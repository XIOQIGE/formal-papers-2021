module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiwei Guo, Orcun Karaca, Sepide Azhdari,
   Maryam Kamgarpour, Giancarlo Ferrari-Trecate, "Actuator Placement for Structural
   Controllability beyond Strong Connectivity and towards Robustness", arXiv:2104.01850,
   https://arxiv.org/abs/2104.01850. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01850.CactusBud

import PaperLib.Optimization.Control.Controllability.Hautus

/-!
# Cactus Realization and Spectral Separation

This module proves the controllability of the exponentially weighted stem-bud cactus realization
matrix $A_0 = \mathrm{cactusMatrix}(\mathrm{pred}, \sigma, L)$ via the real
Popov–Belevitch–Hautus (PBH) spectral-separation criterion (`arXiv:2104.01850`, Section II-B,
citing Lin 1974, Theorem 1).

Using the bud-cycle spectral separation lemmas and bud-parent tree propagation from
`Papers.arxiv_2104_01850.CactusBud`, any complex left eigenvector of $(A_0, B(S))$ vanishes on all
non-ancestor stems (`cactusStem_not_anc_zero`) and hence vanishes identically
(`cactusMatrix_isControllable`).

## Main declarations

* `cactusMatrix_isControllable`: controllability of `cactusMatrix pred σ L` paired with
  `actuatorMatrix S` via the real PBH test and spectral separation across bud cycles.

## Source correspondence

* `root.tex`, Section II-B
  (``): controllability of the cactus realization matrix in
  the sufficiency proof of Lin's structural controllability theorem.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_01850

open Finset Function Matrix Relation

section CactusRealization
variable {V : Type*}

private lemma cactusStem_not_anc_zero [Fintype V] [DecidableEq V]
    {pred : V → Option V}
    {σ : Equiv.Perm {u : V // ¬ InStem pred u}}
    {L : List ({u : V // ¬ InStem pred u} × V)} {lam : ℂ} {w : V → ℂ}
    (heig : ∀ u : V,
      (∑ z : V, (if pred z = some u then
        @ite _ (InStem pred z) (Classical.propDecidable _) (1 : ℂ)
          (∑ t : Fin L.length,
            if z ∈ cactusBudCycle σ (L[t.1]).1 then
              algebraMap ℝ ℂ (cactusCycleWeight (Fintype.card V) t.1)
            else 0)
      else 0) * w z) +
      (∑ t : Fin L.length, if u = (L[t.1]).2 then w ((L[t.1]).1).1 else 0) = lam * w u)
    (hlam_ne : lam ≠ 0) (tmax t_root : Fin L.length)
    (hroot_uniq : ∀ s : Fin L.length,
      Relation.ReflTransGen (CactusBudParent σ L) s tmax → InStem pred (L[s.1]).2 → s = t_root)
    (hw_not_anc : ∀ t : Fin L.length,
      ¬ Relation.ReflTransGen (CactusBudParent σ L) t tmax →
      ∀ y ∈ cactusBudCycle σ (L[t.1]).1, w y = 0)
    (decAnc : ∀ a c : V, Decidable (Relation.ReflTransGen (fun x y ↦ pred x = some y) a c))
    (d : ℕ) (z : V) (hz : InStem pred z)
    (hd : (@Finset.filter V
      (fun a ↦ Relation.ReflTransGen (fun x y ↦ pred x = some y) a z)
      (fun a ↦ decAnc a z) Finset.univ).card ≤ d)
    (hnot : ¬ Relation.ReflTransGen (fun x y ↦ pred x = some y) (L[t_root.1]).2 z) :
    w z = 0 := by
  let ancCount : V → ℕ := fun c ↦
    (@Finset.filter V (fun a ↦ Relation.ReflTransGen (fun x y ↦ pred x = some y) a c)
      (fun a ↦ decAnc a c) Finset.univ).card
  induction d generalizing z with
  | zero =>
    have hd' : ancCount z ≤ 0 := hd
    have hpos : 0 < ancCount z :=
      Finset.card_pos.mpr ⟨z, (@Finset.mem_filter _ _ (fun a ↦ decAnc a z) _ _).mpr
        ⟨Finset.mem_univ z, .refl⟩⟩
    exact absurd hd' (not_le_of_gt hpos)
  | succ d ih =>
    have hd' : ancCount z ≤ d + 1 := hd
    have heig_z := heig z
    have h1 :
        (∑ u : V, (if pred u = some z then
          @ite _ (InStem pred u) (Classical.propDecidable _) (1 : ℂ)
            (∑ t : Fin L.length,
              if u ∈ cactusBudCycle σ (L[t.1]).1 then
                algebraMap ℝ ℂ (cactusCycleWeight (Fintype.card V) t.1)
              else 0)
        else 0) * w u) = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      by_cases huz : pred u = some z
      · have hu_st : InStem pred u := InStem.step huz hz
        have hnot_u : ¬ Relation.ReflTransGen (fun x y ↦ pred x = some y) (L[t_root.1]).2 u :=
          fun hu ↦ hnot (hu.tail huz)
        have hlt_anc : ancCount u < ancCount z := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun a ha ↦ ?_, fun heq ↦ ?_⟩
          · rw [@Finset.mem_filter _ _ (fun a ↦ decAnc a u)] at ha
            exact (@Finset.mem_filter _ _ (fun a ↦ decAnc a z) _ _).mpr
              ⟨Finset.mem_univ a, ha.2.tail huz⟩
          · have hz_mem : z ∈ @Finset.filter V
                (fun a ↦ Relation.ReflTransGen (fun x y ↦ pred x = some y) a u)
                (fun a ↦ decAnc a u) Finset.univ := by
              rw [heq]
              exact (@Finset.mem_filter _ _ (fun a ↦ decAnc a z) _ _).mpr
                ⟨Finset.mem_univ z, .refl⟩
            have hzu : Relation.ReflTransGen (fun x y ↦ pred x = some y) z u :=
              ((@Finset.mem_filter _ _ (fun a ↦ decAnc a u) _ _).mp hz_mem).2
            exact absurd rfl (cactusStem_acyclic (Relation.TransGen.tail' hzu huz) hz)
        have hu_le : ancCount u ≤ d := Nat.lt_succ_iff.mp (lt_of_lt_of_le hlt_anc hd')
        rw [ih u hu_st hu_le hnot_u, mul_zero]
      · simp [huz]
    have h2 :
        (∑ s : Fin L.length, if z = (L[s.1]).2 then w ((L[s.1]).1).1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro s _
      split_ifs with hzs
      · by_cases hancs : Relation.ReflTransGen (CactusBudParent σ L) s tmax
        · have hsr := hroot_uniq s hancs (hzs ▸ hz)
          subst hsr
          exact (hnot (hzs ▸ .refl)).elim
        · exact hw_not_anc s hancs _ (cactusBudCycle_self_mem σ (L[s.1]).1)
      · rfl
    rw [h1, h2, zero_add] at heig_z
    exact (mul_eq_zero.mp heig_z.symm).resolve_left hlam_ne

/-- Controllability of the cactus realization matrix `cactusMatrix pred σ L` via the real
Popov–Belevitch–Hautus test and spectral separation across bud cycles. -/
theorem cactusMatrix_isControllable [Fintype V] [DecidableEq V]
    {S : Finset V} {pred : V → Option V}
    {σ : Equiv.Perm {u : V // ¬ InStem pred u}}
    {L : List ({u : V // ¬ InStem pred u} × V)}
    (hpred_none : ∀ u : V, pred u = none ↔ u ∈ S)
    (hpred_inj : ∀ {u₁ u₂ z : V}, pred u₁ = some z → pred u₂ = some z → u₁ = u₂)
    (hσ_spec : ∀ u : {u : V // ¬ InStem pred u}, pred u.1 = some (σ u).1)
    (hinv : ∀ i : Fin L.length,
      Disjoint (cactusBudCycle σ (L[i.1]).1) (cactusReached σ (L.take i.1)) ∧
      (L[i.1]).2 ∈ cactusReached σ (L.take i.1))
    (hreached_univ : cactusReached σ L = Finset.univ) :
    Matrix.IsControllable (cactusMatrix pred σ L) (actuatorMatrix S) := by
  classical
  have hcw_pos : ∀ t : ℕ, 0 < cactusCycleWeight (Fintype.card V) t :=
    cactusCycleWeight_pos (Fintype.card V)
  rw [Matrix.isControllable_real_iff_pbh]
  intro lam w hw_ne hAw hBw
  have hw_S : ∀ s ∈ S, w s = 0 := by
    intro s hs
    have h0 := congrFun hBw s
    simp only [mulVec, dotProduct, Matrix.map_apply, transpose_apply, Pi.zero_apply] at h0
    rw [Finset.sum_eq_single s] at h0
    · simpa [actuatorMatrix_apply, hs] using h0
    · intro u _ hus; simp [actuatorMatrix_apply, hus]
    · intro hs'; exact (hs' (Finset.mem_univ s)).elim
  have hdisj : ∀ {t₁ t₂ : Fin L.length}, t₁ ≠ t₂ →
      Disjoint (cactusBudCycle σ (L[t₁.1]).1) (cactusBudCycle σ (L[t₂.1]).1) :=
    fun hne ↦ cactusCycle_disjoint_of_ne hinv hne
  have heig := cactusMatrix_eig_expanded hAw
  have hstep := cactusCycle_step_eq hpred_inj hσ_spec hdisj heig
  have hlam_ne : lam ≠ 0 := by
    intro hlam0
    have hw_bud0 : ∀ (d : ℕ) (t : Fin L.length), L.length - t.1 ≤ d →
        ∀ y ∈ cactusBudCycle σ (L[t.1]).1, w y = 0 := by
      intro d
      induction d with
      | zero => intro t hd _ _; omega
      | succ d ih =>
        intro t hd y hy
        rw [cactusBudCycle_def] at hy
        rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
        have hst := hstep t k
        have hbr :
            (∑ t' : Fin L.length,
              if (((σ ^ (k + 1)) (L[t.1]).1).1) = (L[t'.1]).2 then
                w ((L[t'.1]).1).1
              else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro t' _
          split_ifs with heq
          · by_cases hlt : t < t'
            · exact ih t' (by omega) _ (cactusBudCycle_self_mem σ (L[t'.1]).1)
            · exfalso
              have hreach_t' : (((σ ^ (k + 1)) (L[t.1]).1).1) ∈ cactusReached σ (L.take t'.1) :=
                heq ▸ (hinv t').2
              have hsub : cactusReached σ (L.take t'.1) ⊆ cactusReached σ (L.take t.1) := by
                have hle : t'.1 ≤ t.1 := by omega
                intro x hx
                rw [cactusReached_def] at hx ⊢
                rcases Finset.mem_union.mp hx with hx1 | hx2
                · exact Finset.mem_union_left _ hx1
                · rcases Finset.mem_biUnion.mp hx2 with ⟨q, hq, hxq⟩
                  have hq_take : q ∈ (L.take t.1).toFinset := by
                    rw [List.mem_toFinset, List.mem_take_iff_getElem] at hq ⊢
                    obtain ⟨idx, hidx, rfl⟩ := hq
                    exact ⟨idx, by omega, rfl⟩
                  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq_take, hxq⟩)
              exact Finset.disjoint_left.mp (hinv t).1
                (cactusBudCycle_pow_mem σ (L[t.1]).1 (k + 1)) (hsub hreach_t')
          · rfl
        rw [hbr, add_zero, hlam0, zero_mul] at hst
        exact (mul_eq_zero.mp hst).resolve_left
          (Complex.ofReal_ne_zero.mpr (hcw_pos t.1).ne')
    have hw_stem0 : ∀ u : V, InStem pred u → w u = 0 := by
      intro u hu
      refine InStem.induction (pred := pred) (motive := fun u ↦ w u = 0)
        (fun h0 ↦ hw_S _ ((hpred_none _).mp h0)) (fun {u p} hup hp ih ↦ ?_) hu
      have heig_p := heig p
      have h1 :
          (∑ z : V, (if pred z = some p then
            @ite _ (InStem pred z) (Classical.propDecidable _) (1 : ℂ)
              (∑ t : Fin L.length,
                if z ∈ cactusBudCycle σ (L[t.1]).1 then
                  algebraMap ℝ ℂ (cactusCycleWeight (Fintype.card V) t.1)
                else 0)
          else 0) * w z) = w u := by
        rw [Finset.sum_eq_single u]
        · simp [hup, InStem.step hup hp]
        · intro z _ hzu
          by_cases hzp : pred z = some p
          · exfalso; exact hzu (hpred_inj hzp hup)
          · simp [hzp]
        · intro h; exact (h (Finset.mem_univ u)).elim
      have h2 :
          (∑ t : Fin L.length, if p = (L[t.1]).2 then w ((L[t.1]).1).1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro t _
        split_ifs with hpt
        · exact hw_bud0 L.length t (by omega) _ (cactusBudCycle_self_mem σ (L[t.1]).1)
        · rfl
      rw [h1, h2, add_zero, ih, mul_zero] at heig_p
      exact heig_p
    apply hw_ne
    ext v
    have hv_reach : v ∈ cactusReached σ L := hreached_univ ▸ Finset.mem_univ v
    rw [cactusReached_def] at hv_reach
    rcases Finset.mem_union.mp hv_reach with hv1 | hv2
    · exact hw_stem0 v (Finset.mem_filter.mp hv1).2
    · rcases Finset.mem_biUnion.mp hv2 with ⟨p, hp, hvp⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hp)
      exact hw_bud0 L.length ⟨idx, hidx⟩ (by omega) v hvp
  let P_act : Fin L.length → Prop := fun t ↦ ∃ y ∈ cactusBudCycle σ (L[t.1]).1, w y ≠ 0
  by_cases hex_bud : ∃ t : Fin L.length, P_act t
  · let activeIdx : Finset (Fin L.length) :=
      @Finset.filter _ P_act (Classical.decPred P_act) Finset.univ
    have hactive_ne : activeIdx.Nonempty := by
      obtain ⟨t, ht⟩ := hex_bud
      exact ⟨t, (@Finset.mem_filter _ P_act (Classical.decPred P_act) _ _).mpr
        ⟨Finset.mem_univ t, ht⟩⟩
    let tmax : Fin L.length := activeIdx.max' hactive_ne
    have htmax_mem : tmax ∈ activeIdx := Finset.max'_mem activeIdx hactive_ne
    have htmax_ex : P_act tmax :=
      ((@Finset.mem_filter _ P_act (Classical.decPred P_act) _ _).mp htmax_mem).2
    have hw_gt_tmax : ∀ t : Fin L.length, tmax < t →
        ∀ y ∈ cactusBudCycle σ (L[t.1]).1, w y = 0 := by
      intro t hgt y hy
      by_contra hwy
      have hmem : t ∈ activeIdx :=
        (@Finset.mem_filter _ P_act (Classical.decPred P_act) _ _).mpr
          ⟨Finset.mem_univ t, y, hy, hwy⟩
      exact not_lt_of_ge (Finset.le_max' activeIdx t hmem) hgt
    have hbridge_tmax : ∀ y ∈ cactusBudCycle σ (L[tmax.1]).1,
        (∑ t' : Fin L.length, if y = (L[t'.1]).2 then w ((L[t'.1]).1).1 else 0) = 0 := by
      intro y hy
      apply Finset.sum_eq_zero
      intro t' _
      split_ifs with heq
      · by_cases hlt : tmax < t'
        · exact hw_gt_tmax t' hlt _ (cactusBudCycle_self_mem σ (L[t'.1]).1)
        · exfalso
          have hreach_t' : y ∈ cactusReached σ (L.take t'.1) := heq ▸ (hinv t').2
          have hsub : cactusReached σ (L.take t'.1) ⊆ cactusReached σ (L.take tmax.1) := by
            have hle : t'.1 ≤ tmax.1 := by omega
            intro x hx
            rw [cactusReached_def] at hx ⊢
            rcases Finset.mem_union.mp hx with hx1 | hx2
            · exact Finset.mem_union_left _ hx1
            · rcases Finset.mem_biUnion.mp hx2 with ⟨q, hq, hxq⟩
              have hq_take : q ∈ (L.take tmax.1).toFinset := by
                rw [List.mem_toFinset, List.mem_take_iff_getElem] at hq ⊢
                obtain ⟨idx, hidx, rfl⟩ := hq
                exact ⟨idx, by omega, rfl⟩
              exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hq_take, hxq⟩)
          exact Finset.disjoint_left.mp (hinv tmax).1 hy (hsub hreach_t')
      · rfl
    have hlam_norm : ‖lam‖ = cactusCycleWeight (Fintype.card V) tmax.1 := by
      by_contra hne_norm
      obtain ⟨y, hy, hwy⟩ := htmax_ex
      exact hwy (cactusCycle_zero_of_bridge_zero hstep hlam_ne tmax hne_norm hbridge_tmax y hy)
    have hw_btmax_ne : w ((L[tmax.1]).1).1 ≠ 0 := by
      intro hb0
      obtain ⟨y, hy, hwy⟩ := htmax_ex
      rw [cactusBudCycle_def] at hy
      rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
      have hpow0 : ∀ j : ℕ, w (((σ ^ j) (L[tmax.1]).1).1) = 0 := by
        intro j
        induction j with
        | zero => simpa using hb0
        | succ j ih =>
          have hst := hstep tmax j
          rw [ih, mul_zero, hbridge_tmax _ (cactusBudCycle_pow_mem σ (L[tmax.1]).1 (j + 1)),
            add_zero] at hst
          exact (mul_eq_zero.mp hst.symm).resolve_left hlam_ne
      exact hwy (hpow0 k)
    have hnorm_ne_of_ne : ∀ t : Fin L.length, t ≠ tmax →
        ‖lam‖ ≠ cactusCycleWeight (Fintype.card V) t.1 := by
      intro t hne heq
      rw [hlam_norm, cactusCycleWeight_def, cactusCycleWeight_def] at heq
      have hexp_eq : (Fintype.card V + 1) ^ tmax.1 = (Fintype.card V + 1) ^ t.1 :=
        pow_right_injective₀ (a := (2 : ℝ)) (by norm_num) (by norm_num) heq
      have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨(L[tmax.1]).2⟩
      have hval_eq : tmax.1 = t.1 := by
        rcases lt_trichotomy tmax.1 t.1 with h1 | h2 | h3
        · exfalso
          have := Nat.pow_lt_pow_right (by omega : 1 < Fintype.card V + 1) h1
          omega
        · exact h2
        · exfalso
          have := Nat.pow_lt_pow_right (by omega : 1 < Fintype.card V + 1) h3
          omega
      exact hne (Fin.ext hval_eq).symm
    have hbp_lt : ∀ {p c : Fin L.length}, CactusBudParent σ L p c → p < c :=
      fun hbp ↦ cactusBudParent_lt hinv hbp
    have hbp_uniq : ∀ {p₁ p₂ c : Fin L.length},
        CactusBudParent σ L p₁ c → CactusBudParent σ L p₂ c → p₁ = p₂ := by
      intro p₁ p₂ c h1 h2
      rw [cactusBudParent_def] at h1 h2
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hne) h1 h2
    have hw_not_anc_bud : ∀ t : Fin L.length,
        ¬ Relation.ReflTransGen (CactusBudParent σ L) t tmax →
        ∀ y ∈ cactusBudCycle σ (L[t.1]).1, w y = 0 :=
      fun t hnot ↦ cactusBud_not_anc_zero hstep hlam_ne tmax hw_gt_tmax hnorm_ne_of_ne
        hbp_lt L.length t (by omega) hnot
    have hw_anc_bud : ∀ t : Fin L.length,
        Relation.ReflTransGen (CactusBudParent σ L) t tmax → w ((L[t.1]).1).1 ≠ 0 :=
      fun t hanc ↦ cactusBud_anc_ne_zero hstep hlam_ne tmax hw_btmax_ne hw_not_anc_bud
        hbp_lt hbp_uniq L.length t (by omega) hanc
    obtain ⟨t_root, hroot_anc, hroot_stem⟩ :
        ∃ t_root : Fin L.length,
          Relation.ReflTransGen (CactusBudParent σ L) t_root tmax ∧
            InStem pred (L[t_root.1]).2 := by
      have hex_root : ∀ (k : ℕ) (t : Fin L.length), t.1 ≤ k →
          Relation.ReflTransGen (CactusBudParent σ L) t tmax →
          ∃ t_root : Fin L.length,
            Relation.ReflTransGen (CactusBudParent σ L) t_root tmax ∧
              InStem pred (L[t_root.1]).2 := by
        intro k
        induction k with
        | zero =>
          intro t hk hanc
          have hx_reach := (hinv t).2
          have htake0 : L.take t.1 = [] := by
            have : t.1 = 0 := by omega
            simp [this]
          rw [htake0, cactusReached_def, List.toFinset_nil, Finset.biUnion_empty,
            Finset.union_empty, Finset.mem_filter] at hx_reach
          exact ⟨t, hanc, hx_reach.2⟩
        | succ k ih =>
          intro t hk hanc
          have hx_reach := (hinv t).2
          rw [cactusReached_def] at hx_reach
          rcases Finset.mem_union.mp hx_reach with hx1 | hx2
          · exact ⟨t, hanc, (Finset.mem_filter.mp hx1).2⟩
          · rcases Finset.mem_biUnion.mp hx2 with ⟨q, hq, hxq⟩
            rw [List.mem_toFinset, List.mem_take_iff_getElem] at hq
            obtain ⟨idx, hidx, hq_eq⟩ := hq
            let t' : Fin L.length := ⟨idx, by omega⟩
            have hbp : CactusBudParent σ L t' t := by
              dsimp only [t']
              rw [cactusBudParent_def, hq_eq]
              exact hxq
            have ht'_lt : t' < t := hbp_lt hbp
            exact ih t' (by omega) (Relation.ReflTransGen.head hbp hanc)
      exact hex_root L.length tmax (le_of_lt tmax.2) .refl
    have hroot_uniq : ∀ s : Fin L.length,
        Relation.ReflTransGen (CactusBudParent σ L) s tmax →
        InStem pred (L[s.1]).2 → s = t_root := by
      intro s hancs hstems
      by_contra hne_s
      rcases cactusBudAnc_linear hbp_uniq hroot_anc hancs with hrs | hsr
      · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hrs with rfl | htr
        · exact hne_s rfl
        · obtain ⟨p, _, hps⟩ := Relation.TransGen.tail'_iff.mp htr
          rw [cactusBudParent_def, cactusBudCycle_def] at hps
          rcases Finset.mem_image.mp hps with ⟨j, _, hj_eq⟩
          have hnot_st : ¬InStem pred (L[s.1]).2 := hj_eq ▸ ((σ ^ j) (L[p.1]).1).2
          exact hnot_st hstems
      · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hsr with rfl | htr
        · exact hne_s rfl
        · obtain ⟨p, _, hpr⟩ := Relation.TransGen.tail'_iff.mp htr
          rw [cactusBudParent_def, cactusBudCycle_def] at hpr
          rcases Finset.mem_image.mp hpr with ⟨j, _, hj_eq⟩
          have hnot_st : ¬InStem pred (L[t_root.1]).2 := hj_eq ▸ ((σ ^ j) (L[p.1]).1).2
          exact hnot_st hroot_stem
    let x_root : V := (L[t_root.1]).2
    let StemAnc : V → V → Prop := Relation.ReflTransGen (fun x y ↦ pred x = some y)
    have hw_not_stem_anc : ∀ z : V, InStem pred z → ¬ StemAnc x_root z → w z = 0 :=
      fun z hz hnot ↦ cactusStem_not_anc_zero heig hlam_ne tmax t_root hroot_uniq
        hw_not_anc_bud (Classical.decRel _) (Fintype.card V) z hz (Finset.card_le_univ _) hnot
    have hw_stem_anc : ∀ u : V, InStem pred u → StemAnc x_root u → w u ≠ 0 := by
      intro u hu hanc
      induction hanc with
      | refl =>
        have heig_x := heig x_root
        have h1 :
            (∑ z : V, (if pred z = some x_root then
              @ite _ (InStem pred z) (Classical.propDecidable _) (1 : ℂ)
                (∑ t : Fin L.length,
                  if z ∈ cactusBudCycle σ (L[t.1]).1 then
                    algebraMap ℝ ℂ (cactusCycleWeight (Fintype.card V) t.1)
                  else 0)
            else 0) * w z) = 0 := by
          apply Finset.sum_eq_zero
          intro z _
          by_cases hzx : pred z = some x_root
          · have hz_st : InStem pred z := InStem.step hzx hu
            have hnot_z : ¬ StemAnc x_root z := by
              intro hz_anc
              rcases Relation.reflTransGen_iff_eq_or_transGen.mp hz_anc with rfl | htr
              · exact cactusStem_acyclic (.single hzx) hz_st rfl
              · exact cactusStem_acyclic (htr.tail hzx) hu rfl
            rw [hw_not_stem_anc z hz_st hnot_z, mul_zero]
          · simp [hzx]
        have h2 :
            (∑ s : Fin L.length, if x_root = (L[s.1]).2 then w ((L[s.1]).1).1 else 0) =
              w ((L[t_root.1]).1).1 := by
          rw [Finset.sum_eq_single t_root]
          · simp [x_root]
          · intro s _ hsr
            split_ifs with hxs
            · by_cases hancs : Relation.ReflTransGen (CactusBudParent σ L) s tmax
              · exact (hsr (hroot_uniq s hancs (hxs ▸ hu))).elim
              · exact hw_not_anc_bud s hancs _ (cactusBudCycle_self_mem σ (L[s.1]).1)
            · rfl
          · intro h; exact (h (Finset.mem_univ t_root)).elim
        rw [h1, h2, zero_add] at heig_x
        intro hwx0
        rw [hwx0, mul_zero] at heig_x
        exact hw_anc_bud t_root hroot_anc heig_x
      | @tail u p hanc_u hup ih =>
        have hu_st : InStem pred u := InStem.step hup hu
        have hwu_ne : w u ≠ 0 := ih hu_st
        have heig_p := heig p
        have h1 :
            (∑ z : V, (if pred z = some p then
              @ite _ (InStem pred z) (Classical.propDecidable _) (1 : ℂ)
                (∑ t : Fin L.length,
                  if z ∈ cactusBudCycle σ (L[t.1]).1 then
                    algebraMap ℝ ℂ (cactusCycleWeight (Fintype.card V) t.1)
                  else 0)
            else 0) * w z) = w u := by
          rw [Finset.sum_eq_single u]
          · simp [hup, hu_st]
          · intro z _ hzu
            by_cases hzp : pred z = some p
            · exfalso; exact hzu (hpred_inj hzp hup)
            · simp [hzp]
          · intro h; exact (h (Finset.mem_univ u)).elim
        have h2 :
            (∑ s : Fin L.length, if p = (L[s.1]).2 then w ((L[s.1]).1).1 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro s _
          split_ifs with hps
          · by_cases hancs : Relation.ReflTransGen (CactusBudParent σ L) s tmax
            · have hsr := hroot_uniq s hancs (hps ▸ hu)
              subst hsr
              exfalso
              have htr : Relation.TransGen (fun x y ↦ pred x = some y) x_root p :=
                Relation.TransGen.tail' hanc_u hup
              have hx_st : InStem pred x_root := by
                dsimp only [x_root]
                rw [← hps]
                exact hu
              exact cactusStem_acyclic htr hx_st hps.symm
            · exact hw_not_anc_bud s hancs _ (cactusBudCycle_self_mem σ (L[s.1]).1)
          · rfl
        rw [h1, h2, add_zero] at heig_p
        intro hwp0
        rw [hwp0, mul_zero] at heig_p
        exact hwu_ne heig_p
    have hw_to_S : ∀ u : V, InStem pred u → StemAnc x_root u → False := by
      intro u hu
      refine InStem.induction (pred := pred) (motive := fun u ↦ StemAnc x_root u → False)
        (fun h0 hanc ↦ hw_stem_anc _ (InStem.root h0) hanc (hw_S _ ((hpred_none _).mp h0)))
        (fun hup _ ih hanc ↦ ih (hanc.tail hup)) hu
    exact hw_to_S x_root hroot_stem .refl
  · push Not at hex_bud
    have hw_stem : ∀ u : V, InStem pred u → w u = 0 := by
      intro u hu
      refine InStem.induction (pred := pred) (motive := fun u ↦ w u = 0)
        (fun h0 ↦ hw_S _ ((hpred_none _).mp h0)) (fun {u p} hup hp ih ↦ ?_) hu
      have heig_p := heig p
      have h1 :
          (∑ z : V, (if pred z = some p then
            @ite _ (InStem pred z) (Classical.propDecidable _) (1 : ℂ)
              (∑ t : Fin L.length,
                if z ∈ cactusBudCycle σ (L[t.1]).1 then
                  algebraMap ℝ ℂ (cactusCycleWeight (Fintype.card V) t.1)
                else 0)
          else 0) * w z) = w u := by
        rw [Finset.sum_eq_single u]
        · simp [hup, InStem.step hup hp]
        · intro z _ hzu
          by_cases hzp : pred z = some p
          · exfalso; exact hzu (hpred_inj hzp hup)
          · simp [hzp]
        · intro h; exact (h (Finset.mem_univ u)).elim
      have h2 :
          (∑ t : Fin L.length, if p = (L[t.1]).2 then w ((L[t.1]).1).1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro t _
        split_ifs with hpt
        · by_contra hne
          exact hex_bud t ⟨_, cactusBudCycle_self_mem σ (L[t.1]).1, hne⟩
        · rfl
      rw [h1, h2, add_zero, ih, mul_zero] at heig_p
      exact heig_p
    apply hw_ne
    ext v
    have hv_reach : v ∈ cactusReached σ L := hreached_univ ▸ Finset.mem_univ v
    rw [cactusReached_def] at hv_reach
    rcases Finset.mem_union.mp hv_reach with hv1 | hv2
    · exact hw_stem v (Finset.mem_filter.mp hv1).2
    · rcases Finset.mem_biUnion.mp hv2 with ⟨p, hp, hvp⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hp)
      by_contra hne
      exact hex_bud ⟨idx, hidx⟩ ⟨v, hvp, hne⟩

end CactusRealization

end Papers.arxiv_2104_01850
