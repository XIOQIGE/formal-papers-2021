module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind S. Sankar, Anand Louis, Meghana
   Nasre, Prajakta Nimbhorkar, "Matchings with Group Fairness Constraints: Online and Offline
   Algorithms", arXiv:2105.09522, https://arxiv.org/abs/2105.09522. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09522.OnlineDual
import CslibFrontier.Probability.TupleSampler
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-Order `1 - 1/e` Competitive Ratio for Laminar Many-to-Many CMM

Completes the proof of Theorem 4 (`\label{thm:approx-online-random}`, `main.tex:322-324, 681-875`)
of Sankar, Louis, Nasre, and Nimbhorkar (`arXiv:2105.09522`): for any Many-to-Many CMM instance
whose platform and item fairness classes form laminar families, the irrevocable online greedy
algorithm against any fixed platform ranking achieves expected matching size at least
`(1 - e⁻¹) * |M*|` under a uniformly random arrival permutation of items (Model 3).

## Main definitions

* `expectedRandomOrderMatchingSize`: expected matching cardinality over uniform arrival
  permutations `π : A ≃ Fin (Fintype.card A)`.

## Main results

* `sum_telescopingDual_update_ge`: discrete column dual-sum bound `≥ K * (1 - (K / (K + 1)) ^ K)`
  on every edge `(a_i, p) ∈ I.edges`.
* `grid_competitive_ratio_lp`: discrete `1 - (K / (K + 1)) ^ K` competitive ratio on `A → Fin K`.
* `thm_approx_online_random_lp`, `thm_approx_online_random`: exact `1 - e⁻¹` random-order
  competitive ratio.
-/

open scoped Topology
open Filter Cslib.Algorithms.Online.BipartiteMatching

public section

namespace Papers.arxiv_2105_09522

section RandomOrderTheorem

variable {A P : Type*} [Fintype A] [DecidableEq A] [DecidableEq P]

private theorem sum_djkWeight_range' {K t : ℕ} (ht : t ≤ K) :
    ∑ k ∈ Finset.range t, djkWeight K k = (K : ℝ) * (djkWeight K t - djkWeight K 0) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le ht)]
    have hsub : K - t = (K - (t + 1)) + 1 := by omega
    have hstep : djkWeight K t = ((K : ℝ) / ((K : ℝ) + 1)) * djkWeight K (t + 1) := by
      simp only [djkWeight, hsub, pow_succ']
    have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
    rw [hstep]
    field_simp [hK1]
    ring

private theorem djkWeight_balance' {K t : ℕ} (ht : t ≤ K) :
    (∑ k ∈ Finset.range t, djkWeight K k) + (K : ℝ) * (1 - djkWeight K t) =
      (K : ℝ) * (1 - ((K : ℝ) / ((K : ℝ) + 1)) ^ K) := by
  rw [sum_djkWeight_range' ht]
  simp only [djkWeight, Nat.sub_zero]
  ring

/-- **Column dual-sum lower bound**: for any edge `(a_i, p) ∈ I.edges` and any fixed ranks `y` on
the remaining items, summing `(telescopingLaminarDual ...).edgeSum a_i p` over all `r : Fin K`
for `y[a_i ↦ r]` is at least `K * (1 - (K / (K + 1)) ^ K)`. -/
theorem sum_telescopingDual_update_ge {K : ℕ} (I : ManyToManyCMM A P)
    (hlam : I.HasLaminarClasses) {platOrder : List P} (hndP : platOrder.Nodup)
    (hP : ∀ p : P, p ∈ platOrder)
    (y : A → Fin K) (ord : A ≃ Fin (Fintype.card A))
    {a_i : A} {p : P} (he : (a_i, p) ∈ I.edges) :
    (K : ℝ) * (1 - ((K : ℝ) / ((K : ℝ) + 1)) ^ K) ≤
      ∑ r : Fin K,
        (telescopingLaminarDual I hlam (Function.update y a_i r)
          (onlineGreedyCMM I platOrder (gridArrivals (Function.update y a_i r) ord))).edgeSum
          a_i p := by
  classical
  let M_of : Fin K → Finset (A × P) := fun r =>
    onlineGreedyCMM I platOrder (gridArrivals (Function.update y a_i r) ord)
  let M_before : Fin K → Finset (A × P) := fun r =>
    onlineGreedyCMM I platOrder
      ((gridArrivals (Function.update y a_i r) ord).filter
        (fun b => decide (gridKey (Function.update y a_i r) ord b <
          gridKey (Function.update y a_i r) ord a_i)))
  let covered : Fin K → Prop := fun r =>
    (itemConstraints I hlam a_i).IsCovered (ManyToOneCMM.matchedPlatforms (M_of r) a_i) p
  have hmatch_eq : ∀ r : Fin K,
      ManyToOneCMM.matchedPlatforms (M_of r) a_i =
        LaminarConstraints.greedyLaminar (itemConstraints I hlam a_i) platOrder
          (availPlatforms I hlam (M_before r) a_i) := by
    intro r
    set y_r := Function.update y a_i r
    set pref := (gridArrivals y_r ord).filter
      (fun b => decide (gridKey y_r ord b < gridKey y_r ord a_i))
    set suf := (gridArrivals y_r ord).filter
      (fun b => decide (gridKey y_r ord a_i < gridKey y_r ord b))
    have hsplit := gridArrivals_split_at y_r ord a_i
    have hnot_pref : a_i ∉ pref := by
      intro h; exact lt_irrefl _ (of_decide_eq_true (List.mem_filter.mp h).2)
    have hnot_suf : a_i ∉ suf := by
      intro h; exact lt_irrefl _ (of_decide_eq_true (List.mem_filter.mp h).2)
    have hfresh : ManyToOneCMM.matchedPlatforms (M_before r) a_i = ∅ := by
      ext q
      simp only [ManyToOneCMM.mem_matchedPlatforms, Finset.notMem_empty, iff_false]
      intro h
      exact hnot_pref (mem_onlineGreedyCMM_items I platOrder pref h).1
    have hM_before_feas : I.IsFeasible (M_before r) := isFeasible_onlineGreedyCMM I platOrder pref
    have hstep_eq : ManyToOneCMM.matchedPlatforms (M_of r) a_i =
        ManyToOneCMM.matchedPlatforms (onlineArrivalStep I platOrder (M_before r) a_i) a_i := by
      ext q
      simp only [ManyToOneCMM.mem_matchedPlatforms]
      have hfull : M_of r = suf.foldl (onlineArrivalStep I platOrder)
          (onlineArrivalStep I platOrder (M_before r) a_i) := by
        change onlineGreedyCMM I platOrder (gridArrivals y_r ord) = _
        rw [hsplit]
        have hcat : pref ++ a_i :: suf = (pref ++ [a_i]) ++ suf := by simp
        rw [hcat, onlineGreedyCMM_append, onlineGreedyCMM_append_singleton]
      rw [hfull]
      have hstep_feas := isFeasible_onlineArrivalStep I platOrder hM_before_feas a_i
      have hspec := foldl_online_spec I platOrder suf
        (onlineArrivalStep I platOrder (M_before r) a_i) hstep_feas
      constructor
      · intro h
        rcases hspec.2.2 (a_i, q) h with hin | ⟨hmem, _⟩
        · exact hin
        · exact absurd hmem hnot_suf
      · exact fun h => hspec.2.1 h
    rw [hstep_eq]
    exact matchedPlatforms_onlineArrivalStep_eq I hlam hndP hM_before_feas hfresh
  have halpha_of_cov : ∀ r : Fin K, covered r →
      djkWeight K r.1 ≤
        (telescopingLaminarDual I hlam (Function.update y a_i r) (M_of r)).edgeSum a_i p := by
    intro r hcr
    have hMfeas := isFeasible_onlineGreedyCMM I platOrder
      (gridArrivals (Function.update y a_i r) ord)
    have hα := telescopingLaminarDual_alpha_ge_of_isCovered I hlam
      (Function.update y a_i r) hMfeas hcr
    simp only [Function.update_self] at hα
    have hd := DualAssignment.isNonneg_iff.mp
      (telescopingLaminarDual_isNonneg I hlam (Function.update y a_i r) (M_of r))
    have hβ_nn : 0 ≤ (telescopingLaminarDual I hlam (Function.update y a_i r) (M_of r)).betaAll p +
        ∑ k : Fin (I.platformClasses p).length,
          if a_i ∈ ((I.platformClasses p)[k]).members then
            (telescopingLaminarDual I hlam (Function.update y a_i r) (M_of r)).betaClass p k
          else 0 :=
      add_nonneg (hd.2.2.2.1 p) (Finset.sum_nonneg fun k _ => by
        split_ifs; exacts [hd.2.2.2.2 p k, le_rfl])
    rw [DualAssignment.edgeSum_eq]
    linarith
  by_cases hall : ∀ r : Fin K, covered r
  · calc (K : ℝ) * (1 - ((K : ℝ) / ((K : ℝ) + 1)) ^ K)
        = ∑ k ∈ Finset.range K, djkWeight K k := by
          have := djkWeight_balance' (K := K) (t := K) le_rfl
          simp only [djkWeight, Nat.sub_self, pow_zero, sub_self, mul_zero, add_zero] at this
          exact this.symm
      _ = ∑ r : Fin K, djkWeight K r.1 := (Fin.sum_univ_eq_sum_range (djkWeight K) K).symm
      _ ≤ ∑ r : Fin K,
            (telescopingLaminarDual I hlam (Function.update y a_i r) (M_of r)).edgeSum a_i p :=
          Finset.sum_le_sum fun r _ => halpha_of_cov r (hall r)
  · push Not at hall
    let unc := Finset.univ.filter fun r : Fin K => ¬ covered r
    have hunc_ne : unc.Nonempty := by
      obtain ⟨r, hr⟩ := hall
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
    obtain ⟨θ, hθ_mem, hθ_min⟩ := unc.exists_min_image Fin.val hunc_ne
    have hθ_unc : ¬ covered θ := (Finset.mem_filter.mp hθ_mem).2
    have hcov_lt : ∀ r : Fin K, r.1 < θ.1 → covered r := by
      intro r hr
      by_contra hnc
      have hle := hθ_min r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hnc⟩)
      omega
    have hblocked_θ : (platformConstraints I hlam p).IsBlocked
        (ManyToOneCMM.matchedItems (M_before θ) p) a_i := by
      by_contra hnb
      have hp_avail : p ∈ availPlatforms I hlam (M_before θ) a_i :=
        mem_availPlatforms_iff.mpr ⟨he, hnb⟩
      have hcov_θ : covered θ := by
        dsimp only [covered]
        rw [hmatch_eq θ]
        exact LaminarConstraints.greedyLaminar_covered_of_mem_avail
          (itemConstraints I hlam a_i) platOrder _ (hP p) hp_avail
      exact hθ_unc hcov_θ
    have hbeta_ge : ∀ r : Fin K,
        1 - djkWeight K θ.1 ≤
          (telescopingLaminarDual I hlam (Function.update y a_i r) (M_of r)).betaAll p +
          ∑ k : Fin (I.platformClasses p).length,
            if a_i ∈ ((I.platformClasses p)[k]).members then
              (telescopingLaminarDual I hlam (Function.update y a_i r) (M_of r)).betaClass p k
            else 0 := by
      intro r
      set y_r := Function.update y a_i r
      set y_θ := Function.update y a_i θ
      set L_le := (gridArrivals y_r ord).filter
        (fun b => decide (gridKey y_r ord b ≤ gridKey y_θ ord a_i))
      have hnd_le : L_le.Nodup := (nodup_gridArrivals y_r ord).filter _
      have hdel_eq : L_le.filter (· ≠ a_i) =
          (gridArrivals y_θ ord).filter
            (fun b => decide (gridKey y_θ ord b < gridKey y_θ ord a_i)) :=
        filter_ne_prefix_update_eq y ord a_i r θ
      have hinv := (onlineGreedyCMM_deleteItem_invariant I hlam hndP hnd_le a_i).1
      have hbl_le : (platformConstraints I hlam p).IsBlocked
          (ManyToOneCMM.matchedItems (onlineGreedyCMM I platOrder L_le) p) a_i := by
        refine hinv p a_i ?_
        rw [hdel_eq]
        exact hblocked_θ
      have hpref_eq := split_filter_le_of_pairwise_lt (gridKey y_r ord)
        (gridKey y_θ ord a_i) (gridArrivals y_r ord) (pairwise_gridArrivals y_r ord)
      have hM_le_sub : onlineGreedyCMM I platOrder L_le ⊆ M_of r := by
        change onlineGreedyCMM I platOrder L_le ⊆ onlineGreedyCMM I platOrder (gridArrivals y_r ord)
        rw [hpref_eq]
        exact onlineGreedyCMM_prefix_subset I platOrder L_le _
      obtain ⟨c, hc, ha_c, hq_le⟩ := LaminarConstraints.isBlocked_iff.mp hbl_le
      have hM_r_feas : I.IsFeasible (M_of r) := isFeasible_onlineGreedyCMM I platOrder _
      have hpf_r := ((isFeasible_iff_laminarConstraints I hlam).mp hM_r_feas).2.1 p
      have hsub_inter :
          ManyToOneCMM.matchedItems (onlineGreedyCMM I platOrder L_le) p ∩ c.members ⊆
            ManyToOneCMM.matchedItems (M_of r) p ∩ c.members :=
        Finset.inter_subset_inter_right (ManyToOneCMM.matchedItems_mono hM_le_sub p)
      have hcard_eq : (ManyToOneCMM.matchedItems (M_of r) p ∩ c.members).card = c.quota :=
        le_antisymm ((LaminarConstraints.isFeasible_iff.mp hpf_r) c hc)
          (hq_le.trans (Finset.card_le_card hsub_inter))
      have hinter_eq :
          ManyToOneCMM.matchedItems (onlineGreedyCMM I platOrder L_le) p ∩ c.members =
            ManyToOneCMM.matchedItems (M_of r) p ∩ c.members :=
        Finset.eq_of_subset_of_card_le hsub_inter (by rw [hcard_eq]; exact hq_le)
      have hall_le : ∀ b ∈ ManyToOneCMM.matchedItems (M_of r) p ∩ c.members, (y_r b).1 ≤ θ.1 := by
        intro b hb
        rw [← hinter_eq] at hb
        have hbL : b ∈ L_le :=
          (mem_onlineGreedyCMM_items I platOrder L_le
            (ManyToOneCMM.mem_matchedItems.mp (Finset.mem_inter.mp hb).1)).1
        have hkle : gridKey y_r ord b ≤ gridKey y_θ ord a_i :=
          of_decide_eq_true (List.mem_filter.mp hbL).2
        by_cases hba : b = a_i
        · subst hba
          have hkey_le : gridKey y_r ord b ≤ gridKey y_θ ord b := hkle
          simp only [gridKey, y_r, y_θ, Function.update_self] at hkey_le
          have hcard_pos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨b⟩
          have : r.1 ≤ θ.1 := by
            by_contra hgt
            push Not at hgt
            have := Nat.mul_le_mul_left (Fintype.card A) hgt
            rw [Nat.mul_succ] at this
            omega
          simpa [y_r] using this
        · have hkey_eq : gridKey y_r ord b = gridKey y_θ ord b := by
            simp [gridKey, y_r, y_θ, Function.update_of_ne hba]
          rw [hkey_eq] at hkle
          have hle := val_le_of_gridKey_le' hkle
          simpa [y_r, y_θ, Function.update_of_ne hba, Function.update_self] using hle
      have hc_tight : c.members ∈ tightPlatSets I hlam (M_of r) p :=
        mem_tightPlatSets_iff.mpr ⟨⟨a_i, ha_c⟩, c, hc, rfl, hcard_eq⟩
      exact (satHeight_ge_of_forall_le y_r hall_le).trans
        (telescopingLaminarDual_beta_ge_of_tight I hlam y_r (M_of r) hc_tight ha_c)
    have hsplit_sum :
        ∑ r : Fin K,
          (telescopingLaminarDual I hlam (Function.update y a_i r) (M_of r)).edgeSum a_i p =
        (∑ r : Fin K,
          ((telescopingLaminarDual I hlam (Function.update y a_i r) (M_of r)).alphaEdge a_i p +
           (telescopingLaminarDual I hlam (Function.update y a_i r) (M_of r)).alphaAll a_i +
           ∑ k : Fin (I.itemClasses a_i).length,
             if p ∈ ((I.itemClasses a_i)[k]).members then
               (telescopingLaminarDual I hlam (Function.update y a_i r) (M_of r)).alphaClass a_i k
             else 0)) +
        (∑ r : Fin K,
          ((telescopingLaminarDual I hlam (Function.update y a_i r) (M_of r)).betaAll p +
           ∑ k : Fin (I.platformClasses p).length,
             if a_i ∈ ((I.platformClasses p)[k]).members then
               (telescopingLaminarDual I hlam (Function.update y a_i r) (M_of r)).betaClass p k
             else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [DualAssignment.edgeSum_eq]
      ring
    have hsum_α : ∑ k ∈ Finset.range θ.1, djkWeight K k ≤
        ∑ r : Fin K,
          ((telescopingLaminarDual I hlam (Function.update y a_i r) (M_of r)).alphaEdge a_i p +
           (telescopingLaminarDual I hlam (Function.update y a_i r) (M_of r)).alphaAll a_i +
           ∑ k : Fin (I.itemClasses a_i).length,
             if p ∈ ((I.itemClasses a_i)[k]).members then
               (telescopingLaminarDual I hlam (Function.update y a_i r) (M_of r)).alphaClass a_i k
             else 0) := by
      calc ∑ k ∈ Finset.range θ.1, djkWeight K k
          = ∑ r ∈ Finset.univ.filter (fun r : Fin K => r.1 < θ.1), djkWeight K r.1 := by
            refine Finset.sum_bij (fun k hk => ⟨k, by have := Finset.mem_range.mp hk; omega⟩)
              (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩)
              (fun _ _ _ _ h => congrArg Fin.val h)
              (fun r hr => ⟨r.1, Finset.mem_range.mpr (Finset.mem_filter.mp hr).2, Fin.ext rfl⟩)
              (fun _ _ => rfl)
        _ ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin K => r.1 < θ.1),
              ((telescopingLaminarDual I hlam (Function.update y a_i r) (M_of r)).alphaEdge a_i p +
               (telescopingLaminarDual I hlam (Function.update y a_i r) (M_of r)).alphaAll a_i +
               ∑ k : Fin (I.itemClasses a_i).length,
                 if p ∈ ((I.itemClasses a_i)[k]).members then
                   (telescopingLaminarDual I hlam (Function.update y a_i r) (M_of r)).alphaClass
                     a_i k
                 else 0) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hMfeas := isFeasible_onlineGreedyCMM I platOrder
              (gridArrivals (Function.update y a_i r) ord)
            have hα := telescopingLaminarDual_alpha_ge_of_isCovered I hlam
              (Function.update y a_i r) hMfeas (hcov_lt r (Finset.mem_filter.mp hr).2)
            simpa only [Function.update_self] using hα
        _ ≤ ∑ r : Fin K, _ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ => ?_
            have hd := DualAssignment.isNonneg_iff.mp
              (telescopingLaminarDual_isNonneg I hlam (Function.update y a_i r) (M_of r))
            exact add_nonneg (add_nonneg (hd.1 a_i p) (hd.2.1 a_i))
              (Finset.sum_nonneg fun k _ => by split_ifs; exacts [hd.2.2.1 a_i k, le_rfl])
    have hsum_β : (K : ℝ) * (1 - djkWeight K θ.1) ≤
        ∑ r : Fin K,
          ((telescopingLaminarDual I hlam (Function.update y a_i r) (M_of r)).betaAll p +
           ∑ k : Fin (I.platformClasses p).length,
             if a_i ∈ ((I.platformClasses p)[k]).members then
               (telescopingLaminarDual I hlam (Function.update y a_i r) (M_of r)).betaClass p k
             else 0) := by
      calc (K : ℝ) * (1 - djkWeight K θ.1)
          = ∑ _r : Fin K, (1 - djkWeight K θ.1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun r _ => hbeta_ge r
    rw [hsplit_sum]
    linarith [djkWeight_balance' (K := K) (t := θ.1) θ.2.le]

/-- **Discrete `K`-grid competitive ratio**: averaging over uniform i.i.d. ranks `y : A → Fin K`,
`onlineGreedyCMM` achieves expected matching size at least `(1 - (K / (K + 1)) ^ K)` times every
primal LP feasible solution `x`. -/
theorem grid_competitive_ratio_lp (I : ManyToManyCMM A P) (hlam : I.HasLaminarClasses)
    {platOrder : List P} (hndP : platOrder.Nodup) (hP : ∀ p : P, p ∈ platOrder)
    (K : ℕ) (hK : 0 < K) (ord : A ≃ Fin (Fintype.card A))
    {x : A × P → ℝ} (hx : PrimalFeasible I x) :
    (1 - ((K : ℝ) / ((K : ℝ) + 1)) ^ K) * (∑ e ∈ I.edges, x e) ≤
      (∑ y : A → Fin K,
        ((onlineGreedyCMM I platOrder (gridArrivals y ord)).card : ℝ)) /
        (Fintype.card (A → Fin K) : ℝ) := by
  have : Fintype P := ⟨platOrder.toFinset, fun p => List.mem_toFinset.mpr (hP p)⟩
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  let M : (A → Fin K) → Finset (A × P) := fun y =>
    onlineGreedyCMM I platOrder (gridArrivals y ord)
  let d : (A → Fin K) → DualAssignment I := fun y =>
    telescopingLaminarDual I hlam y (M y)
  refine fact_dual_fitting
    (fun y => telescopingLaminarDual_isNonneg I hlam y (M y))
    (fun y => telescopingLaminarDual_obj_le I hlam y (isFeasible_onlineGreedyCMM I platOrder _))
    ?_ hx
  intro ⟨a_i, p⟩ he
  have hKsum :
      (K : ℝ) * ((1 - ((K : ℝ) / ((K : ℝ) + 1)) ^ K) * (Fintype.card (A → Fin K) : ℝ)) ≤
      (K : ℝ) * ∑ y : A → Fin K, (d y).edgeSum a_i p := by
    calc (K : ℝ) * ((1 - ((K : ℝ) / ((K : ℝ) + 1)) ^ K) * (Fintype.card (A → Fin K) : ℝ))
        = ∑ _y : A → Fin K, (K : ℝ) * (1 - ((K : ℝ) / ((K : ℝ) + 1)) ^ K) := by
          simp [mul_left_comm, mul_comm]
      _ ≤ ∑ y : A → Fin K, ∑ r : Fin K, (d (Function.update y a_i r)).edgeSum a_i p :=
          Finset.sum_le_sum fun y _ =>
            sum_telescopingDual_update_ge I hlam hndP hP y ord he
      _ = ∑ r : Fin K, ∑ y : A → Fin K, (d (Function.update y a_i r)).edgeSum a_i p :=
          Finset.sum_comm
      _ = (K : ℝ) * ∑ y : A → Fin K, (d y).edgeSum a_i p := by
          rw [Cslib.Probability.sum_sum_update_eq_card_nsmul_sum a_i
            (fun (_ : Fin K) (y : A → Fin K) => (d y).edgeSum a_i p),
            Fintype.card_fin, nsmul_eq_mul]
  exact le_of_mul_le_mul_left hKsum hKpos

/-- Expected matching cardinality of `onlineGreedyCMM I platOrder (permArrivals π)` over a
uniformly random arrival permutation `π : A ≃ Fin (Fintype.card A)` (Model 3,
`main.tex:269-271, 685`). -/
noncomputable def expectedRandomOrderMatchingSize (I : ManyToManyCMM A P)
    (platOrder : List P) : ℝ :=
  (∑ π : A ≃ Fin (Fintype.card A),
    ((onlineGreedyCMM I platOrder (permArrivals π)).card : ℝ)) /
    (Fintype.card (A ≃ Fin (Fintype.card A)) : ℝ)

private theorem sum_injective_grid_cmm_eq (I : ManyToManyCMM A P) (platOrder : List P)
    (K : ℕ) (ord : A ≃ Fin (Fintype.card A)) :
    (∑ y ∈ Finset.univ.filter (fun y : A → Fin K => Function.Injective y),
      ((onlineGreedyCMM I platOrder (gridArrivals y ord)).card : ℝ)) =
      ((K.choose (Fintype.card A) : ℕ) : ℝ) *
        ∑ π : A ≃ Fin (Fintype.card A),
          ((onlineGreedyCMM I platOrder (permArrivals π)).card : ℝ) := by
  classical
  let Sset := (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card A)
  have hbij :
      ∑ y ∈ Finset.univ.filter (fun y : A → Fin K => Function.Injective y),
        ((onlineGreedyCMM I platOrder (gridArrivals y ord)).card : ℝ) =
      ∑ p ∈ Sset ×ˢ (Finset.univ : Finset (A ≃ Fin (Fintype.card A))),
        ((onlineGreedyCMM I platOrder (permArrivals p.2)).card : ℝ) := by
    symm
    refine Finset.sum_bij
      (fun (p : Finset (Fin K) × (A ≃ Fin (Fintype.card A))) (hp : p ∈ Sset ×ˢ Finset.univ) =>
        fun u : A =>
          p.1.orderEmbOfFin (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2 (p.2 u))
      ?_ ?_ ?_ ?_
    · intro p hp
      have hcard : p.1.card = Fintype.card A :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (p.1.orderEmbOfFin hcard).injective.comp p.2.injective⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hc₁ : p₁.1.card = Fintype.card A :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).1).2
      have hc₂ : p₂.1.card = Fintype.card A :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₂).1).2
      have hS : p₁.1 = p₂.1 := Finset.coe_injective <| by
        rw [← Finset.range_orderEmbOfFin p₁.1 hc₁, ← Finset.range_orderEmbOfFin p₂.1 hc₂]
        ext x
        exact ⟨fun ⟨r, hr⟩ =>
            ⟨p₂.2 (p₁.2.symm r), by simpa [← hr] using (congrFun heq (p₁.2.symm r)).symm⟩,
          fun ⟨r, hr⟩ =>
            ⟨p₁.2 (p₂.2.symm r), by simpa [← hr] using congrFun heq (p₂.2.symm r)⟩⟩
      rcases p₁ with ⟨S₁, π₁⟩
      rcases p₂ with ⟨S₂, π₂⟩
      subst hS
      exact Prod.ext rfl (Equiv.ext fun u =>
        (S₁.orderEmbOfFin hc₁).injective (congrFun heq u))
    · intro y hy
      have hyinj : Function.Injective y := (Finset.mem_filter.mp hy).2
      let S : Finset (Fin K) := Finset.univ.image y
      have hScard : S.card = Fintype.card A := by
        rw [Finset.card_image_of_injective _ hyinj, Finset.card_univ]
      let eS : Fin (Fintype.card A) ≃ S := (S.orderIsoOfFin hScard).toEquiv
      let eY : A ≃ S :=
        Equiv.ofBijective (fun u => ⟨y u, Finset.mem_image_of_mem y (Finset.mem_univ u)⟩)
          ⟨fun u₁ u₂ h => hyinj (congrArg Subtype.val h),
            fun ⟨x, hx⟩ => by
              obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
              exact ⟨u, rfl⟩⟩
      refine ⟨(S, eY.trans eS.symm), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hScard⟩, Finset.mem_univ _⟩, ?_⟩
      funext u
      exact congrArg Subtype.val (eS.apply_symm_apply (eY u))
    · intro p hp
      have hc : p.1.card = Fintype.card A :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).1).2
      rw [gridArrivals_eq_permArrivals ord p.1 hc p.2]
  rw [hbij, Finset.sum_product]
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private theorem card_injective_grid_A (K : ℕ) :
    (Finset.univ.filter (fun y : A → Fin K => Function.Injective y)).card =
      K.descFactorial (Fintype.card A) := by
  classical
  let hequiv : {y : A → Fin K // Function.Injective y} ≃ (A ↪ Fin K) :=
    ⟨fun y => ⟨y.1, y.2⟩, fun f => ⟨f, f.injective⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← Fintype.card_subtype, Fintype.card_congr hequiv, Fintype.card_embedding_eq,
    Fintype.card_fin]

private theorem tendsto_one_sub_div_pow_inv_exp' :
    Tendsto (fun K : ℕ => 1 - ((K : ℝ) / ((K : ℝ) + 1)) ^ K) atTop
      (𝓝 (1 - Real.exp (-1))) := by
  refine tendsto_const_nhds.sub ?_
  rw [Real.exp_neg]
  refine ((Real.tendsto_one_add_div_pow_exp 1).inv₀ (Real.exp_ne_zero 1)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
  rw [← inv_pow]
  congr 1
  field_simp [hK0, hK1]

private theorem tendsto_descFactorial_div_pow' (n : ℕ) :
    Tendsto (fun K : ℕ => (K.descFactorial n : ℝ) / ((K : ℝ) ^ n)) atTop (𝓝 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hfac : Tendsto (fun K : ℕ => 1 - (n : ℝ) / (K : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hmul := hfac.mul ih
    simp only [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (n + 1)] with K hK
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), pow_succ']
    field_simp [hK0]

/-- **Theorem 4 (LP relaxation form)** (`\label{thm:approx-online-random}`,
`main.tex:322-324, 681-875`): for any laminar Many-to-Many CMM instance `I` and any fixed
duplicate-free platform ranking `platOrder` covering `P`, the expected cardinality of the online
greedy matching under a uniformly random item arrival permutation is at least `(1 - e⁻¹)` times
the value of every primal LP feasible solution `x`. -/
theorem thm_approx_online_random_lp (I : ManyToManyCMM A P) (hlam : I.HasLaminarClasses)
    {platOrder : List P} (hndP : platOrder.Nodup) (hP : ∀ p : P, p ∈ platOrder)
    {x : A × P → ℝ} (hx : PrimalFeasible I x) :
    (1 - Real.exp (-1)) * (∑ e ∈ I.edges, x e) ≤
      expectedRandomOrderMatchingSize I platOrder := by
  classical
  let n := Fintype.card A
  let ord : A ≃ Fin n := Fintype.equivFin A
  let E_rand := expectedRandomOrderMatchingSize I platOrder
  have hbound : ∀ K : ℕ, 1 ≤ K →
      (1 - ((K : ℝ) / ((K : ℝ) + 1)) ^ K) * (∑ e ∈ I.edges, x e) ≤
        ((K.descFactorial n : ℝ) / ((K : ℝ) ^ n)) * E_rand +
          (1 - (K.descFactorial n : ℝ) / ((K : ℝ) ^ n)) * (I.edges.card : ℝ) := by
    intro K hK
    have hKpos : 0 < K := by omega
    have : Nonempty (Fin K) := ⟨⟨0, hKpos⟩⟩
    have hKn_pos : (0 : ℝ) < (K : ℝ) ^ n := by positivity
    have hgrid := grid_competitive_ratio_lp I hlam hndP hP K hKpos ord hx
    rw [Fintype.card_fun, Fintype.card_fin] at hgrid
    have hgrid' : (1 - ((K : ℝ) / ((K : ℝ) + 1)) ^ K) * (∑ e ∈ I.edges, x e) ≤
        (∑ y : A → Fin K, ((onlineGreedyCMM I platOrder (gridArrivals y ord)).card : ℝ)) /
          ((K : ℝ) ^ n) := by
      simpa [Nat.cast_pow, n] using hgrid
    refine hgrid'.trans ?_
    set Inj := Finset.univ.filter (fun y : A → Fin K => Function.Injective y)
    set Coll := Finset.univ.filter (fun y : A → Fin K => ¬Function.Injective y)
    have hsplit :
        (∑ y : A → Fin K, ((onlineGreedyCMM I platOrder (gridArrivals y ord)).card : ℝ)) =
        (∑ y ∈ Inj, ((onlineGreedyCMM I platOrder (gridArrivals y ord)).card : ℝ)) +
        (∑ y ∈ Coll, ((onlineGreedyCMM I platOrder (gridArrivals y ord)).card : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun y : A → Fin K => Function.Injective y)]
    have hInj_val :
        (∑ y ∈ Inj, ((onlineGreedyCMM I platOrder (gridArrivals y ord)).card : ℝ)) =
          (K.descFactorial n : ℝ) * E_rand := by
      dsimp only [E_rand, expectedRandomOrderMatchingSize]
      rw [sum_injective_grid_cmm_eq I platOrder K ord]
      have hcard_perm : (Fintype.card (A ≃ Fin (Fintype.card A)) : ℝ) = (n.factorial : ℝ) := by
        exact_mod_cast Fintype.card_equiv ord
      have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
      have hdesc : (K.descFactorial n : ℝ) = (n.factorial : ℝ) * (K.choose n : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose K n
      set S_perm : ℝ :=
        ∑ π : A ≃ Fin (Fintype.card A), ((onlineGreedyCMM I platOrder (permArrivals π)).card : ℝ)
      rw [hcard_perm, hdesc]
      change ((K.choose n : ℕ) : ℝ) * S_perm =
        (n.factorial : ℝ) * ((K.choose n : ℕ) : ℝ) * (S_perm / (n.factorial : ℝ))
      field_simp [hfact_pos.ne']
    have hColl_card : (Coll.card : ℝ) = (K : ℝ) ^ n - (K.descFactorial n : ℝ) := by
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (A → Fin K))) (p := fun y => Function.Injective y)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
      change Inj.card + Coll.card = K ^ n at h
      have hInj : Inj.card = K.descFactorial n := card_injective_grid_A (A := A) K
      have hnat : Coll.card = K ^ n - K.descFactorial n := by omega
      rw [hnat, Nat.cast_sub (Nat.descFactorial_le_pow K n), Nat.cast_pow]
    set S_coll : ℝ := ∑ y ∈ Coll, ((onlineGreedyCMM I platOrder (gridArrivals y ord)).card : ℝ)
    have hColl_le :
        S_coll ≤ ((K : ℝ) ^ n - (K.descFactorial n : ℝ)) * (I.edges.card : ℝ) := by
      calc S_coll
          ≤ ∑ _y ∈ Coll, (I.edges.card : ℝ) :=
            Finset.sum_le_sum fun y _ => by
              exact_mod_cast Finset.card_le_card
                (ManyToManyCMM.isFeasible_iff.mp
                  (isFeasible_onlineGreedyCMM I platOrder (gridArrivals y ord))).1
        _ = (Coll.card : ℝ) * (I.edges.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((K : ℝ) ^ n - (K.descFactorial n : ℝ)) * (I.edges.card : ℝ) := by rw [hColl_card]
    rw [hsplit, hInj_val, add_div]
    have h1 : (K.descFactorial n : ℝ) * E_rand / (K : ℝ) ^ n =
        ((K.descFactorial n : ℝ) / (K : ℝ) ^ n) * E_rand := by ring
    have h2 : S_coll / (K : ℝ) ^ n ≤
        (1 - (K.descFactorial n : ℝ) / (K : ℝ) ^ n) * (I.edges.card : ℝ) := by
      calc S_coll / (K : ℝ) ^ n
          ≤ ((K : ℝ) ^ n - (K.descFactorial n : ℝ)) * (I.edges.card : ℝ) / (K : ℝ) ^ n :=
            div_le_div_of_nonneg_right hColl_le hKn_pos.le
        _ = (1 - (K.descFactorial n : ℝ) / (K : ℝ) ^ n) * (I.edges.card : ℝ) := by
            field_simp [hKn_pos.ne']
    linarith
  have hLHS : Tendsto (fun K : ℕ => (1 - ((K : ℝ) / ((K : ℝ) + 1)) ^ K) * (∑ e ∈ I.edges, x e))
      atTop (𝓝 ((1 - Real.exp (-1)) * (∑ e ∈ I.edges, x e))) :=
    tendsto_one_sub_div_pow_inv_exp'.mul tendsto_const_nhds
  have hRHS : Tendsto
      (fun K : ℕ => ((K.descFactorial n : ℝ) / ((K : ℝ) ^ n)) * E_rand +
        (1 - (K.descFactorial n : ℝ) / ((K : ℝ) ^ n)) * (I.edges.card : ℝ))
      atTop (𝓝 E_rand) := by
    have h1 := (tendsto_descFactorial_div_pow' n).mul (tendsto_const_nhds (x := E_rand))
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_descFactorial_div_pow' n)).mul
      (tendsto_const_nhds (x := (I.edges.card : ℝ)))
    simpa using h1.add h2
  exact le_of_tendsto_of_tendsto hLHS hRHS ((eventually_ge_atTop 1).mono hbound)

/-- **Theorem 4 (`\label{thm:approx-online-random}`, `main.tex:322-324, 681-875`)**: for any
Many-to-Many CMM instance whose item and platform fairness classes each form a laminar family,
and any fixed duplicate-free platform ranking `platOrder` covering `P`, the irrevocable online
greedy algorithm achieves feasibility on every arrival permutation and an expected competitive
ratio of `1 - e⁻¹` under a uniformly random item arrival order (Model 3). -/
theorem thm_approx_online_random (I : ManyToManyCMM A P) (hlam : I.HasLaminarClasses)
    {platOrder : List P} (hndP : platOrder.Nodup) (hP : ∀ p : P, p ∈ platOrder) :
    (∀ π : A ≃ Fin (Fintype.card A),
      I.IsFeasible (onlineGreedyCMM I platOrder (permArrivals π))) ∧
    ∀ Mstar : Finset (A × P), I.IsFeasible Mstar →
      (1 - Real.exp (-1)) * (Mstar.card : ℝ) ≤ expectedRandomOrderMatchingSize I platOrder := by
  refine ⟨fun π => isFeasible_onlineGreedyCMM I platOrder (permArrivals π), fun Mstar hMstar => ?_⟩
  have h := thm_approx_online_random_lp I hlam hndP hP (primalFeasible_indicator hMstar)
  rwa [sum_primalIndicator (ManyToManyCMM.isFeasible_iff.mp hMstar).1] at h

end RandomOrderTheorem

end Papers.arxiv_2105_09522
