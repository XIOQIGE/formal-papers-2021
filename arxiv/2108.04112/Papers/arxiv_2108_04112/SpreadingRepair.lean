module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112v2,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04112.ExplorationSymmetry
public import Papers.arxiv_2108_04112.BranchingStopping

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.InfinitePi

/-!
# Proposition 4.6 Counterexamples and Repaired Adapted Spreading/Growth Bounds

This module formalizes the Erratum #6 counterexamples to Proposition 4.6 and the repaired adapted
exponential-growth, Bernoulli lower-tail, torus-lift, and critical-thinned subtree window lemmas
supporting Section 4 (``) of Ivan Kryven and Rik Versendaal, *Giant component
in the configuration model under geometric constraints* (`arXiv:2108.04112v2`), under standard
Lean axioms: `exists_prop_spreading_graph_counterexample`,
`exists_prop_spreading_branching_step_counterexample`, `exist_growth_rate_params`,
`exists_adapted_exp_growth_tail`, `exists_adapted_bernoulli_lower_tail`,
`exists_torus_int_lift`, `criticalThinnedLaw_measureReal_Ici_one_pos`, and
`critical_thinned_subtree_window_lower`.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal Topology

/-! ### 1. Erratum #6: Counterexamples to Proposition 4.6 -/

section ErratumProp46

private lemma card_fin_filter_lt (a b : ℕ) (h : a ≤ b) :
    #(Finset.univ.filter fun s : Fin b ↦ s.1 < a) = a := by
  rw [show (Finset.univ.filter fun s : Fin b ↦ s.1 < a) = Finset.univ.image (Fin.castLE h) by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hs ↦ ⟨⟨s.1, hs⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩,
    Finset.card_image_of_injective _ (Fin.castLE_injective h), Finset.card_fin]

private lemma card_fin_filter_ge (a b : ℕ) (h : a ≤ b) :
    #(Finset.univ.filter fun s : Fin b ↦ a ≤ s.1) = b - a := by
  have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b)))
    (p := fun s : Fin b ↦ s.1 < a)
  simp only [Finset.card_univ, Fintype.card_fin, not_lt] at hadd
  rw [card_fin_filter_lt a b h] at hadd; omega

section GraphCounterexample

open scoped Sym2

private lemma card_fin_filter_Ico (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    #(Finset.univ.filter fun s : Fin c ↦ a ≤ s.1 ∧ s.1 < b) = b - a := by
  let f : Fin (b - a) → Fin c := fun x ↦ ⟨a + x.1, by omega⟩
  have hf : Function.Injective f := fun x y h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp [f] at this; omega)
  rw [show (Finset.univ.filter fun s : Fin c ↦ a ≤ s.1 ∧ s.1 < b) = Finset.univ.image f by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨s.1 - a, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩, ?_⟩
      rintro ⟨x, rfl⟩; dsimp [f]; omega,
    Finset.card_image_of_injective _ hf, Finset.card_fin]

private lemma explorationU_subset_zero {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (initR initA : CompartmentIdx d k → Finset (CompartmentVertex d k m))
    (l : ℕ) (i : CompartmentIdx d k) :
    explorationU σ initR initA l i ⊆ explorationU σ initR initA 0 i := by
  induction l with
  | zero => exact Finset.Subset.refl _
  | succ l ih => rw [explorationU_succ]; exact Finset.sdiff_subset.trans ih

private lemma mem_support_sequentialMatchingPMF_of_perfect {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} :
    ∀ (N : ℕ) (U : Finset (SimpleGraph.HalfEdge deg)), #U = N →
      ∀ {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)},
        Function.Involutive σ → (∀ h, h ∉ U → σ h = h) →
        (∀ h ∈ U, σ h ∈ U ∧ AreAllowedHalfEdges h (σ h)) →
        σ ∈ (sequentialMatchingPMF U).support := by
  classical
  intro N; induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro U hcard σ hinv hfix hU
    by_cases hUe : U = ∅
    · subst hUe; rw [sequentialMatchingPMF_empty, PMF.mem_support_pure_iff]
      exact Equiv.Perm.ext fun h ↦ hfix h (Finset.notMem_empty h)
    · obtain ⟨a, haU⟩ := Finset.nonempty_iff_ne_empty.mpr hUe
      set b := σ a; obtain ⟨hbU, hab⟩ := hU a haU; have hba : σ b = a := hinv a
      have he : s(a, b) ∈ allowedPairFinset U := mk_mem_allowedPairFinset.mpr ⟨haU, hbU, hab⟩
      have hne : (allowedPairFinset U).Nonempty := ⟨s(a, b), he⟩
      let U' := U.filter (· ∉ s(a, b))
      let τ : Equiv.Perm (SimpleGraph.HalfEdge deg) := sym2Swap s(a, b) * σ
      have hmul : sym2Swap s(a, b) * τ = σ := Equiv.Perm.ext fun x ↦ by
        change sym2Swap s(a, b) (sym2Swap s(a, b) (σ x)) = σ x
        rw [sym2Swap_mk, Equiv.swap_apply_self]
      have hσ_out : ∀ x, x ∉ s(a, b) → σ x ∉ s(a, b) := fun x hx hmem ↦ by
        rw [Sym2.mem_iff] at hx hmem
        rcases hmem with h1 | h2
        · exact hx (Or.inr (by rw [← hinv x, h1]))
        · exact hx (Or.inl (by rw [← hinv x, h2, hba]))
      have hτ_a : τ a = a := by simp [τ, b]
      have hτ_b : τ b = b := by simp [τ, hba]
      have hτ_out : ∀ x, x ∉ s(a, b) → τ x = σ x := fun x hx ↦
        sym2Swap_apply_of_notMem (hσ_out x hx)
      have hτ_inv : Function.Involutive τ := fun x ↦ by
        by_cases hx : x ∈ s(a, b)
        · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp [hτ_a, hτ_b]
        · rw [hτ_out x hx, hτ_out (σ x) (hσ_out x hx), hinv x]
      have hτ_fix : ∀ h, h ∉ U' → τ h = h := fun h hh ↦ by
        by_cases hx : h ∈ s(a, b)
        · rcases Sym2.mem_iff.mp hx with rfl | rfl <;> [exact hτ_a; exact hτ_b]
        · rw [hτ_out h hx, hfix h fun hmem ↦ hh (Finset.mem_filter.mpr ⟨hmem, hx⟩)]
      have hτ_U' : ∀ h ∈ U', τ h ∈ U' ∧ AreAllowedHalfEdges h (τ h) := fun h hh ↦ by
        obtain ⟨hhU, hx⟩ := Finset.mem_filter.mp hh; rw [hτ_out h hx]
        exact ⟨Finset.mem_filter.mpr ⟨(hU h hhU).1, hσ_out h hx⟩, (hU h hhU).2⟩
      have hτ_supp := ih #U' (hcard ▸ card_filter_notMem_lt_of_mem_allowedPairFinset he)
        U' rfl hτ_inv hτ_fix hτ_U'
      rw [sequentialMatchingPMF_of_nonempty hne, PMF.mem_support_bind_iff]
      exact ⟨s(a, b), (mem_support_uniformFinsetPMF hne).mpr he,
        by rw [PMF.mem_support_map_iff]; exact ⟨τ, hτ_supp, hmul⟩⟩

private lemma exists_tree_involution {d k q L : ℕ} (hd : 1 ≤ d) (hk : 3 ≤ k)
    (hL : 1 ≤ L) (hB : 2 * (3 ^ L - 1) ≤ q) :
    let deg : CompartmentVertex d k (3 * q) → ℕ :=
      fun x ↦ if x.2.1 < 2 * q then 0 else 4
    let i₁ : CompartmentIdx d k := Pi.single ⟨0, by omega⟩ (1 : ZMod k)
    let v₀ : CompartmentVertex d k (3 * q) := (0, ⟨2 * q, by
      have : 3 ≤ 3 ^ L := (show 3 = 3 ^ 1 by norm_num).le.trans (Nat.pow_le_pow_right (by omega) hL)
      omega⟩)
    ∃ σ : Equiv.Perm (SimpleGraph.HalfEdge deg),
      Function.Involutive σ ∧ (∀ h, AreAllowedHalfEdges h (σ h)) ∧
      (∀ w, (toCompartmentGraph σ).Adj v₀ w ↔
        w.1 = i₁ ∧ 2 * q ≤ w.2.1 ∧ w.2.1 < 2 * q + 4) ∧
      (∀ (t : ℕ) (ht : t < 2 * (3 ^ (L - 1) - 1)) (w : CompartmentVertex d k (3 * q)),
        (toCompartmentGraph σ).Adj (i₁, ⟨2 * q + t, by
          have := Nat.pow_le_pow_right (by omega : 1 ≤ 3) (Nat.sub_le L 1); omega⟩) w ↔
          (t < 4 ∧ w = v₀) ∨
          (4 ≤ t ∧ w.1 = i₁ ∧ w.2.1 = 2 * q + (t - 4) / 3) ∨
          (w.1 = i₁ ∧ ∃ s : ℕ, 1 ≤ s ∧ s ≤ 3 ∧ w.2.1 = 2 * q + 3 * t + 3 + s)) := by
  classical
  intro deg i₁ v₀
  have h1p : 1 ≤ 3 ^ (L - 1) := Nat.one_le_pow _ _ (by omega)
  have hpowL : 3 ^ L = 3 * 3 ^ (L - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hL, pow_succ']
  let A : ℕ := 2 * (3 ^ (L - 1) - 1); let B : ℕ := 2 * (3 ^ L - 1)
  have hBA : B = 3 * A + 4 := by dsimp [A, B]; omega
  have hB4 : 4 ≤ B := by omega
  have hq4 : 4 ≤ q := by omega
  have hAeven : A % 2 = 0 := by dsimp [A]; omega
  have hBeven : B % 2 = 0 := by dsimp [B]; omega
  have : Fact (1 < k) := ⟨by omega⟩
  have hi₁_ne : i₁ ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, by omega⟩
    simp only [i₁, Pi.single_eq_same, Pi.zero_apply] at h0; exact one_ne_zero h0
  have hallow01 : AreAllowedCompartments (0 : CompartmentIdx d k) i₁ := by
    rw [areAllowedCompartments_iff, ProbabilityTheory.torusLeeDist_def,
      Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)
        (fun j _ hj ↦ by simp [i₁, Pi.single_eq_of_ne hj, ProbabilityTheory.torusCoordDist_self])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [i₁, Pi.single_eq_same, Pi.zero_apply, ProbabilityTheory.torusCoordDist_def, sub_zero]
    exact (min_le_right _ _).trans_eq (ZMod.val_one k)
  let phi : CompartmentIdx d k × ℕ × ℕ → CompartmentIdx d k × ℕ × ℕ := fun ⟨j, t, s⟩ ↦
    if j = 0 ∧ t = 0 then (i₁, s, 0)
    else if j = i₁ ∧ t < B then
      if s = 0 then if t < 4 then (0, 0, t) else (i₁, (t - 4) / 3, (t - 4) % 3 + 1)
      else if t < A then (i₁, 3 * t + 3 + s, 0)
      else (i₁, if t % 2 = 0 then t + 1 else t - 1, s)
    else (j, t, if s % 2 = 0 then s + 1 else s - 1)
  have hphi_bounds : ∀ j t s, t < q → s < 4 →
      (phi (j, t, s)).2.1 < q ∧ (phi (j, t, s)).2.2 < 4 := fun j t s ht hs ↦ by
    dsimp only [phi]; split_ifs <;> dsimp only <;> omega
  have hphi_inv : ∀ j t s, t < q → s < 4 → phi (phi (j, t, s)) = (j, t, s) := fun j t s ht hs ↦ by
    by_cases h1 : j = 0 ∧ t = 0
    · rcases h1 with ⟨rfl, rfl⟩
      rw [show phi (0, 0, s) = (i₁, s, 0) by simp only [phi, and_self, ↓reduceIte]]
      simp only [phi, hi₁_ne, false_and, ↓reduceIte, show s < B by omega, and_self, hs]
    · by_cases h2 : j = i₁ ∧ t < B
      · rcases h2 with ⟨rfl, htB⟩; by_cases hs0 : s = 0
        · subst hs0; by_cases ht4 : t < 4
          · rw [show phi (i₁, t, 0) = (0, 0, t) by
              simp only [phi, hi₁_ne, false_and, ↓reduceIte, htB, and_self, ht4]]
            simp only [phi, and_self, ↓reduceIte]
          · rw [show phi (i₁, t, 0) = (i₁, (t - 4) / 3, (t - 4) % 3 + 1) by
              simp only [phi, hi₁_ne, false_and, ↓reduceIte, htB, and_self, ht4]]
            simp only [phi, hi₁_ne, false_and, ↓reduceIte, show (t - 4) / 3 < B by omega,
              and_self, show (t - 4) % 3 + 1 ≠ 0 by omega, show (t - 4) / 3 < A by omega]
            exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
        · by_cases htA : t < A
          · rw [show phi (i₁, t, s) = (i₁, 3 * t + 3 + s, 0) by
              simp only [phi, hi₁_ne, false_and, ↓reduceIte, htB, and_self, hs0, htA]]
            simp only [phi, hi₁_ne, false_and, ↓reduceIte, show 3 * t + 3 + s < B by omega,
              and_self, show ¬ 3 * t + 3 + s < 4 by omega]
            exact Prod.ext rfl (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
          · by_cases ht2 : t % 2 = 0
            · rw [show phi (i₁, t, s) = (i₁, t + 1, s) by
                simp only [phi, hi₁_ne, false_and, ↓reduceIte, htB, and_self, hs0, htA, ht2]]
              simp only [phi, hi₁_ne, false_and, ↓reduceIte, show t + 1 < B by omega, and_self,
                hs0, show ¬ t + 1 < A by omega, show ¬ (t + 1) % 2 = 0 by omega]
              exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
            · rw [show phi (i₁, t, s) = (i₁, t - 1, s) by
                simp only [phi, hi₁_ne, false_and, ↓reduceIte, htB, and_self, hs0, htA, ht2]]
              simp only [phi, hi₁_ne, false_and, ↓reduceIte, show t - 1 < B by omega, and_self,
                hs0, show ¬ t - 1 < A by omega, show (t - 1) % 2 = 0 by omega]
              exact Prod.ext rfl (Prod.ext (by dsimp only; omega) rfl)
      · by_cases hs2 : s % 2 = 0
        · rw [show phi (j, t, s) = (j, t, s + 1) by simp only [phi, h1, h2, ↓reduceIte, hs2]]
          simp only [phi, h1, h2, ↓reduceIte, show ¬ (s + 1) % 2 = 0 by omega]
          exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
        · rw [show phi (j, t, s) = (j, t, s - 1) by simp only [phi, h1, h2, ↓reduceIte, hs2]]
          simp only [phi, h1, h2, ↓reduceIte, show (s - 1) % 2 = 0 by omega]
          exact Prod.ext rfl (Prod.ext rfl (by dsimp only; omega))
  have hphi_ne : ∀ j t s, t < q → s < 4 → phi (j, t, s) ≠ (j, t, s) := fun j t s ht hs heq ↦ by
    dsimp only [phi] at heq; split_ifs at heq with h1 h2 h3 h4 h5 h6
    · exact hi₁_ne ((Prod.mk.inj heq).1.trans h1.1)
    · exact hi₁_ne (h2.1.symm.trans (Prod.mk.inj heq).1.symm)
    all_goals first | (have := (Prod.mk.inj (Prod.mk.inj heq).2).2; omega) |
      (have := (Prod.mk.inj (Prod.mk.inj heq).2).1; omega)
  have hphi_allow : ∀ j t s, t < q → s < 4 → AreAllowedCompartments j (phi (j, t, s)).1 :=
    fun j t s ht hs ↦ by
      dsimp only [phi]; split_ifs with h1 h2 h3 h4
      · rw [h1.1]; exact hallow01
      · rw [h2.1]; exact hallow01.symm
      all_goals (try rw [h2.1]); exact areAllowedCompartments_refl _
  have hge : ∀ h : SimpleGraph.HalfEdge deg, 2 * q ≤ h.1.2.1 := fun h ↦ by
    by_contra hlt; push Not at hlt
    exact Fin.elim0 ((by dsimp [deg]; exact ite_eq_left_iff.mpr fun hc ↦ absurd hlt hc :
      deg h.1 = 0) ▸ h.2)
  have hs_lt : ∀ h : SimpleGraph.HalfEdge deg, h.2.1 < 4 := fun h ↦
    (ite_eq_right_iff.mpr fun hc ↦ absurd (hge h) (not_le.mpr hc) : deg h.1 = 4) ▸ h.2.2
  have ht_lt : ∀ h : SimpleGraph.HalfEdge deg, h.1.2.1 - 2 * q < q := fun h ↦ by
    have := h.1.2.2; have := hge h; omega
  let mkHE (j : CompartmentIdx d k) (t : ℕ) (ht : t < q) (s : ℕ) (hs : s < 4) :
      SimpleGraph.HalfEdge deg :=
    ⟨(j, ⟨2 * q + t, by omega⟩), ⟨s, by
      change s < if 2 * q + t < 2 * q then 0 else 4
      rw [ite_eq_right_iff.mpr (by omega)]; exact hs⟩⟩
  let toTriple (h : SimpleGraph.HalfEdge deg) : CompartmentIdx d k × ℕ × ℕ :=
    (h.1.1, h.1.2.1 - 2 * q, h.2.1)
  have htoTriple_mkHE : ∀ j t ht s hs, toTriple (mkHE j t ht s hs) = (j, t, s) := fun _ _ _ _ _ ↦
    Prod.ext rfl (Prod.ext (by dsimp [toTriple, mkHE]; omega) rfl)
  have htoTriple_inj : Function.Injective toTriple := fun h₁ h₂ heq ↦ by
    have hv : h₁.1 = h₂.1 := Prod.ext (congrArg (fun p ↦ p.1) heq) (Fin.ext (by
      have := hge h₁; have := hge h₂
      have h2 := congrArg (fun p ↦ p.2.1) heq; dsimp [toTriple] at h2; omega))
    have h3 := congrArg (fun p ↦ p.2.2) heq
    rcases h₁ with ⟨v₁, s₁⟩; rcases h₂ with ⟨v₂, s₂⟩; dsimp only at hv; subst hv
    exact Sigma.ext rfl (heq_of_eq (Fin.ext h3))
  let f (h : SimpleGraph.HalfEdge deg) : SimpleGraph.HalfEdge deg :=
    let p := phi (toTriple h)
    mkHE p.1 p.2.1 (hphi_bounds _ _ _ (ht_lt h) (hs_lt h)).1
      p.2.2 (hphi_bounds _ _ _ (ht_lt h) (hs_lt h)).2
  have htoTriple_f : ∀ h, toTriple (f h) = phi (toTriple h) := fun h ↦
    htoTriple_mkHE _ _ (hphi_bounds _ _ _ (ht_lt h) (hs_lt h)).1 _
      (hphi_bounds _ _ _ (ht_lt h) (hs_lt h)).2
  have hf_inv : Function.Involutive f := fun h ↦ htoTriple_inj (by
    rw [htoTriple_f, htoTriple_f]; exact hphi_inv _ _ _ (ht_lt h) (hs_lt h))
  have hf_ne : ∀ h, f h ≠ h := fun h heq ↦
    hphi_ne _ _ _ (ht_lt h) (hs_lt h) (by rw [← htoTriple_f, heq])
  refine ⟨hf_inv.toPerm f, hf_inv, fun h ↦ areAllowedHalfEdges_iff.mpr
    ⟨(hf_ne h).symm, hphi_allow _ _ _ (ht_lt h) (hs_lt h)⟩, fun w ↦ ?_, fun t ht w ↦ ?_⟩
  · rw [toCompartmentGraph_adj_of_involutive hf_inv]; refine ⟨?_, ?_⟩
    · rintro ⟨h, -, hv0, hw⟩
      have htr : toTriple h = (0, 0, h.2.1) := Prod.ext (congrArg (fun v ↦ v.1) hv0) (Prod.ext (by
        have h2 : h.1.2.1 = 2 * q := congrArg (fun v ↦ v.2.1) hv0; dsimp [toTriple]; omega) rfl)
      have h1 : (f h).1.1 = i₁ := by change (phi (toTriple h)).1 = i₁; rw [htr]; simp [phi]
      have h2 : (f h).1.2.1 = 2 * q + h.2.1 := by
        change 2 * q + (phi (toTriple h)).2.1 = _; rw [htr]; simp [phi]
      have := hs_lt h; change (f h).1 = w at hw
      rw [← hw, h1, h2]; exact ⟨rfl, by omega, by omega⟩
    · rintro ⟨hw1, hwge, hwlt⟩
      let h := mkHE 0 0 (by omega) (w.2.1 - 2 * q) (by omega)
      refine ⟨h, hf_ne h, rfl, Prod.ext ?_ (Fin.ext ?_)⟩
      · change (phi (toTriple h)).1 = w.1
        rw [htoTriple_mkHE 0 0 (by omega) (w.2.1 - 2 * q) (by omega)]; simp [phi, hw1]
      · change 2 * q + (phi (toTriple h)).2.1 = w.2.1
        rw [htoTriple_mkHE 0 0 (by omega) (w.2.1 - 2 * q) (by omega)]; simp [phi]; omega
  · have htq : t < q := by omega
    have htB : t < B := by omega
    rw [toCompartmentGraph_adj_of_involutive hf_inv]; refine ⟨?_, ?_⟩
    · rintro ⟨h, -, hu, hw⟩
      have htr : toTriple h = (i₁, t, h.2.1) := Prod.ext (congrArg (fun v ↦ v.1) hu) (Prod.ext (by
        have h2 : h.1.2.1 = 2 * q + t := congrArg (fun v ↦ v.2.1) hu; dsimp [toTriple]; omega) rfl)
      have hf1 : w.1 = (phi (i₁, t, h.2.1)).1 := by rw [← hw, ← htr]; rfl
      have hf2 : w.2.1 = 2 * q + (phi (i₁, t, h.2.1)).2.1 := by rw [← hw, ← htr]; rfl
      have hs4 := hs_lt h
      by_cases hs0 : h.2.1 = 0
      · by_cases ht4 : t < 4
        · left; simp only [phi, hi₁_ne, false_and, ↓reduceIte, htB, and_self, hs0, ht4] at hf1 hf2
          exact ⟨ht4, Prod.ext hf1 (Fin.ext (by dsimp [v₀]; omega))⟩
        · right; left
          simp only [phi, hi₁_ne, false_and, ↓reduceIte, htB, and_self, hs0, ht4] at hf1 hf2
          exact ⟨by omega, hf1, hf2⟩
      · right; right
        simp only [phi, hi₁_ne, false_and, ↓reduceIte, htB, and_self, hs0, show t < A from ht]
          at hf1 hf2
        exact ⟨hf1, h.2.1, by omega, by omega, by omega⟩
    · rintro (⟨ht4, rfl⟩ | ⟨ht4, hw1, hw2⟩ | ⟨hw1, s, hs1, hs3, hw2⟩)
      · let h := mkHE i₁ t htq 0 (by omega)
        refine ⟨h, hf_ne h, rfl, Prod.ext ?_ (Fin.ext ?_)⟩
        · change (phi (toTriple h)).1 = 0
          rw [htoTriple_mkHE i₁ t htq 0 (by omega)]; simp [phi, hi₁_ne, htB, ht4]
        · change 2 * q + (phi (toTriple h)).2.1 = 2 * q
          rw [htoTriple_mkHE i₁ t htq 0 (by omega)]; simp [phi, hi₁_ne, htB, ht4]
      · let h := mkHE i₁ t htq 0 (by omega)
        refine ⟨h, hf_ne h, rfl, Prod.ext ?_ (Fin.ext ?_)⟩
        · change (phi (toTriple h)).1 = w.1
          rw [htoTriple_mkHE i₁ t htq 0 (by omega)]
          simp [phi, hi₁_ne, htB, show ¬ t < 4 by omega, hw1]
        · change 2 * q + (phi (toTriple h)).2.1 = w.2.1
          rw [htoTriple_mkHE i₁ t htq 0 (by omega)]
          simp [phi, hi₁_ne, htB, show ¬ t < 4 by omega, hw2]
      · let h := mkHE i₁ t htq s (by omega)
        refine ⟨h, hf_ne h, rfl, Prod.ext ?_ (Fin.ext ?_)⟩
        · change (phi (toTriple h)).1 = w.1
          rw [htoTriple_mkHE i₁ t htq s (by omega)]
          simp [phi, hi₁_ne, htB, show s ≠ 0 by omega, show t < A from ht, hw1]
        · change 2 * q + (phi (toTriple h)).2.1 = w.2.1
          rw [htoTriple_mkHE i₁ t htq s (by omega)]
          simp [phi, hi₁_ne, htB, show s ≠ 0 by omega, show t < A from ht]
          omega

private lemma exists_tree_reach_matching {d k q L : ℕ} [NeZero k] (hd : 1 ≤ d) (hk : 3 ≤ k)
    (hL : 1 ≤ L) (hB : 2 * (3 ^ L - 1) ≤ q) :
    let deg : CompartmentVertex d k (3 * q) → ℕ :=
      fun x ↦ if x.2.1 < 2 * q then 0 else 4
    let v₀ : CompartmentVertex d k (3 * q) := (0, ⟨2 * q, by
      have : 3 ≤ 3 ^ L := (show 3 = 3 ^ 1 by norm_num).le.trans (Nat.pow_le_pow_right (by omega) hL)
      omega⟩)
    let E : CompartmentIdx d k → Finset (CompartmentVertex d k (3 * q)) :=
      fun i ↦ if i = 0 then (compartmentFinset d k (3 * q) 0).filter fun x ↦ 2 * q < x.2.1
        else ∅
    ∃ σ : Equiv.Perm (SimpleGraph.HalfEdge deg),
      σ ∈ (compartmentModelPMF deg).support ∧
      totalActiveNorm σ E (initAOfVertex v₀) L = 4 * 3 ^ (L - 1) := by
  classical
  intro deg v₀ E
  let i₁ : CompartmentIdx d k := Pi.single ⟨0, by omega⟩ (1 : ZMod k)
  obtain ⟨σ, hinv, hall, hadj0, hadj_tree⟩ := exists_tree_involution (d := d) (k := k) hd hk hL hB
  have hsupp : σ ∈ (compartmentModelPMF deg).support := by
    rw [compartmentModelPMF_def]
    exact mem_support_sequentialMatchingPMF_of_perfect _ Finset.univ rfl hinv
      (fun h hh ↦ absurd (Finset.mem_univ h) hh) (fun h _ ↦ ⟨Finset.mem_univ _, hall h⟩)
  have : Fact (1 < k) := ⟨by omega⟩
  have hi₁_ne : i₁ ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, by omega⟩
    simp only [i₁, Pi.single_eq_same, Pi.zero_apply] at h0; exact one_ne_zero h0
  have h3L_le : 3 ^ (L - 1) ≤ 3 ^ L := Nat.pow_le_pow_right (by omega) (Nat.sub_le L 1)
  let a : ℕ → ℕ := fun r ↦ 2 * (3 ^ r - 1)
  have ha_succ (r : ℕ) : a (r + 1) = 3 * a r + 4 := by
    have : 1 ≤ 3 ^ r := Nat.one_le_pow _ _ (by omega); dsimp [a]; rw [pow_succ']; omega
  have ha_mono : ∀ {r₁ r₂}, r₁ ≤ r₂ → a r₁ ≤ a r₂ := fun h ↦
    Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) h) 1)
  have hU0_i₁ : explorationU σ E (initAOfVertex v₀) 0 i₁ = compartmentFinset d k (3 * q) i₁ := by
    ext w; simp [explorationU_zero, E, hi₁_ne, v₀]
  have hv0_notU (r : ℕ) : v₀ ∉ explorationU σ E (initAOfVertex v₀) r 0 := fun h ↦ by
    have h0 := explorationU_subset_zero σ E (initAOfVertex v₀) r 0 h
    simp [explorationU_zero, v₀] at h0
  have hlayer : ∀ r, 1 ≤ r → r ≤ L →
      (∀ j, explorationA σ E (initAOfVertex v₀) r j =
        if j = i₁ then
          (compartmentFinset d k (3 * q) i₁).filter fun x ↦
            2 * q + a (r - 1) ≤ x.2.1 ∧ x.2.1 < 2 * q + a r
        else ∅) ∧
      explorationU σ E (initAOfVertex v₀) r i₁ =
        (compartmentFinset d k (3 * q) i₁).filter fun x ↦
          x.2.1 < 2 * q ∨ 2 * q + a r ≤ x.2.1 := by
    intro r hr1 hrL; induction r with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · have hA1 : ∀ j, explorationA σ E (initAOfVertex v₀) 1 j =
            if j = i₁ then
              (compartmentFinset d k (3 * q) i₁).filter fun x ↦
                2 * q + a 0 ≤ x.2.1 ∧ x.2.1 < 2 * q + a 1
            else ∅ := fun j ↦ by
          ext w; rw [mem_explorationA_succ]; by_cases hj : j = i₁
          · subst hj; rw [ite_eq_left rfl, hU0_i₁]
            simp only [explorationA_zero, mem_initAOfVertex, Finset.mem_filter,
              mem_compartmentFinset]
            refine ⟨fun ⟨hw1, _, _, ⟨rfl, rfl⟩, hadj⟩ ↦ by
              obtain ⟨-, h1, h2⟩ := (hadj0 w).mp hadj; exact ⟨hw1, by dsimp [a]; omega,
                by dsimp [a]; omega⟩, fun ⟨hw1, h1, h2⟩ ↦
              ⟨hw1, 0, v₀, ⟨rfl, rfl⟩, (hadj0 w).mpr ⟨hw1, by dsimp [a] at h1; omega,
                by dsimp [a] at h2; omega⟩⟩⟩
          · rw [ite_eq_right hj]; simp only [Finset.notMem_empty, iff_false]
            rintro ⟨hwU, _, _, hu, hadj⟩
            rw [explorationA_zero, mem_initAOfVertex] at hu; rcases hu with ⟨rfl, rfl⟩
            have hwU0 := explorationU_subset_zero σ E (initAOfVertex v₀) 0 j hwU
            rw [explorationU_zero] at hwU0
            have hw1 : w.1 = j := mem_compartmentFinset.mp (Finset.sdiff_subset hwU0)
            exact hj (hw1.symm.trans ((hadj0 w).mp hadj).1)
        refine ⟨hA1, ?_⟩
        ext w; rw [explorationU_succ, Finset.mem_sdiff, hU0_i₁, hA1 i₁, ite_eq_left rfl]
        simp only [Finset.mem_filter, mem_compartmentFinset, not_and, not_lt]
        exact ⟨fun ⟨hw1, hnot⟩ ↦ ⟨hw1, if h : w.2.1 < 2 * q then Or.inl h else
            Or.inr (hnot hw1 (by dsimp [a]; omega))⟩,
          fun ⟨hw1, h⟩ ↦ ⟨hw1, fun _ h1 ↦ h.elim (fun _ ↦ by omega)
            (fun _ ↦ by dsimp [a] at h1; omega)⟩⟩
      · obtain ⟨ihA, ihU⟩ := ih hrpos (by omega)
        have harL : a r ≤ 2 * (3 ^ (L - 1) - 1) := ha_mono (by omega)
        have hprev : a r = 3 * a (r - 1) + 4 := by
          have := ha_succ (r - 1); rwa [Nat.sub_add_cancel hrpos] at this
        have hsr := ha_succ r
        have hAr1 : ∀ j, explorationA σ E (initAOfVertex v₀) (r + 1) j =
            if j = i₁ then
              (compartmentFinset d k (3 * q) i₁).filter fun x ↦
                2 * q + a r ≤ x.2.1 ∧ x.2.1 < 2 * q + a (r + 1)
            else ∅ := fun j ↦ by
          ext w; rw [mem_explorationA_succ]; by_cases hj : j = i₁
          · subst hj; rw [ite_eq_left rfl, ihU]
            simp only [Finset.mem_filter, mem_compartmentFinset]
            constructor
            · rintro ⟨⟨hw1, hwU⟩, j', u, hu, hadj⟩
              rw [ihA j'] at hu; split_ifs at hu with hj'
              · subst hj'; rw [Finset.mem_filter, mem_compartmentFinset] at hu
                obtain ⟨hu1, huge, hult⟩ := hu
                let t := u.2.1 - 2 * q
                have htA : t < 2 * (3 ^ (L - 1) - 1) := by dsimp [t]; omega
                have hu_eq : u = (i₁, ⟨2 * q + t, by omega⟩) :=
                  Prod.ext hu1 (Fin.ext (by dsimp [t]; omega))
                rw [hu_eq, hadj_tree t htA w] at hadj
                rcases hadj with ⟨-, rfl⟩ | ⟨ht4, -, hw2⟩ | ⟨-, s, hs1, hs3, hw2⟩
                · exact absurd hw1 hi₁_ne.symm
                · rcases hwU with hlt | hge <;> (dsimp [t] at *; omega)
                · exact ⟨hw1, by dsimp [t] at *; omega, by dsimp [t] at *; omega⟩
              · exact absurd hu (Finset.notMem_empty _)
            · rintro ⟨hw1, hwge, hwlt⟩
              let v := w.2.1 - 2 * q; let t := (v - 4) / 3; let s := (v - 4) % 3 + 1
              have hv4 : 4 ≤ v := by
                have := ha_mono hrpos; dsimp [a] at this; dsimp [v]; omega
              have htA : t < 2 * (3 ^ (L - 1) - 1) := by dsimp [t, v]; omega
              refine ⟨⟨hw1, Or.inr hwge⟩, i₁, (i₁, ⟨2 * q + t, by omega⟩), ?_, ?_⟩
              · rw [ihA i₁, ite_eq_left rfl, Finset.mem_filter, mem_compartmentFinset]
                exact ⟨rfl, by dsimp [t, v]; omega, by dsimp [t, v]; omega⟩
              · rw [hadj_tree t htA w]; right; right
                exact ⟨hw1, s, by dsimp [s]; omega, by dsimp [s]; omega, by dsimp [t, s, v]; omega⟩
          · rw [ite_eq_right hj]; simp only [Finset.notMem_empty, iff_false]
            rintro ⟨hwU, j', u, hu, hadj⟩
            rw [ihA j'] at hu; split_ifs at hu with hj'
            · subst hj'; rw [Finset.mem_filter, mem_compartmentFinset] at hu
              obtain ⟨hu1, huge, hult⟩ := hu
              let t := u.2.1 - 2 * q
              have htA : t < 2 * (3 ^ (L - 1) - 1) := by dsimp [t]; omega
              have hu_eq : u = (i₁, ⟨2 * q + t, by omega⟩) :=
                Prod.ext hu1 (Fin.ext (by dsimp [t]; omega))
              rw [hu_eq, hadj_tree t htA w] at hadj
              have hwU0 := explorationU_subset_zero σ E (initAOfVertex v₀) r j hwU
              rw [explorationU_zero] at hwU0
              have hw1 : w.1 = j := mem_compartmentFinset.mp (Finset.sdiff_subset hwU0)
              rcases hadj with ⟨-, rfl⟩ | ⟨-, hwi, -⟩ | ⟨hwi, -⟩
              · have hw1' : 0 = j := hw1; exact (hw1' ▸ hv0_notU r) hwU
              · exact hj (hw1.symm.trans hwi)
              · exact hj (hw1.symm.trans hwi)
            · exact absurd hu (Finset.notMem_empty _)
        refine ⟨hAr1, ?_⟩
        ext w; rw [explorationU_succ, Finset.mem_sdiff, ihU, hAr1 i₁, ite_eq_left rfl]
        simp only [Finset.mem_filter, mem_compartmentFinset, not_and, not_lt]
        have hmono := ha_mono (Nat.le_succ r)
        exact ⟨fun ⟨⟨hw1, h⟩, hnot⟩ ↦ ⟨hw1, h.elim Or.inl fun hge ↦ Or.inr (hnot hw1 hge)⟩,
          fun ⟨hw1, h⟩ ↦ ⟨⟨hw1, h.elim Or.inl fun hge ↦ Or.inr (by omega)⟩,
            fun _ h1 ↦ h.elim (fun _ ↦ by omega) id⟩⟩
  obtain ⟨hAL, -⟩ := hlayer L hL le_rfl
  refine ⟨σ, hsupp, ?_⟩
  rw [totalActiveNorm_def, Finset.sum_eq_single i₁
    (fun j _ hj ↦ by rw [hAL j, ite_eq_right hj, Finset.card_empty])
    (fun h ↦ absurd (Finset.mem_univ _) h), hAL i₁, ite_eq_left rfl,
    show ((compartmentFinset d k (3 * q) i₁).filter fun x ↦
          2 * q + a (L - 1) ≤ x.2.1 ∧ x.2.1 < 2 * q + a L) =
        (Finset.univ.filter fun s : Fin (3 * q) ↦
          2 * q + a (L - 1) ≤ s.1 ∧ s.1 < 2 * q + a L).map
          ⟨fun s ↦ (i₁, s), fun _ _ h ↦ (Prod.mk.injEq .. ▸ h).2⟩ by
        rw [compartmentFinset_def, Finset.filter_map]; rfl,
    Finset.card_map, card_fin_filter_Ico (2 * q + a (L - 1)) (2 * q + a L) (3 * q)
      (by have := ha_mono (Nat.sub_le L 1); omega) (by dsimp [a]; omega)]
  have h1p : 1 ≤ 3 ^ (L - 1) := Nat.one_le_pow _ _ (by omega)
  have hpowL : 3 ^ L = 3 * 3 ^ (L - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hL, pow_succ']
  dsimp [a]; omega

section
attribute [local instance] Classical.propDecidable

/-- **Erratum #6 (graph-side Proposition 4.6 counterexample)**: under all Theorem 2.2 standing
hypotheses (`k(n)^d * m(n) / n → 1`, `n / m(n)^κ → 0`, supercritical exponential-tail degree law
`D = (2/3) δ_0 + (1/3) δ_4`) and Proposition 4.1's prior-exposure hypothesis (`η = 1 / 2`),
exposing all degree-`4` vertices of `C_0^n` except a single starting vertex `v₀ n` leaves only
degree-`0` unexposed vertices in `C_0^n`, so the explored component in `C_0^n` always has size `1`,
while the active-set reaching event `∃ l, m(n)^{2/3} ≤ ‖A_l‖` has strictly positive probability via
a 3-ary tree rooted at `v₀ n` growing inside a neighboring compartment `C_{i₁}^n`, refuting
Proposition 4.6's conditional lower bound. -/
theorem exists_prop_spreading_graph_counterexample (d : ℕ) (hd : 1 ≤ d) :
    ∃ (D : Measure ℕ) (k m : ℕ → ℕ)
      (deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ)
      (v₀ : ∀ n, CompartmentVertex d (k n) (m n))
      (E : ∀ n, CompartmentIdx d (k n) → Finset (CompartmentVertex d (k n) (m n))),
      IsProbabilityMeasure D ∧ 0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D ∧
      (∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D) ∧
      (∀ n, 3 ≤ k n ∧ 1 ≤ m n) ∧ Tendsto k atTop atTop ∧ Tendsto m atTop atTop ∧
      Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ)) atTop (𝓝 1) ∧
      (∃ κ : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) / ((m n : ℝ) ^ κ)) atTop (𝓝 0)) ∧
      ConvergentDegreeSeq k m deg D ∧
      (∀ (n : ℕ) (i : CompartmentIdx d (k n)),
        E n i ⊆ compartmentFinset d (k n) (m n) i ∧
        (#(E n i) : ℝ) ≤ (1 / 2 : ℝ) * (m n : ℝ)) ∧
      (∀ n : ℕ, v₀ n ∈ compartmentFinset d (k n) (m n) 0 \ E n 0 ∧ deg n (v₀ n) = 4) ∧
      (∀ (n : ℕ) [NeZero (k n)] (σ : Equiv.Perm (SimpleGraph.HalfEdge (deg n))),
        (∀ l : ℕ, 1 ≤ l → explorationA σ (E n) (initAOfVertex (v₀ n)) l 0 = ∅) ∧
        #((compartmentFinset d (k n) (m n) 0).filter fun w ↦
          ∃ l : ℕ, w ∈ explorationA σ (E n) (initAOfVertex (v₀ n)) l 0) = 1) ∧
      (∀ ε > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) (2 / 3), ∀ᶠ n : ℕ in atTop,
        ∀ [NeZero (k n)],
          let Reach := {σ : Equiv.Perm (SimpleGraph.HalfEdge (deg n)) |
            ∃ l : ℕ, (m n : ℝ) ^ ((2 : ℝ) / 3) ≤
              (totalActiveNorm σ (E n) (initAOfVertex (v₀ n)) l : ℝ)}
          let Expl0 (σ : Equiv.Perm (SimpleGraph.HalfEdge (deg n))) :=
            (compartmentFinset d (k n) (m n) 0).filter fun w ↦
              ∃ l : ℕ, w ∈ explorationA σ (E n) (initAOfVertex (v₀ n)) l 0
          0 < (compartmentModelMeasure (deg n)).real Reach ∧
          (1 : ℝ) < ε * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ) ∧
          (compartmentModelMeasure (deg n)).real
            (Reach ∩ {σ | ε * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ) ≤ (#(Expl0 σ) : ℝ)}) = 0 ∧
          (τ < 1 / 3 →
            0 < (1 - 2 * Real.exp (-(1 / 8 : ℝ) * ε ^ 2 *
                  (m n : ℝ) ^ ((2 : ℝ) / 3 - 2 * τ))) *
                (1 - 2 * Real.exp (-2 * (m n : ℝ) ^ ((2 : ℝ) / (d : ℝ) * τ))))) := by
  let D : Measure ℕ :=
    (ENNReal.ofReal (2 / 3)) • Measure.dirac 0 + (ENNReal.ofReal (1 / 3)) • Measure.dirac 4
  let α : ℝ := 1 / ((d : ℝ) + 1); have hα_pos : 0 < α := by positivity
  let k : ℕ → ℕ := fun n ↦ max 3 (Nat.floor ((n : ℝ) ^ α))
  let q : ℕ → ℕ := fun n ↦ max 1 (n / (3 * (k n) ^ d))
  let m : ℕ → ℕ := fun n ↦ 3 * q n
  let deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ :=
    fun n x ↦ if x.2.1 < 2 * q n then 0 else 4
  have hq_ge1 (n : ℕ) : 1 ≤ q n := le_max_left _ _
  have hk_ge3 (n : ℕ) : 3 ≤ k n := le_max_left _ _
  let v₀ : ∀ n, CompartmentVertex d (k n) (m n) :=
    fun n ↦ (0, ⟨2 * q n, by dsimp [m]; have := hq_ge1 n; omega⟩)
  let E : ∀ n, CompartmentIdx d (k n) → Finset (CompartmentVertex d (k n) (m n)) :=
    fun n i ↦ if i = 0 then (compartmentFinset d (k n) (m n) 0).filter fun x ↦ 2 * q n < x.2.1
      else ∅
  have hμ (c : ℝ) (x : ℕ) (f : ℕ → ℝ) :
      Integrable f ((ENNReal.ofReal c) • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hD_eval (f : ℕ → ℝ) : ∫ r : ℕ, f r ∂D = (2 / 3 : ℝ) * f 0 + (1 / 3 : ℝ) * f 4 := by
    rw [integral_add_measure (hμ _ 0 f) (hμ _ 4 f), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]; simp [smul_eq_mul]
  have hD_real (j : ℕ) : D.real {j} =
      (if j = 0 then (2 / 3 : ℝ) else 0) + (if j = 4 then (1 / 3 : ℝ) else 0) := by
    rw [Measure.real, show D {j} = ENNReal.ofReal (2 / 3) * Measure.dirac 0 {j} +
        ENNReal.ofReal (1 / 3) * Measure.dirac 4 {j} by simp [D], ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
      Measure.dirac_apply' _ (measurableSet_singleton j),
      Measure.dirac_apply' _ (measurableSet_singleton j)]
    simp only [Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
    rcases eq_or_ne j 0 with rfl | hj0; · norm_num
    · rcases eq_or_ne j 4 with rfl | hj4 <;> [norm_num; simp [hj0, hj4, Ne.symm hj0, Ne.symm hj4]]
  have hdegCount (n : ℕ) (i : CompartmentIdx d (k n)) (j : ℕ) : degCount (deg n) i j =
      (if j = 0 then 2 * q n else 0) + (if j = 4 then q n else 0) := by
    rw [degCount_def, compartmentFinset_def, Finset.filter_map, Finset.card_map]
    have hfilt (p : Fin (m n) → Prop) [DecidablePred p]
        (hp : ∀ s : Fin (m n), deg n (i, s) = j ↔ p s) :
        Finset.univ.filter ((fun x ↦ deg n x = j) ∘ (⟨fun s ↦ (i, s), fun _ _ h ↦
          (Prod.mk.injEq .. ▸ h).2⟩ : Fin (m n) ↪ CompartmentVertex d (k n) (m n))) =
          Finset.univ.filter p := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      exact hp s
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [hfilt (fun s ↦ s.1 < 2 * q n) fun s ↦ by dsimp [deg]; split_ifs <;> simp_all,
        card_fin_filter_lt (2 * q n) (m n) (by dsimp [m]; omega)]; norm_num
    · rcases eq_or_ne j 4 with rfl | hj4
      · rw [hfilt (fun s ↦ 2 * q n ≤ s.1) fun s ↦ by
          dsimp [deg]; split_ifs with h <;> [simp [not_le.mpr h]; simp [le_of_not_gt h]],
          card_fin_filter_ge (2 * q n) (m n) (by dsimp [m]; omega)]; dsimp [m]; omega
      · rw [hfilt (fun _ ↦ False) fun s ↦ by
          dsimp [deg]; split_ifs <;> [simp [Ne.symm hj0]; simp [Ne.symm hj4]],
          Finset.filter_false, Finset.card_empty]; simp [hj0, hj4]
  have hconv : ConvergentDegreeSeq k m deg D := by
    have hmn (n : ℕ) : (m n : ℝ) = 3 * (q n : ℝ) := by dsimp [m]; push_cast; ring
    rw [convergentDegreeSeq_iff]
    refine ⟨fun ε hε ↦ ⟨0, fun n _ i j ↦ ?_⟩, fun ε hε ↦ ⟨0, fun n _ i ↦ ?_⟩⟩
    · have hq0 : (q n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq_ge1 n; omega)
      rw [hdegCount, hD_real]; rcases eq_or_ne j 0 with rfl | hj0
      · simp only [↓reduceIte, add_zero, OfNat.zero_ne_ofNat, Nat.cast_mul, Nat.cast_ofNat]
        rw [show 2 * (q n : ℝ) / (m n : ℝ) - 2 / 3 = 0 by rw [hmn]; field_simp [hq0]; ring,
          abs_zero]; exact hε
      · rcases eq_or_ne j 4 with rfl | hj4
        · simp only [hj0, ↓reduceIte, zero_add]
          rw [show (q n : ℝ) / (m n : ℝ) - 1 / 3 = 0 by rw [hmn]; field_simp [hq0]; ring,
            abs_zero]; exact hε
        · simp [hj0, hj4, hε]
    · have hq0 : (q n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hq_ge1 n; omega)
      have hhalf : halfTotalDeg (deg n) i = 2 * (q n : ℝ) := by
        rw [halfTotalDeg_eq_tsum_degCount, tsum_eq_single 4 fun j hj ↦ by
          rw [hdegCount]; by_cases hj0 : j = 0 <;> simp [hj0, hj], hdegCount]
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, zero_add]; ring
      rw [hhalf, hD_eval, hmn]; norm_num
      rw [show 2 * (q n : ℝ) / (3 * (q n : ℝ)) - 2 / 3 = 0 by field_simp [hq0]; ring, abs_zero]
      exact hε
  have hpow_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop
  have hneg_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-α)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hα_pos).comp tendsto_natCast_atTop_atTop
  have hk_atTop : Tendsto k atTop atTop := tendsto_atTop_atTop.mpr fun b ↦ by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hpow_atTop (b : ℝ)
    exact ⟨N, fun n hn ↦ (Nat.le_floor (hN n hn)).trans (le_max_right _ _)⟩
  have hlarge : ∀ n : ℕ, 3 ≤ (n : ℝ) ^ α →
      (n : ℝ) - 3 * (n : ℝ) ^ ((d : ℝ) * α) ≤ (k n : ℝ) ^ d * (m n : ℝ) ∧
      (k n : ℝ) ^ d * (m n : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ^ α - 3 ≤ (m n : ℝ) := fun n hn3 ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      by_contra hle; push Not at hle
      have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
      subst hn0; simp [Real.zero_rpow hα_pos.ne'] at hn3; linarith
    have hk_le : (k n : ℝ) ≤ (n : ℝ) ^ α := by
      have hk_eq : k n = Nat.floor ((n : ℝ) ^ α) :=
        max_eq_right (Nat.le_floor (by exact_mod_cast hn3))
      rw [hk_eq]
      exact Nat.floor_le (by positivity)
    have hkd_le : (k n : ℝ) ^ d ≤ (n : ℝ) ^ ((d : ℝ) * α) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le d).trans_eq (by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, mul_comm])
    have hmul_pow : (n : ℝ) ^ α * (n : ℝ) ^ ((d : ℝ) * α) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos,
        show α + (d : ℝ) * α =
          1 by dsimp [α]; field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]; ring,
        Real.rpow_one]
    have h3kd_le : 3 * (k n) ^ d ≤ n := by
      exact_mod_cast ((by linarith : 3 * (k n : ℝ) ^ d ≤ 3 * (n : ℝ) ^ ((d : ℝ) * α)).trans
        ((mul_le_mul_of_nonneg_right hn3 (by positivity)).trans_eq hmul_pow))
    have h3kd_pos : 0 < 3 * (k n) ^ d := by have := hk_ge3 n; positivity
    have hq_eq : q n = n / (3 * (k n) ^ d) := max_eq_right (Nat.div_pos h3kd_le h3kd_pos)
    have hdiv_le : (k n : ℝ) ^ d * (m n : ℝ) ≤ (n : ℝ) := by
      rw [show (k n : ℝ) ^ d * (m n : ℝ) = (3 * (k n) ^ d * q n : ℕ) by dsimp [m]; push_cast; ring]
      exact_mod_cast hq_eq ▸ Nat.mul_div_le n (3 * (k n) ^ d)
    have hdiv_gt : (n : ℝ) < (k n : ℝ) ^ d * (m n : ℝ) + 3 * (k n : ℝ) ^ d := by
      have hgt : (n : ℝ) < (3 * (k n) ^ d * (q n + 1) : ℕ) := by
        exact_mod_cast (hq_eq ▸ Nat.lt_mul_div_succ n h3kd_pos)
      dsimp [m]; push_cast at hgt ⊢; linarith
    have hkd_pos : (0 : ℝ) < (k n : ℝ) ^ d := by have := hk_ge3 n; positivity
    have h3 : (n : ℝ) ^ α ≤ (n : ℝ) / (k n : ℝ) ^ d := (le_div_iff₀ hkd_pos).mpr
      ((mul_le_mul_of_nonneg_left hkd_le (by positivity)).trans_eq hmul_pow)
    have h2 : (n : ℝ) / (k n : ℝ) ^ d - 3 ≤ (m n : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hkd_pos]; linarith
    exact ⟨by linarith, hdiv_le, by linarith⟩
  have hm_atTop : Tendsto m atTop atTop := tendsto_atTop_atTop.mpr fun b ↦ by
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hpow_atTop (max 3 ((b : ℝ) + 3))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hmge := (hlarge n ((le_max_left _ _).trans (hN n hn))).2.2
    have hnb := (le_max_right _ _).trans (hN n hn)
    exact_mod_cast (by linarith : (b : ℝ) ≤ (m n : ℝ))
  have hnorm : Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using tendsto_const_nhds.sub (hneg_zero.const_mul 3)) tendsto_const_nhds ?_ ?_
    · filter_upwards [hpow_atTop.eventually_ge_atTop 3, eventually_ge_atTop 1] with n hn3 hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv : (n : ℝ) ^ (-α) * (n : ℝ) = (n : ℝ) ^ ((d : ℝ) * α) := by
        nth_rw 2 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]
        congr 1; dsimp [α]; field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]; ring
      rw [le_div_iff₀ hn_pos]; linarith [(hlarge n hn3).1, hdiv]
    · filter_upwards [hpow_atTop.eventually_ge_atTop 3, eventually_ge_atTop 1] with n hn3 hn1
      exact (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (hlarge n hn3).2.1
  have hpoly : ∃ κ : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) / ((m n : ℝ) ^ κ)) atTop (𝓝 0) := by
    refine ⟨d + 2, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hneg_zero.const_mul ((2 : ℝ) ^ (d + 2)))
      (Eventually.of_forall fun _ ↦ by positivity) ?_⟩
    filter_upwards [hpow_atTop.eventually_ge_atTop 6, eventually_ge_atTop 1] with n hn6 hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_ge : (1 / 2 : ℝ) * (n : ℝ) ^ α ≤ (m n : ℝ) := by
      have := (hlarge n (by linarith)).2.2; linarith
    have hpow_ge : (1 / 2 : ℝ) ^ (d + 2) * ((n : ℝ) * (n : ℝ) ^ α) ≤ (m n : ℝ) ^ (d + 2) := by
      calc (1 / 2 : ℝ) ^ (d + 2) * ((n : ℝ) * (n : ℝ) ^ α)
          = ((1 / 2 : ℝ) * (n : ℝ) ^ α) ^ (d + 2) := by
            rw [mul_pow]; congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
            nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; congr 1
            dsimp [α]; push_cast; field_simp [show (d : ℝ) + 1 ≠ 0 by positivity]; ring
        _ ≤ (m n : ℝ) ^ (d + 2) := pow_le_pow_left₀ (by positivity) hm_ge (d + 2)
    rw [div_le_iff₀ (by have := hq_ge1 n; dsimp [m]; positivity)]
    calc (n : ℝ) = (2 : ℝ) ^ (d + 2) * (n : ℝ) ^ (-α) *
          ((1 / 2 : ℝ) ^ (d + 2) * ((n : ℝ) * (n : ℝ) ^ α)) := by
          have h2 : (2 : ℝ) ^ (d + 2) * (1 / 2 : ℝ) ^ (d + 2) = 1 := by rw [← mul_pow]; norm_num
          have hr : (n : ℝ) ^ (-α) * (n : ℝ) ^ α = 1 := by
            rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero]
          rw [show (2 : ℝ) ^ (d + 2) * (n : ℝ) ^ (-α) *
              ((1 / 2 : ℝ) ^ (d + 2) * ((n : ℝ) * (n : ℝ) ^ α)) =
            ((2 : ℝ) ^ (d + 2) * (1 / 2 : ℝ) ^ (d + 2)) * (n : ℝ) *
              ((n : ℝ) ^ (-α) * (n : ℝ) ^ α) by ring, h2, hr, one_mul, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow_ge (by positivity)
  have hdet : ∀ (n : ℕ) [NeZero (k n)] (σ : Equiv.Perm (SimpleGraph.HalfEdge (deg n))),
      (∀ l : ℕ, 1 ≤ l → explorationA σ (E n) (initAOfVertex (v₀ n)) l 0 = ∅) ∧
      #((compartmentFinset d (k n) (m n) 0).filter fun w ↦
        ∃ l : ℕ, w ∈ explorationA σ (E n) (initAOfVertex (v₀ n)) l 0) = 1 := fun n _ σ ↦ by
    have hA_empty : ∀ l : ℕ, 1 ≤ l → explorationA σ (E n) (initAOfVertex (v₀ n)) l 0 = ∅ := by
      intro l hl; obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      ext w; simp only [Finset.notMem_empty, iff_false]; intro hw
      obtain ⟨hwU, _, u, -, e, he⟩ := mem_explorationA_succ.mp hw
      have hw0 := explorationU_subset_zero σ (E n) (initAOfVertex (v₀ n)) r 0 hwU
      simp only [explorationU_zero, Finset.mem_sdiff, mem_compartmentFinset, Finset.mem_union,
        E, ↓reduceIte, Finset.mem_filter, mem_initAOfVertex, not_or, not_and] at hw0
      have hwlt : w.2.1 < 2 * q n := by
        have hnotgt : ¬ 2 * q n < w.2.1 := fun hgt ↦ hw0.2.1 hw0.1 hgt
        have hne2q : w.2.1 ≠ 2 * q n := fun heq ↦
          hw0.2.2 rfl (Prod.ext hw0.1 (Fin.ext heq))
        omega
      obtain ⟨-, h₂, -, -, -, -, hw2⟩ := (toCompartmentGraph_adj σ u w).mp ⟨e, he⟩
      have hdeg0 : deg n w = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hwlt h
      exact Fin.elim0 (by have hlt := h₂.2; rwa [hw2, hdeg0] at hlt)
    refine ⟨hA_empty, ?_⟩
    rw [show ((compartmentFinset d (k n) (m n) 0).filter fun w ↦
          ∃ l : ℕ, w ∈ explorationA σ (E n) (initAOfVertex (v₀ n)) l 0) = {v₀ n} by
        ext w; simp only [Finset.mem_filter, mem_compartmentFinset, Finset.mem_singleton]
        refine ⟨fun ⟨_, l, hl⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases Nat.eq_zero_or_pos l with rfl | hpos
          · exact (mem_initAOfVertex.mp (explorationA_zero .. ▸ hl)).2
          · exact absurd (hA_empty l hpos ▸ hl) (Finset.notMem_empty _)
        · exact ⟨h ▸ rfl, 0, by rw [explorationA_zero, mem_initAOfVertex]; exact ⟨rfl, h⟩⟩,
      Finset.card_singleton]
  refine ⟨D, k, m, deg, v₀, E, ⟨by
      rw [show D Set.univ = ENNReal.ofReal (2 / 3) + ENNReal.ofReal (1 / 3) by simp [D],
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩,
    by rw [hD_eval]; norm_num, ⟨1, zero_lt_one, (hμ _ 0 _).add_measure (hμ _ 4 _)⟩,
    fun n ↦ ⟨hk_ge3 n, by dsimp [m]; have := hq_ge1 n; omega⟩,
    hk_atTop, hm_atTop, hnorm, hpoly, hconv, fun n i ↦ ?_, fun n ↦ ?_, hdet, fun ε hε τ hτ ↦ ?_⟩
  · by_cases hi : i = 0
    · subst hi; refine ⟨by simp [E, Finset.filter_subset], ?_⟩
      rw [show E n 0 = (Finset.univ.filter fun s : Fin (m n) ↦ 2 * q n + 1 ≤ s.1).map
            ⟨fun s ↦ (0, s), fun _ _ h ↦ (Prod.mk.injEq .. ▸ h).2⟩ by
          dsimp [E]; rw [ite_eq_left rfl, compartmentFinset_def, Finset.filter_map]; congr 1,
        Finset.card_map, card_fin_filter_ge (2 * q n + 1) (m n)
          (by dsimp [m]; have := hq_ge1 n; omega)]
      exact (Nat.cast_le.mpr (by dsimp [m]; omega : m n - (2 * q n + 1) ≤ q n)).trans
        (by dsimp [m]; push_cast; linarith)
    · simp only [E, hi, ↓reduceIte, Finset.empty_subset, Finset.card_empty, Nat.cast_zero, true_and]
      positivity
  · exact ⟨Finset.mem_sdiff.mpr ⟨by simp [v₀], by simp [E, v₀]⟩, by dsimp [deg, v₀]; simp⟩
  · have hm_r : Tendsto (fun n : ℕ ↦ (m n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hm_atTop
    have hev_eps : ∀ᶠ n : ℕ in atTop, (1 : ℝ) < ε * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ) :=
      (((tendsto_rpow_atTop (sub_pos.mpr hτ.2)).comp hm_r).const_mul_atTop hε).eventually_gt_atTop 1
    have hev_q : ∀ᶠ n : ℕ in atTop,
        6 * Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3)) + 10 ≤ q n := by
      filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
        hm_r).eventually_ge_atTop 42, hm_r.eventually_ge_atTop 1] with n hn42 hm1
      dsimp only [Function.comp_apply] at hn42
      have hm_pos : (0 : ℝ) < (m n : ℝ) := by linarith
      have hm23_ge : (16 : ℝ) ≤ (m n : ℝ) ^ ((2 : ℝ) / 3) := by
        have h := Real.rpow_le_rpow (by norm_num) hn42 (by norm_num : (0 : ℝ) ≤ 2)
        rw [← Real.rpow_mul hm_pos.le, show ((1 : ℝ) / 3) * 2 = 2 / 3 by norm_num] at h
        norm_num at h; linarith
      have hceil : (Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3)) : ℝ) ≤ 2 * (m n : ℝ) ^ ((2 : ℝ) / 3) := by
        linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (m n : ℝ) ^ ((2 : ℝ) / 3))]
      have hprod : 42 * (m n : ℝ) ^ ((2 : ℝ) / 3) ≤ (m n : ℝ) :=
        (mul_le_mul_of_nonneg_right hn42 (by positivity)).trans_eq
          (by rw [← Real.rpow_add hm_pos]; norm_num)
      have hmq : (m n : ℝ) = 3 * (q n : ℝ) := by dsimp [m]; push_cast; ring
      exact_mod_cast (by linarith : (6 * Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3)) + 10 : ℝ) ≤ q n)
    have hev_bound : ∀ᶠ n : ℕ in atTop, τ < 1 / 3 →
        0 < (1 - 2 * Real.exp (-(1 / 8 : ℝ) * ε ^ 2 * (m n : ℝ) ^ ((2 : ℝ) / 3 - 2 * τ))) *
            (1 - 2 * Real.exp (-2 * (m n : ℝ) ^ ((2 : ℝ) / (d : ℝ) * τ))) := by
      by_cases hτ3 : τ < 1 / 3
      · have hexp_lt1 (c p : ℝ) (hc : 0 < c) (hp : 0 < p) :
            ∀ᶠ n : ℕ in atTop, 2 * Real.exp (-c * (m n : ℝ) ^ p) < 1 := by
          have ht : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-c * (m n : ℝ) ^ p)) atTop (𝓝 0) := by
            have hneg : Tendsto (fun n : ℕ ↦ -c * (m n : ℝ) ^ p) atTop atBot := by
              simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp
                (((tendsto_rpow_atTop hp).comp hm_r).const_mul_atTop hc)
            simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul 2
          exact ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
        have h1 := hexp_lt1 ((1 / 8 : ℝ) * ε ^ 2) ((2 : ℝ) / 3 - 2 * τ) (by positivity)
          (by linarith)
        have h2 := hexp_lt1 2 ((2 : ℝ) / (d : ℝ) * τ) (by norm_num) (by
          have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega); have := hτ.1; positivity)
        filter_upwards [h1, h2] with n hn1 hn2 _
        rw [show -(1 / 8 : ℝ) * ε ^ 2 = -((1 / 8 : ℝ) * ε ^ 2) by ring]
        exact mul_pos (by linarith) (by linarith)
      · exact Eventually.of_forall fun _ h ↦ absurd h hτ3
    filter_upwards [hev_eps, hev_q, hev_bound] with n hn_eps hn_q hn_bnd _
    intro Reach Expl0
    have hreach_pos : 0 < (compartmentModelMeasure (deg n)).real Reach := by
      let target := Nat.ceil ((m n : ℝ) ^ ((2 : ℝ) / 3))
      have hexL : ∃ L : ℕ, 1 ≤ L ∧ target ≤ 4 * 3 ^ (L - 1) :=
        ⟨target + 1, by omega, by
          rw [Nat.add_sub_cancel]
          exact (Nat.lt_pow_self (by norm_num : 1 < 3)).le.trans (by omega)⟩
      let L := Nat.find hexL
      have hLspec : 1 ≤ L ∧ target ≤ 4 * 3 ^ (L - 1) := Nat.find_spec hexL
      have hB_le : 2 * (3 ^ L - 1) ≤ q n := by
        rcases eq_or_lt_of_le hLspec.1 with hL1 | hL2
        · rw [← hL1]; omega
        · have hlt : 4 * 3 ^ (L - 2) < target := by
            by_contra hge; push Not at hge
            exact Nat.find_min hexL (show L - 1 < L by omega)
              ⟨by omega, by simpa [show L - 1 - 1 = L - 2 by omega] using hge⟩
          have hpow : 3 ^ L = 9 * 3 ^ (L - 2) := by
            conv_lhs => rw [show L = (L - 2) + 2 by omega, pow_add]; norm_num; rw [mul_comm]
          omega
      obtain ⟨σ₀, hσ₀_supp, hσ₀_norm⟩ :=
        exists_tree_reach_matching (d := d) (k := k n) (q := q n) (L := L)
          hd (hk_ge3 n) hLspec.1 hB_le
      have hσ₀_mem : σ₀ ∈ Reach := ⟨L, by
        rw [hσ₀_norm]; exact (Nat.le_ceil _).trans (by exact_mod_cast hLspec.2)⟩
      have hsing_pos : 0 < (compartmentModelMeasure (deg n)).real {σ₀} := by
        rw [Measure.real, compartmentModelMeasure_def,
          PMF.toMeasure_apply_singleton _ _ (MeasurableSet.of_discrete)]
        exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hσ₀_supp) (PMF.apply_ne_top _ _)
      exact hsing_pos.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr hσ₀_mem)
        (measure_ne_top _ _))
    refine ⟨hreach_pos, hn_eps, ?_, hn_bnd⟩
    rw [show Reach ∩ {σ | ε * (m n : ℝ) ^ ((2 : ℝ) / 3 - τ) ≤ (#(Expl0 σ) : ℝ)} = ∅ by
        ext σ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and, not_le]
        intro _; rw [(hdet n σ).2, Nat.cast_one]; exact hn_eps,
      measureReal_empty]

end

end GraphCounterexample

/-- **Erratum #6 (branching-walk step Proposition 4.6 counterexample)**: even for `M = ⌈m^{2/3}⌉`
independent 1D lazy random walks of length `p = max 1 ⌊2 m^{1/3}⌋`, taking `ε = 10` gives a
Markov upper bound `≤ 1 / 5 < 1 - 2 exp(-(1 / 8) ε² m^{1/3})` eventually in `m`. -/
theorem exists_prop_spreading_branching_step_counterexample :
    ∃ ε > 0, ∀ᶠ m : ℕ in atTop,
      let M := Nat.ceil ((m : ℝ) ^ ((2 : ℝ) / 3))
      let p := max 1 (Nat.floor (2 * (m : ℝ) ^ ((1 : ℝ) / 3)))
      (Measure.pi fun _ : Fin M ↦ ProbabilityTheory.lazyLatticePositionMeasure 1 p).real
          {x | ε * (m : ℝ) ^ ((1 : ℝ) / 2) ≤
            (#(Finset.univ.filter fun i : Fin M ↦ x i = 0) : ℝ)} <
        1 - 2 * Real.exp (-(1 / 8 : ℝ) * ε ^ 2 * (m : ℝ) ^ ((1 : ℝ) / 3)) := by
  refine ⟨10, by norm_num, ?_⟩
  have hgauss_lt : ((3 : ℝ) / (4 * Real.pi)) ^ ((1 : ℝ) / 2) < 1 / 2 := Real.sqrt_eq_rpow _ ▸
    (Real.sqrt_lt' (by norm_num)).mpr ((div_lt_iff₀ (by positivity)).mpr
      (by linarith [Real.pi_gt_three]))
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp
    (ProbabilityTheory.tendsto_sup_lazyLatticeWalk_sub_gaussian (d := 1) le_rfl))
    (1 / 2) (by norm_num)
  have hp_le : ∀ p ≥ max N₀ 1, (ProbabilityTheory.lazyLatticePositionMeasure 1 p).real {0} ≤
      (p : ℝ) ^ (-(1 : ℝ) / 2) := fun p hp ↦ by
    have h0 := (le_ciSup (ProbabilityTheory.bddAbove_range_abs_lazyLatticeWalk_sub_gaussian 1 p)
      0).trans_lt ((le_abs_self _).trans_lt (by
        have hdist := hN₀ p (le_trans (le_max_left _ _) hp); rwa [Real.dist_eq, sub_zero] at hdist))
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [show (p : ℝ) ^ (-(1 : ℝ) / 2) = 1 / (p : ℝ) ^ ((1 : ℝ) / 2) by
        rw [one_div, ← Real.rpow_neg hp_pos.le]; congr 1; ring,
      le_div_iff₀' (Real.rpow_pos_of_pos hp_pos _)]
    linarith [(abs_lt.mp h0).2, show ProbabilityTheory.lazyLatticeGaussianDensity 1 p 0 =
      ((3 : ℝ) / (4 * Real.pi)) ^ ((1 : ℝ) / 2) by
        rw [ProbabilityTheory.lazyLatticeGaussianDensity_zero]; norm_num, hgauss_lt]
  filter_upwards [eventually_ge_atTop (max 8 (max N₀ 1 ^ 3))] with m hm; intro M p
  have hm_ge8 : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm13_ge2 : (2 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) := (show (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    ).symm ▸ Real.rpow_le_rpow (by norm_num) hm_ge8 (by norm_num)
  have hm13_ge_N : ((max N₀ 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) := by
    have h2 := Real.rpow_le_rpow (by positivity) (show ((max N₀ 1 : ℕ) : ℝ) ^ (3 : ℝ) ≤ m by
        rw [Real.rpow_ofNat]; exact_mod_cast le_trans (le_max_right _ _) hm)
      (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [← Real.rpow_mul (Nat.cast_nonneg _), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
      Real.rpow_one] at h2
  have hp_neg_le : (p : ℝ) ^ (-(1 : ℝ) / 2) ≤ (m : ℝ) ^ (-(1 : ℝ) / 6) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by linarith) ((by linarith :
      (m : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 3) - 1).trans
      ((Nat.sub_one_lt_floor _).le.trans (Nat.cast_le.mpr (le_max_right 1 _))))
      (by norm_num : (-(1 : ℝ) / 2) ≤ 0)
    rwa [← Real.rpow_mul hm_pos.le, show ((1 : ℝ) / 3) * (-(1 : ℝ) / 2) = -(1 : ℝ) / 6 by ring]
      at h1
  let P := Measure.pi fun _ : Fin M ↦ ProbabilityTheory.lazyLatticePositionMeasure 1 p
  let Z : (Fin M → Fin 1 → ℤ) → ℝ := fun x ↦ (#(Finset.univ.filter fun i : Fin M ↦ x i = 0) : ℝ)
  have hZ_eq (x) : Z x = ∑ i : Fin M, ({0} : Set (Fin 1 → ℤ)).indicator 1 (x i) := by
    simp only [Z, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
  have hterm_int (i : Fin M) :
      Integrable (fun x : Fin M → Fin 1 → ℤ ↦ ({0} : Set (Fin 1 → ℤ)).indicator 1 (x i)) P :=
    (integrable_const (1 : ℝ)).mono' ((measurable_of_countable
      (({0} : Set (Fin 1 → ℤ)).indicator 1)).comp (measurable_pi_apply i)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Set.indicator_apply]; split_ifs <;> norm_num)
  have hEZ_le : ∫ x, Z x ∂P ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [funext hZ_eq, integral_finsetSum _ fun i _ ↦ hterm_int i]
    have hval (i : Fin M) : ∫ x, ({0} : Set (Fin 1 → ℤ)).indicator 1 (x i) ∂P =
        (ProbabilityTheory.lazyLatticePositionMeasure 1 p).real {0} := by
      change ∫ x, (({0} : Set (Fin 1 → ℤ)).indicator 1) (Function.eval i x) ∂P = _
      rw [← MeasureTheory.integral_map (measurable_pi_apply i).aemeasurable
          (measurable_of_countable (({0} : Set (Fin 1 → ℤ)).indicator 1)).aestronglyMeasurable,
        (MeasureTheory.measurePreserving_eval _ i).map_eq,
        integral_indicator_one (measurableSet_singleton 0)]
    simp_rw [hval, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hmul := mul_le_mul (Nat.ceil_lt_add_one (by positivity :
        (0 : ℝ) ≤ (m : ℝ) ^ ((2 : ℝ) / 3))).le ((hp_le p (le_max_of_le_right
        (Nat.le_floor (by linarith)))).trans hp_neg_le) measureReal_nonneg (by positivity)
    have hpow1 : (m : ℝ) ^ ((2 : ℝ) / 3) * (m : ℝ) ^ (-(1 : ℝ) / 6) = (m : ℝ) ^ ((1 : ℝ) / 2) :=
      by rw [← Real.rpow_add hm_pos]; congr 1; ring
    have hpow2 : (m : ℝ) ^ (-(1 : ℝ) / 6) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    linarith [show ((m : ℝ) ^ ((2 : ℝ) / 3) + 1) * (m : ℝ) ^ (-(1 : ℝ) / 6) =
      (m : ℝ) ^ ((1 : ℝ) / 2) + (m : ℝ) ^ (-(1 : ℝ) / 6) by rw [add_mul, hpow1, one_mul]]
  have hprob_le : P.real {x | 10 * (m : ℝ) ^ ((1 : ℝ) / 2) ≤ Z x} ≤ 1 / 5 := by
    have hZ_int : Integrable Z P :=
      (funext hZ_eq).symm ▸ integrable_finsetSum _ fun i _ ↦ hterm_int i
    have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
      hZ_int (10 * (m : ℝ) ^ ((1 : ℝ) / 2))
    rw [← le_div_iff₀' (by positivity)] at hmk
    exact hmk.trans ((div_le_div_of_nonneg_right hEZ_le (by positivity)).trans_eq
      (by field_simp [(Real.rpow_pos_of_pos hm_pos ((1 : ℝ) / 2)).ne']; norm_num))
  have hexp_lt : 2 * Real.exp (-(1 / 8 : ℝ) * 10 ^ 2 * (m : ℝ) ^ ((1 : ℝ) / 3)) < 4 / 5 := by
    have hexp2 : Real.exp (-2 : ℝ) ≤ 1 / 7 := by
      rw [Real.exp_neg, one_div]; refine inv_le_of_inv_le₀ (by norm_num) ?_
      have hsq : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith [Real.exp_one_gt_d9]
      rw [← Real.exp_nat_mul] at hsq; norm_num at hsq ⊢; linarith
    linarith [Real.exp_le_exp.mpr
      (by linarith : -(1 / 8 : ℝ) * 10 ^ 2 * (m : ℝ) ^ ((1 : ℝ) / 3) ≤ -2)]
  linarith

end ErratumProp46

/-! ### 2. Repaired Adapted Exponential Growth Lemma (`Prop 4.5` repair) -/

section AdaptedExponentialGrowth

/-- **Growth-rate parameter existence (`Prop 4.5` repair)**: for any bounded supercritical
offspring law `ν_sub` (`1 < offspringMean ν_sub`) and small `ε_coll ≥ 0` with
`1 < (1 - ε_coll) * offspringMean ν_sub - 2 * ε_coll`, there exist `η > 1`, `θ_g > 0`, and
`c_grow > 0` satisfying the exponential MGF contraction inequality. -/
theorem exist_growth_rate_params (ν_sub : Measure ℕ) [IsProbabilityMeasure ν_sub]
    {B_max : ℕ} (hB : ν_sub (Set.Ioi B_max) = 0) (hsup : 1 < offspringMean ν_sub)
    {ε_coll : ℝ} (hε0 : 0 ≤ ε_coll)
    (hε : 1 < (1 - ε_coll) * offspringMean ν_sub - 2 * ε_coll) :
    ∃ η > 1, ∃ θ_g > 0, ∃ c_grow > 0,
      ((1 - ε_coll) * ∫ k : ℕ, Real.exp (-θ_g * ((k : ℝ) - 1)) ∂ν_sub +
        ε_coll * Real.exp (2 * θ_g)) * Real.exp (θ_g * (η - 1)) ≤ Real.exp (-c_grow) := by
  have hsum_eval (f : ℕ → ℝ) : ∫ k : ℕ, f k ∂ν_sub =
      ∑ k ∈ Finset.range (B_max + 1), ν_sub.real {k} * f k := by
    rw [integral_countable (integrable_natCast_of_Ioi_eq_zero hB f)]; simp_rw [smul_eq_mul]
    exact tsum_eq_sum fun k hk ↦ by simp [Measure.real, measure_mono_null
      (Set.singleton_subset_iff.mpr (Set.mem_Ioi.mpr (Nat.not_lt.mp (Finset.mem_range.not.mp hk))))
      hB]
  have hsum_one : ∑ k ∈ Finset.range (B_max + 1), ν_sub.real {k} = 1 := by
    simpa [integral_const, probReal_univ] using (hsum_eval (fun _ ↦ 1)).symm
  have hε_lt1 : ε_coll < 1 := by
    by_contra! h1; nlinarith [show (1 - ε_coll) * offspringMean ν_sub ≤ 0 by nlinarith [hsup]]
  let η : ℝ := 1 + ((1 - ε_coll) * (offspringMean ν_sub - 1) - 2 * ε_coll) / 2
  let Φ : ℝ → ℝ := fun t ↦ (1 - ε_coll) * (∑ k ∈ Finset.range (B_max + 1),
    ν_sub.real {k} * Real.exp (-t * ((k : ℝ) - 1))) + ε_coll * Real.exp (2 * t)
  let Ψ : ℝ → ℝ := fun t ↦ Φ t * Real.exp (t * (η - 1))
  have hΦ0 : Φ 0 = 1 := by simp [Φ, hsum_one]
  have hΦ_deriv :
      HasDerivAt Φ (-((1 - ε_coll) * (offspringMean ν_sub - 1) - 2 * ε_coll)) 0 := by
    have hsum_d : HasDerivAt (fun t ↦ ∑ k ∈ Finset.range (B_max + 1),
        ν_sub.real {k} * Real.exp (-t * ((k : ℝ) - 1))) (-(offspringMean ν_sub - 1)) 0 := by
      refine (HasDerivAt.fun_sum fun k _ ↦ by
        have hl : HasDerivAt (fun t : ℝ ↦ -t * ((k : ℝ) - 1)) (-((k : ℝ) - 1)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).neg).mul_const ((k : ℝ) - 1)
        simpa using (hl.exp).const_mul (ν_sub.real {k})).congr_deriv ?_
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hsum_one]
      rw [← hsum_eval fun k ↦ (k : ℝ), ← offspringMean_def]; ring
    exact ((hsum_d.const_mul (1 - ε_coll)).add (by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).exp).const_mul ε_coll)).congr_deriv
      (by ring)
  have hΨ_deriv :
      HasDerivAt Ψ (-((1 - ε_coll) * (offspringMean ν_sub - 1) - 2 * ε_coll) / 2) 0 := by
    refine (hΦ_deriv.mul (by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η - 1)).exp)).congr_deriv ?_
    simp only [hΦ0, zero_mul, Real.exp_zero, mul_one, one_mul, η]; ring
  have hev := (hasDerivAt_iff_tendsto_slope.mp hΨ_deriv).eventually (gt_mem_nhds
    (by linarith : -((1 - ε_coll) * (offspringMean ν_sub - 1) - 2 * ε_coll) / 2 < 0))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, _, hball⟩ := hev; let θ_g : ℝ := δ / 2; have hθ_pos : 0 < θ_g := by positivity
  have hΨ_lt1 : Ψ θ_g < 1 := by
    have hs := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]; dsimp [θ_g]; linarith)
      hθ_pos.ne'
    rw [slope_def_field, show Ψ 0 = 1 by simp [Ψ, hΦ0], sub_zero, div_lt_iff₀ hθ_pos] at hs
    linarith [zero_mul θ_g]
  have hΨ_pos : 0 < Ψ θ_g := by
    obtain ⟨k, hk, hkp⟩ : ∃ k ∈ Finset.range (B_max + 1), 0 < ν_sub.real {k} := by
      by_contra! hle; linarith [Finset.sum_nonpos hle, hsum_one]
    exact mul_pos (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hε_lt1) (lt_of_lt_of_le
      (mul_pos hkp (Real.exp_pos _)) (Finset.single_le_sum
        (f := fun j ↦ ν_sub.real {j} * Real.exp (-θ_g * ((j : ℝ) - 1)))
        (fun _ _ ↦ mul_nonneg measureReal_nonneg (Real.exp_pos _).le) hk)))
      (mul_nonneg hε0 (Real.exp_pos _).le)) (Real.exp_pos _)
  refine ⟨η, by dsimp [η]; linarith, θ_g, hθ_pos, -Real.log (Ψ θ_g),
    neg_pos.mpr (Real.log_neg hΨ_pos hΨ_lt1), ?_⟩
  rw [neg_neg, Real.exp_log hΨ_pos, hsum_eval]

/-- **Sequential adapted exponential-growth tail (`Prop 4.5` repair)**: without any independence
assumption beyond a prefix-filtration conditional MGF bound at each step `r : Fin x`, the lower
tail of `∑ r, Δ r` decays exponentially as `Real.exp (-c_grow * x)`. -/
theorem exists_adapted_exp_growth_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (x : ℕ) (Δ : Fin x → Ω → ℤ)
    (hΔ_meas : ∀ r : Fin x, Measurable (Δ r)) (hΔ_ge : ∀ r ω, (-2 : ℤ) ≤ Δ r ω)
    {η θ_g c_grow : ℝ} (hθ : 0 < θ_g)
    (hstep : ∀ (r : Fin x) (hist : {s : Fin x // s < r} → ℤ),
      ∫ ω in {ω | ∀ s, Δ s.1 ω = hist s}, Real.exp (-θ_g * (Δ r ω : ℝ)) ∂P ≤
        Real.exp (-θ_g * (η - 1) - c_grow) * P.real {ω | ∀ s, Δ s.1 ω = hist s}) :
    P.real {ω | ∑ r : Fin x, (Δ r ω : ℝ) ≤ (η - 1) * (x : ℝ)} ≤
      Real.exp (-c_grow * (x : ℝ)) := by
  let γ : ℝ := Real.exp (-θ_g * (η - 1) - c_grow)
  let W : ℕ → Ω → ℝ :=
    fun m ω ↦ Real.exp (-θ_g * ∑ r : Fin x, if r.1 < m then (Δ r ω : ℝ) else 0)
  have hW_int (m : ℕ) : Integrable (W m) P :=
    (integrable_const (Real.exp (2 * θ_g * (x : ℝ)))).mono'
      (((Finset.measurable_sum Finset.univ fun r _ ↦ by
        by_cases hr : r.1 < m <;> simp only [hr, ↓reduceIte]
        · exact (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (hΔ_meas r)
        · exact measurable_const).const_mul (-θ_g)).exp).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; refine Real.exp_le_exp.mpr ?_
        have hge : (-2 : ℝ) * (x : ℝ) ≤ ∑ r : Fin x, if r.1 < m then (Δ r ω : ℝ) else 0 :=
          (show (-2 : ℝ) * (x : ℝ) = ∑ _r : Fin x, (-2 : ℝ) by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring).le.trans
            (Finset.sum_le_sum fun r _ ↦ by split_ifs <;> [exact_mod_cast hΔ_ge r ω; norm_num])
        nlinarith [hθ])
  have hW_le : ∀ m ≤ x, ∫ ω, W m ω ∂P ≤ γ ^ m := fun m hm ↦ by
    induction m with
    | zero => simp [W, probReal_univ]
    | succ m ih =>
      let r₀ : Fin x := ⟨m, hm⟩; let H := {s : Fin x // s < r₀} → ℤ
      let B (hist : H) : Set Ω := {ω | ∀ s, Δ s.1 ω = hist s}
      have hB_meas (hist : H) : MeasurableSet (B hist) :=
        (show B hist = ⋂ s : {s : Fin x // s < r₀}, (Δ s.1) ⁻¹' {hist s} by ext ω; simp [B]) ▸
          MeasurableSet.iInter fun s ↦ (hΔ_meas s.1) (measurableSet_singleton _)
      have hB_disj : Pairwise (Function.onFun Disjoint B) := fun h₁ h₂ hne ↦
        Set.disjoint_left.mpr fun ω hω1 hω2 ↦ hne (funext fun s ↦ (hω1 s).symm.trans (hω2 s))
      have hB_union : (⋃ hist : H, B hist) = Set.univ := by
        ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        exact ⟨fun s ↦ Δ s.1 ω, fun _ ↦ rfl⟩
      let c (hist : H) : ℝ :=
        Real.exp (-θ_g * ∑ r : Fin x, if h : r < r₀ then (hist ⟨r, h⟩ : ℝ) else 0)
      have hW_on (hist : H) {ω : Ω} (hω : ω ∈ B hist) : W m ω = c hist := by
        dsimp only [W, c]; congr 2; refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : r < r₀
        · have hrm : r.1 < m := hr; simp only [hrm, hr, ↓reduceIte, ↓reduceDIte, hω ⟨r, hr⟩]
        · have hrm : ¬ r.1 < m := hr; simp only [hrm, hr, ↓reduceIte, ↓reduceDIte]
      have hW_succ (ω : Ω) : W (m + 1) ω = W m ω * Real.exp (-θ_g * (Δ r₀ ω : ℝ)) := by
        dsimp only [W]; rw [← Real.exp_add]; congr 1
        have hsplit : ∑ r : Fin x, (if r.1 < m + 1 then (Δ r ω : ℝ) else 0) =
            (∑ r : Fin x, if r.1 < m then (Δ r ω : ℝ) else 0) + (Δ r₀ ω : ℝ) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀),
            ← Finset.add_sum_erase Finset.univ (fun r : Fin x ↦
              if r.1 < m then (Δ r ω : ℝ) else 0) (Finset.mem_univ r₀)]
          simp only [r₀, lt_add_one, ↓reduceIte, lt_self_iff_false, zero_add]
          rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hne : r.1 ≠ m := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
          by_cases hlt : r.1 < m
          · simp only [Nat.lt_succ_of_lt hlt, hlt, ↓reduceIte]
          · have hge : ¬ r.1 < m + 1 := by omega
            simp only [hge, hlt, ↓reduceIte]
        rw [hsplit]; ring
      have hs_m1 := MeasureTheory.hasSum_integral_iUnion hB_meas hB_disj
        (by rw [hB_union]; exact (hW_int (m + 1)).integrableOn)
      have hs_m := MeasureTheory.hasSum_integral_iUnion hB_meas hB_disj
        (by rw [hB_union]; exact (hW_int m).integrableOn)
      rw [hB_union, setIntegral_univ] at hs_m1 hs_m
      have hterm_le (hist : H) : ∫ ω in B hist, W (m + 1) ω ∂P ≤ γ * ∫ ω in B hist, W m ω ∂P := by
        rw [show ∫ ω in B hist, W (m + 1) ω ∂P = c hist * ∫ ω in B hist,
              Real.exp (-θ_g * (Δ r₀ ω : ℝ)) ∂P by
            rw [← integral_const_mul]
            exact setIntegral_congr_fun (hB_meas hist) fun ω hω ↦ by rw [hW_succ ω, hW_on hist hω],
          show ∫ ω in B hist, W m ω ∂P = c hist * P.real (B hist) by
            rw [setIntegral_congr_fun (hB_meas hist) fun ω hω ↦ hW_on hist hω, setIntegral_const,
              smul_eq_mul, mul_comm], mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hstep r₀ hist) (Real.exp_pos _).le
      exact ((hs_m1.tsum_eq.symm.le.trans (hs_m1.summable.tsum_le_tsum hterm_le
        (hs_m.summable.mul_left γ))).trans_eq (tsum_mul_left.trans (congrArg (γ * ·) hs_m.tsum_eq))
        ).trans ((mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm))
        (Real.exp_pos _).le).trans_eq (pow_succ' γ m).symm)
  let th : ℝ := Real.exp (-θ_g * (η - 1) * (x : ℝ))
  have hsub : {ω | ∑ r : Fin x, (Δ r ω : ℝ) ≤ (η - 1) * (x : ℝ)} ⊆ {ω | th ≤ W x ω} :=
    fun ω hω ↦ by
      have hWx : W x ω = Real.exp (-θ_g * ∑ r : Fin x, (Δ r ω : ℝ)) := by
        dsimp only [W]; congr 2
        exact Finset.sum_congr rfl fun r _ ↦ ite_eq_left_iff.mpr (absurd r.2)
      rw [Set.mem_ofPred_eq, hWx]
      exact Real.exp_le_exp.mpr (by nlinarith [hθ, Set.mem_ofPred_eq.mp hω])
  refine (measureReal_mono hsub (measure_ne_top P _)).trans
    (((le_div_iff₀' (Real.exp_pos _)).mpr (mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (hW_int x) th)).trans
      ((div_le_div_of_nonneg_right (hW_le x le_rfl) (Real.exp_pos _).le).trans_eq ?_))
  dsimp only [γ, th]; rw [← Real.exp_nat_mul, ← Real.exp_sub]; congr 1; ring

end AdaptedExponentialGrowth

/-! ### 3. Adapted Bernoulli Lower Tail, Torus Lift, and Critical-Thinned Subtree Window -/

section AdaptedBernoulliAndCriticalWindow

/-- **Adapted Bernoulli lower tail**: if at every step `r : Fin K` and prefix history `hist`,
`P(Z_r = true | hist) ≥ p_hit`, then
`P(#{r | Z_r = true} < (p_hit / 2) * K) ≤ exp(-(p_hit / 8) * K)`. -/
theorem exists_adapted_bernoulli_lower_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (K : ℕ) (Z : Fin K → Ω → Bool)
    (hZ_meas : ∀ r : Fin K, Measurable (Z r)) {p_hit : ℝ} (hp : 0 ≤ p_hit)
    (hstep : ∀ (r : Fin K) (hist : {s : Fin K // s < r} → Bool),
      p_hit * P.real {ω | ∀ s, Z s.1 ω = hist s} ≤
        P.real {ω | (∀ s, Z s.1 ω = hist s) ∧ Z r ω = true}) :
    P.real {ω | (#(Finset.univ.filter fun r : Fin K ↦ Z r ω = true) : ℝ) <
        (p_hit / 2) * (K : ℝ)} ≤ Real.exp (-(p_hit / 8) * (K : ℝ)) := by
  let Δ : Fin K → Ω → ℤ := fun r ω ↦ if Z r ω = true then 1 else 0
  have hΔ_meas (r : Fin K) : Measurable (Δ r) :=
    (measurable_of_countable (fun b : Bool ↦ if b = true then (1 : ℤ) else 0)).comp (hZ_meas r)
  have hexp1_lt : Real.exp (-1 : ℝ) < 3 / 8 := by
    rw [Real.exp_neg]; exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith [Real.exp_one_gt_d9])
  have hstep_exp : ∀ (r : Fin K) (hist' : {s : Fin K // s < r} → ℤ),
      ∫ ω in {ω | ∀ s, Δ s.1 ω = hist' s}, Real.exp (-1 * (Δ r ω : ℝ)) ∂P ≤
        Real.exp (-1 * ((1 + p_hit / 2) - 1) - p_hit / 8) *
          P.real {ω | ∀ s, Δ s.1 ω = hist' s} := fun r hist' ↦ by
    by_cases hbin : ∀ s : {s : Fin K // s < r}, hist' s = 0 ∨ hist' s = 1
    · let hist : {s : Fin K // s < r} → Bool := fun s ↦ decide (hist' s = 1)
      let B : Set Ω := {ω | ∀ s, Z s.1 ω = hist s}
      let B₁ : Set Ω := B ∩ {ω | Z r ω = true}; let B₀ : Set Ω := B ∩ {ω | Z r ω = false}
      have hB_eq : {ω | ∀ s, Δ s.1 ω = hist' s} = B := by
        ext ω; simp only [B, Set.mem_ofPred_eq]; refine forall_congr' fun s ↦ ?_
        rcases hbin s with hs0 | hs1
        · rw [show hist s = false by simp [hist, hs0], hs0]; dsimp [Δ]; cases Z s.1 ω <;> simp
        · rw [show hist s = true by simp [hist, hs1], hs1]; dsimp [Δ]; cases Z s.1 ω <;> simp
      have hB_meas : MeasurableSet B := (show B = ⋂ s : {s : Fin K // s < r}, (Z s.1) ⁻¹' {hist s}
        by ext ω; simp [B]) ▸ MeasurableSet.iInter fun s ↦ (hZ_meas s.1) (measurableSet_singleton _)
      have hB1_meas : MeasurableSet B₁ := hB_meas.inter ((hZ_meas r) (measurableSet_singleton _))
      have hB0_meas : MeasurableSet B₀ := hB_meas.inter ((hZ_meas r) (measurableSet_singleton _))
      have hdisj : Disjoint B₁ B₀ := Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h0⟩ ↦ by simp_all
      have hunion : B = B₁ ∪ B₀ := by
        ext ω; simp only [B₁, B₀, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun hω ↦ by cases hZr : Z r ω <;> [exact Or.inr ⟨hω, rfl⟩; exact Or.inl ⟨hω, rfl⟩],
          by rintro (⟨hω, _⟩ | ⟨hω, _⟩) <;> exact hω⟩
      have hint_exp : Integrable (fun ω ↦ Real.exp (-1 * (Δ r ω : ℝ))) P :=
        (integrable_const (1 : ℝ)).mono' (((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
          (hΔ_meas r)).const_mul (-1)).exp.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_one_iff.mpr (by dsimp [Δ]; split_ifs <;> norm_num))
      have hint_eq : ∫ ω in B, Real.exp (-1 * (Δ r ω : ℝ)) ∂P =
          P.real B - (1 - Real.exp (-1)) * P.real B₁ := by
        rw [hunion, setIntegral_union hdisj hB0_meas hint_exp.integrableOn hint_exp.integrableOn,
          setIntegral_congr_fun hB1_meas (fun ω hω ↦ show Real.exp (-1 * (Δ r ω : ℝ)) =
            Real.exp (-1) by have h1 : Z r ω = true := hω.2; simp [Δ, h1]),
          setIntegral_congr_fun hB0_meas (fun ω hω ↦ show Real.exp (-1 * (Δ r ω : ℝ)) = 1 by
            have h0 : Z r ω = false := hω.2; simp [Δ, h0]),
          setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, ← hunion,
          ← show P.real B₁ + P.real B₀ = P.real B by
            rw [← measureReal_union hdisj hB0_meas, ← hunion]]; ring
      rw [hB_eq, hint_eq]
      have hB1_ge : p_hit * P.real B ≤ P.real B₁ := hstep r hist
      have hstep1 := mul_le_mul_of_nonneg_left hB1_ge (by linarith : (0 : ℝ) ≤ 1 - Real.exp (-1))
      have hle1 : P.real B - (1 - Real.exp (-1)) * P.real B₁ ≤
          (1 - p_hit * (1 - Real.exp (-1))) * P.real B := by
        rw [show (1 - Real.exp (-1)) * (p_hit * P.real B) =
          p_hit * (1 - Real.exp (-1)) * P.real B by ring] at hstep1; linarith
      have hle2 : 1 - p_hit * (1 - Real.exp (-1)) ≤
          Real.exp (-1 * ((1 + p_hit / 2) - 1) - p_hit / 8) :=
        (by linarith [Real.add_one_le_exp (-p_hit * (1 - Real.exp (-1)))] :
          1 - p_hit * (1 - Real.exp (-1)) ≤ Real.exp (-p_hit * (1 - Real.exp (-1)))).trans
          (Real.exp_le_exp.mpr (by nlinarith [hexp1_lt, hp]))
      exact hle1.trans (mul_le_mul_of_nonneg_right hle2 measureReal_nonneg)
    · push Not at hbin; rcases hbin with ⟨s, hs0, hs1⟩
      rw [show {ω | ∀ t, Δ t.1 ω = hist' t} = ∅ by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hω; have hs := hω s; dsimp [Δ] at hs
        split_ifs at hs <;> [exact hs1 hs.symm; exact hs0 hs.symm],
        setIntegral_empty, measureReal_empty, mul_zero]
  exact (measureReal_mono (fun ω hω ↦ by
    rw [Set.mem_ofPred_eq, show ∑ r : Fin K, (Δ r ω : ℝ) =
        (#(Finset.univ.filter fun r : Fin K ↦ Z r ω = true) : ℝ) by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by dsimp [Δ]; split_ifs <;> norm_num]
    exact (Set.mem_ofPred_eq.mp hω).le.trans_eq (by ring)) (measure_ne_top P _)).trans
    (exists_adapted_exp_growth_tail P K Δ hΔ_meas (fun r ω ↦ by dsimp [Δ]; split_ifs <;> norm_num)
      (by norm_num : (0 : ℝ) < 1) hstep_exp)

/-- **Torus integer lift**: for any compartment pair `a, b : CompartmentIdx d k` (`[NeZero k]`),
there exists `v : Fin d → ℤ` with `‖v‖₁ = torusLeeDist a b` projecting to `b - a` in `ZMod k`. -/
theorem exists_torus_int_lift {d k : ℕ} [NeZero k] (a b : CompartmentIdx d k) :
    ∃ v : Fin d → ℤ,
      (∑ j : Fin d, (v j).natAbs) = ProbabilityTheory.torusLeeDist a b ∧
      (fun j ↦ (v j : ZMod k)) = b - a := by
  let v : Fin d → ℤ := fun j ↦
    if (b j - a j).val ≤ (a j - b j).val then ((b j - a j).val : ℤ)
    else -(((a j - b j).val : ℕ) : ℤ)
  refine ⟨v, ?_, funext fun j ↦ ?_⟩
  · rw [ProbabilityTheory.torusLeeDist_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ProbabilityTheory.torusCoordDist_def]; dsimp only [v]; split_ifs with h
    · rw [Int.natAbs_natCast, min_eq_right h]
    · rw [Int.natAbs_neg, Int.natAbs_natCast, min_eq_left (Nat.le_of_not_ge h)]
  · dsimp only [v]; split_ifs
    · rw [Int.cast_natCast, ZMod.natCast_zmod_val]; rfl
    · rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]; simp

/-- Positivity of `P(X ≥ 1)` for `criticalThinnedLaw ν` when `ν` is bounded supercritical. -/
theorem criticalThinnedLaw_measureReal_Ici_one_pos (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {B : ℕ} (hB : ν (Set.Ioi B) = 0) (hsup : 1 < offspringMean ν) :
    0 < (criticalThinnedLaw ν).real (Set.Ici 1) := by
  have _ : IsProbabilityMeasure (criticalThinnedLaw ν) :=
    isProbabilityMeasure_criticalThinnedLaw ν hsup.le
  have hpz := ProbabilityTheory.offspringMean_sq_le_integral_sq_mul_measureReal_Ici_one
    (criticalThinnedLaw ν)
    (integrable_natCast_of_Ioi_eq_zero (criticalThinnedLaw_Ioi_eq_zero ν hB) _)
  rw [criticalThinnedLaw_offspringMean_eq_one ν hB hsup.le, one_pow] at hpz
  have _ : 0 ≤ ∫ k : ℕ, (k : ℝ) ^ 2 ∂criticalThinnedLaw ν := integral_nonneg fun _ ↦ sq_nonneg _
  by_contra! hle; nlinarith [show (criticalThinnedLaw ν).real (Set.Ici 1) = 0 from
    le_antisymm hle measureReal_nonneg]

private def truncT2 (T₂ : ℕ) (ω : List ℕ → ℕ) : List ℕ → ℕ :=
  fun w ↦ if w.length < T₂ then ω w else 0

private lemma ulamHarrisGenFinset_truncT2 {T₂ n : ℕ} (hn : n ≤ T₂) (ω : List ℕ → ℕ) :
    ProbabilityTheory.ulamHarrisGenFinset (truncT2 T₂ ω) n =
      ProbabilityTheory.ulamHarrisGenFinset ω n :=
  ProbabilityTheory.ulamHarrisGenFinset_congr_of_length_lt fun _ hw ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (hw.trans_le hn) h

private lemma measurable_ulamHarrisAlive (w : List ℕ) :
    Measurable fun ω : List ℕ → ℕ ↦ ProbabilityTheory.ulamHarrisAlive ω w := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [show (fun ω : List ℕ → ℕ ↦ ProbabilityTheory.ulamHarrisAlive ω []) = fun _ ↦ true from
      funext ProbabilityTheory.ulamHarrisAlive_nil]; exact measurable_const
  | append_singleton u i ih =>
    rw [show (fun ω : List ℕ → ℕ ↦ ProbabilityTheory.ulamHarrisAlive ω (u ++ [i])) =
        fun ω ↦ ProbabilityTheory.ulamHarrisAlive ω u && decide (i < ω u) from
      funext fun ω ↦ ProbabilityTheory.ulamHarrisAlive_snoc ω u i]
    exact (measurable_of_countable (fun p : Bool × Bool ↦ p.1 && p.2)).comp (ih.prodMk
      ((measurable_of_countable (fun k : ℕ ↦ decide (i < k))).comp (measurable_pi_apply u)))

private lemma indepFun_truncT2_eval (ν : Measure ℕ) [IsProbabilityMeasure ν] (T₂ : ℕ)
    {u : List ℕ} (hu : u.length = T₂) :
    truncT2 T₂ ⟂ᵢ[ProbabilityTheory.gwTreeMeasure ν] (fun ω ↦ ω u) := by
  let I₁ : Set (List ℕ) := {w | w.length < T₂}; let I₂ : Set (List ℕ) := {u}
  have hset := (ProbabilityTheory.iIndepFun_eval_gwTreeMeasure ν).indepFun_set I₁ I₂
    (Set.disjoint_singleton_right.mpr fun h ↦ by simp [I₁, hu] at h) fun _ ↦ measurable_pi_apply _
  let φ : (I₁ → ℕ) → (List ℕ → ℕ) := fun z w ↦ if hw : w.length < T₂ then z ⟨w, hw⟩ else 0
  have hφ : Measurable φ := measurable_pi_iff.mpr fun w ↦ by
    by_cases hw : w.length < T₂ <;> simp only [φ, hw, ↓reduceDIte]
    · exact measurable_pi_apply (⟨w, hw⟩ : I₁)
    · exact measurable_const
  rw [show truncT2 T₂ = φ ∘ fun ω (i : I₁) ↦ ω i.1 by
      ext ω w; by_cases hw : w.length < T₂ <;> simp [truncT2, φ, hw]]
  exact hset.comp hφ (measurable_pi_apply (⟨u, rfl⟩ : I₂))

private lemma split_good_subtree_prob {d : ℕ} (ν_crit : Measure ℕ) [IsProbabilityMeasure ν_crit]
    (T₂ L_cap : ℕ) (v : Fin d → ℤ) :
    let P := lazyBranchingMeasure d ν_crit
    ν_crit.real (Set.Ici 1) * P.real
        {s | 1 ≤ lazyBranchingCount d T₂ v s ∧
          ProbabilityTheory.ulamHarrisBallSize s.1 T₂ < L_cap} ≤
      P.real {s | (∃ u ∈ ProbabilityTheory.ulamHarrisGenFinset s.1 T₂,
          lazyNodePos s u = v ∧ 1 ≤ s.1 u) ∧
        ProbabilityTheory.ulamHarrisBallSize s.1 T₂ < L_cap} := by
  intro P
  let A_good : Set (LazyBranchingSample d) :=
    {s | 1 ≤ lazyBranchingCount d T₂ v s ∧ ProbabilityTheory.ulamHarrisBallSize s.1 T₂ < L_cap}
  let S_v (s : LazyBranchingSample d) : Finset (List ℕ) :=
    (ProbabilityTheory.ulamHarrisGenFinset (truncT2 T₂ s.1) T₂).filter (fun u ↦ lazyNodePos s u = v)
  let u₀ (s : LazyBranchingSample d) : List ℕ :=
    if h : (S_v s).Nonempty then
      (Encodable.decode (α := List ℕ) (((S_v s).image Encodable.encode).min' (h.image _))).getD []
    else []
  have hSv_eq_orig (s : LazyBranchingSample d) :
      S_v s = (ProbabilityTheory.ulamHarrisGenFinset s.1 T₂).filter (fun u ↦ lazyNodePos s u = v) :=
    by dsimp only [S_v]; rw [ulamHarrisGenFinset_truncT2 le_rfl]
  have hu₀_spec (s : LazyBranchingSample d) (hs : (S_v s).Nonempty) :
      u₀ s ∈ S_v s ∧ ∀ w ∈ S_v s, Encodable.encode (u₀ s) ≤ Encodable.encode w := by
    obtain ⟨w, hw, hcode⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hs.image Encodable.encode))
    have hval : u₀ s = w := by simp only [u₀, hs, ↓reduceDIte]; rw [← hcode, Encodable.encodek]; rfl
    exact ⟨hval ▸ hw, fun z hz ↦ by
      rw [hval, hcode]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hz)⟩
  have hu₀_eq_iff (s : LazyBranchingSample d) (u : List ℕ) :
      u₀ s = u ↔ (u ∈ S_v s ∧ ∀ w ∈ S_v s, Encodable.encode u ≤ Encodable.encode w) ∨
        (u = [] ∧ ∀ w : List ℕ, w ∉ S_v s) := by
    refine ⟨fun h ↦ ?_, ?_⟩
    · by_cases hs : (S_v s).Nonempty
      · exact Or.inl (h ▸ hu₀_spec s hs)
      · exact Or.inr ⟨h.symm.trans (by simp only [u₀, hs, ↓reduceDIte]), fun w hw ↦ hs ⟨w, hw⟩⟩
    · rintro (⟨hu, hmin⟩ | ⟨rfl, hemp⟩)
      · have hs : (S_v s).Nonempty := ⟨u, hu⟩
        have hmin_eq : ((S_v s).image Encodable.encode).min' (hs.image _) = Encodable.encode u :=
          le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu)) (Finset.le_min' _
            (hs.image _) _ fun c hc ↦ by
              obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc; exact hmin w hw)
        simp only [u₀, hs, ↓reduceDIte]; rw [hmin_eq, Encodable.encodek]; rfl
      · have hne : ¬ (S_v s).Nonempty := fun ⟨w, hw⟩ ↦ hemp w hw; simp only [u₀, hne, ↓reduceDIte]
  have hmemSv_meas (w : List ℕ) : MeasurableSet {s : LazyBranchingSample d | w ∈ S_v s} := by
    rw [show {s : LazyBranchingSample d | w ∈ S_v s} = {s | w.length = T₂} ∩
        ({s | ProbabilityTheory.ulamHarrisAlive (truncT2 T₂ s.1) w = true} ∩
          {s | lazyNodePos s w = v}) by
      ext s; simp [S_v, ProbabilityTheory.mem_ulamHarrisGenFinset, and_assoc]]
    have hpos : Measurable fun s : LazyBranchingSample d ↦ lazyNodePos s w :=
      (show (fun s : LazyBranchingSample d ↦ lazyNodePos s w) =
          fun s ↦ ∑ k ∈ Finset.range w.length, s.2 (w.take (k + 1)) from
        funext fun s ↦ lazyNodePos_def s w) ▸
        Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply _).comp measurable_snd
    have htr : Measurable (truncT2 T₂) := measurable_pi_iff.mpr fun z ↦ by
      dsimp only [truncT2]; split_ifs <;> [exact measurable_pi_apply z; exact measurable_const]
    exact MeasurableSet.inter (by by_cases hw : w.length = T₂ <;> simp [hw])
      ((((measurable_ulamHarrisAlive w).comp (htr.comp measurable_fst))
        (measurableSet_singleton true)).inter (hpos (measurableSet_singleton v)))
  have hu₀_meas (u : List ℕ) : MeasurableSet {s : LazyBranchingSample d | u₀ s = u} := by
    rw [show {s : LazyBranchingSample d | u₀ s = u} = ({s | u ∈ S_v s} ∩ ⋂ w : List ℕ,
        ({s | w ∈ S_v s}ᶜ ∪ {s : LazyBranchingSample d | Encodable.encode u ≤ Encodable.encode w}))
        ∪ ({s : LazyBranchingSample d | u = []} ∩ ⋂ w : List ℕ, {s | w ∈ S_v s}ᶜ) by
      ext s; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_ofPred_eq, hu₀_eq_iff, ← imp_iff_not_or]]
    exact ((hmemSv_meas u).inter (MeasurableSet.iInter fun w ↦ (hmemSv_meas w).compl.union
      (by by_cases h : Encodable.encode u ≤ Encodable.encode w <;> simp [h]))).union
      (MeasurableSet.inter (by by_cases hu : u = [] <;> simp [hu])
        (MeasurableSet.iInter fun w ↦ (hmemSv_meas w).compl))
  let U := {u : List ℕ // u.length = T₂}; let A_u (u : U) := A_good ∩ {s | u₀ s = u.1}
  have hAu_meas (u : U) : MeasurableSet (A_u u) :=
    (((measurable_lazyBranchingCount d T₂ v) measurableSet_Ici).inter
      (((ProbabilityTheory.measurable_ulamHarrisBallSize T₂).comp measurable_fst)
        measurableSet_Iio)).inter (hu₀_meas u.1)
  have hmeas2 (u : U) : MeasurableSet (A_u u ∩ {s | 1 ≤ s.1 u.1}) :=
    (hAu_meas u).inter (((measurable_pi_apply u.1).comp measurable_fst) measurableSet_Ici)
  have hterm_eq (u : U) : P (A_u u ∩ {s | 1 ≤ s.1 u.1}) = P (A_u u) * ν_crit (Set.Ici 1) := by
    rw [show P = (ProbabilityTheory.gwTreeMeasure ν_crit).prod (Measure.infinitePi fun _ : List ℕ ↦
        ProbabilityTheory.lazyLatticeStepMeasure d) from lazyBranchingMeasure_def d ν_crit,
      Measure.prod_apply_symm (hmeas2 u), Measure.prod_apply_symm (hAu_meas u)]
    have hslice (η : List ℕ → Fin d → ℤ) :
        ProbabilityTheory.gwTreeMeasure ν_crit ((fun ω ↦ (ω, η)) ⁻¹' (A_u u ∩ {s | 1 ≤ s.1 u.1})) =
          ProbabilityTheory.gwTreeMeasure ν_crit ((fun ω ↦ (ω, η)) ⁻¹' A_u u) *
            ν_crit (Set.Ici 1) := by
      let S_η : Set (List ℕ → ℕ) := (fun ω ↦ (ω, η)) ⁻¹' A_u u
      have hSη_pre : S_η = truncT2 T₂ ⁻¹' S_η := by
        have hball (ω) : ProbabilityTheory.ulamHarrisBallSize (truncT2 T₂ ω) T₂ =
            ProbabilityTheory.ulamHarrisBallSize ω T₂ := by
          simp_rw [ProbabilityTheory.ulamHarrisBallSize_eq_sum,
            ProbabilityTheory.ulamHarrisGenSize_apply]
          exact Finset.sum_congr rfl fun n hn ↦ congrArg Finset.card
            (ulamHarrisGenFinset_truncT2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) ω)
        ext ω; simp only [S_η, Set.mem_preimage, A_u, A_good, Set.mem_inter_iff, Set.mem_ofPred_eq,
          lazyBranchingCount_def, ulamHarrisGenFinset_truncT2 le_rfl, hball, lazyNodePos_def]
        rw [show u₀ (truncT2 T₂ ω, η) = u₀ (ω, η) by
          have hSv_t : S_v (truncT2 T₂ ω, η) = S_v (ω, η) := by
            dsimp only [S_v]; rw [show truncT2 T₂ (truncT2 T₂ ω) = truncT2 T₂ ω by
              ext w; dsimp [truncT2]; split_ifs <;> rfl]; congr 1; ext u; simp [lazyNodePos_def]
          dsimp only [u₀]; simp_rw [hSv_t]]
      change ProbabilityTheory.gwTreeMeasure ν_crit (S_η ∩ (fun ω ↦ ω u.1) ⁻¹' Set.Ici 1) =
        ProbabilityTheory.gwTreeMeasure ν_crit S_η * ν_crit (Set.Ici 1)
      nth_rw 1 [hSη_pre]
      rw [(indepFun_truncT2_eval ν_crit T₂ u.2).measure_inter_preimage_eq_mul S_η (Set.Ici 1)
          (measurable_prodMk_right (hAu_meas u)) measurableSet_Ici, ← hSη_pre,
        ← Measure.map_apply (measurable_pi_apply u.1) measurableSet_Ici,
        ProbabilityTheory.gwTreeMeasure_map_eval]
    simp_rw [hslice]; exact MeasureTheory.lintegral_mul_const' _ _ (measure_ne_top _ _)
  have hmem_of_good {s : LazyBranchingSample d} (hs : s ∈ A_good) :
      u₀ s ∈ ProbabilityTheory.ulamHarrisGenFinset s.1 T₂ ∧ lazyNodePos s (u₀ s) = v := by
    have hSv_ne : (S_v s).Nonempty := Finset.card_pos.mp (by
      have h1 : 1 ≤ lazyBranchingCount d T₂ v s := hs.1
      rwa [lazyBranchingCount_def, ← hSv_eq_orig] at h1)
    have hmem := (hu₀_spec s hSv_ne).1; rwa [hSv_eq_orig, Finset.mem_filter] at hmem
  have hdisj1 : Pairwise (Function.onFun Disjoint A_u) := fun u₁ u₂ hne ↦
    Set.disjoint_left.mpr fun s ⟨_, h1⟩ ⟨_, h2⟩ ↦ hne (Subtype.ext (h1.symm.trans h2))
  have hprob_eq : P (A_good ∩ {s | 1 ≤ s.1 (u₀ s)}) = ν_crit (Set.Ici 1) * P A_good := by
    rw [show A_good ∩ {s | 1 ≤ s.1 (u₀ s)} = ⋃ u : U, (A_u u ∩ {s | 1 ≤ s.1 u.1}) by
        ext s; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, A_u]
        exact ⟨fun ⟨hs, h1⟩ ↦ ⟨⟨u₀ s, (ProbabilityTheory.mem_ulamHarrisGenFinset.mp
          (hmem_of_good hs).1).1⟩, ⟨hs, rfl⟩, h1⟩, fun ⟨_, ⟨hs, hu⟩, h1⟩ ↦ ⟨hs, hu.symm ▸ h1⟩⟩,
      MeasureTheory.measure_iUnion (fun u₁ u₂ hne ↦ (hdisj1 hne).mono
        Set.inter_subset_left Set.inter_subset_left) hmeas2,
      show P A_good = ∑' u : U, P (A_u u) by
        rw [show A_good = ⋃ u : U, A_u u by
          ext s; simp only [Set.mem_iUnion, A_u, Set.mem_inter_iff, Set.mem_ofPred_eq]
          exact ⟨fun hs ↦ ⟨⟨u₀ s, (ProbabilityTheory.mem_ulamHarrisGenFinset.mp
            (hmem_of_good hs).1).1⟩, hs, rfl⟩, fun ⟨_, hs, _⟩ ↦ hs⟩,
          MeasureTheory.measure_iUnion hdisj1 hAu_meas]]
    simp_rw [hterm_eq, ENNReal.tsum_mul_right, mul_comm]
  exact (show ν_crit.real (Set.Ici 1) * P.real A_good = P.real (A_good ∩ {s | 1 ≤ s.1 (u₀ s)}) by
    rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul, hprob_eq]).le.trans
    (measureReal_mono (fun s ⟨hs, h1⟩ ↦
      ⟨⟨u₀ s, (hmem_of_good hs).1, (hmem_of_good hs).2, h1⟩, hs.2⟩) (measure_ne_top P _))

/-- **Critical-thinned subtree window lower bound**: for any bounded supercritical offspring law
`ν_sub`, `τ > 0`, and `C_dist > 0`, taking `T_2 = max 1 ⌈(C_dist log m)^2⌉` and
`L_cap = max 1 ⌈m^{τ/4}⌉`, hitting any `‖v‖₁ ≤ √T_2` with an alive offspring `≥ 1` at `T_2`
inside a total ball `< L_cap` has probability at least `c_hit / (log m)^(d + 2)` eventually. -/
theorem critical_thinned_subtree_window_lower {d : ℕ} (hd : 1 ≤ d) (ν_sub : Measure ℕ)
    [IsProbabilityMeasure ν_sub] {B : ℕ} (hB : ν_sub (Set.Ioi B) = 0)
    (hsup : 1 < offspringMean ν_sub) {τ C_dist : ℝ} (hτ : 0 < τ) (hC : 0 < C_dist) :
    ∃ c_hit > 0, ∀ᶠ m : ℕ in atTop,
      let T_2 := max 1 (Nat.ceil ((C_dist * Real.log (m : ℝ)) ^ 2))
      let L_cap := max 1 (Nat.ceil ((m : ℝ) ^ (τ / 4)))
      ∀ v : Fin d → ℤ, ((∑ j : Fin d, (v j).natAbs : ℕ) : ℝ) ≤ Real.sqrt (T_2 : ℝ) →
        c_hit / (Real.log (m : ℝ)) ^ (d + 2) ≤
          (lazyBranchingMeasure d (criticalThinnedLaw ν_sub)).real
            {s | (∃ u ∈ ProbabilityTheory.ulamHarrisGenFinset s.1 T_2,
                lazyNodePos s u = v ∧ 1 ≤ s.1 u) ∧
              ProbabilityTheory.ulamHarrisBallSize s.1 T_2 < L_cap} := by
  let ν_crit := criticalThinnedLaw ν_sub
  have _ : IsProbabilityMeasure ν_crit := isProbabilityMeasure_criticalThinnedLaw ν_sub hsup.le
  have hν_crit_pos : 0 < ν_crit.real (Set.Ici 1) :=
    criticalThinnedLaw_measureReal_Ici_one_pos ν_sub hB hsup
  obtain ⟨c_lb, hclb_pos, N₀, hlow⟩ := exists_critical_lazyBranchingCount_pos_lower hd ν_sub hB hsup
  let K₁ : ℝ := 2 * C_dist ^ 2; let c₀ : ℝ := c_lb * K₁ ^ (-(d : ℝ) / 2 - 1)
  let c_hit : ℝ := ν_crit.real (Set.Ici 1) * (c₀ / 2)
  have hK1_pos : 0 < K₁ := by positivity
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨c_hit, by positivity, ?_⟩
  have htend_log : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htend_ratio : Tendsto (fun m : ℕ ↦
      (K₁ * (Real.log (m : ℝ)) ^ 2 + 2) * (Real.log (m : ℝ)) ^ (d + 2) / (m : ℝ) ^ (τ / 4))
      atTop (𝓝 0) := by
    have h0 := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 (d + 4) one_ne_zero).comp
      (tendsto_rpow_atTop (by positivity : 0 < τ / 4))).const_mul ((4 / τ) ^ (d + 4))
    rw [mul_zero] at h0
    have hlog_pow : Tendsto (fun x : ℝ ↦ Real.log x ^ (d + 4) / x ^ (τ / 4)) atTop (𝓝 0) := by
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; dsimp only [Function.comp_apply]
      rw [Real.log_rpow hx (τ / 4), mul_pow, mul_div_assoc', ← mul_assoc, one_mul, add_zero,
        ← mul_pow, div_mul_div_cancel₀ hτ.ne', div_self (by norm_num : (4 : ℝ) ≠ 0), one_pow,
        one_mul]
    have h1 := (hlog_pow.comp tendsto_natCast_atTop_atTop).const_mul (K₁ + 2); rw [mul_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [htend_log.eventually_ge_atTop 1] with m hm; dsimp only [Function.comp_apply]
    have hle2 : (Real.log (m : ℝ)) ^ (d + 2) ≤ (Real.log (m : ℝ)) ^ (d + 4) := by
      rw [show d + 4 = (d + 2) + 2 by omega, pow_add (Real.log (m : ℝ)) (d + 2) 2]
      exact le_mul_of_one_le_right (pow_nonneg (by linarith) (d + 2)) (one_le_pow₀ hm)
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by
      rw [add_mul, mul_assoc, ← pow_add, show 2 + (d + 2) = d + 4 by omega]
      linarith : (K₁ * (Real.log (m : ℝ)) ^ 2 + 2) * (Real.log (m : ℝ)) ^ (d + 2) ≤
        (K₁ + 2) * (Real.log (m : ℝ)) ^ (d + 4)) (Real.rpow_nonneg (Nat.cast_nonneg m) _)
  filter_upwards [eventually_ge_atTop 2, htend_log.eventually_ge_atTop (max 1 (1 / C_dist)),
    ((tendsto_pow_atTop (by omega : 2 ≠ 0)).comp (htend_log.const_mul_atTop hC)).eventually_ge_atTop
      (N₀ : ℝ), htend_ratio.eventually (gt_mem_nhds (by positivity : 0 < c₀ / 2))]
    with m _ hlog_ge hT2_N0 hratio_lt; intro T_2 L_cap v hv
  have hlog_pos : 0 < Real.log (m : ℝ) :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hlog_ge)
  have hT2_le : (T_2 : ℝ) ≤ K₁ * (Real.log (m : ℝ)) ^ 2 := by
    have hsq1 : (1 : ℝ) ≤ (C_dist * Real.log (m : ℝ)) ^ 2 :=
      one_le_pow₀ ((div_le_iff₀' hC).mp ((le_max_right (1 : ℝ) (1 / C_dist)).trans hlog_ge))
    have hT2_r : (T_2 : ℝ) ≤ (C_dist * Real.log (m : ℝ)) ^ 2 + 1 := by
      dsimp [T_2]; push_cast; exact max_le (by linarith) (Nat.ceil_lt_add_one (by positivity)).le
    exact hT2_r.trans (by dsimp [K₁]; rw [mul_pow]; linarith)
  have hlow1 : c₀ / (Real.log (m : ℝ)) ^ (d + 2) ≤
      (lazyBranchingMeasure d ν_crit).real {s | 1 ≤ lazyBranchingCount d T_2 v s} := by
    refine le_trans ?_ (hlow T_2 (le_max_of_le_right (Nat.cast_le.mp
      (hT2_N0.trans (Nat.le_ceil _)))) v hv)
    have hrpow_ge : (K₁ * (Real.log (m : ℝ)) ^ 2) ^ (-(d : ℝ) / 2 - 1) ≤
        (T_2 : ℝ) ^ (-(d : ℝ) / 2 - 1) :=
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by dsimp [T_2]; omega)) hT2_le
        (by linarith [show (0 : ℝ) ≤ d by positivity])
    rw [Real.mul_rpow hK1_pos.le (sq_nonneg _), div_eq_mul_inv,
      show (Real.log (m : ℝ)) ^ 2 = (Real.log (m : ℝ)) ^ (2 : ℝ) by norm_cast,
      ← Real.rpow_mul hlog_pos.le,
      show (2 : ℝ) * (-(d : ℝ) * 2⁻¹ - 1) = -((d + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hlog_pos.le, Real.rpow_natCast, ← div_eq_mul_inv] at hrpow_ge
    exact (by dsimp [c₀]; ring_nf : c₀ / (Real.log (m : ℝ)) ^ (d + 2) =
      c_lb * (K₁ ^ (-(d : ℝ) / 2 - 1) / (Real.log (m : ℝ)) ^ (d + 2))).symm ▸
      mul_le_mul_of_nonneg_left hrpow_ge hclb_pos.le
  have hball_le : (lazyBranchingMeasure d ν_crit).real
      {s | (L_cap : ℝ) ≤ (ProbabilityTheory.ulamHarrisBallSize s.1 T_2 : ℝ)} ≤
      (c₀ / 2) / (Real.log (m : ℝ)) ^ (d + 2) :=
    (critical_ulamHarrisBallSize_ge_le d ν_sub hB hsup T_2
      (Nat.cast_pos.mpr (by dsimp [L_cap]; omega))).trans
      ((div_le_div₀ (by positivity) (by linarith) (Real.rpow_pos_of_pos (by positivity) _)
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))) :
        ((T_2 : ℝ) + 1) / (L_cap : ℝ) ≤ (K₁ * (Real.log (m : ℝ)) ^ 2 + 2) / (m : ℝ) ^ (τ / 4)).trans
        ((le_div_iff₀ (pow_pos hlog_pos _)).mpr (by rw [div_mul_eq_mul_div]; exact hratio_lt.le)))
  let A_good : Set (LazyBranchingSample d) :=
    {s | 1 ≤ lazyBranchingCount d T_2 v s ∧ ProbabilityTheory.ulamHarrisBallSize s.1 T_2 < L_cap}
  have hAgood_ge : c₀ / 2 / (Real.log (m : ℝ)) ^ (d + 2) ≤
      (lazyBranchingMeasure d ν_crit).real A_good := by
    have h1 : (lazyBranchingMeasure d ν_crit).real {s | 1 ≤ lazyBranchingCount d T_2 v s} ≤
        (lazyBranchingMeasure d ν_crit).real A_good + (lazyBranchingMeasure d ν_crit).real
          {s | (L_cap : ℝ) ≤ (ProbabilityTheory.ulamHarrisBallSize s.1 T_2 : ℝ)} :=
      (measureReal_mono (fun s hs ↦ by
        by_cases hlt : ProbabilityTheory.ulamHarrisBallSize s.1 T_2 < L_cap
        · exact Or.inl ⟨hs, hlt⟩
        · exact Or.inr (by exact_mod_cast not_lt.mp hlt))
        (measure_ne_top (lazyBranchingMeasure d ν_crit) _)).trans (measureReal_union_le _ _)
    linarith [hlow1, hball_le, h1, show c₀ / (Real.log (m : ℝ)) ^ (d + 2) =
      c₀ / 2 / (Real.log (m : ℝ)) ^ (d + 2) + (c₀ / 2) / (Real.log (m : ℝ)) ^ (d + 2) by ring]
  exact (show c_hit / (Real.log (m : ℝ)) ^ (d + 2) =
      ν_crit.real (Set.Ici 1) * (c₀ / 2 / (Real.log (m : ℝ)) ^ (d + 2)) by
      dsimp [c_hit]; ring).symm ▸
    (mul_le_mul_of_nonneg_left hAgood_ge measureReal_nonneg).trans
      (split_good_subtree_prob ν_crit T_2 L_cap v)

end AdaptedBernoulliAndCriticalWindow

end Papers.arxiv_2108_04112
