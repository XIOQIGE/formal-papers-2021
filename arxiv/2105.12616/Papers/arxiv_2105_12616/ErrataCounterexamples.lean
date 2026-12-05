module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Pasini, "Computations regarding
   certain graphs associated to finite polar spaces", arXiv:2105.12616,
   https://arxiv.org/abs/2105.12616. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12616.SpecialCaseRankComparison
public import Papers.arxiv_2105_12616.JoinAndMaxPerpDegrees

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Genuine-Carrier Counterexamples for Source Discrepancies

Counterexamples on classical finite polar spaces ($W(5, \mathbb{F}_2)$, $Q^+(5, \mathbb{F}_2)$,
$W(7, \mathbb{F}_2)$, $W(9, \mathbb{F}_2)$, $Q^+(11, \mathbb{F}_2)$) for the six errata in
Antonio Pasini, *"Computations regarding certain graphs associated to finite polar spaces"*,
`arXiv:2105.12616v1`, using only standard Lean axioms:

1. **Prop. `\ref{lemma com 4}` (`errata_lemma_com_4_counterexample`)**: $W(9, \mathbb{F}_2)$,
   $(i, j) = (0, 1)$, $|\Delta_0| \le |\Delta_1|$ yet $2n - 3 + \log_s t = 8 > 2 = i + 2j$.
2. **Remark on $\chi_2$ (`errata_remark_chi_two_arithmetic`,
   `errata_remark_chi_two_counterexample`)**: $s^5(s^3 + s + 1) \neq s^5(s^2 + s + 1)$
   ($s \ge 2$), realized on $W(9, \mathbb{F}_2)$.
3. **Sec. 3 claim $\chi_i < \chi_0$ (`errata_sec3_chi_lt_chi_zero_counterexample`)**: on
   $W(7, \mathbb{F}_2)$ ($n = 4$), $\chi_0 = 254 < 426 = \chi_1$.
4. **Unguarded Prop. `\ref{N 1}(1)` (`errata_prop_N1_symplectic_counterexample`,
   `errata_dspN1_unguarded_false`)**: $W(5, \mathbb{F}_2)$ ($s = 2, h = 3, i = 0, j = 1$).
5. **Unguarded Prop. `\ref{N 1}(2)` & `\ref{N 2}(1),(3)`
   (`errata_prop_N1_quadric_and_N2_counterexample`, `errata_dspN2_unguarded_false`)**:
   refutations on $W(5, \mathbb{F}_2)$ and $Q^+(5, \mathbb{F}_2)$ ($h = 2$).
6. **Inequality `\eqref{kappa com 2}` (`errata_kappa_com_2_counterexample`)**: on
   $Q^+(11, \mathbb{F}_2)$ ($n = 6, i = 2, k = 1$), $490 < 3360$.
-/

public section

namespace Papers.arxiv_2105_12616

open PolarSpace PolarSpace.SingularSubspace Configuration

section CardinalityAndDegreeErrata

private lemma symplectic_locallyFinite {n i : ℕ} (hn : 2 ≤ n) :
    Nonempty ((perpOrApproxGraph (SymplecticPolarPoint (ZMod 2) n)
      (SymplecticPolarLine (ZMod 2) n) i).LocallyFinite) := by
  classical
  have := symplecticPolar_isFinitePolarSpace (F := ZMod 2) hn
  have := finite_singularSubspace (P := SymplecticPolarPoint (ZMod 2) n)
    (L := SymplecticPolarLine (ZMod 2) n)
  have : Fintype (RankSubspace (SymplecticPolarPoint (ZMod 2) n)
      (SymplecticPolarLine (ZMod 2) n) i) := Fintype.ofFinite _
  exact ⟨inferInstance⟩

/-- Counterexample to the printed direction of Proposition `\ref{lemma com 4}` on
$W(9, \mathbb{F}_2)$ ($n = 5, s = 2, t = 2, i = 0, j = 1$). -/
theorem errata_lemma_com_4_counterexample :
    IsFinitePolarSpace (SymplecticPolarPoint (ZMod 2) 5) (SymplecticPolarLine (ZMod 2) 5)
        5 2 2 ∧ HasClassicalOrderRatio 2 2 ∧ 3 ≤ 5 ∧ 0 < 1 ∧ 1 < 5 ∧
      Nat.card (RankSubspace (SymplecticPolarPoint (ZMod 2) 5)
        (SymplecticPolarLine (ZMod 2) 5) 0) ≤
        Nat.card (RankSubspace (SymplecticPolarPoint (ZMod 2) 5)
          (SymplecticPolarLine (ZMod 2) 5) 1) ∧
      ¬ (2 * (5 : ℝ) - 3 + Real.logb 2 2 ≤ 0 + 2 * 1) := by
  have hFPS := symplecticPolar_isFinitePolarSpace (F := ZMod 2) (n := 5) (by decide)
  rw [Nat.card_zmod] at hFPS
  refine ⟨hFPS, hasClassicalOrderRatio_self 2, by decide, by decide, by decide, ?_, ?_⟩
  · rw [delta_eq_natCard_rankSubspace (n := 5) (s := 2) (t := 2) (by decide),
      delta_eq_natCard_rankSubspace (n := 5) (s := 2) (t := 2) (by decide), delta_def, delta_def]
    decide
  · rw [Real.logb_self_eq_one (by norm_num)]; linarith

/-- Arithmetic refutation of the printed formula for $\chi_2$ in Section 2.3 for all $s \ge 2$. -/
theorem errata_remark_chi_two_arithmetic {s : ℕ} (hs : 2 ≤ s) :
    chiFormula 5 s s 2 ≠ kappaFormula 5 s s 2 + s ^ 5 * (s ^ 3 + s + 1) := by
  rw [chiFormula_five_two_repaired]
  have hpow : s ^ 2 < s ^ 3 := Nat.pow_lt_pow_right (by omega) (by omega)
  have := Nat.mul_lt_mul_of_pos_left (by omega : s ^ 2 + s + 1 < s ^ 3 + s + 1)
    (pow_pos (by omega : 0 < s) 5)
  omega

/-- Genuine-carrier counterexample to the printed $\chi_2$ formula on $W(9, \mathbb{F}_2)$. -/
theorem errata_remark_chi_two_counterexample :
    IsFinitePolarSpace (SymplecticPolarPoint (ZMod 2) 5) (SymplecticPolarLine (ZMod 2) 5)
        5 2 2 ∧ HasClassicalOrderRatio 2 2 ∧
      Nonempty ((perpOrApproxGraph (SymplecticPolarPoint (ZMod 2) 5)
        (SymplecticPolarLine (ZMod 2) 5) 2).LocallyFinite) ∧
      (∀ [(perpOrApproxGraph (SymplecticPolarPoint (ZMod 2) 5)
          (SymplecticPolarLine (ZMod 2) 5) 2).LocallyFinite],
        (perpOrApproxGraph (SymplecticPolarPoint (ZMod 2) 5)
          (SymplecticPolarLine (ZMod 2) 5) 2).IsRegularOfDegree (chiFormula 5 2 2 2)) ∧
      chiFormula 5 2 2 2 ≠ kappaFormula 5 2 2 2 + 2 ^ 5 * (2 ^ 3 + 2 + 1) := by
  have hFPS := symplecticPolar_isFinitePolarSpace (F := ZMod 2) (n := 5) (by decide)
  rw [Nat.card_zmod] at hFPS
  exact ⟨hFPS, hasClassicalOrderRatio_self 2, symplectic_locallyFinite (by decide),
    fun {_} ↦ perpOrApproxGraph_isRegularOfDegree (by decide),
    errata_remark_chi_two_arithmetic (by decide)⟩

/-- Counterexample to the Section 3 claim $\chi_i < \chi_0$ ($i > 0$) on $W(7, \mathbb{F}_2)$:
$\chi_0 = 254 < 426 = \chi_1$. -/
theorem errata_sec3_chi_lt_chi_zero_counterexample :
    IsFinitePolarSpace (SymplecticPolarPoint (ZMod 2) 4) (SymplecticPolarLine (ZMod 2) 4)
        4 2 2 ∧ HasClassicalOrderRatio 2 2 ∧ 3 ≤ 4 ∧ 0 < 1 ∧ 1 < 4 ∧
      Nonempty ((perpOrApproxGraph (SymplecticPolarPoint (ZMod 2) 4)
        (SymplecticPolarLine (ZMod 2) 4) 0).LocallyFinite) ∧
      Nonempty ((perpOrApproxGraph (SymplecticPolarPoint (ZMod 2) 4)
        (SymplecticPolarLine (ZMod 2) 4) 1).LocallyFinite) ∧
      (∀ [(perpOrApproxGraph (SymplecticPolarPoint (ZMod 2) 4)
          (SymplecticPolarLine (ZMod 2) 4) 0).LocallyFinite],
        (perpOrApproxGraph (SymplecticPolarPoint (ZMod 2) 4)
          (SymplecticPolarLine (ZMod 2) 4) 0).IsRegularOfDegree (chiFormula 4 2 2 0)) ∧
      (∀ [(perpOrApproxGraph (SymplecticPolarPoint (ZMod 2) 4)
          (SymplecticPolarLine (ZMod 2) 4) 1).LocallyFinite],
        (perpOrApproxGraph (SymplecticPolarPoint (ZMod 2) 4)
          (SymplecticPolarLine (ZMod 2) 4) 1).IsRegularOfDegree (chiFormula 4 2 2 1)) ∧
      chiFormula 4 2 2 0 = 254 ∧ chiFormula 4 2 2 1 = 426 ∧
      ¬ (chiFormula 4 2 2 1 < chiFormula 4 2 2 0) := by
  have hFPS := symplecticPolar_isFinitePolarSpace (F := ZMod 2) (n := 4) (by decide)
  rw [Nat.card_zmod] at hFPS
  have hchi0 : chiFormula 4 2 2 0 = 254 := by
    rw [chiFormula_zero_eq_delta_sub_one (by decide) (by decide), delta_def]; decide
  have hchi1 : chiFormula 4 2 2 1 = 426 := by
    rw [chiFormula_def, kappaFormula_def, rkMin_def, lambdaFormula_def]
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, kappaTerm_def,
      kappaFactorF_def, kappaFactorG_def]
    rw [show Finset.Icc 0 1 = {0, 1} by decide, Finset.sum_pair (by decide),
      show Finset.Ico 0 2 = {0, 1} by decide, Finset.prod_pair (by decide),
      show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton]; decide
  refine ⟨hFPS, hasClassicalOrderRatio_self 2, by decide, by decide, by decide,
    symplectic_locallyFinite (by decide), symplectic_locallyFinite (by decide),
    fun {_} ↦ perpOrApproxGraph_isRegularOfDegree (by decide),
    fun {_} ↦ perpOrApproxGraph_isRegularOfDegree (by decide), hchi0, hchi1, by omega⟩

/-- Counterexample to `\eqref{kappa com 2}` on $Q^+(11, \mathbb{F}_2)$ ($n = 6, s = 2, t = 1$):
at $i = 2$ and $k = 1$ (`rk = 2`), $490 < 3360$. -/
theorem errata_kappa_com_2_counterexample :
    IsFinitePolarSpace (HyperbolicQuadricPoint (ZMod 2) 6)
        (HyperbolicQuadricLine (ZMod 2) 6) 6 2 1 ∧ HasClassicalOrderRatio 2 1 ∧
      6 ≤ 2 * 2 + 2 ∧ 2 + 1 < 6 ∧ (2 : ℤ) * 2 - 6 + 3 ≤ 1 ∧ (1 : ℤ) ≤ 2 - 1 ∧
      kappaTerm 6 2 1 2 2 = 490 ∧ kappaTerm 6 2 1 3 2 = 3360 ∧
      kappaTerm 6 2 1 2 2 < kappaTerm 6 2 1 3 2 ∧
      ¬ (kappaTerm 6 2 1 3 2 < kappaTerm 6 2 1 2 2) := by
  have hFPS := hyperbolicQuadric_isFinitePolarSpace (F := ZMod 2) (n := 6) (by decide)
  rw [Nat.card_zmod] at hFPS
  have ht1 : kappaTerm 6 2 1 2 2 = 490 := by
    rw [kappaTerm_def, kappaFactorF_def, kappaFactorG_def]
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub]
    rw [show Finset.Ico 2 3 = {2} by decide, Finset.prod_singleton,
      show qBinom 2 3 1 = 7 by decide, show qBinom 2 3 2 = 7 by decide]; decide
  have ht2 : kappaTerm 6 2 1 3 2 = 3360 := by
    rw [kappaTerm_def, kappaFactorF_def, kappaFactorG_def]
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub]
    rw [show Finset.Ico 0 2 = {0, 1} by decide, Finset.prod_pair (by decide),
      show qBinom 2 4 2 = 35 by decide]; decide
  refine ⟨hFPS, hasClassicalOrderRatio_one 2, by decide, by decide, by decide, by decide,
    ht1, ht2, by omega, by omega⟩

end CardinalityAndDegreeErrata

section WeylTwinGraphErrata

section GenericHelpers

private lemma index_le_finrank_of_strictMono {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {k : ℕ} (f : Fin (k + 1) → Submodule F V)
    (hf : ∀ i : Fin k, f i.castSucc < f i.succ) (i : Fin (k + 1)) :
    i.1 ≤ Module.finrank F (f i) :=
  Fin.induction (Nat.zero_le _) (fun m ih ↦ by
    have := Submodule.finrank_lt_finrank_of_lt (hf m); simp only [Fin.val_succ,
      Fin.val_castSucc] at *; omega) i

private lemma rank_eq_finrank_of_orderIso {P L F V : Type*} [Membership P L] {n : ℕ}
    [IsProjectivePolarSpace P L n] [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {P_iso : Submodule F V → Prop}
    (hdown : ∀ {U W : Submodule F V}, U ≤ W → P_iso W → P_iso U)
    (e : SingularSubspace P L ≃o { U : Submodule F V // P_iso U }) (X : SingularSubspace P L) :
    X.rank = Module.finrank F (e X).1 := by
  classical
  let m : ℕ := Module.finrank F (e X).1
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs_h, hs_l⟩ :=
      SingularSubspace.exists_compositionSeries_Icc (M := X) (A := ⊥) (B := ⊤) bot_le
    have hr := SingularSubspace.length_compositionSeries_eq s
    rw [hs_h, hs_l, SingularSubspace.Sub.val_bot, SingularSubspace.Sub.val_top,
      SingularSubspace.rank_bot, Nat.add_zero] at hr
    have hl := index_le_finrank_of_strictMono (fun i ↦ (e (s i).val).1)
      (fun i ↦ e.strictMono (SingularSubspace.Sub.covBy_iff_val_covBy.mp (s.step i)).lt)
      (Fin.last s.length)
    rwa [show (s (Fin.last s.length)).val = X from by
      change s.last.val = X; rw [hs_l, SingularSubspace.Sub.val_top], Fin.val_last, hr] at hl
  · let b := Module.finBasis F (e X).1; let v : Fin m → V := fun j ↦ (b j).1
    have hv_li : LinearIndependent F v :=
      b.linearIndependent.map' (e X).1.subtype (Submodule.ker_subtype _)
    let U : ∀ k ≤ m, Submodule F V :=
      fun k hk ↦ Submodule.span F (Set.range (v ∘ Fin.castLE hk))
    have hU_le : ∀ {k} (hk : k ≤ m), U k hk ≤ (e X).1 := fun _ ↦
      Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (b _).2)
    have hU_rk : ∀ {k} (hk : k ≤ m), Module.finrank F (U k hk) = k := fun hk ↦ by
      rw [finrank_span_eq_card (hv_li.comp (Fin.castLE hk) (Fin.castLE_injective hk)),
        Fintype.card_fin]
    have hU_lt : ∀ {k} (hk : k < m), U k (Nat.le_of_lt hk) < U (k + 1) hk := fun hk ↦
      lt_of_le_of_ne (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.castSucc, rfl⟩))
        fun heq ↦ by have h1 := hU_rk (Nat.le_of_lt hk); rw [heq] at h1
                     exact absurd (h1.symm.trans (hU_rk hk)) (by simp)
    have hc : ∀ k (hk : k ≤ m), k ≤ (e.symm ⟨U k hk, hdown (hU_le hk) (e X).2⟩).rank :=
      Nat.rec (fun _ ↦ Nat.zero_le _) fun k ih hk ↦ Nat.lt_of_le_of_lt (ih (Nat.le_of_lt hk))
        (SingularSubspace.rank_lt_rank_of_lt (e.symm.strictMono (hU_lt hk)))
    exact (hc m le_rfl).trans (SingularSubspace.rank_mono (e.symm_apply_le.mpr (hU_le le_rfl)))

private lemma orderIso_inf_eq {P L F V : Type*} [Membership P L]
    [Field F] [AddCommGroup V] [Module F V] {P_iso : Submodule F V → Prop}
    (hdown : ∀ {U W : Submodule F V}, U ≤ W → P_iso W → P_iso U)
    (e : SingularSubspace P L ≃o { U : Submodule F V // P_iso U })
    (A B : SingularSubspace P L) : (e (A ⊓ B)).1 = (e A).1 ⊓ (e B).1 := by
  let I : { U : Submodule F V // P_iso U } := ⟨(e A).1 ⊓ (e B).1, hdown inf_le_left (e A).2⟩
  have h1 : I ≤ e (A ⊓ B) := e.symm_apply_le.mp (le_inf
    (e.symm_apply_le.mpr (inf_le_left : (e A).1 ⊓ (e B).1 ≤ (e A).1))
    (e.symm_apply_le.mpr (inf_le_right : (e A).1 ⊓ (e B).1 ≤ (e B).1)))
  exact le_antisymm (le_inf (e.monotone inf_le_left) (e.monotone inf_le_right)) h1

private lemma weylBipartite_zero_one_adj_iff {P L : Type*} [Membership P L]
    [IsProjectivePolarSpace P L 3] (I : RankSubspace P L 0) (J : RankSubspace P L 1) :
    (weylBipartiteGraph P L 0 1 0 3).Adj (Sum.inl I) (Sum.inr J) ↔
      (I.1 ⊓ J.1).rank = 0 ∧ I.1.IsPerp J.1 := by
  rw [weylBipartiteGraph_adj_inl_inr]; constructor
  · rintro ⟨hrk0, hproj⟩; refine ⟨hrk0, ?_⟩
    have hgr := SingularSubspace.rank_supOfIsPerp_add_rank_inf_eq
      (SingularSubspace.isPerp_infSetPerp I.1 J.1)
    rw [← SingularSubspace.projSubspace_def] at hgr
    have hinf := SingularSubspace.rank_mono (inf_le_inf_left I.1
      (SingularSubspace.infSetPerp_le J.1 I.1))
    have hI := I.2; have hJ := J.2
    have heq : J.1.infSetPerp I.1 = J.1 :=
      SingularSubspace.eq_of_le_of_rank_eq (SingularSubspace.infSetPerp_le J.1 I.1) (by omega)
    simpa only [heq] using SingularSubspace.isPerp_infSetPerp I.1 J.1
  · rintro ⟨hrk0, hperp⟩; refine ⟨hrk0, ?_⟩
    have heq : J.1.infSetPerp I.1 = J.1 := SingularSubspace.ext fun z ↦
      ⟨fun hz ↦ (SingularSubspace.mem_infSetPerp_iff.mp hz).1,
       fun hz ↦ SingularSubspace.mem_infSetPerp_iff.mpr ⟨hz, fun x hx ↦ hperp x hx z hz⟩⟩
    have hgr := SingularSubspace.rank_supOfIsPerp_add_rank_inf_eq
      (SingularSubspace.isPerp_infSetPerp I.1 J.1)
    rw [← SingularSubspace.projSubspace_def, heq, hrk0, I.2, J.2] at hgr; omega

private lemma orderIso_le_of_isPerp {P L F V : Type*} [Membership P L] [IsPolarSpace P L]
    [Field F] [AddCommGroup V] [Module F V] {P_iso : Submodule F V → Prop}
    (e : SingularSubspace P L ≃o { U : Submodule F V // P_iso U })
    {A B : SingularSubspace P L} (h : A.IsPerp B) :
    ∃ W : Submodule F V, P_iso W ∧ (e A).1 ≤ W ∧ (e B).1 ≤ W :=
  let C := SingularSubspace.supOfIsPerp h
  ⟨(e C).1, (e C).2, e.monotone (SingularSubspace.le_supOfIsPerp_left h),
    e.monotone (SingularSubspace.le_supOfIsPerp_right h)⟩

private lemma isPerp_of_orderIso_sup {P L F V : Type*} [Membership P L]
    [Field F] [AddCommGroup V] [Module F V] {P_iso : Submodule F V → Prop}
    (e : SingularSubspace P L ≃o { U : Submodule F V // P_iso U })
    {A B : SingularSubspace P L} (hIso : P_iso ((e A).1 ⊔ (e B).1)) : A.IsPerp B :=
  let C : SingularSubspace P L := e.symm ⟨(e A).1 ⊔ (e B).1, hIso⟩
  fun _ hx _ hy ↦ C.collinear
    ((e.le_symm_apply.mpr (le_sup_left : (e A).1 ≤ (e A).1 ⊔ (e B).1)) hx)
    ((e.le_symm_apply.mpr (le_sup_right : (e B).1 ≤ (e A).1 ⊔ (e B).1)) hy)

private lemma span_singleton_of_finrank_one {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {U : Submodule (ZMod 2) V} (hrk : Module.finrank (ZMod 2) U = 1) :
    ∃ v : V, v ≠ 0 ∧ U = Submodule.span (ZMod 2) {v} := by
  obtain ⟨⟨v, hvU⟩, hv0, hspan⟩ := finrank_eq_one_iff'.mp hrk
  refine ⟨v, fun h ↦ hv0 (Subtype.ext h), le_antisymm ?_
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvU))⟩
  intro w hw; obtain ⟨c, hc⟩ := hspan ⟨w, hw⟩
  have hcw : c • v = w := congrArg Subtype.val hc
  rw [← hcw]; exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v)

private lemma zmod2_dichotomy (c : ZMod 2) : c = 0 ∨ c = 1 :=
  match c with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma inf_span_singleton_eq_bot_of_not_mem {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {v : V} {W : Submodule (ZMod 2) V} (hvW : v ∉ W) :
    Submodule.span (ZMod 2) {v} ⊓ W = ⊥ := by
  rw [eq_bot_iff]; intro z ⟨hzv, hzW⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hzv
  rcases zmod2_dichotomy c with rfl | rfl
  · simp
  · rw [one_smul] at hzW; exact absurd hzW hvW

end GenericHelpers

section ConcreteF2Spaces

private abbrev Vec3F2 := (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)

private def bv0 : Vec3F2 := (fun i ↦ if i = 0 then 1 else 0, 0)
private def bv1 : Vec3F2 := (fun i ↦ if i = 1 then 1 else 0, 0)
private def bv2 : Vec3F2 := (fun i ↦ if i = 2 then 1 else 0, 0)
private def bv3 : Vec3F2 := (0, fun i ↦ if i = 0 then 0 else 1)

private def subUX : Submodule (ZMod 2) Vec3F2 := Submodule.span (ZMod 2) {bv0, bv1}
private def subUY : Submodule (ZMod 2) Vec3F2 := Submodule.span (ZMod 2) {bv0, bv2}
private def subUX' : Submodule (ZMod 2) Vec3F2 := Submodule.span (ZMod 2) {bv0, bv3}
private def subUXY : Submodule (ZMod 2) Vec3F2 := Submodule.span (ZMod 2) {bv0, bv1, bv2}

private lemma bv0_ne_zero : bv0 ≠ 0 := fun h ↦ by
  have h0 := congr_fun (congrArg Prod.fst h) 0; simp [bv0] at h0

private lemma finrank_span_bv0_pair {w : Vec3F2} (hw : w ≠ 0) (huw : bv0 ≠ w) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {bv0, w}) = 2 := by
  have hli : LinearIndependent (ZMod 2) ![bv0, w] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hneg_s : ∀ x : ZMod 2, -x = x := fun x ↦ by
      rcases zmod2_dichotomy x with rfl | rfl <;> rfl
    have hneg : -w = w := Prod.ext (funext fun _ ↦ hneg_s _) (funext fun _ ↦ hneg_s _)
    rcases zmod2_dichotomy (c 0) with h0 | h0 <;> rcases zmod2_dichotomy (c 1) with h1 | h1
    · fin_cases i <;> assumption
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, zero_smul,
        one_smul, zero_add] at hc; exact absurd hc hw
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, zero_smul,
        one_smul, add_zero] at hc; exact absurd hc bv0_ne_zero
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1,
        one_smul] at hc; exact absurd ((eq_neg_of_add_eq_zero_left hc).trans hneg) huw
  rw [show ({bv0, w} : Set Vec3F2) = Set.range ![bv0, w] from by ext x; simp; tauto,
    finrank_span_eq_card hli, Fintype.card_fin]

private lemma finrank_subUX : Module.finrank (ZMod 2) subUX = 2 := finrank_span_bv0_pair
  (fun h ↦ by have h1 := congr_fun (congrArg Prod.fst h) 1; simp [bv1] at h1)
  (fun h ↦ by have h0 := congr_fun (congrArg Prod.fst h) 0; simp [bv0, bv1] at h0)

private lemma finrank_subUY : Module.finrank (ZMod 2) subUY = 2 := finrank_span_bv0_pair
  (fun h ↦ by have h2 := congr_fun (congrArg Prod.fst h) 2; simp [bv2] at h2)
  (fun h ↦ by have h0 := congr_fun (congrArg Prod.fst h) 0; simp [bv0, bv2] at h0)

private lemma finrank_subUX' : Module.finrank (ZMod 2) subUX' = 2 := finrank_span_bv0_pair
  (fun h ↦ by have h1 := congr_fun (congrArg Prod.snd h) 1; simp [bv3] at h1)
  (fun h ↦ by have h0 := congr_fun (congrArg Prod.fst h) 0; simp [bv0, bv3] at h0)

private lemma subUX_le_subUXY : subUX ≤ subUXY :=
  Submodule.span_mono (by rintro _ (rfl | rfl) <;> simp)

private lemma subUY_le_subUXY : subUY ≤ subUXY :=
  Submodule.span_mono (by rintro _ (rfl | rfl) <;> simp)

private lemma snd_eq_zero_of_mem_subUXY {v : Vec3F2} (hv : v ∈ subUXY) : v.2 = 0 :=
  (Submodule.span_le.mpr (by rintro _ (rfl | rfl | rfl) <;> simp [bv0, bv1, bv2]) :
    subUXY ≤ LinearMap.ker (LinearMap.snd (ZMod 2) (Fin 3 → ZMod 2) (Fin 3 → ZMod 2))) hv

private lemma subUX_ne_subUY : subUX ≠ subUY := fun heq ↦ by
  have hm : bv1 ∈ subUY := heq ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hm
  have h1 := congr_fun (congrArg Prod.fst hab) 1; simp [bv0, bv1, bv2] at h1

private lemma subUX'_ne_subUX : subUX' ≠ subUX := fun heq ↦ by
  have hm : bv3 ∈ subUX := heq ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have h2 := congr_fun (snd_eq_zero_of_mem_subUXY (subUX_le_subUXY hm)) 1; simp [bv3] at h2

private lemma subUX'_ne_subUY : subUX' ≠ subUY := fun heq ↦ by
  have hm : bv3 ∈ subUY := heq ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have h2 := congr_fun (snd_eq_zero_of_mem_subUXY (subUY_le_subUXY hm)) 1; simp [bv3] at h2

private lemma finrank_subUX_inf_subUY : Module.finrank (ZMod 2) ↥(subUX ⊓ subUY) = 1 := by
  have heq : subUX ⊓ subUY = Submodule.span (ZMod 2) {bv0} := by
    refine le_antisymm ?_ (le_inf
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span (by simp))))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span (by simp)))))
    intro z ⟨hzX, hzY⟩
    obtain ⟨a, b, habX⟩ := Submodule.mem_span_pair.mp hzX
    obtain ⟨c, d, habY⟩ := Submodule.mem_span_pair.mp hzY
    have hz1 : z.1 1 = 0 := by
      have h := congr_fun (congrArg Prod.fst habY) 1; simpa [bv0, bv2] using h.symm
    have hb : b = 0 := by
      have h := congr_fun (congrArg Prod.fst habX) 1
      simp only [Prod.fst_add, Pi.add_apply, bv0, bv1] at h; simpa [hz1] using h
    rw [← habX, hb, zero_smul, add_zero]; exact Submodule.smul_mem _ a (Submodule.subset_span rfl)
  rw [heq]; exact finrank_span_singleton bv0_ne_zero

private lemma symplectic_subUXY_isotropic : Projectivization.IsSymplecticIsotropic subUXY := by
  rw [Projectivization.isSymplecticIsotropic_iff]; intro v₁ hv₁ v₂ hv₂
  rw [Projectivization.symplecticPolarForm_apply, snd_eq_zero_of_mem_subUXY hv₁,
    snd_eq_zero_of_mem_subUXY hv₂, dotProduct_zero, zero_dotProduct, sub_zero]

private lemma symplectic_subUX'_isotropic : Projectivization.IsSymplecticIsotropic subUX' := by
  rw [Projectivization.isSymplecticIsotropic_iff]; intro v₁ hv₁ v₂ hv₂
  obtain ⟨a₁, b₁, rfl⟩ := Submodule.mem_span_pair.mp hv₁
  obtain ⟨a₂, b₂, rfl⟩ := Submodule.mem_span_pair.mp hv₂
  simp [Projectivization.symplecticPolarForm_apply, bv0, bv3, dotProduct, Fin.sum_univ_three]

private lemma quadric_subUXY_sing : ∀ v ∈ subUXY, hyperbolicQuadForm (ZMod 2) 3 v = 0 :=
  fun v hv ↦ by rw [hyperbolicQuadForm_apply, snd_eq_zero_of_mem_subUXY hv, dotProduct_zero]

private lemma quadric_subUX'_sing : ∀ v ∈ subUX', hyperbolicQuadForm (ZMod 2) 3 v = 0 := by
  intro _ hv; obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hv
  simp [hyperbolicQuadForm_apply, bv0, bv3, dotProduct, Fin.sum_univ_three]

private lemma common_neighbor_vec_props {v : Vec3F2} (hv0 : v ≠ 0)
    (hw0 : v.2 0 = 0) (hw1 : v.2 1 = 0) (hw2 : v.2 2 = 0)
    (hX : Submodule.span (ZMod 2) {v} ⊓ subUX = ⊥)
    (hY : Submodule.span (ZMod 2) {v} ⊓ subUY = ⊥) :
    v.2 = 0 ∧ v.1 1 = 1 ∧ v.1 2 = 1 ∧ v ∉ subUX' := by
  have hv2 : v.2 = 0 := by ext i; fin_cases i <;> assumption
  have hnot : ∀ W : Submodule (ZMod 2) Vec3F2, Submodule.span (ZMod 2) {v} ⊓ W = ⊥ → v ∉ W :=
    fun W hW hm ↦ hv0 (by
      have h : v ∈ Submodule.span (ZMod 2) {v} ⊓ W := ⟨Submodule.mem_span_singleton_self v, hm⟩
      rwa [hW, Submodule.mem_bot] at h)
  have hu2 : v.1 2 ≠ 0 := fun h2 ↦ hnot subUX hX (by
    rw [show v = v.1 0 • bv0 + v.1 1 • bv1 from Prod.ext (funext fun i ↦ by
      fin_cases i <;> simp [bv0, bv1, h2]) (by simpa [bv0, bv1] using hv2)]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  have hu1 : v.1 1 ≠ 0 := fun h1 ↦ hnot subUY hY (by
    rw [show v = v.1 0 • bv0 + v.1 2 • bv2 from Prod.ext (funext fun i ↦ by
      fin_cases i <;> simp [bv0, bv2, h1]) (by simpa [bv0, bv2] using hv2)]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  have hu1_eq : v.1 1 = 1 := (zmod2_dichotomy _).resolve_left hu1
  have hu2_eq : v.1 2 = 1 := (zmod2_dichotomy _).resolve_left hu2
  refine ⟨hv2, hu1_eq, hu2_eq, fun hvX' ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hvX'
  have h1 := congr_fun (congrArg Prod.fst hab) 1
  change a * 0 + b * 0 = v.1 1 at h1
  rw [mul_zero, mul_zero, add_zero, hu1_eq] at h1; exact absurd h1 (by decide)

private lemma lin_vec_eval {v : Vec3F2} (hv2 : v.2 = 0) (hu1 : v.1 1 = 1) (hu2 : v.1 2 = 1)
    (c a b : ZMod 2) : let w := c • v + (a • bv0 + b • bv3)
    w.1 1 = c ∧ w.1 2 = c ∧ w.2 0 = 0 ∧ w.2 1 = b ∧ w.2 2 = b := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [bv0, bv3, hv2, hu1, hu2]

private lemma not_twinRight_of_orderIso {P L : Type*} [Membership P L]
    [IsProjectivePolarSpace P L 3] {P_iso : Submodule (ZMod 2) Vec3F2 → Prop}
    (hdown : ∀ {U W : Submodule (ZMod 2) Vec3F2}, U ≤ W → P_iso W → P_iso U)
    (e : SingularSubspace P L ≃o { U : Submodule (ZMod 2) Vec3F2 // P_iso U })
    {X Y X' : RankSubspace P L 1} (hXX' : X' ≠ X) (hYX' : X' ≠ Y)
    (heX : (e X.1).1 = subUX) (heY : (e Y.1).1 = subUY) (heX' : (e X'.1).1 = subUX')
    (hw_of_perp : ∀ (v : Vec3F2) (WX WY : Submodule (ZMod 2) Vec3F2),
      P_iso WX → P_iso WY → v ∈ WX → bv0 ∈ WX → bv1 ∈ WX → v ∈ WY → bv2 ∈ WY →
      v.2 0 = 0 ∧ v.2 1 = 0 ∧ v.2 2 = 0)
    (hsup_iso : ∀ v : Vec3F2, v.2 = 0 → v.1 1 = 1 → v.1 2 = 1 →
      P_iso (Submodule.span (ZMod 2) {v} ⊔ subUX')) :
    ¬ (weylTwinRightGraph P L 0 1 0 3).Adj X Y := by
  rw [weylTwinRightGraph_adj_iff]; rintro ⟨-, heq⟩
  have hmem : Sum.inr X' ∈ weylDoubleCommonNeighbors P L 0 1 0 3 (Sum.inr X) (Sum.inr Y) := by
    rw [mem_weylDoubleCommonNeighbors_iff]; rintro (P₀ | Z) hXz hYz
    · rw [weylBipartiteGraph_adj_inr_inl, ← weylBipartiteGraph_adj_inl_inr] at hXz hYz
      rw [weylBipartite_zero_one_adj_iff] at hXz hYz ⊢
      obtain ⟨v, hv0, hv_span⟩ := span_singleton_of_finrank_one
        (by rw [← rank_eq_finrank_of_orderIso hdown e P₀.1, P₀.2])
      have hinf_eq : ∀ {W : RankSubspace P L 1} {U : Submodule (ZMod 2) Vec3F2}, (e W.1).1 = U →
          (P₀.1 ⊓ W.1).rank = 0 → Submodule.span (ZMod 2) {v} ⊓ U = ⊥ := fun hWU hrk0 ↦ by
        rw [← hv_span, ← hWU, ← orderIso_inf_eq hdown e]
        exact Submodule.finrank_eq_zero.mp (by rw [← rank_eq_finrank_of_orderIso hdown e, hrk0])
      obtain ⟨WX, hWX, hPWX, hXWX⟩ := orderIso_le_of_isPerp e hXz.2
      obtain ⟨WY, hWY, hPWY, hYWY⟩ := orderIso_le_of_isPerp e hYz.2
      obtain ⟨hw0, hw1, hw2⟩ := hw_of_perp v WX WY hWX hWY
        (hPWX (hv_span ▸ Submodule.mem_span_singleton_self v))
        (hXWX (heX ▸ Submodule.subset_span (Set.mem_insert _ _)))
        (hXWX (heX ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
        (hPWY (hv_span ▸ Submodule.mem_span_singleton_self v))
        (hYWY (heY ▸ Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      obtain ⟨hv2, hu1, hu2, hv_nX'⟩ := common_neighbor_vec_props hv0 hw0 hw1 hw2
        (hinf_eq heX hXz.1) (hinf_eq heY hYz.1)
      refine ⟨?_, isPerp_of_orderIso_sup e (by rw [hv_span, heX']; exact hsup_iso v hv2 hu1 hu2)⟩
      rw [rank_eq_finrank_of_orderIso hdown e, orderIso_inf_eq hdown e, hv_span, heX',
        inf_span_singleton_eq_bot_of_not_mem hv_nX', finrank_bot]
    · simp at hXz
  rw [heq] at hmem; rcases hmem with h | h
  · exact hXX' (Sum.inr.inj h)
  · exact hYX' (Sum.inr.inj h)

end ConcreteF2Spaces

section WitnessDefinitions

scoped instance instIsPolarSpaceSymplecticZMod2_3 :
    IsPolarSpace (SymplecticPolarPoint (ZMod 2) 3) (SymplecticPolarLine (ZMod 2) 3) :=
  symplecticPolar_isPolarSpace (F := ZMod 2) (n := 3) (by decide)

scoped instance instIsPolarSpaceQuadricZMod2_3 :
    IsPolarSpace (HyperbolicQuadricPoint (ZMod 2) 3) (HyperbolicQuadricLine (ZMod 2) 3) :=
  hyperbolicQuadric_isPolarSpace (F := ZMod 2) (n := 3) (by decide)

private lemma symplectic_down : ∀ {U W : Submodule (ZMod 2) Vec3F2}, U ≤ W →
    Projectivization.IsSymplecticIsotropic W → Projectivization.IsSymplecticIsotropic U :=
  fun hUW hW v₁ hv₁ v₂ hv₂ ↦ hW v₁ (hUW hv₁) v₂ (hUW hv₂)

private lemma quadric_down : ∀ {U W : Submodule (ZMod 2) Vec3F2}, U ≤ W →
    (∀ v ∈ W, hyperbolicQuadForm (ZMod 2) 3 v = 0) →
    (∀ v ∈ U, hyperbolicQuadForm (ZMod 2) 3 v = 0) := fun hUW hW v hv ↦ hW v (hUW hv)

private noncomputable def mkSympWitness (U : Submodule (ZMod 2) Vec3F2)
    (hiso : Projectivization.IsSymplecticIsotropic U) (hrk : Module.finrank (ZMod 2) U = 2) :
    RankSubspace (SymplecticPolarPoint (ZMod 2) 3) (SymplecticPolarLine (ZMod 2) 3) 1 :=
  have := symplecticPolar_isProjectivePolarSpace (F := ZMod 2) (n := 3) (by decide)
  let e := symplecticSubspaceOrderIso (F := ZMod 2) (n := 3) (by decide)
  ⟨e.symm ⟨U, hiso⟩, by rw [rank_eq_finrank_of_orderIso symplectic_down e,
    congrArg Subtype.val (e.apply_symm_apply _), hrk]⟩

private noncomputable def mkQuadWitness (U : Submodule (ZMod 2) Vec3F2)
    (hsing : ∀ v ∈ U, hyperbolicQuadForm (ZMod 2) 3 v = 0) (hrk : Module.finrank (ZMod 2) U = 2) :
    RankSubspace (HyperbolicQuadricPoint (ZMod 2) 3) (HyperbolicQuadricLine (ZMod 2) 3) 1 :=
  have := hyperbolicQuadric_isProjectivePolarSpace (F := ZMod 2) (n := 3) (by decide)
  let e := hyperbolicSubspaceOrderIso (F := ZMod 2) (n := 3) (by decide)
  ⟨e.symm ⟨U, hsing⟩, by rw [rank_eq_finrank_of_orderIso quadric_down e,
    congrArg Subtype.val (e.apply_symm_apply _), hrk]⟩

/-- Witness line $X = \langle (e_0, 0), (e_1, 0) \rangle$ in $W(5, \mathbb{F}_2)$. -/
noncomputable def symplecticWitnessX :
    RankSubspace (SymplecticPolarPoint (ZMod 2) 3) (SymplecticPolarLine (ZMod 2) 3) 1 :=
  mkSympWitness subUX
    (fun _ h₁ _ h₂ ↦ symplectic_subUXY_isotropic _ (subUX_le_subUXY h₁) _ (subUX_le_subUXY h₂))
    finrank_subUX

/-- Witness line $Y = \langle (e_0, 0), (e_2, 0) \rangle$ in $W(5, \mathbb{F}_2)$. -/
noncomputable def symplecticWitnessY :
    RankSubspace (SymplecticPolarPoint (ZMod 2) 3) (SymplecticPolarLine (ZMod 2) 3) 1 :=
  mkSympWitness subUY
    (fun _ h₁ _ h₂ ↦ symplectic_subUXY_isotropic _ (subUY_le_subUXY h₁) _ (subUY_le_subUXY h₂))
    finrank_subUY

/-- Third line $X' = \langle (e_0, 0), (0, e_1 + e_2) \rangle \in \mathrm{N}(\mathrm{N}(X, Y))$
in $W(5, \mathbb{F}_2)$. -/
noncomputable def symplecticWitnessX' :
    RankSubspace (SymplecticPolarPoint (ZMod 2) 3) (SymplecticPolarLine (ZMod 2) 3) 1 :=
  mkSympWitness subUX' symplectic_subUX'_isotropic finrank_subUX'

/-- Witness line $X = \langle (e_0, 0), (e_1, 0) \rangle$ in $Q^+(5, \mathbb{F}_2)$. -/
noncomputable def quadricWitnessX :
    RankSubspace (HyperbolicQuadricPoint (ZMod 2) 3) (HyperbolicQuadricLine (ZMod 2) 3) 1 :=
  mkQuadWitness subUX (fun _ hv ↦ quadric_subUXY_sing _ (subUX_le_subUXY hv)) finrank_subUX

/-- Witness line $Y = \langle (e_0, 0), (e_2, 0) \rangle$ in $Q^+(5, \mathbb{F}_2)$. -/
noncomputable def quadricWitnessY :
    RankSubspace (HyperbolicQuadricPoint (ZMod 2) 3) (HyperbolicQuadricLine (ZMod 2) 3) 1 :=
  mkQuadWitness subUY (fun _ hv ↦ quadric_subUXY_sing _ (subUY_le_subUXY hv)) finrank_subUY

/-- Third line $X' = \langle (e_0, 0), (0, e_1 + e_2) \rangle \in \mathrm{N}(\mathrm{N}(X, Y))$
in $Q^+(5, \mathbb{F}_2)$. -/
noncomputable def quadricWitnessX' :
    RankSubspace (HyperbolicQuadricPoint (ZMod 2) 3) (HyperbolicQuadricLine (ZMod 2) 3) 1 :=
  mkQuadWitness subUX' quadric_subUX'_sing finrank_subUX'

private lemma symplecticWitness_vals :
    let e := symplecticSubspaceOrderIso (F := ZMod 2) (n := 3) (by decide)
    (e symplecticWitnessX.1).1 = subUX ∧ (e symplecticWitnessY.1).1 = subUY ∧
      (e symplecticWitnessX'.1).1 = subUX' := by
  intro e; refine ⟨?_, ?_, ?_⟩ <;> exact congrArg Subtype.val (e.apply_symm_apply _)

private lemma quadricWitness_vals :
    let e := hyperbolicSubspaceOrderIso (F := ZMod 2) (n := 3) (by decide)
    (e quadricWitnessX.1).1 = subUX ∧ (e quadricWitnessY.1).1 = subUY ∧
      (e quadricWitnessX'.1).1 = subUX' := by
  intro e; refine ⟨?_, ?_, ?_⟩ <;> exact congrArg Subtype.val (e.apply_symm_apply _)

end WitnessDefinitions

section PropN1AndN2Counterexamples

private lemma witness_ne_of_sub_ne {P L F V : Type*} [Membership P L] [Field F] [AddCommGroup V]
    [Module F V] {P_iso : Submodule F V → Prop}
    (e : SingularSubspace P L ≃o { U : Submodule F V // P_iso U }) {i : ℕ}
    {A B : RankSubspace P L i} {UA UB : Submodule F V}
    (hA : (e A.1).1 = UA) (hB : (e B.1).1 = UB) (hne : UA ≠ UB) : A ≠ B := fun h ↦
  hne (hA.symm.trans ((congrArg (fun Z : RankSubspace P L i ↦ (e Z.1).1) h).trans hB))

private lemma symplectic_not_twinRight :
    ¬ (weylTwinRightGraph (SymplecticPolarPoint (ZMod 2) 3)
        (SymplecticPolarLine (ZMod 2) 3) 0 1 0 3).Adj
        symplecticWitnessX symplecticWitnessY := by
  have := symplecticPolar_isProjectivePolarSpace (F := ZMod 2) (n := 3) (by decide)
  let e := symplecticSubspaceOrderIso (F := ZMod 2) (n := 3) (by decide)
  refine not_twinRight_of_orderIso symplectic_down e
    (witness_ne_of_sub_ne e symplecticWitness_vals.2.2 symplecticWitness_vals.1 subUX'_ne_subUX)
    (witness_ne_of_sub_ne e symplecticWitness_vals.2.2 symplecticWitness_vals.2.1 subUX'_ne_subUY)
    symplecticWitness_vals.1 symplecticWitness_vals.2.1 symplecticWitness_vals.2.2 ?_ ?_
  · intro v WX WY hWX hWY hvX h0 h1 hvY h2
    have hm0 := hWX v hvX bv0 h0; have hm1 := hWX v hvX bv1 h1; have hm2 := hWY v hvY bv2 h2
    simp only [Projectivization.symplecticPolarForm_apply, bv0, bv1, bv2, dotProduct,
      Fin.sum_univ_three] at hm0 hm1 hm2
    exact ⟨by simpa using hm0, by simpa using hm1, by simpa using hm2⟩
  · intro v hv2 hu1 hu2; rw [Projectivization.isSymplecticIsotropic_iff]; intro x₁ hx₁ x₂ hx₂
    obtain ⟨_, hy₁, _, hz₁, rfl⟩ := Submodule.mem_sup.mp hx₁
    obtain ⟨_, hy₂, _, hz₂, rfl⟩ := Submodule.mem_sup.mp hx₂
    obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
    obtain ⟨a₁, b₁, rfl⟩ := Submodule.mem_span_pair.mp hz₁
    obtain ⟨a₂, b₂, rfl⟩ := Submodule.mem_span_pair.mp hz₂
    have he₁ := lin_vec_eval hv2 hu1 hu2 c₁ a₁ b₁
    have he₂ := lin_vec_eval hv2 hu1 hu2 c₂ a₂ b₂
    rw [Projectivization.symplecticPolarForm_apply, dotProduct, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_three, he₁.1, he₁.2.1, he₁.2.2.1, he₁.2.2.2.1, he₁.2.2.2.2, he₂.1, he₂.2.1,
      he₂.2.2.1, he₂.2.2.2.1, he₂.2.2.2.2]
    calc _ = (c₁ * b₂ - b₁ * c₂) * (1 + 1) := by ring
      _ = 0 := by rw [show (1 + 1 : ZMod 2) = 0 from rfl, mul_zero]

private lemma quadric_not_twinRight :
    ¬ (weylTwinRightGraph (HyperbolicQuadricPoint (ZMod 2) 3)
        (HyperbolicQuadricLine (ZMod 2) 3) 0 1 0 3).Adj
        quadricWitnessX quadricWitnessY := by
  have := hyperbolicQuadric_isProjectivePolarSpace (F := ZMod 2) (n := 3) (by decide)
  let e := hyperbolicSubspaceOrderIso (F := ZMod 2) (n := 3) (by decide)
  refine not_twinRight_of_orderIso quadric_down e
    (witness_ne_of_sub_ne e quadricWitness_vals.2.2 quadricWitness_vals.1 subUX'_ne_subUX)
    (witness_ne_of_sub_ne e quadricWitness_vals.2.2 quadricWitness_vals.2.1 subUX'_ne_subUY)
    quadricWitness_vals.1 quadricWitness_vals.2.1 quadricWitness_vals.2.2 ?_ ?_
  · intro v WX WY hWX hWY hvX h0 h1 hvY h2
    have hpol : ∀ {W : Submodule (ZMod 2) Vec3F2},
        (∀ u ∈ W, hyperbolicQuadForm (ZMod 2) 3 u = 0) → ∀ {a b : Vec3F2}, a ∈ W → b ∈ W →
          QuadraticMap.polar (hyperbolicQuadForm (ZMod 2) 3) a b = 0 := fun hW a b ha hb ↦ by
      rw [QuadraticMap.polar, hW _ (Submodule.add_mem _ ha hb), hW a ha, hW b hb]; simp
    have hm0 := hpol hWX hvX h0; have hm1 := hpol hWX hvX h1; have hm2 := hpol hWY hvY h2
    simp only [polar_hyperbolicQuadForm, bv0, bv1, bv2, dotProduct, Fin.sum_univ_three]
      at hm0 hm1 hm2
    exact ⟨by simpa using hm0, by simpa using hm1, by simpa using hm2⟩
  · intro v hv2 hu1 hu2 x hx
    obtain ⟨_, hy, _, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hz
    have he := lin_vec_eval hv2 hu1 hu2 c a b
    rw [hyperbolicQuadForm_apply, dotProduct, Fin.sum_univ_three,
      he.1, he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2]
    calc _ = (c * b) * (1 + 1) := by ring
      _ = 0 := by rw [show (1 + 1 : ZMod 2) = 0 from rfl, mul_zero]

/-- Counterexample to unguarded Prop. `\ref{N 1}(1)` on $W(5, \mathbb{F}_2)$ ($h = 3 > 2$,
$i = 0, j = 1 = n - 2$): `symplecticWitnessX`, `symplecticWitnessY` are adjacent in `perpGraph`
but not in `weylTwinRightGraph`. -/
theorem errata_prop_N1_symplectic_counterexample :
    IsFinitePolarSpace (SymplecticPolarPoint (ZMod 2) 3) (SymplecticPolarLine (ZMod 2) 3)
        3 2 2 ∧
      HasHyperbolicOrder (SymplecticPolarPoint (ZMod 2) 3) (SymplecticPolarLine (ZMod 2) 3) 3 ∧
      (perpGraph (SymplecticPolarPoint (ZMod 2) 3) (SymplecticPolarLine (ZMod 2) 3) 1).Adj
        symplecticWitnessX symplecticWitnessY ∧
      ¬ (weylTwinRightGraph (SymplecticPolarPoint (ZMod 2) 3)
          (SymplecticPolarLine (ZMod 2) 3) 0 1 0 3).Adj
          symplecticWitnessX symplecticWitnessY := by
  have hFPS := symplecticPolar_isFinitePolarSpace (F := ZMod 2) (n := 3) (by decide)
  have hH := symplecticPolar_hasHyperbolicOrder (F := ZMod 2) (n := 3) (by decide)
  rw [Nat.card_zmod] at hFPS hH
  refine ⟨hFPS, hH, ?_, symplectic_not_twinRight⟩
  let e := symplecticSubspaceOrderIso (F := ZMod 2) (n := 3) (by decide)
  rw [perpGraph_adj_iff]
  refine ⟨witness_ne_of_sub_ne e symplecticWitness_vals.1 symplecticWitness_vals.2.1
    subUX_ne_subUY, isPerp_of_orderIso_sup e ?_⟩
  rw [symplecticWitness_vals.1, symplecticWitness_vals.2.1]
  exact symplectic_down (sup_le subUX_le_subUXY subUY_le_subUXY) symplectic_subUXY_isotropic

/-- The unguarded statement of `DspN1Hypothesis` (without `3 ≤ s ∨ ¬(i = 0 ∧ j = n - 2)`) is
`False`, refuted by `W(5, \mathbb{F}_2)`. -/
theorem errata_dspN1_unguarded_false :
    ¬ (∀ {P : Type} {L : Type} [Membership P L] {n s t h i j rk : ℕ}
      [IsFinitePolarSpace P L n s t], HasHyperbolicOrder P L h →
      3 ≤ n → i < j → j + 1 < n → i + j + 2 = n + rk → rk ≤ i + 1 →
      ((2 < h → weylTwinLeftGraph P L i j rk n = perpGraph P L i ∧
          weylTwinRightGraph P L i j rk n = perpGraph P L j) ∧
       (h = 2 → weylTwinLeftGraph P L i j rk n = perpOrApproxGraph P L i ∧
          weylTwinRightGraph P L i j rk n = perpOrApproxGraph P L j))) := by
  intro hN1; obtain ⟨hFPS, hH, hperp, hntw⟩ := errata_prop_N1_symplectic_counterexample
  have hinst := @hN1 (SymplecticPolarPoint (ZMod 2) 3) (SymplecticPolarLine (ZMod 2) 3) _
    3 2 2 3 0 1 0 hFPS hH (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨-, hR⟩ := hinst.1 (by decide); rw [hR] at hntw; exact hntw hperp

/-- Counterexamples to unguarded Prop. `\ref{N 1}(2)` and Prop. `\ref{N 2}(1),(3)` on
$W(5, \mathbb{F}_2)$ ($\perp_{\mathrm{max}}$) and $Q^+(5, \mathbb{F}_2)$ ($h = 2$,
$\perp \cup \approx$ and $\approx$). -/
theorem errata_prop_N1_quadric_and_N2_counterexample :
    ((perpMaxGraph (SymplecticPolarPoint (ZMod 2) 3) (SymplecticPolarLine (ZMod 2) 3) 1).Adj
        symplecticWitnessX symplecticWitnessY ∧
      ¬ (weylTwinRightGraph (SymplecticPolarPoint (ZMod 2) 3)
          (SymplecticPolarLine (ZMod 2) 3) 0 1 0 3).Adj
          symplecticWitnessX symplecticWitnessY) ∧
    (IsFinitePolarSpace (HyperbolicQuadricPoint (ZMod 2) 3)
        (HyperbolicQuadricLine (ZMod 2) 3) 3 2 1 ∧
      HasHyperbolicOrder (HyperbolicQuadricPoint (ZMod 2) 3)
        (HyperbolicQuadricLine (ZMod 2) 3) 2 ∧
      (perpOrApproxGraph (HyperbolicQuadricPoint (ZMod 2) 3)
          (HyperbolicQuadricLine (ZMod 2) 3) 1).Adj quadricWitnessX quadricWitnessY ∧
      (approxGraph (HyperbolicQuadricPoint (ZMod 2) 3)
          (HyperbolicQuadricLine (ZMod 2) 3) 1).Adj quadricWitnessX quadricWitnessY ∧
      ¬ (weylTwinRightGraph (HyperbolicQuadricPoint (ZMod 2) 3)
          (HyperbolicQuadricLine (ZMod 2) 3) 0 1 0 3).Adj quadricWitnessX quadricWitnessY) := by
  have := symplecticPolar_isProjectivePolarSpace (F := ZMod 2) (n := 3) (by decide)
  have := hyperbolicQuadric_isProjectivePolarSpace (F := ZMod 2) (n := 3) (by decide)
  obtain ⟨-, -, hperpW, hntwW⟩ := errata_prop_N1_symplectic_counterexample
  have hpmax : (perpMaxGraph _ _ 1).Adj symplecticWitnessX symplecticWitnessY := by
    rwa [perpMaxGraph_eq_perpGraph_of_eq (P := SymplecticPolarPoint (ZMod 2) 3)
      (L := SymplecticPolarLine (ZMod 2) 3) (n := 3) (i := 1) rfl]
  have hFPSQ := hyperbolicQuadric_isFinitePolarSpace (F := ZMod 2) (n := 3) (by decide)
  rw [Nat.card_zmod] at hFPSQ
  have happrox : (approxGraph _ _ 1).Adj quadricWitnessX quadricWitnessY := by
    let e := hyperbolicSubspaceOrderIso (F := ZMod 2) (n := 3) (by decide)
    rw [approxGraph_adj_iff]
    refine ⟨witness_ne_of_sub_ne e quadricWitness_vals.1 quadricWitness_vals.2.1
      subUX_ne_subUY, ?_⟩
    rw [rank_eq_finrank_of_orderIso quadric_down e, orderIso_inf_eq quadric_down e,
      quadricWitness_vals.1, quadricWitness_vals.2.1, finrank_subUX_inf_subUY]
  exact ⟨⟨hpmax, hntwW⟩, ⟨hFPSQ, hyperbolicQuadric_hasHyperbolicOrder (F := ZMod 2) (n := 3)
    (by decide), perpOrApproxGraph_adj_iff.mpr (Or.inr happrox), happrox, quadric_not_twinRight⟩⟩

/-- The unguarded statement of `DspN2Hypothesis` (without `3 ≤ s ∨ ¬(i = 0 ∧ j = n - 2)`) is
`False`, refuted by `W(5, \mathbb{F}_2)` (and likewise by $Q^+(5, \mathbb{F}_2)$). -/
theorem errata_dspN2_unguarded_false :
    ¬ (∀ {P : Type} {L : Type} [Membership P L] {n s t h i j rk : ℕ}
      [IsFinitePolarSpace P L n s t], HasHyperbolicOrder P L h →
      3 ≤ n → i < j → j + 1 < n → i + j + 2 = n + rk → rk ≤ i + 1 →
      ((n ≤ 2 * i + 2 → (i + 2 = n → 2 < h) → ∀ X Y : RankSubspace P L i,
          (perpMaxGraph P L i).Adj X Y ↔ (weylTwinLeftGraph P L i j rk n).Adj X Y ∧
            (weylTwinRightGraph P L i j rk n).IsClique
              (weylLeftCommonNeighbors P L i j rk n X Y) ∧
            (weylLeftCommonNeighbors P L i j rk n X Y).Nontrivial) ∧
       (n ≤ 2 * j + 2 → (j + 2 = n → 2 < h) → ∀ X Y : RankSubspace P L j,
          (perpMaxGraph P L j).Adj X Y ↔ (weylTwinRightGraph P L i j rk n).Adj X Y ∧
            (weylTwinLeftGraph P L i j rk n).IsClique
              (weylRightCommonNeighbors P L i j rk n X Y) ∧
            (weylRightCommonNeighbors P L i j rk n X Y).Nontrivial) ∧
       (2 * i + 2 < n → ∀ X Y : RankSubspace P L i, (weylTwinLeftGraph P L i j rk n).Adj X Y →
          ¬ (weylTwinRightGraph P L i j rk n).IsClique
            (weylLeftCommonNeighbors P L i j rk n X Y)) ∧
       (j + 2 = n → i = 0 → h = 2 → ∀ X Y : RankSubspace P L j,
          (approxGraph P L j).Adj X Y ↔ (weylTwinRightGraph P L i j rk n).Adj X Y ∧
            (weylTwinLeftGraph P L i j rk n).IsClique
              (weylRightCommonNeighbors P L i j rk n X Y) ∧
            (weylRightCommonNeighbors P L i j rk n X Y).Nontrivial) ∧
       (j + 2 = n → 0 < i → h = 2 → ∀ X Y : RankSubspace P L j,
          (weylTwinRightGraph P L i j rk n).Adj X Y → ¬ (perpGraph P L j).Adj X Y →
          ¬ (weylTwinLeftGraph P L i j rk n).IsClique
            (weylRightCommonNeighbors P L i j rk n X Y)))) := by
  intro hN2; obtain ⟨hFPS, hH, -, -⟩ := errata_prop_N1_symplectic_counterexample
  obtain ⟨⟨hpmax, hntw⟩, -⟩ := errata_prop_N1_quadric_and_N2_counterexample
  have hinst := @hN2 (SymplecticPolarPoint (ZMod 2) 3) (SymplecticPolarLine (ZMod 2) 3) _
    3 2 2 3 0 1 0 hFPS hH (by decide) (by decide) (by decide) (by decide) (by decide)
  exact hntw ((hinst.2.1 (by decide) (fun _ ↦ by decide)
    symplecticWitnessX symplecticWitnessY).mp hpmax).1

end PropN1AndN2Counterexamples

end WeylTwinGraphErrata

end Papers.arxiv_2105_12616
