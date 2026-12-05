module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neta Dafni, Yuval Filmus, Noam Lifshitz,
   Nathan Lindzey, and Marc Vinyals, "Complexity Measures on the Symmetric Group and Beyond",
   lipics-itcs-2021-87, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2021.87. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2021_87.PerfectMatchingBase

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification of Boolean Degree-1 Functions on Perfect Matchings (Theorem 4)

This file completes the proof of **Theorem 4** (`theorem_4_perfect_matching_degree_one_iff`):
a Boolean function `f : TauCeti.PerfectMatching (Fin (2 * n)) → Bool` has degree at most `1`
if and only if it is constant, a dictator (depends only on the partner of a fixed vertex),
or a triangle indicator (or its negation), together with concrete non-vacuity witnesses for
all three classes.
-/

public section

namespace Papers.lipics_itcs_2021_87

open Finset

/-! ## Finite base case `n = 3` (`|M_6| = 15`) -/

private def mk6 (a0 a1 a2 a3 a4 a5 : Fin 6) : Fin 6 → Fin 6
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5

private def m15 : List (Fin 6 → Fin 6) :=
  [ mk6 1 0 3 2 5 4, mk6 1 0 4 5 2 3, mk6 1 0 5 4 3 2,
    mk6 2 3 0 1 5 4, mk6 2 4 0 5 1 3, mk6 2 5 0 4 3 1,
    mk6 3 2 1 0 5 4, mk6 3 4 5 0 1 2, mk6 3 5 4 0 2 1,
    mk6 4 2 1 5 0 3, mk6 4 3 5 1 0 2, mk6 4 5 3 2 0 1,
    mk6 5 2 1 4 3 0, mk6 5 3 4 1 2 0, mk6 5 4 3 2 1 0 ]

private def eval15 (d0 b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 : Bool) (g : Fin 6 → Fin 6) : Bool :=
  if g 0 = 1 then (if g 2 = 3 then false else if g 2 = 4 then b2 else c2)
  else if g 0 = 2 then (if g 1 = 3 then true else if g 1 = 4 then b1 else c1)
  else if g 0 = 3 then (if g 1 = 2 then d0 else if g 1 = 4 then b5 else c5)
  else if g 0 = 4 then (if g 1 = 2 then b6 else if g 1 = 3 then b4 else b3)
  else (if g 1 = 2 then c6 else if g 1 = 3 then c4 else c3)

private def b2z (b : Bool) : ℤ := if b then 1 else 0

private def valid13 (d0 b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 : Bool) : Bool :=
  decide ((b2z b1 - 1) + b2z b4 = b2z b5 + (b2z b6 - b2z d0)) &&
  decide ((b2z c1 - 1) + b2z c4 = b2z c5 + (b2z c6 - b2z d0)) &&
  decide (b2z b3 + b2z c2 = b2z b4 + (b2z c1 - 1)) &&
  decide (b2z c3 + b2z b2 = b2z c4 + (b2z b1 - 1)) &&
  decide (b2z b3 + b2z b2 = (b2z b6 - b2z d0) + b2z c5) &&
  decide (b2z c3 + b2z c2 = (b2z c6 - b2z d0) + b2z b5)

private def isClass15 (f : (Fin 6 → Fin 6) → Bool) : Bool :=
  (List.finRange 6).any (fun v ↦
    m15.all fun g₁ ↦ m15.all fun g₂ ↦ !(g₁ v == g₂ v) || (f g₁ == f g₂)) ||
  (List.finRange 6).any (fun u ↦ (List.finRange 6).any fun v ↦ (List.finRange 6).any fun r ↦
    (u != v) && (v != r) && (u != r) &&
    ([false, true] : List Bool).any fun neg ↦
      m15.all fun g ↦ f g == xor neg ((g u == v) || (g v == r) || (g r == u)))

private theorem valid13_imp_isClass15 :
    ∀ d0 b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 : Bool,
      (!valid13 d0 b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 ||
        isClass15 (eval15 d0 b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6)) = true := by
  decide

private theorem fin6_third_pair (M : TauCeti.PerfectMatching (Fin 6))
    {a₁ b₁ c₁ d₁ e₁ f₁ : Fin 6}
    (h1 : M.val a₁ = b₁) (h2 : M.val c₁ = d₁)
    (hcov : ({a₁, b₁, c₁, d₁, e₁, f₁} : Finset (Fin 6)) = Finset.univ)
    (he : e₁ ≠ a₁ ∧ e₁ ≠ b₁ ∧ e₁ ≠ c₁ ∧ e₁ ≠ d₁) :
    M.val e₁ = f₁ := by
  have hmem : M.val e₁ ∈ ({a₁, b₁, c₁, d₁, e₁, f₁} : Finset (Fin 6)) := hcov ▸ mem_univ _
  have hb : M.val b₁ = a₁ := by rw [← h1, M.apply_apply]
  have hd : M.val d₁ = c₁ := by rw [← h2, M.apply_apply]
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h
  · exact absurd (M.val.injective (h.trans hb.symm)) he.2.1
  · exact absurd (M.val.injective (h.trans h1.symm)) he.1
  · exact absurd (M.val.injective (h.trans hd.symm)) he.2.2.2
  · exact absurd (M.val.injective (h.trans h2.symm)) he.2.2.1
  · exact absurd h (M.apply_ne e₁)
  · exact h

private theorem mem_m15 (M : TauCeti.PerfectMatching (Fin 6)) :
    (M.val : Fin 6 → Fin 6) ∈ m15 := by
  have hmk : ∀ (k : ℕ) (hk : k < m15.length) (a₁ b₁ c₁ d₁ e₁ f₁ : Fin 6),
      M.val a₁ = b₁ → M.val c₁ = d₁ →
      ({a₁, b₁, c₁, d₁, e₁, f₁} : Finset (Fin 6)) = Finset.univ →
      (e₁ ≠ a₁ ∧ e₁ ≠ b₁ ∧ e₁ ≠ c₁ ∧ e₁ ≠ d₁) →
      m15[k] a₁ = b₁ → m15[k] b₁ = a₁ → m15[k] c₁ = d₁ → m15[k] d₁ = c₁ →
      m15[k] e₁ = f₁ → m15[k] f₁ = e₁ → (M.val : Fin 6 → Fin 6) ∈ m15 := by
    intro k hk a₁ b₁ c₁ d₁ e₁ f₁ h1 h2 hcov he hg1 hg2 hg3 hg4 hg5 hg6
    have h3 := fin6_third_pair M h1 h2 hcov he
    have hb : M.val b₁ = a₁ := by rw [← h1, M.apply_apply]
    have hd : M.val d₁ = c₁ := by rw [← h2, M.apply_apply]
    have hf : M.val f₁ = e₁ := by rw [← h3, M.apply_apply]
    have heq : (M.val : Fin 6 → Fin 6) = m15[k] := by
      funext i
      have hi : i ∈ ({a₁, b₁, c₁, d₁, e₁, f₁} : Finset (Fin 6)) := hcov ▸ mem_univ i
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
    exact heq ▸ List.getElem_mem hk
  have hne : ∀ u v : Fin 6, M.val u = v → M.val v = u := fun u v h ↦ by rw [← h, M.apply_apply]
  generalize hm0 : M.val 0 = m0
  fin_cases m0
  · exact absurd hm0 (M.apply_ne 0)
  · generalize hm2 : M.val 2 = m2
    fin_cases m2
    · exact absurd (M.val.injective (hm2.trans (hne 0 1 hm0).symm)) (by decide)
    · exact absurd (M.val.injective (hm2.trans hm0.symm)) (by decide)
    · exact absurd hm2 (M.apply_ne 2)
    · exact hmk 0 (by decide) 0 1 2 3 4 5 hm0 hm2 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
    · exact hmk 1 (by decide) 0 1 2 4 3 5 hm0 hm2 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
    · exact hmk 2 (by decide) 0 1 2 5 3 4 hm0 hm2 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
  · generalize hm1 : M.val 1 = m1
    fin_cases m1
    · exact absurd (M.val.injective (hm1.trans (hne 0 2 hm0).symm)) (by decide)
    · exact absurd hm1 (M.apply_ne 1)
    · exact absurd (M.val.injective (hm1.trans hm0.symm)) (by decide)
    · exact hmk 3 (by decide) 0 2 1 3 4 5 hm0 hm1 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
    · exact hmk 4 (by decide) 0 2 1 4 3 5 hm0 hm1 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
    · exact hmk 5 (by decide) 0 2 1 5 3 4 hm0 hm1 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
  · generalize hm1 : M.val 1 = m1
    fin_cases m1
    · exact absurd (M.val.injective (hm1.trans (hne 0 3 hm0).symm)) (by decide)
    · exact absurd hm1 (M.apply_ne 1)
    · exact hmk 6 (by decide) 0 3 1 2 4 5 hm0 hm1 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
    · exact absurd (M.val.injective (hm1.trans hm0.symm)) (by decide)
    · exact hmk 7 (by decide) 0 3 1 4 2 5 hm0 hm1 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
    · exact hmk 8 (by decide) 0 3 1 5 2 4 hm0 hm1 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
  · generalize hm1 : M.val 1 = m1
    fin_cases m1
    · exact absurd (M.val.injective (hm1.trans (hne 0 4 hm0).symm)) (by decide)
    · exact absurd hm1 (M.apply_ne 1)
    · exact hmk 9 (by decide) 0 4 1 2 3 5 hm0 hm1 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
    · exact hmk 10 (by decide) 0 4 1 3 2 5 hm0 hm1 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
    · exact absurd (M.val.injective (hm1.trans hm0.symm)) (by decide)
    · exact hmk 11 (by decide) 0 4 1 5 2 3 hm0 hm1 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
  · generalize hm1 : M.val 1 = m1
    fin_cases m1
    · exact absurd (M.val.injective (hm1.trans (hne 0 5 hm0).symm)) (by decide)
    · exact absurd hm1 (M.apply_ne 1)
    · exact hmk 12 (by decide) 0 5 1 2 3 4 hm0 hm1 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
    · exact hmk 13 (by decide) 0 5 1 3 2 4 hm0 hm1 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
    · exact hmk 14 (by decide) 0 5 1 4 2 3 hm0 hm1 (by decide) (by decide) rfl rfl rfl rfl rfl rfl
    · exact absurd (M.val.injective (hm1.trans hm0.symm)) (by decide)

private theorem classify_n3 {n : ℕ} (D : NormalizedMatchingData n) (hn3 : n = 3) :
    IsMatchingDegreeOneClass D.f := by
  classical
  have hR2 : D.R.card = 2 := by rw [D.card_R]; omega
  obtain ⟨x, y, hxy, hReq⟩ := Finset.card_eq_two.mp hR2
  have hxR : x ∈ D.R := hReq ▸ mem_insert_self x _
  have hyR : y ∈ D.R := hReq ▸ mem_insert_of_mem (mem_singleton_self y)
  have hxQ : x ∉ D.Q := (mem_sdiff.mp hxR).2
  have hyQ : y ∉ D.Q := (mem_sdiff.mp hyR).2
  have hxne : x ≠ D.a ∧ x ≠ D.b ∧ x ≠ D.c ∧ x ≠ D.d := by
    simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton, not_or] at hxQ; exact hxQ
  have hyne : y ≠ D.a ∧ y ≠ D.b ∧ y ≠ D.c ∧ y ≠ D.d := by
    simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton, not_or] at hyQ; exact hyQ
  let toF : Fin 6 → Fin (2 * n)
    | ⟨0, _⟩ => D.a | ⟨1, _⟩ => D.b | ⟨2, _⟩ => D.c
    | ⟨3, _⟩ => D.d | ⟨4, _⟩ => x | ⟨5, _⟩ => y
  have hinj : Function.Injective toF := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [toF, D.hab, D.hac, D.had, D.hbc, D.hbd, D.hcd, D.hab.symm, D.hac.symm,
        D.had.symm, D.hbc.symm, D.hbd.symm, D.hcd.symm, hxne.1, hxne.2.1, hxne.2.2.1, hxne.2.2.2,
        hxne.1.symm, hxne.2.1.symm, hxne.2.2.1.symm, hxne.2.2.2.symm, hyne.1, hyne.2.1,
        hyne.2.2.1, hyne.2.2.2, hyne.1.symm, hyne.2.1.symm, hyne.2.2.1.symm, hyne.2.2.2.symm,
        hxy.symm]
  let e6 : Fin 6 ≃ Fin (2 * n) := Equiv.ofBijective toF
    ((Fintype.bijective_iff_injective_and_card toF).mpr
      ⟨hinj, by rw [Fintype.card_fin, Fintype.card_fin]; omega⟩)
  let liftM (M : TauCeti.PerfectMatching (Fin (2 * 3))) :
      TauCeti.PerfectMatching (Fin (2 * n)) :=
    TauCeti.PerfectMatching.mk (e6.permCongr M.val)
      (fun u ↦ by simp [Equiv.permCongr_apply])
      (fun u heq ↦ M.apply_ne (e6.symm u)
        (e6.injective (by simpa [Equiv.permCongr_apply] using heq)))
  let f6 : TauCeti.PerfectMatching (Fin (2 * 3)) → Bool := fun M ↦ D.f (liftM M)
  suffices h6 : IsMatchingDegreeOneClass f6 by
    let unliftM (M : TauCeti.PerfectMatching (Fin (2 * n))) :
        TauCeti.PerfectMatching (Fin (2 * 3)) :=
      TauCeti.PerfectMatching.mk (e6.symm.permCongr M.val)
        (fun u ↦ by simp [Equiv.permCongr_apply])
        (fun u heq ↦ M.apply_ne (e6 u)
          (e6.symm.injective (by simpa [Equiv.permCongr_apply] using heq)))
    have hback : ∀ M, liftM (unliftM M) = M := fun M ↦
      Subtype.ext (Equiv.ext fun u ↦ by
        simp [liftM, unliftM, Equiv.permCongr_apply])
    rcases h6 with ⟨bv, hbv⟩ | ⟨v, S, hS⟩ | ⟨u, v, r, neg, h1, h2, h3, htri⟩
    · left; exact ⟨bv, fun M ↦ by simpa [f6, hback M] using hbv (unliftM M)⟩
    · right; left
      refine ⟨e6 v, S.image e6, fun M ↦ ?_⟩
      have hm := hS (unliftM M); simp only [f6, hback M] at hm; rw [hm]
      refine decide_eq_decide.mpr ?_
      simp only [unliftM, TauCeti.PerfectMatching.val_mk, Equiv.permCongr_apply,
        Equiv.symm_symm, mem_image]
      exact ⟨fun h ↦ ⟨_, h, by simp⟩,
        fun ⟨z, hz, heq⟩ ↦ by rwa [show e6.symm (M.val (e6 v)) = z by rw [← heq]; simp]⟩
    · right; right
      refine ⟨e6 u, e6 v, e6 r, neg, fun h ↦ h1 (e6.injective h),
        fun h ↦ h2 (e6.injective h), fun h ↦ h3 (e6.injective h), fun M ↦ ?_⟩
      have hm := htri (unliftM M); simp only [f6, hback M] at hm; rw [hm]
      congr 1; refine decide_eq_decide.mpr ?_
      simp only [unliftM, TauCeti.PerfectMatching.val_mk, Equiv.permCongr_apply,
        Equiv.symm_symm]
      constructor <;> rintro (h | h | h)
      · left; exact (Equiv.symm_apply_eq e6).mp h
      · right; left; exact (Equiv.symm_apply_eq e6).mp h
      · right; right; exact (Equiv.symm_apply_eq e6).mp h
      · left; exact (Equiv.symm_apply_eq e6).mpr h
      · right; left; exact (Equiv.symm_apply_eq e6).mpr h
      · right; right; exact (Equiv.symm_apply_eq e6).mpr h
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := D.six_eqs hxR hyR hxy
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := D.six_eqs hyR hxR hxy.symm
  let bv (r : ℝ) : Bool := decide (r = 1)
  have hbv_real : ∀ r : ℝ, (r = 0 ∨ r = 1) → r = (b2z (bv r) : ℝ) := fun r hr ↦ by
    rcases hr with rfl | rfl <;> simp [bv, b2z]
  set d0 := bv D.δ
  set b1 := bv (1 + D.w D.b x + D.w D.d y)
  set b2 := bv (D.w D.c x + D.w D.d y)
  set b3 := bv (D.w D.a x + D.w D.b y)
  set b4 := bv (D.w D.a x + D.w D.c y)
  set b5 := bv (D.w D.b x + D.w D.c y)
  set b6 := bv (D.δ + D.w D.a x + D.w D.d y)
  set c1 := bv (1 + D.w D.b y + D.w D.d x)
  set c2 := bv (D.w D.c y + D.w D.d x)
  set c3 := bv (D.w D.a y + D.w D.b x)
  set c4 := bv (D.w D.a y + D.w D.c x)
  set c5 := bv (D.w D.b y + D.w D.c x)
  set c6 := bv (D.δ + D.w D.a y + D.w D.d x)
  have hvalid : valid13 d0 b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 = true := by
    have hreal : ∀ z₁ z₂ : ℤ, (z₁ : ℝ) = (z₂ : ℝ) → z₁ = z₂ := fun _ _ h ↦ Int.cast_injective h
    have r0 := hbv_real _ D.hδ
    have rb1 := hbv_real _ hb1; have rb2 := hbv_real _ hb2; have rb3 := hbv_real _ hb3
    have rb4 := hbv_real _ hb4; have rb5 := hbv_real _ hb5; have rb6 := hbv_real _ hb6
    have rc1 := hbv_real _ hc1; have rc2 := hbv_real _ hc2; have rc3 := hbv_real _ hc3
    have rc4 := hbv_real _ hc4; have rc5 := hbv_real _ hc5; have rc6 := hbv_real _ hc6
    simp only [valid13, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨hreal _ _ ?_, hreal _ _ ?_⟩, hreal _ _ ?_⟩, hreal _ _ ?_⟩, hreal _ _ ?_⟩,
      hreal _ _ ?_⟩
    all_goals push_cast; linarith
  have hclass := valid13_imp_isClass15 d0 b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6
  rw [hvalid] at hclass
  simp only [Bool.not_true, Bool.false_or] at hclass
  have hf6_eq : ∀ M : TauCeti.PerfectMatching (Fin 6),
      f6 M = eval15 d0 b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 M.val := by
    intro M
    have hQsum : matchingEvalWeight 0 D.w (liftM M) = (1 / 2 : ℝ) *
        ((D.w D.a ((liftM M).val D.a) +
            if (liftM M).val D.a ∈ D.Q then 0 else D.w ((liftM M).val D.a) D.a) +
         (D.w D.b ((liftM M).val D.b) +
            if (liftM M).val D.b ∈ D.Q then 0 else D.w ((liftM M).val D.b) D.b) +
         (D.w D.c ((liftM M).val D.c) +
            if (liftM M).val D.c ∈ D.Q then 0 else D.w ((liftM M).val D.c) D.c) +
         (D.w D.d ((liftM M).val D.d) +
            if (liftM M).val D.d ∈ D.Q then 0 else D.w ((liftM M).val D.d) D.d)) := by
      rw [D.eval_eq_sum_Q (liftM M)]; congr 1
      rw [NormalizedMatchingData.Q_eq, Finset.sum_insert (by simp [D.hab, D.hac, D.had]),
        Finset.sum_insert (by simp [D.hbc, D.hbd]), Finset.sum_pair D.hcd]; ring
    have hlift : ∀ i : Fin 6, (liftM M).val (e6 i) = e6 (M.val i) := fun i ↦ by
      simp [liftM, Equiv.permCongr_apply]
    have hQa : D.a ∈ D.Q := by simp [NormalizedMatchingData.Q_eq]
    have hQb : D.b ∈ D.Q := by simp [NormalizedMatchingData.Q_eq]
    have hQc : D.c ∈ D.Q := by simp [NormalizedMatchingData.Q_eq]
    have hQd : D.d ∈ D.Q := by simp [NormalizedMatchingData.Q_eq]
    have h0 : e6 0 = D.a := rfl; have h1 : e6 1 = D.b := rfl
    have h2 : e6 2 = D.c := rfl; have h3 : e6 3 = D.d := rfl
    have h4 : e6 4 = x := rfl; have h5 : e6 5 = y := rfl
    have hstep : ∀ (r : ℝ) (hr : r = 0 ∨ r = 1),
        matchingEvalWeight 0 D.w (liftM M) = r → f6 M = bv r := by
      intro r hr heq
      have hb : Cslib.BitString.bitVal ℝ (f6 M) = r := (D.hbit (liftM M)).trans heq
      rcases hr with rfl | rfl <;> cases hf : f6 M <;> rw [hf] at hb <;>
        simp [bv, Cslib.BitString.bitVal] at hb ⊢
    have hmem := mem_m15 M
    simp only [m15, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      have ha : M.val 0 = _ := congrFun h 0
      have hb' : M.val 1 = _ := congrFun h 1
      have hc' : M.val 2 = _ := congrFun h 2
      have hd' : M.val 3 = _ := congrFun h 3
      dsimp only [mk6] at ha hb' hc' hd'
      dsimp only [eval15]
      rw [ha, hb', hc']
      simp only [Fin.reduceEq, ↓reduceIte]
      rw [← h0, ← h1, ← h2, ← h3, hlift, hlift, hlift, hlift, ha, hb', hc', hd'] at hQsum
      simp only [h0, h1, h2, h3, h4, h5, hQa, hQb, hQc, hQd, hxQ, hyQ, ↓reduceIte, D.hw_ab,
        D.hw_ac, D.hw_ad, D.hw_bc, D.hw_bd, D.hw_cd, D.hsym D.b D.a, D.hsym D.c D.a,
        D.hsym D.d D.a, D.hsym D.c D.b, D.hsym D.d D.b, D.hsym D.d D.c, D.hsym x D.a,
        D.hsym x D.b, D.hsym x D.c, D.hsym x D.d, D.hsym y D.a, D.hsym y D.b, D.hsym y D.c,
        D.hsym y D.d] at hQsum
    · exact (hstep 0 (Or.inl rfl) (by linarith)).trans (by simp [bv])
    · exact hstep _ hb2 (by linarith)
    · exact hstep _ hc2 (by linarith)
    · exact (hstep 1 (Or.inr rfl) (by linarith)).trans (by simp [bv])
    · exact hstep _ hb1 (by linarith)
    · exact hstep _ hc1 (by linarith)
    · exact hstep _ D.hδ (by linarith)
    · exact hstep _ hb5 (by linarith)
    · exact hstep _ hc5 (by linarith)
    · exact hstep _ hb6 (by linarith)
    · exact hstep _ hb4 (by linarith)
    · exact hstep _ hb3 (by linarith)
    · exact hstep _ hc6 (by linarith)
    · exact hstep _ hc4 (by linarith)
    · exact hstep _ hc3 (by linarith)
  simp only [isClass15, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, Bool.not_eq_true',
    beq_iff_eq, bne_iff_ne, Bool.and_eq_true] at hclass
  rcases hclass with ⟨v, _, hv⟩ | ⟨u, _, v, _, r, _, ⟨⟨⟨h1, h2⟩, h3⟩, neg, _, htri⟩⟩
  · right; left
    let S : Finset (Fin 6) := Finset.univ.filter fun z ↦
      ∃ g ∈ m15, g v = z ∧ eval15 d0 b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 g = true
    refine ⟨v, S, fun M ↦ ?_⟩
    rw [hf6_eq M]
    have hM := mem_m15 M
    cases hev : eval15 d0 b1 b2 b3 b4 b5 b6 c1 c2 c3 c4 c5 c6 M.val
    · symm; rw [decide_eq_false_iff_not]; intro hm
      obtain ⟨g, hg, hgv, hgt⟩ := (mem_filter.mp hm).2
      have := hv g hg M.val hM
      rcases this with hne | heq
      · exact absurd hgv (by simpa [beq_eq_false_iff_ne] using hne)
      · rw [hgt, hev] at heq; exact Bool.noConfusion heq
    · symm; rw [decide_eq_true_iff]
      exact mem_filter.mpr ⟨mem_univ _, M.val, hM, rfl, hev⟩
  · right; right
    refine ⟨u, v, r, neg, h1, h2, h3, fun M ↦ ?_⟩
    rw [hf6_eq M, htri M.val (mem_m15 M)]
    congr 1
    by_cases e1 : M.val u = v <;> by_cases e2 : M.val v = r <;> by_cases e3 : M.val r = u <;>
      simp [e1, e2, e3]

/-! ## Case 1 (`n ≥ 4`): all four vertex rows constant on `R` -/

private theorem solve_const_eqs {δ α β γ η : ℝ}
    (hδ : δ = 0 ∨ δ = 1) (e1 : 1 + β + η = 0 ∨ 1 + β + η = 1)
    (e2 : γ + η = 0 ∨ γ + η = 1) (e3 : α + β = 0 ∨ α + β = 1)
    (e4 : α + γ = 0 ∨ α + γ = 1) (e5 : β + γ = 0 ∨ β + γ = 1)
    (e6 : δ + α + η = 0 ∨ δ + α + η = 1) :
    ((δ = 0 ∧ α = 1 / 2 ∧ β = -1 / 2 ∧ γ = 1 / 2 ∧ η = -1 / 2) ∨
     (δ = 0 ∧ α = 0 ∧ β = 0 ∧ γ = 0 ∧ η = 0) ∨
     (δ = 0 ∧ α = 1 ∧ β = 0 ∧ γ = 0 ∧ η = 0) ∨
     (δ = 0 ∧ α = 0 ∧ β = 0 ∧ γ = 1 ∧ η = 0) ∨
     (δ = 0 ∧ α = 1 / 2 ∧ β = 1 / 2 ∧ γ = 1 / 2 ∧ η = -1 / 2) ∨
     (δ = 0 ∧ α = 1 / 2 ∧ β = -1 / 2 ∧ γ = 1 / 2 ∧ η = 1 / 2)) ∨
    ((δ = 1 ∧ α = 0 ∧ β = 0 ∧ γ = 0 ∧ η = 0) ∨
     (δ = 1 ∧ α = 0 ∧ β = 0 ∧ γ = 1 ∧ η = -1) ∨
     (δ = 1 ∧ α = 1 / 2 ∧ β = -1 / 2 ∧ γ = 1 / 2 ∧ η = -1 / 2) ∨
     (δ = 1 ∧ α = -1 / 2 ∧ β = 1 / 2 ∧ γ = 1 / 2 ∧ η = -1 / 2) ∨
     (δ = 1 ∧ α = 0 ∧ β = 0 ∧ γ = 1 ∧ η = 0) ∨
     (δ = 1 ∧ α = 1 / 2 ∧ β = 1 / 2 ∧ γ = 1 / 2 ∧ η = -1 / 2)) := by
  have hcheck12 : ∀ (s3 s4 s5 s2 : ℝ),
      α + β = s3 → α + γ = s4 → β + γ = s5 → γ + η = s2 →
      (α = (s3 + s4 - s5) / 2 ∧ β = (s3 + s5 - s4) / 2 ∧
       γ = (s4 + s5 - s3) / 2 ∧ η = s2 - (s4 + s5 - s3) / 2) := fun _ _ _ _ _ _ _ _ ↦
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  rcases e3 with h3 | h3 <;> rcases e4 with h4' | h4' <;> rcases e5 with h5 | h5 <;>
    rcases e2 with h2 | h2
  all_goals
    have ⟨hα, hβ, hγ, hη⟩ := hcheck12 _ _ _ _ h3 h4' h5 h2
    simp only [hα, hβ, hγ, hη] at e1 e6 ⊢
    first
    | (norm_num at e1; done)
    | (rcases hδ with rfl | rfl <;> first | (norm_num at e6; done) | norm_num)

private theorem check_const_pot {n : ℕ} (D : NormalizedMatchingData n) {α β γ η : ℝ}
    (hA : ∀ x ∈ D.R, D.w D.a x = α) (hB : ∀ x ∈ D.R, D.w D.b x = β)
    (hC : ∀ x ∈ D.R, D.w D.c x = γ) (hD : ∀ x ∈ D.R, D.w D.d x = η)
    (pa pb pc pd : ℝ) (tgt : Fin (2 * n) → Fin (2 * n) → ℝ)
    (htsym : ∀ u v, tgt u v = tgt v u)
    (htR : ∀ x ∈ D.R, ∀ y ∈ D.R, x ≠ y → tgt x y = 0)
    (htQR : ∀ x ∈ D.R, tgt D.a x = α - pa ∧ tgt D.b x = β - pb ∧
      tgt D.c x = γ - pc ∧ tgt D.d x = η - pd)
    (htQ : tgt D.a D.b = -pa - pb ∧ tgt D.a D.c = 1 - pa - pc ∧ tgt D.a D.d = -pa - pd ∧
      tgt D.b D.c = D.δ - pb - pc ∧ tgt D.b D.d = -pb - pd ∧ tgt D.c D.d = -pc - pd) :
    ∀ u v, u ≠ v →
      D.w u v -
        (if u = D.a then pa else if u = D.b then pb else if u = D.c then pc
         else if u = D.d then pd else 0) -
        (if v = D.a then pa else if v = D.b then pb else if v = D.c then pc
         else if v = D.d then pd else 0) = tgt u v := by
  intro u v huv
  by_cases huQ : u ∈ D.Q <;> by_cases hvQ : v ∈ D.Q
  · simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton] at huQ hvQ
    rcases huQ with rfl | rfl | rfl | rfl <;> rcases hvQ with rfl | rfl | rfl | rfl
    all_goals try exact absurd rfl huv
    all_goals
      simp only [eq_self, ite_true, D.hab.symm, D.hac.symm, D.had.symm, D.hbc.symm, D.hbd.symm,
        D.hcd.symm, ite_false, D.hw_ab, D.hw_ac, D.hw_ad, D.hw_bc, D.hw_bd, D.hw_cd,
        D.hsym D.b D.a, D.hsym D.c D.a, D.hsym D.d D.a, D.hsym D.c D.b, D.hsym D.d D.b,
        D.hsym D.d D.c]
      try rw [htsym D.b D.a]
      try rw [htsym D.c D.a]
      try rw [htsym D.d D.a]
      try rw [htsym D.c D.b]
      try rw [htsym D.d D.b]
      try rw [htsym D.d D.c]
      linarith [htQ.1, htQ.2.1, htQ.2.2.1, htQ.2.2.2.1, htQ.2.2.2.2.1, htQ.2.2.2.2.2]
  · have hvR : v ∈ D.R := mem_sdiff.mpr ⟨mem_univ v, hvQ⟩
    have hvne : v ≠ D.a ∧ v ≠ D.b ∧ v ≠ D.c ∧ v ≠ D.d := by
      simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton, not_or] at hvQ; exact hvQ
    simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton] at huQ
    rcases huQ with rfl | rfl | rfl | rfl
    · simp [hvne.1, hvne.2.1, hvne.2.2.1, hvne.2.2.2, hA v hvR, (htQR v hvR).1]
    · simp [hvne.1, hvne.2.1, hvne.2.2.1, hvne.2.2.2, D.hab.symm, hB v hvR, (htQR v hvR).2.1]
    · simp [hvne.1, hvne.2.1, hvne.2.2.1, hvne.2.2.2, D.hac.symm, D.hbc.symm, hC v hvR,
        (htQR v hvR).2.2.1]
    · simp [hvne.1, hvne.2.1, hvne.2.2.1, hvne.2.2.2, D.had.symm, D.hbd.symm, D.hcd.symm,
        hD v hvR, (htQR v hvR).2.2.2]
  · have huR : u ∈ D.R := mem_sdiff.mpr ⟨mem_univ u, huQ⟩
    have hune : u ≠ D.a ∧ u ≠ D.b ∧ u ≠ D.c ∧ u ≠ D.d := by
      simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton, not_or] at huQ; exact huQ
    simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton] at hvQ
    rcases hvQ with rfl | rfl | rfl | rfl
    · rw [D.hsym u D.a, htsym u D.a]
      simp [hune.1, hune.2.1, hune.2.2.1, hune.2.2.2, hA u huR, (htQR u huR).1]
    · rw [D.hsym u D.b, htsym u D.b]
      simp [hune.1, hune.2.1, hune.2.2.1, hune.2.2.2, D.hab.symm, hB u huR, (htQR u huR).2.1]
    · rw [D.hsym u D.c, htsym u D.c]
      simp [hune.1, hune.2.1, hune.2.2.1, hune.2.2.2, D.hac.symm, D.hbc.symm, hC u huR,
        (htQR u huR).2.2.1]
    · rw [D.hsym u D.d, htsym u D.d]
      simp [hune.1, hune.2.1, hune.2.2.1, hune.2.2.2, D.had.symm, D.hbd.symm, D.hcd.symm,
        hD u huR, (htQR u huR).2.2.2]
  · have huR : u ∈ D.R := mem_sdiff.mpr ⟨mem_univ u, huQ⟩
    have hvR : v ∈ D.R := mem_sdiff.mpr ⟨mem_univ v, hvQ⟩
    have hune : u ≠ D.a ∧ u ≠ D.b ∧ u ≠ D.c ∧ u ≠ D.d := by
      simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton, not_or] at huQ; exact huQ
    have hvne : v ≠ D.a ∧ v ≠ D.b ∧ v ≠ D.c ∧ v ≠ D.d := by
      simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton, not_or] at hvQ; exact hvQ
    rw [D.hwR u v huQ hvQ, htR u huR v hvR huv]
    simp [hune.1, hune.2.1, hune.2.2.1, hune.2.2.2, hvne.1, hvne.2.1, hvne.2.2.1, hvne.2.2.2]

private abbrev starVal {m : ℕ} (v₀ : Fin m) (S : Finset (Fin m)) (s : ℝ) (u v : Fin m) : ℝ :=
  if (u = v₀ ∧ v ∈ S) ∨ (v = v₀ ∧ u ∈ S) then s else 0

private theorem const_dict {n : ℕ} (D : NormalizedMatchingData n) {α β γ η : ℝ}
    (hA : ∀ x ∈ D.R, D.w D.a x = α) (hB : ∀ x ∈ D.R, D.w D.b x = β)
    (hC : ∀ x ∈ D.R, D.w D.c x = γ) (hD : ∀ x ∈ D.R, D.w D.d x = η)
    (v₀ : Fin (2 * n)) (S : Finset (Fin (2 * n))) (pa pb pc pd : ℝ)
    (hv₀ : v₀ ∉ S) (hsum : pa + pb + pc + pd = 0)
    (htR : ∀ x ∈ D.R, ∀ y ∈ D.R, x ≠ y → starVal v₀ S 1 x y = 0)
    (htQR : ∀ x ∈ D.R, starVal v₀ S 1 D.a x = α - pa ∧ starVal v₀ S 1 D.b x = β - pb ∧
      starVal v₀ S 1 D.c x = γ - pc ∧ starVal v₀ S 1 D.d x = η - pd)
    (htQ : starVal v₀ S 1 D.a D.b = -pa - pb ∧ starVal v₀ S 1 D.a D.c = 1 - pa - pc ∧
      starVal v₀ S 1 D.a D.d = -pa - pd ∧ starVal v₀ S 1 D.b D.c = D.δ - pb - pc ∧
      starVal v₀ S 1 D.b D.d = -pb - pd ∧ starVal v₀ S 1 D.c D.d = -pc - pd) :
    IsMatchingDegreeOneClass D.f :=
  isMatchingDegreeOneClass_of_star_pot D.hbit v₀ S
    (fun u ↦ if u = D.a then pa else if u = D.b then pb else if u = D.c then pc
      else if u = D.d then pd else 0) hv₀ (by rw [D.sum_pot_Q]; exact hsum)
    (check_const_pot D hA hB hC hD pa pb pc pd _
      (fun _ _ ↦ by refine if_congr ?_ rfl rfl; exact or_comm) htR htQR htQ)

private theorem const_dict_neg {n : ℕ} (D : NormalizedMatchingData n) {α β γ η : ℝ}
    (hA : ∀ x ∈ D.R, D.w D.a x = α) (hB : ∀ x ∈ D.R, D.w D.b x = β)
    (hC : ∀ x ∈ D.R, D.w D.c x = γ) (hD : ∀ x ∈ D.R, D.w D.d x = η)
    (v₀ : Fin (2 * n)) (S : Finset (Fin (2 * n))) (pa pb pc pd : ℝ)
    (hv₀ : v₀ ∉ S) (hsum : pa + pb + pc + pd = 1)
    (htR : ∀ x ∈ D.R, ∀ y ∈ D.R, x ≠ y → starVal v₀ S (-1) x y = 0)
    (htQR : ∀ x ∈ D.R, starVal v₀ S (-1) D.a x = α - pa ∧ starVal v₀ S (-1) D.b x = β - pb ∧
      starVal v₀ S (-1) D.c x = γ - pc ∧ starVal v₀ S (-1) D.d x = η - pd)
    (htQ : starVal v₀ S (-1) D.a D.b = -pa - pb ∧ starVal v₀ S (-1) D.a D.c = 1 - pa - pc ∧
      starVal v₀ S (-1) D.a D.d = -pa - pd ∧ starVal v₀ S (-1) D.b D.c = D.δ - pb - pc ∧
      starVal v₀ S (-1) D.b D.d = -pb - pd ∧ starVal v₀ S (-1) D.c D.d = -pc - pd) :
    IsMatchingDegreeOneClass D.f :=
  isMatchingDegreeOneClass_of_star_neg_pot D.hbit v₀ S
    (fun u ↦ if u = D.a then pa else if u = D.b then pb else if u = D.c then pc
      else if u = D.d then pd else 0) hv₀ (by rw [D.sum_pot_Q]; exact hsum)
    (check_const_pot D hA hB hC hD pa pb pc pd _
      (fun _ _ ↦ by refine if_congr ?_ rfl rfl; exact or_comm) htR htQR htQ)

private theorem classify_const_d0 {n : ℕ} (D : NormalizedMatchingData n) {α β γ η : ℝ}
    (hA : ∀ x ∈ D.R, D.w D.a x = α) (hB : ∀ x ∈ D.R, D.w D.b x = β)
    (hC : ∀ x ∈ D.R, D.w D.c x = γ) (hD : ∀ x ∈ D.R, D.w D.d x = η)
    (hsol :
      (D.δ = 0 ∧ α = 1 / 2 ∧ β = -1 / 2 ∧ γ = 1 / 2 ∧ η = -1 / 2) ∨
      (D.δ = 0 ∧ α = 0 ∧ β = 0 ∧ γ = 0 ∧ η = 0) ∨
      (D.δ = 0 ∧ α = 1 ∧ β = 0 ∧ γ = 0 ∧ η = 0) ∨
      (D.δ = 0 ∧ α = 0 ∧ β = 0 ∧ γ = 1 ∧ η = 0) ∨
      (D.δ = 0 ∧ α = 1 / 2 ∧ β = 1 / 2 ∧ γ = 1 / 2 ∧ η = -1 / 2) ∨
      (D.δ = 0 ∧ α = 1 / 2 ∧ β = -1 / 2 ∧ γ = 1 / 2 ∧ η = 1 / 2)) :
    IsMatchingDegreeOneClass D.f := by
  have hRne : ∀ x ∈ D.R, x ≠ D.a ∧ x ≠ D.b ∧ x ≠ D.c ∧ x ≠ D.d ∧
      D.a ≠ x ∧ D.b ≠ x ∧ D.c ≠ x ∧ D.d ≠ x := fun x hx ↦ by
    have h := (mem_sdiff.mp hx).2
    simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton, not_or] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2,
      Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2⟩
  have h1 := D.hab; have h2 := D.hac; have h3 := D.had; have h4 := D.hbc
  have h5 := D.hbd; have h6 := D.hcd; have h1' := D.hab.symm; have h2' := D.hac.symm
  have h3' := D.had.symm; have h4' := D.hbc.symm; have h5' := D.hbd.symm; have h6' := D.hcd.symm
  rcases hsol with ⟨hδ, hα, hβ, hγ, hη⟩ | ⟨hδ, hα, hβ, hγ, hη⟩ | ⟨hδ, hα, hβ, hγ, hη⟩ |
    ⟨hδ, hα, hβ, hγ, hη⟩ | ⟨hδ, hα, hβ, hγ, hη⟩ | ⟨hδ, hα, hβ, hγ, hη⟩
  · refine const_dict D hA hB hC hD D.b {D.d} (1 / 2) (-1 / 2) (1 / 2) (-1 / 2)
      (by simp [D.hbd]) (by norm_num)
      (fun x hx y hy _ ↦ by simp [starVal, (hRne x hx).2.1, (hRne y hy).2.1])
      (fun x hx ↦ by have ⟨_, _, _, _, _, _, _, _⟩ := hRne x hx
                     simp [starVal, hα, hβ, hγ, hη]; tauto)
      (by norm_num [starVal, hδ]; tauto)
  · refine const_dict D hA hB hC hD D.a {D.c} 0 0 0 0 (by simp [D.hac]) (by simp)
      (fun x hx y hy _ ↦ by simp [starVal, (hRne x hx).1, (hRne y hy).1])
      (fun x hx ↦ by have ⟨_, _, _, _, _, _, _, _⟩ := hRne x hx
                     simp [starVal, hα, hβ, hγ, hη]; tauto)
      (by norm_num [starVal, hδ]; tauto)
  · refine const_dict D hA hB hC hD D.a (insert D.c D.R) 0 0 0 0
      (by simp [NormalizedMatchingData.R_eq, NormalizedMatchingData.Q_eq, D.hac]) (by simp)
      (fun x hx y hy _ ↦ by simp [starVal, (hRne x hx).1, (hRne y hy).1])
      (fun x hx ↦ by have ⟨_, _, _, _, _, _, _, _⟩ := hRne x hx
                     simp [starVal, hx, hα, hβ, hγ, hη]; tauto)
      (by simp [starVal, NormalizedMatchingData.R_eq, NormalizedMatchingData.Q_eq, hδ]; tauto)
  · refine const_dict D hA hB hC hD D.c (insert D.a D.R) 0 0 0 0
      (by simp [NormalizedMatchingData.R_eq, NormalizedMatchingData.Q_eq, D.hac.symm]) (by simp)
      (fun x hx y hy _ ↦ by simp [starVal, (hRne x hx).2.2.1, (hRne y hy).2.2.1])
      (fun x hx ↦ by have ⟨_, _, _, _, _, _, _, _⟩ := hRne x hx
                     simp [starVal, hx, hα, hβ, hγ, hη]; tauto)
      (by simp [starVal, NormalizedMatchingData.R_eq, NormalizedMatchingData.Q_eq, hδ]; tauto)
  · refine const_dict_neg D hA hB hC hD D.b {D.a, D.c} (1 / 2) (1 / 2) (1 / 2) (-1 / 2)
      (by simp [D.hab.symm, D.hbc]) (by norm_num)
      (fun x hx y hy _ ↦ by simp [starVal, (hRne x hx).2.1, (hRne y hy).2.1])
      (fun x hx ↦ by have ⟨_, _, _, _, _, _, _, _⟩ := hRne x hx
                     simp [starVal, hα, hβ, hγ, hη]; tauto)
      (by norm_num [starVal, hδ]; tauto)
  · refine const_dict_neg D hA hB hC hD D.d {D.a, D.c} (1 / 2) (-1 / 2) (1 / 2) (1 / 2)
      (by simp [D.had.symm, D.hcd.symm]) (by norm_num)
      (fun x hx y hy _ ↦ by simp [starVal, (hRne x hx).2.2.2.1, (hRne y hy).2.2.2.1])
      (fun x hx ↦ by have ⟨_, _, _, _, _, _, _, _⟩ := hRne x hx
                     simp [starVal, hα, hβ, hγ, hη]; tauto)
      (by norm_num [starVal, hδ]; tauto)

private theorem classify_const_d1 {n : ℕ} (D : NormalizedMatchingData n) {α β γ η : ℝ}
    (hA : ∀ x ∈ D.R, D.w D.a x = α) (hB : ∀ x ∈ D.R, D.w D.b x = β)
    (hC : ∀ x ∈ D.R, D.w D.c x = γ) (hD : ∀ x ∈ D.R, D.w D.d x = η)
    (hsol :
      (D.δ = 1 ∧ α = 0 ∧ β = 0 ∧ γ = 0 ∧ η = 0) ∨ (D.δ = 1 ∧ α = 0 ∧ β = 0 ∧ γ = 1 ∧ η = -1) ∨
      (D.δ = 1 ∧ α = 1 / 2 ∧ β = -1 / 2 ∧ γ = 1 / 2 ∧ η = -1 / 2) ∨
      (D.δ = 1 ∧ α = -1 / 2 ∧ β = 1 / 2 ∧ γ = 1 / 2 ∧ η = -1 / 2) ∨
      (D.δ = 1 ∧ α = 0 ∧ β = 0 ∧ γ = 1 ∧ η = 0) ∨
      (D.δ = 1 ∧ α = 1 / 2 ∧ β = 1 / 2 ∧ γ = 1 / 2 ∧ η = -1 / 2)) :
    IsMatchingDegreeOneClass D.f := by
  have hRne : ∀ x ∈ D.R, x ≠ D.a ∧ x ≠ D.b ∧ x ≠ D.c ∧ x ≠ D.d ∧
      D.a ≠ x ∧ D.b ≠ x ∧ D.c ≠ x ∧ D.d ≠ x := fun x hx ↦ by
    have h := (mem_sdiff.mp hx).2
    simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton, not_or] at h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2,
      Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1, Ne.symm h.2.2.2⟩
  have h1 := D.hab; have h2 := D.hac; have h3 := D.had; have h4 := D.hbc
  have h5 := D.hbd; have h6 := D.hcd; have h1' := D.hab.symm; have h2' := D.hac.symm
  have h3' := D.had.symm; have h4' := D.hbc.symm; have h5' := D.hbd.symm; have h6' := D.hcd.symm
  rcases hsol with ⟨hδ, hα, hβ, hγ, hη⟩ | ⟨hδ, hα, hβ, hγ, hη⟩ | ⟨hδ, hα, hβ, hγ, hη⟩ |
    ⟨hδ, hα, hβ, hγ, hη⟩ | ⟨hδ, hα, hβ, hγ, hη⟩ | ⟨hδ, hα, hβ, hγ, hη⟩
  · refine const_dict D hA hB hC hD D.c {D.a, D.b} 0 0 0 0 (by simp [D.hac.symm, D.hbc.symm])
      (by simp) (fun x hx y hy _ ↦ by simp [starVal, (hRne x hx).2.2.1, (hRne y hy).2.2.1])
      (fun x hx ↦ by have ⟨_, _, _, _, _, _, _, _⟩ := hRne x hx
                     simp [starVal, hα, hβ, hγ, hη]; tauto)
      (by norm_num [starVal, hδ]; tauto)
  · refine const_dict D hA hB hC hD D.d {D.a, D.b} 0 0 1 (-1) (by simp [D.had.symm, D.hbd.symm])
      (by ring) (fun x hx y hy _ ↦ by simp [starVal, (hRne x hx).2.2.2.1, (hRne y hy).2.2.2.1])
      (fun x hx ↦ by have ⟨_, _, _, _, _, _, _, _⟩ := hRne x hx
                     simp [starVal, hα, hβ, hγ, hη]; tauto)
      (by norm_num [starVal, hδ]; tauto)
  · refine const_dict D hA hB hC hD D.b {D.c, D.d} (1 / 2) (-1 / 2) (1 / 2) (-1 / 2)
      (by simp [D.hbc, D.hbd]) (by norm_num)
      (fun x hx y hy _ ↦ by simp [starVal, (hRne x hx).2.1, (hRne y hy).2.1])
      (fun x hx ↦ by have ⟨_, _, _, _, _, _, _, _⟩ := hRne x hx
                     simp [starVal, hα, hβ, hγ, hη]; tauto)
      (by norm_num [starVal, hδ]; tauto)
  · refine const_dict D hA hB hC hD D.a {D.c, D.d} (-1 / 2) (1 / 2) (1 / 2) (-1 / 2)
      (by simp [D.hac, D.had]) (by norm_num)
      (fun x hx y hy _ ↦ by simp [starVal, (hRne x hx).1, (hRne y hy).1])
      (fun x hx ↦ by have ⟨_, _, _, _, _, _, _, _⟩ := hRne x hx
                     simp [starVal, hα, hβ, hγ, hη]; tauto)
      (by norm_num [starVal, hδ]; tauto)
  · refine const_dict D hA hB hC hD D.c (insert D.a (insert D.b D.R)) 0 0 0 0
      (by simp [NormalizedMatchingData.R_eq, NormalizedMatchingData.Q_eq, D.hac.symm, D.hbc.symm])
      (by simp) (fun x hx y hy _ ↦ by simp [starVal, (hRne x hx).2.2.1, (hRne y hy).2.2.1])
      (fun x hx ↦ by have ⟨_, _, _, _, _, _, _, _⟩ := hRne x hx
                     simp [starVal, hx, hα, hβ, hγ, hη]; tauto)
      (by simp [starVal, NormalizedMatchingData.R_eq, NormalizedMatchingData.Q_eq, hδ]; tauto)
  · refine const_dict_neg D hA hB hC hD D.a {D.b} (1 / 2) (1 / 2) (1 / 2) (-1 / 2)
      (by simp [D.hab]) (by norm_num)
      (fun x hx y hy _ ↦ by simp [starVal, (hRne x hx).1, (hRne y hy).1])
      (fun x hx ↦ by have ⟨_, _, _, _, _, _, _, _⟩ := hRne x hx
                     simp [starVal, hα, hβ, hγ, hη]; tauto)
      (by norm_num [starVal, hδ]; tauto)

private theorem classify_const {n : ℕ} (D : NormalizedMatchingData n) (hn4 : 4 ≤ n)
    (hconst :
      (∀ x ∈ D.R, ∀ y ∈ D.R, D.w D.a x = D.w D.a y) ∧
      (∀ x ∈ D.R, ∀ y ∈ D.R, D.w D.b x = D.w D.b y) ∧
      (∀ x ∈ D.R, ∀ y ∈ D.R, D.w D.c x = D.w D.c y) ∧
      (∀ x ∈ D.R, ∀ y ∈ D.R, D.w D.d x = D.w D.d y)) :
    IsMatchingDegreeOneClass D.f := by
  have hR4 : 4 ≤ D.R.card := by rw [D.card_R]; omega
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < D.R.card)
  obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hx₁]; omega : 0 < (D.R.erase x₁).card)
  have hx₂R : x₂ ∈ D.R := Finset.erase_subset _ _ hx₂
  have h12 : x₁ ≠ x₂ := (mem_erase.mp hx₂).1.symm
  set α := D.w D.a x₁; set β := D.w D.b x₁; set γ := D.w D.c x₁; set η := D.w D.d x₁
  have hA : ∀ x ∈ D.R, D.w D.a x = α := fun x hx ↦ hconst.1 x hx x₁ hx₁
  have hB : ∀ x ∈ D.R, D.w D.b x = β := fun x hx ↦ hconst.2.1 x hx x₁ hx₁
  have hC : ∀ x ∈ D.R, D.w D.c x = γ := fun x hx ↦ hconst.2.2.1 x hx x₁ hx₁
  have hD : ∀ x ∈ D.R, D.w D.d x = η := fun x hx ↦ hconst.2.2.2 x hx x₁ hx₁
  have h6 := D.six_eqs hx₁ hx₂R h12
  rw [hA x₁ hx₁, hB x₁ hx₁, hC x₁ hx₁, hB x₂ hx₂R, hC x₂ hx₂R, hD x₂ hx₂R] at h6
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := h6
  rcases solve_const_eqs D.hδ e1 e2 e3 e4 e5 e6 with h | h
  · exact classify_const_d0 D hA hB hC hD h
  · exact classify_const_d1 D hA hB hC hD h

/-! ## Case 2 (`n ≥ 4`): `D.w D.a ·` non-constant on `R`, and symmetry dispatch -/

private theorem tri_symm {α : Type*} (a b c u v : α) :
    ((u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = b) ∨
     (u = c ∧ v = a) ∨ (u = a ∧ v = c)) ↔
    ((v = a ∧ u = b) ∨ (v = b ∧ u = a) ∨ (v = b ∧ u = c) ∨ (v = c ∧ u = b) ∨
     (v = c ∧ u = a) ∨ (v = a ∧ u = c)) := by
  constructor <;>
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

private theorem symm_pot_check {n : ℕ} (D : NormalizedMatchingData n)
    (φ : Fin (2 * n) → ℝ) (tgt : Fin (2 * n) → Fin (2 * n) → ℝ)
    (htsym : ∀ u v, tgt u v = tgt v u)
    (hQQ : ∀ u ∈ D.Q, ∀ v ∈ D.Q, u ≠ v → D.w u v - φ u - φ v = tgt u v)
    (hQR : ∀ u ∈ D.Q, ∀ v ∈ D.R, D.w u v - φ u - φ v = tgt u v)
    (hRR : ∀ u ∈ D.R, ∀ v ∈ D.R, u ≠ v → D.w u v - φ u - φ v = tgt u v) :
    ∀ u v, u ≠ v → D.w u v - φ u - φ v = tgt u v := by
  intro u v huv
  by_cases huQ : u ∈ D.Q <;> by_cases hvQ : v ∈ D.Q
  · exact hQQ u huQ v hvQ huv
  · exact hQR u huQ v (mem_sdiff.mpr ⟨mem_univ v, hvQ⟩)
  · have h := hQR v hvQ u (mem_sdiff.mpr ⟨mem_univ u, huQ⟩)
    rw [D.hsym u v, htsym u v]; linarith
  · exact hRR u (mem_sdiff.mpr ⟨mem_univ u, huQ⟩) v (mem_sdiff.mpr ⟨mem_univ v, hvQ⟩) huv

private theorem classify_nonconst_A_d0 {n : ℕ} (D : NormalizedMatchingData n)
    {p q u₁ : Fin (2 * n)} (hpR : p ∈ D.R) (hqR : q ∈ D.R) (hu₁R : u₁ ∈ D.R)
    (hpq : p ≠ q) (hu₁p : u₁ ≠ p) (hu₁q : u₁ ≠ q) (hδ0 : D.δ = 0)
    (hap : D.w D.a p = 1) (haq : D.w D.a q = 0)
    (hother : ∀ z ∈ D.R, z ≠ p → z ≠ q → D.w D.b z = 0 ∧ D.w D.c z = 0 ∧ D.w D.d z = 0)
    (hAz_val : ∀ z ∈ D.R, D.w D.a z = 0 ∨ D.w D.a z = 1)
    (hforce_z : ∀ z ∈ D.R,
      (∃ r₁ ∈ D.R, r₁ ≠ z ∧ D.w D.a r₁ = 1) → (∃ r₂ ∈ D.R, r₂ ≠ z ∧ D.w D.a r₂ = 0) →
      D.w D.b z = 0 ∧ D.w D.c z = 0 ∧ D.w D.d z = 0) :
    IsMatchingDegreeOneClass D.f := by
  classical
  have h1u := hother u₁ hu₁R hu₁p hu₁q
  by_cases hall_bcd : ∀ z ∈ D.R, D.w D.b z = 0 ∧ D.w D.c z = 0 ∧ D.w D.d z = 0
  · let S : Finset (Fin (2 * n)) := insert D.c (D.R.filter fun z ↦ D.w D.a z = 1)
    refine isMatchingDegreeOneClass_of_star_pot D.hbit D.a S (fun _ ↦ 0)
      (by simp [S, NormalizedMatchingData.R_eq, NormalizedMatchingData.Q_eq, D.hac]) (by simp)
      (symm_pot_check D (fun _ ↦ 0) _
        (fun _ _ ↦ by refine if_congr ?_ rfl rfl; exact or_comm) ?_ ?_ ?_)
    · intro u huQ v hvQ huv
      simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton] at huQ hvQ
      rcases huQ with rfl | rfl | rfl | rfl <;> rcases hvQ with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl huv
      all_goals
        simp [S, NormalizedMatchingData.R_eq, NormalizedMatchingData.Q_eq, D.hsym D.b D.a,
          D.hsym D.c D.a, D.hsym D.d D.a, D.hsym D.c D.b, D.hsym D.d D.b, D.hsym D.d D.c,
          D.hw_ab, D.hw_ac, D.hw_ad, D.hw_bc, D.hw_bd, D.hw_cd, hδ0, D.hab, D.hac, D.had,
          D.hbc, D.hbd, D.hcd, D.hab.symm, D.hac.symm, D.had.symm, D.hbc.symm, D.hbd.symm,
          D.hcd.symm]
    · intro u huQ v hvR
      have hvQ := (mem_sdiff.mp hvR).2
      have hvne : v ≠ D.a ∧ v ≠ D.b ∧ v ≠ D.c ∧ v ≠ D.d := by
        simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton, not_or] at hvQ; exact hvQ
      simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton] at huQ
      rcases huQ with rfl | rfl | rfl | rfl
      · rcases hAz_val v hvR with h0 | h1
        · simp [S, hvR, hvne.2.2.1, h0, hvne.1]
        · simp [S, hvR, h1]
      · simp [S, (hall_bcd v hvR).1, D.hab.symm, hvne.1]
      · simp [S, (hall_bcd v hvR).2.1, D.hac.symm, hvne.1]
      · simp [S, (hall_bcd v hvR).2.2, D.had.symm, hvne.1]
    · intro u huR v hvR _
      have huQ := (mem_sdiff.mp huR).2; have hvQ := (mem_sdiff.mp hvR).2
      rw [D.hwR u v huQ hvQ]
      have hune : u ≠ D.a := fun h ↦ huQ (by simp [NormalizedMatchingData.Q_eq, h])
      have hvne : v ≠ D.a := fun h ↦ hvQ (by simp [NormalizedMatchingData.Q_eq, h])
      simp [hune, hvne]
  · have huniq_p : ∀ z ∈ D.R, z ≠ p → D.w D.a z = 0 := by
      intro z hz hzp
      by_contra hne0
      have haz1 : D.w D.a z = 1 := (hAz_val z hz).resolve_left hne0
      apply hall_bcd
      intro r hr
      by_cases hrq : r = q
      · rw [hrq]
        by_cases hu10 : D.w D.a u₁ = 0
        · exact hforce_z q hqR ⟨p, hpR, hpq, hap⟩ ⟨u₁, hu₁R, hu₁q, hu10⟩
        · have hau1 : D.w D.a u₁ = 1 := (hAz_val u₁ hu₁R).resolve_left hu10
          have h1 := D.six_eqs hu₁R hqR hu₁q
          have h2 := D.six_eqs hqR hu₁R hu₁q.symm
          rw [hau1, h1u.1, h1u.2.1, hδ0] at h1
          rw [haq, h1u.1, h1u.2.1, h1u.2.2, hδ0] at h2
          simp only [zero_add, add_zero] at h1 h2
          refine ⟨?_, ?_, ?_⟩
          · rcases h1.2.2.1 with a1 | a1 <;> rcases h2.2.2.2.2.1 with a2 | a2 <;> linarith
          · rcases h1.2.2.2.1 with a1 | a1 <;> rcases h2.2.1 with a2 | a2 <;> linarith
          · rcases h1.2.2.2.2.2 with a1 | a1 <;> rcases h1.2.1 with a2 | a2 <;> linarith
      · by_cases hrp : r = p
        · rw [hrp]; exact hforce_z p hpR ⟨z, hz, hzp, haz1⟩ ⟨q, hqR, hpq.symm, haq⟩
        · exact hother r hr hrp hrq
    have hbcd_other : ∀ z ∈ D.R, z ≠ p → D.w D.b z = 0 ∧ D.w D.c z = 0 ∧ D.w D.d z = 0 := by
      intro z hz hzp
      by_cases hzq : z = q
      · rw [hzq]; exact hforce_z q hqR ⟨p, hpR, hpq, hap⟩ ⟨u₁, hu₁R, hu₁q, huniq_p u₁ hu₁R hu₁p⟩
      · exact hother z hz hzp hzq
    have hq0 := hbcd_other q hqR hpq.symm
    have hpb : D.w D.b p = 0 := by
      have h1 := (D.six_eqs hpR hqR hpq).1; have h2 := (D.six_eqs hpR hqR hpq).2.2.2.2.1
      rw [hq0.2.2] at h1; rw [hq0.2.1] at h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
    have hpd : D.w D.d p = 0 := by
      have h1 := (D.six_eqs hqR hpR hpq.symm).1; have h2 := (D.six_eqs hqR hpR hpq.symm).2.2.2.2.2
      rw [hq0.1] at h1; rw [haq, hδ0] at h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
    have hpc : D.w D.c p = 1 := by
      have h1 := (D.six_eqs hpR hqR hpq).2.1
      rw [hq0.2.2] at h1
      rcases h1 with h0 | h1
      · exfalso; apply hall_bcd; intro z hz
        by_cases hzp : z = p
        · subst hzp; exact ⟨hpb, by linarith, hpd⟩
        · exact hbcd_other z hz hzp
      · linarith
    have hpQ : p ∉ D.Q := (mem_sdiff.mp hpR).2
    have hpa : D.a ≠ p := fun h ↦ hpQ (by simp [NormalizedMatchingData.Q_eq, h.symm])
    have hpb_ne : D.b ≠ p := fun h ↦ hpQ (by simp [NormalizedMatchingData.Q_eq, h.symm])
    have hpc_ne : D.c ≠ p := fun h ↦ hpQ (by simp [NormalizedMatchingData.Q_eq, h.symm])
    have hpd_ne : D.d ≠ p := fun h ↦ hpQ (by simp [NormalizedMatchingData.Q_eq, h.symm])
    refine isMatchingDegreeOneClass_of_tri_pot D.hbit D.a D.c p (fun _ ↦ 0)
      D.hac hpc_ne hpa (by simp)
      (symm_pot_check D (fun _ ↦ 0) _
        (fun u v ↦ by refine if_congr (tri_symm D.a D.c p u v) rfl rfl) ?_ ?_ ?_)
    · intro u huQ v hvQ huv
      simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton] at huQ hvQ
      rcases huQ with rfl | rfl | rfl | rfl <;> rcases hvQ with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl huv
      all_goals
        simp [D.hsym D.b D.a, D.hsym D.c D.a, D.hsym D.d D.a, D.hsym D.c D.b, D.hsym D.d D.b,
          D.hsym D.d D.c, D.hw_ab, D.hw_ac, D.hw_ad, D.hw_bc, D.hw_bd, D.hw_cd, hδ0,
          D.hac, D.hbc, D.hab.symm, D.hac.symm, D.had.symm, D.hcd.symm,
          hpa, hpb_ne, hpc_ne, hpd_ne]
    · intro u huQ v hvR
      have hvQ := (mem_sdiff.mp hvR).2
      have hvne : v ≠ D.a ∧ v ≠ D.b ∧ v ≠ D.c ∧ v ≠ D.d := by
        simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton, not_or] at hvQ; exact hvQ
      simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton] at huQ
      rcases huQ with rfl | rfl | rfl | rfl
      · by_cases hvp : v = p
        · subst hvp; simp [hap]
        · simp [huniq_p v hvR hvp, hvne.1, hvne.2.2.1, hvp]
      · by_cases hvp : v = p
        · subst hvp; simp [hpb, D.hab.symm, D.hbc, hpb_ne]
        · simp [(hbcd_other v hvR hvp).1, D.hab.symm, D.hbc, hpb_ne]
      · by_cases hvp : v = p
        · subst hvp; simp [hpc]
        · simp [(hbcd_other v hvR hvp).2.1, D.hac.symm, hvp, hvne.1, hvne.2.2.1]
      · by_cases hvp : v = p
        · subst hvp; simp [hpd, D.had.symm, D.hcd.symm, hpd_ne]
        · simp [(hbcd_other v hvR hvp).2.2, D.had.symm, D.hcd.symm, hpd_ne]
    · intro u huR v hvR _
      have huQ := (mem_sdiff.mp huR).2; have hvQ := (mem_sdiff.mp hvR).2
      rw [D.hwR u v huQ hvQ]
      have hune : u ≠ D.a ∧ u ≠ D.c :=
        ⟨fun h ↦ huQ (by simp [NormalizedMatchingData.Q_eq, h]),
         fun h ↦ huQ (by simp [NormalizedMatchingData.Q_eq, h])⟩
      have hvne : v ≠ D.a ∧ v ≠ D.c :=
        ⟨fun h ↦ hvQ (by simp [NormalizedMatchingData.Q_eq, h]),
         fun h ↦ hvQ (by simp [NormalizedMatchingData.Q_eq, h])⟩
      simp [hune.1, hune.2, hvne.1, hvne.2]

private theorem classify_nonconst_A_d1 {n : ℕ} (D : NormalizedMatchingData n)
    {p q u₁ : Fin (2 * n)} (hpR : p ∈ D.R) (hqR : q ∈ D.R) (hu₁R : u₁ ∈ D.R)
    (hpq : p ≠ q) (hu₁p : u₁ ≠ p) (hu₁q : u₁ ≠ q) (hδ1 : D.δ = 1)
    (hap' : D.w D.a p = 1 / 2) (haq' : D.w D.a q = -1 / 2)
    (hother' : ∀ z ∈ D.R, z ≠ p → z ≠ q →
      D.w D.b z = 1 / 2 ∧ D.w D.c z = 1 / 2 ∧ D.w D.d z = -1 / 2)
    (hAz' : ∀ z ∈ D.R, D.w D.a z = -1 / 2 ∨ D.w D.a z = 1 / 2)
    (hforce_z' : ∀ z ∈ D.R,
      (∃ r₁ ∈ D.R, r₁ ≠ z ∧ D.w D.a r₁ = 1 / 2) →
      (∃ r₂ ∈ D.R, r₂ ≠ z ∧ D.w D.a r₂ = -1 / 2) →
      D.w D.b z = 1 / 2 ∧ D.w D.c z = 1 / 2 ∧ D.w D.d z = -1 / 2) :
    IsMatchingDegreeOneClass D.f := by
  classical
  let φ : Fin (2 * n) → ℝ := fun z ↦
    if z = D.a then 1 / 2 else if z = D.b then 1 / 2 else if z = D.c then 1 / 2
    else if z = D.d then -1 / 2 else 0
  have hφ1 : ∑ u : Fin (2 * n), φ u = 1 := by rw [D.sum_pot_Q]; norm_num
  by_cases hall_bcd : ∀ z ∈ D.R, D.w D.b z = 1 / 2 ∧ D.w D.c z = 1 / 2 ∧ D.w D.d z = -1 / 2
  · let S : Finset (Fin (2 * n)) := insert D.b (D.R.filter fun z ↦ D.w D.a z = -1 / 2)
    refine isMatchingDegreeOneClass_of_star_neg_pot D.hbit D.a S φ
      (by simp [S, NormalizedMatchingData.R_eq, NormalizedMatchingData.Q_eq, D.hab]) hφ1
      (symm_pot_check D φ _
        (fun _ _ ↦ by refine if_congr ?_ rfl rfl; exact or_comm) ?_ ?_ ?_)
    · intro u huQ v hvQ huv
      simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton] at huQ hvQ
      rcases huQ with rfl | rfl | rfl | rfl <;> rcases hvQ with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl huv
      all_goals
        simp [φ, S, NormalizedMatchingData.R_eq, NormalizedMatchingData.Q_eq, D.hsym D.b D.a,
          D.hsym D.c D.a, D.hsym D.d D.a, D.hsym D.c D.b, D.hsym D.d D.b, D.hsym D.d D.c,
          D.hw_ab, D.hw_ac, D.hw_ad, D.hw_bc, D.hw_bd, D.hw_cd, hδ1, D.hab, D.hac, D.had,
          D.hbc, D.hbd, D.hcd, D.hab.symm, D.hac.symm, D.had.symm, D.hbc.symm, D.hbd.symm,
          D.hcd.symm]; norm_num
    · intro u huQ v hvR
      have hvQ := (mem_sdiff.mp hvR).2
      have hvne : v ≠ D.a ∧ v ≠ D.b ∧ v ≠ D.c ∧ v ≠ D.d := by
        simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton, not_or] at hvQ; exact hvQ
      simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton] at huQ
      rcases huQ with rfl | rfl | rfl | rfl
      · rcases hAz' v hvR with hm | hp
        · simp [φ, S, hvR, hvne.1, hvne.2.1, hvne.2.2.1, hvne.2.2.2, hm]; norm_num
        · simp [φ, S, hvR, hvne.1, hvne.2.1, hvne.2.2.1, hvne.2.2.2, hp]; norm_num
      · simp [φ, S, (hall_bcd v hvR).1, D.hab.symm, hvne.1, hvne.2.1, hvne.2.2.1, hvne.2.2.2]
      · simp [φ, S, (hall_bcd v hvR).2.1, D.hac.symm, D.hbc.symm, hvne.1, hvne.2.1, hvne.2.2.1,
          hvne.2.2.2]
      · simp [φ, S, (hall_bcd v hvR).2.2, D.had.symm, D.hbd.symm, D.hcd.symm, hvne.1, hvne.2.1,
          hvne.2.2.1, hvne.2.2.2]
    · intro u huR v hvR _
      have huQ := (mem_sdiff.mp huR).2; have hvQ := (mem_sdiff.mp hvR).2
      rw [D.hwR u v huQ hvQ]
      have hune : u ≠ D.a ∧ u ≠ D.b ∧ u ≠ D.c ∧ u ≠ D.d := by
        simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton, not_or] at huQ; exact huQ
      have hvne : v ≠ D.a ∧ v ≠ D.b ∧ v ≠ D.c ∧ v ≠ D.d := by
        simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton, not_or] at hvQ; exact hvQ
      simp [φ, hune.1, hune.2.1, hune.2.2.1, hune.2.2.2, hvne.1, hvne.2.1, hvne.2.2.1, hvne.2.2.2]
  · have huniq_q : ∀ z ∈ D.R, z ≠ q → D.w D.a z = 1 / 2 := by
      intro z hz hzq
      by_contra hne1
      have hazm : D.w D.a z = -1 / 2 := (hAz' z hz).resolve_right hne1
      apply hall_bcd
      intro r hr
      by_cases hrp : r = p
      · rw [hrp]
        by_cases hu1p : D.w D.a u₁ = 1 / 2
        · exact hforce_z' p hpR ⟨u₁, hu₁R, hu₁p, hu1p⟩ ⟨q, hqR, hpq.symm, haq'⟩
        · have hau1 : D.w D.a u₁ = -1 / 2 := (hAz' u₁ hu₁R).resolve_right hu1p
          have h1 := D.six_eqs hu₁R hpR hu₁p; have h2 := D.six_eqs hpR hu₁R hu₁p.symm
          have h1u' := hother' u₁ hu₁R hu₁p hu₁q
          rw [hau1, h1u'.1, h1u'.2.1, hδ1] at h1
          rw [hap', h1u'.1, h1u'.2.1, h1u'.2.2, hδ1] at h2
          refine ⟨?_, ?_, ?_⟩
          · rcases h1.2.2.1 with a1 | a1 <;> rcases h2.1 with a2 | a2 <;> linarith
          · rcases h1.2.2.2.1 with a1 | a1 <;> rcases h1.2.2.2.2.1 with a2 | a2 <;> linarith
          · rcases h1.1 with a1 | a1 <;> rcases h1.2.1 with a2 | a2 <;> linarith
      · by_cases hrq : r = q
        · rw [hrq]; exact hforce_z' q hqR ⟨p, hpR, hpq, hap'⟩ ⟨z, hz, hzq, hazm⟩
        · exact hother' r hr hrp hrq
    have hbcd_other : ∀ z ∈ D.R, z ≠ q →
        D.w D.b z = 1 / 2 ∧ D.w D.c z = 1 / 2 ∧ D.w D.d z = -1 / 2 := by
      intro z hz hzq
      by_cases hzp : z = p
      · rw [hzp]
        exact hforce_z' p hpR ⟨u₁, hu₁R, hu₁p, huniq_q u₁ hu₁R hu₁q⟩ ⟨q, hqR, hpq.symm, haq'⟩
      · exact hother' z hz hzp hzq
    have hp0 := hbcd_other p hpR hpq
    have hqc : D.w D.c q = 1 / 2 := by
      have h1 := (D.six_eqs hqR hpR hpq.symm).2.1; have h2 := (D.six_eqs hpR hqR hpq).2.2.2.1
      rw [hp0.2.2] at h1; rw [hap'] at h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
    have hqd : D.w D.d q = -1 / 2 := by
      have h1 := (D.six_eqs hpR hqR hpq).2.2.2.2.2; have h2 := (D.six_eqs hpR hqR hpq).2.1
      rw [hap', hδ1] at h1; rw [hp0.2.1] at h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
    have hqb : D.w D.b q = -1 / 2 := by
      have h1 := (D.six_eqs hqR hpR hpq.symm).1; rw [hp0.2.2] at h1
      rcases h1 with h1 | h1
      · linarith
      · exfalso; apply hall_bcd; intro z hz
        by_cases hzq : z = q
        · subst hzq; exact ⟨by linarith, hqc, hqd⟩
        · exact hbcd_other z hz hzq
    have hqQ : q ∉ D.Q := (mem_sdiff.mp hqR).2
    have hqa : D.a ≠ q := fun h ↦ hqQ (by simp [NormalizedMatchingData.Q_eq, h.symm])
    have hqb_ne : D.b ≠ q := fun h ↦ hqQ (by simp [NormalizedMatchingData.Q_eq, h.symm])
    have hqc_ne : D.c ≠ q := fun h ↦ hqQ (by simp [NormalizedMatchingData.Q_eq, h.symm])
    have hqd_ne : D.d ≠ q := fun h ↦ hqQ (by simp [NormalizedMatchingData.Q_eq, h.symm])
    refine isMatchingDegreeOneClass_of_tri_neg_pot D.hbit D.a D.b q φ D.hab hqb_ne hqa hφ1
      (symm_pot_check D φ _
        (fun u v ↦ by refine if_congr (tri_symm D.a D.b q u v) rfl rfl) ?_ ?_ ?_)
    · intro u huQ v hvQ huv
      simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton] at huQ hvQ
      rcases huQ with rfl | rfl | rfl | rfl <;> rcases hvQ with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl huv
      all_goals
        simp [φ, D.hsym D.b D.a, D.hsym D.c D.a, D.hsym D.d D.a, D.hsym D.c D.b, D.hsym D.d D.b,
          D.hsym D.d D.c, D.hw_ab, D.hw_ac, D.hw_ad, D.hw_bc, D.hw_bd, D.hw_cd, hδ1, D.hab,
          D.hab.symm, D.hac.symm, D.had.symm, D.hbc.symm, D.hbd.symm, D.hcd.symm,
          hqa, hqb_ne, hqc_ne, hqd_ne]; norm_num
    · intro u huQ v hvR
      have hvQ := (mem_sdiff.mp hvR).2
      have hvne : v ≠ D.a ∧ v ≠ D.b ∧ v ≠ D.c ∧ v ≠ D.d := by
        simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton, not_or] at hvQ; exact hvQ
      simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton] at huQ
      rcases huQ with rfl | rfl | rfl | rfl
      · by_cases hvq : v = q
        · subst hvq; simp [φ, haq', hvne.1, hvne.2.1, hvne.2.2.1, hvne.2.2.2]; norm_num
        · simp [φ, huniq_q v hvR hvq, hvne.1, hvne.2.1, hvne.2.2.1, hvne.2.2.2, hvq]
      · by_cases hvq : v = q
        · subst hvq; simp [φ, hqb, D.hab.symm, hvne.1, hvne.2.1, hvne.2.2.1, hvne.2.2.2]; norm_num
        · simp [φ, (hbcd_other v hvR hvq).1, D.hab.symm, hvne.1, hvne.2.1, hvne.2.2.1,
            hvne.2.2.2, hvq]
      · by_cases hvq : v = q
        · subst hvq; simp [φ, hqc, D.hac.symm, D.hbc.symm, hvne.1, hvne.2.1, hvne.2.2.1,
            hvne.2.2.2, hqc_ne]
        · simp [φ, (hbcd_other v hvR hvq).2.1, D.hac.symm, D.hbc.symm, hvne.1, hvne.2.1,
            hvne.2.2.1, hvne.2.2.2, hqc_ne]
      · by_cases hvq : v = q
        · subst hvq; simp [φ, hqd, D.had.symm, D.hbd.symm, D.hcd.symm, hvne.1, hvne.2.1,
            hvne.2.2.1, hvne.2.2.2, hqd_ne]
        · simp [φ, (hbcd_other v hvR hvq).2.2, D.had.symm, D.hbd.symm, D.hcd.symm, hvne.1,
            hvne.2.1, hvne.2.2.1, hvne.2.2.2, hqd_ne]
    · intro u huR v hvR _
      have huQ := (mem_sdiff.mp huR).2; have hvQ := (mem_sdiff.mp hvR).2
      rw [D.hwR u v huQ hvQ]
      have hune : u ≠ D.a ∧ u ≠ D.b ∧ u ≠ D.c ∧ u ≠ D.d := by
        simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton, not_or] at huQ; exact huQ
      have hvne : v ≠ D.a ∧ v ≠ D.b ∧ v ≠ D.c ∧ v ≠ D.d := by
        simp only [NormalizedMatchingData.Q_eq, mem_insert, mem_singleton, not_or] at hvQ; exact hvQ
      simp [φ, hune.1, hune.2.1, hune.2.2.1, hune.2.2.2, hvne.1, hvne.2.1, hvne.2.2.1, hvne.2.2.2]

private theorem classify_nonconst_A {n : ℕ} (D : NormalizedMatchingData n) (hn4 : 4 ≤ n)
    (hA : ∃ x ∈ D.R, ∃ y ∈ D.R, D.w D.a x ≠ D.w D.a y) :
    IsMatchingDegreeOneClass D.f := by
  classical
  have hR4 : 4 ≤ D.R.card := by rw [D.card_R]; omega
  obtain ⟨x₀, hx₀, y₀, hy₀, hneA⟩ := hA
  have hx₀y₀ : x₀ ≠ y₀ := fun h ↦ hneA (by rw [h])
  have hR3 : 2 ≤ ((D.R.erase x₀).erase y₀).card := by
    rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hx₀y₀.symm, hy₀⟩),
      Finset.card_erase_of_mem hx₀]; omega
  obtain ⟨z₁, hz₁, _, _, _⟩ := Finset.one_lt_card.mp (by omega : 1 < ((D.R.erase x₀).erase y₀).card)
  have hz₁R : z₁ ∈ D.R := Finset.erase_subset _ _ (Finset.erase_subset _ _ hz₁)
  have hz₁x : z₁ ≠ x₀ := (mem_erase.mp (Finset.erase_subset _ _ hz₁)).1
  have hz₁y : z₁ ≠ y₀ := (mem_erase.mp hz₁).1
  have hdiff1 : D.w D.a x₀ - D.w D.a y₀ = 1 ∨ D.w D.a y₀ - D.w D.a x₀ = 1 := by
    have h1 := (D.six_eqs hx₀ hz₁R hz₁x.symm).2.2.2.1
    have h2 := (D.six_eqs hy₀ hz₁R hz₁y.symm).2.2.2.1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (by linarith) hneA
    · right; linarith
    · left; linarith
    · exact absurd (by linarith) hneA
  obtain ⟨p, hpR, q, hqR, hpqA⟩ : ∃ p ∈ D.R, ∃ q ∈ D.R, D.w D.a p = D.w D.a q + 1 := by
    rcases hdiff1 with h | h
    · exact ⟨x₀, hx₀, y₀, hy₀, by linarith⟩
    · exact ⟨y₀, hy₀, x₀, hx₀, by linarith⟩
  have hpq : p ≠ q := fun h ↦ by rw [h] at hpqA; linarith
  set α := D.w D.a q
  have hap : D.w D.a p = α + 1 := hpqA
  have haq : D.w D.a q = α := rfl
  have hother : ∀ z ∈ D.R, z ≠ p → z ≠ q →
      D.w D.b z = -α ∧ D.w D.c z = -α ∧ D.w D.d z = -α - D.δ := by
    intro z hz hzp hzq
    have h1 := D.six_eqs hpR hz hzp.symm; have h2 := D.six_eqs hqR hz hzq.symm
    rw [hap] at h1; rw [haq] at h2
    refine ⟨?_, ?_, ?_⟩
    · rcases h1.2.2.1 with h1' | h1' <;> rcases h2.2.2.1 with h2' | h2' <;> linarith
    · rcases h1.2.2.2.1 with h1' | h1' <;> rcases h2.2.2.2.1 with h2' | h2' <;> linarith
    · rcases h1.2.2.2.2.2 with h1' | h1' <;> rcases h2.2.2.2.2.2 with h2' | h2' <;> linarith
  have hRpq : 2 ≤ ((D.R.erase p).erase q).card := by
    rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hpq.symm, hqR⟩),
      Finset.card_erase_of_mem hpR]; omega
  obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < ((D.R.erase p).erase q).card)
  have hu₁R : u₁ ∈ D.R := Finset.erase_subset _ _ (Finset.erase_subset _ _ hu₁)
  have hu₂R : u₂ ∈ D.R := Finset.erase_subset _ _ (Finset.erase_subset _ _ hu₂)
  have hu₁p : u₁ ≠ p := (mem_erase.mp (Finset.erase_subset _ _ hu₁)).1
  have hu₁q : u₁ ≠ q := (mem_erase.mp hu₁).1
  have hu₂p : u₂ ≠ p := (mem_erase.mp (Finset.erase_subset _ _ hu₂)).1
  have hu₂q : u₂ ≠ q := (mem_erase.mp hu₂).1
  have h1u := hother u₁ hu₁R hu₁p hu₁q; have h2u := hother u₂ hu₂R hu₂p hu₂q
  have hαδ : 2 * α + D.δ = 0 := by
    have h6u := D.six_eqs hu₁R hu₂R hu12
    rw [h1u.1, h1u.2.1, h2u.2.2] at h6u
    rcases h6u.1 with h1 | h1 <;> rcases h6u.2.1 with h2 | h2 <;> linarith
  have hAz_val : ∀ z ∈ D.R, D.w D.a z = α ∨ D.w D.a z = α + 1 := by
    intro z hz
    by_cases hzu : z = u₁
    · have h1 := (D.six_eqs hz hu₂R (by rw [hzu]; exact hu12)).2.2.1
      rw [h2u.1] at h1; rcases h1 with h1 | h1 <;> [left; right] <;> linarith
    · have h1 := (D.six_eqs hz hu₁R hzu).2.2.1
      rw [h1u.1] at h1; rcases h1 with h1 | h1 <;> [left; right] <;> linarith
  have hforce_z : ∀ z ∈ D.R,
      (∃ r₁ ∈ D.R, r₁ ≠ z ∧ D.w D.a r₁ = α + 1) → (∃ r₂ ∈ D.R, r₂ ≠ z ∧ D.w D.a r₂ = α) →
      D.w D.b z = -α ∧ D.w D.c z = -α ∧ D.w D.d z = -α - D.δ := by
    rintro z hz ⟨r₁, hr₁, hr₁z, har₁⟩ ⟨r₂, hr₂, hr₂z, har₂⟩
    have h1 := D.six_eqs hr₁ hz hr₁z; have h2 := D.six_eqs hr₂ hz hr₂z
    rw [har₁] at h1; rw [har₂] at h2
    refine ⟨?_, ?_, ?_⟩
    · rcases h1.2.2.1 with h1' | h1' <;> rcases h2.2.2.1 with h2' | h2' <;> linarith
    · rcases h1.2.2.2.1 with h1' | h1' <;> rcases h2.2.2.2.1 with h2' | h2' <;> linarith
    · rcases h1.2.2.2.2.2 with h1' | h1' <;> rcases h2.2.2.2.2.2 with h2' | h2' <;> linarith
  rcases D.hδ with hδ0 | hδ1
  · have hα0 : α = 0 := by linarith
    rw [hα0] at hAz_val hap haq; rw [hα0, hδ0] at hother hforce_z
    simp only [neg_zero, sub_zero, zero_add] at hother hAz_val hforce_z hap haq
    exact classify_nonconst_A_d0 D hpR hqR hu₁R hpq hu₁p hu₁q hδ0 hap haq hother hAz_val hforce_z
  · have hαh : α = -1 / 2 := by linarith
    exact classify_nonconst_A_d1 D hpR hqR hu₁R hpq hu₁p hu₁q hδ1 (by linarith) hαh
      (fun z hz hzp hzq ↦ by
        have := hother z hz hzp hzq; exact ⟨by linarith, by linarith, by linarith⟩)
      (fun z hz ↦ by rcases hAz_val z hz with h | h <;> [left; right] <;> linarith)
      (fun z hz ⟨r₁, hr₁, hr₁z, h1⟩ ⟨r₂, hr₂, hr₂z, h2⟩ ↦ by
        have := hforce_z z hz ⟨r₁, hr₁, hr₁z, by linarith⟩ ⟨r₂, hr₂, hr₂z, by linarith⟩
        exact ⟨by linarith, by linarith, by linarith⟩)

private theorem classify_normalized {n : ℕ} (D : NormalizedMatchingData n) (hn3 : 3 ≤ n) :
    IsMatchingDegreeOneClass D.f := by
  by_cases hn : n = 3
  · exact classify_n3 D hn
  · have hn4 : 4 ≤ n := by omega
    by_cases hconst :
        (∀ x ∈ D.R, ∀ y ∈ D.R, D.w D.a x = D.w D.a y) ∧
        (∀ x ∈ D.R, ∀ y ∈ D.R, D.w D.b x = D.w D.b y) ∧
        (∀ x ∈ D.R, ∀ y ∈ D.R, D.w D.c x = D.w D.c y) ∧
        (∀ x ∈ D.R, ∀ y ∈ D.R, D.w D.d x = D.w D.d y)
    · exact classify_const D hn4 hconst
    · by_cases hA : ∃ x ∈ D.R, ∃ y ∈ D.R, D.w D.a x ≠ D.w D.a y
      · exact classify_nonconst_A D hn4 hA
      · by_cases hC : ∃ x ∈ D.R, ∃ y ∈ D.R, D.w D.c x ≠ D.w D.c y
        · obtain ⟨x, hx, y, hy, hne⟩ := hC
          exact classify_nonconst_A D.symC hn4
            ⟨x, D.symC_R.symm ▸ hx, y, D.symC_R.symm ▸ hy, by
              rw [D.symC_w_a hx, D.symC_w_a hy]; intro heq; exact hne (by linarith)⟩
        · by_cases hB : ∃ x ∈ D.R, ∃ y ∈ D.R, D.w D.b x ≠ D.w D.b y
          · obtain ⟨x, hx, y, hy, hne⟩ := hB
            exact isMatchingDegreeOneClass_not (classify_nonconst_A D.symB hn4
              ⟨x, D.symB_R.symm ▸ hx, y, D.symB_R.symm ▸ hy, by
                rw [D.symB_w_a hx, D.symB_w_a hy]; intro heq; exact hne (by linarith)⟩)
          · have hD : ∃ x ∈ D.R, ∃ y ∈ D.R, D.w D.d x ≠ D.w D.d y := by
              push Not at hA hC hB
              by_contra hD'; push Not at hD'
              exact hconst ⟨hA, hB, hC, hD'⟩
            obtain ⟨x, hx, y, hy, hne⟩ := hD
            exact isMatchingDegreeOneClass_not (classify_nonconst_A D.symD hn4
              ⟨x, D.symD_R.symm ▸ hx, y, D.symD_R.symm ▸ hy, by
                rw [D.symD_w_a hx, D.symD_w_a hy]; intro heq; exact hne (by linarith)⟩)

/-! ## Theorem 4: Classification of Boolean degree-1 functions on `M_{2n}` -/

/-- **Theorem 4 (Classification of Boolean degree-1 functions on perfect matchings `M_{2n}`)**:
A Boolean function `f : TauCeti.PerfectMatching (Fin (2 * n)) → Bool` has degree at most `1`
if and only if it is constant, a dictator (depends only on `M.val v` for a fixed vertex `v`),
or a triangle indicator (or its negation). -/
theorem theorem_4_perfect_matching_degree_one_iff {n : ℕ}
    (f : TauCeti.PerfectMatching (Fin (2 * n)) → Bool) :
    (fun M ↦ Cslib.BitString.bitVal ℝ (f M)) ∈ matchingDegreeOne n ↔
      IsMatchingDegreeOneClass f := by
  classical
  constructor
  · intro hdeg
    by_cases hn0 : n = 0
    · subst hn0
      left
      obtain ⟨M₀⟩ :=
        exists_perfectMatching_of_even (α := Fin (2 * 0)) (m := 0) (Fintype.card_fin _)
      exact ⟨f M₀, fun M ↦ congrArg f (Subtype.ext (Equiv.ext fun x ↦ Fin.elim0 x))⟩
    by_cases hn1 : n = 1
    · subst hn1
      left
      have hcard : Fintype.card (TauCeti.PerfectMatching (Fin (2 * 1))) = 1 := by
        rw [TauCeti.card_perfectMatching _ (Fintype.card_fin _)]; rfl
      have hsub : Subsingleton (TauCeti.PerfectMatching (Fin (2 * 1))) :=
        Fintype.card_le_one_iff_subsingleton.mp hcard.le
      obtain ⟨M₀⟩ := Fintype.card_pos_iff.mp
        (by omega : 0 < Fintype.card (TauCeti.PerfectMatching (Fin (2 * 1))))
      exact ⟨f M₀, fun M ↦ congrArg f (hsub.elim M M₀)⟩
    by_cases hn2 : n = 2
    · subst hn2
      right; left
      let S : Finset (Fin (2 * 2)) := Finset.univ.filter fun y ↦
        ∃ M : TauCeti.PerfectMatching (Fin (2 * 2)), M.val 0 = y ∧ f M = true
      have hinj0 : ∀ M₁ M₂ : TauCeti.PerfectMatching (Fin (2 * 2)),
          M₁.val 0 = M₂.val 0 → M₁ = M₂ := by
        intro M₁ M₂ h0
        have h1 : M₁.val (M₁.val 0) = M₂.val (M₁.val 0) := by
          rw [M₁.apply_apply, h0, M₂.apply_apply]
        refine Subtype.ext (Equiv.ext fun x ↦ ?_)
        by_cases hx0 : x = 0
        · rw [hx0, h0]
        · by_cases hx1 : x = M₁.val 0
          · rw [hx1, h1]
          · have hfin4 : ∀ u v w y₁ y₂ : Fin (2 * 2),
                u ≠ v → u ≠ w → v ≠ w → y₁ ≠ u → y₁ ≠ v → y₁ ≠ w →
                y₂ ≠ u → y₂ ≠ v → y₂ ≠ w → y₁ = y₂ := by decide
            exact hfin4 0 (M₁.val 0) x (M₁.val x) (M₂.val x)
              (M₁.apply_ne 0).symm (Ne.symm hx0) (Ne.symm hx1)
              (fun h ↦ hx1 (by rw [← h, M₁.apply_apply]))
              (fun h ↦ hx0 (M₁.val.injective h)) (M₁.apply_ne x)
              (fun h ↦ hx1 (by rw [h0, ← h, M₂.apply_apply]))
              (fun h ↦ hx0 (M₂.val.injective (h.trans h0))) (M₂.apply_ne x)
      refine ⟨0, S, fun M ↦ ?_⟩
      cases hf : f M
      · symm; rw [decide_eq_false_iff_not]; intro hm
        obtain ⟨M', hM'0, hM't⟩ := (mem_filter.mp hm).2
        rw [hinj0 M' M hM'0, hf] at hM't; exact Bool.noConfusion hM't
      · symm; rw [decide_eq_true_iff]
        exact mem_filter.mpr ⟨mem_univ _, M, rfl, hf⟩
    have hn3 : 3 ≤ n := by omega
    by_cases hconst : ∀ M₀ M₁, f M₀ = f M₁
    · left
      obtain ⟨M₀⟩ :=
        exists_perfectMatching_of_even (α := Fin (2 * n)) (m := n) (Fintype.card_fin _)
      exact ⟨f M₀, fun M ↦ hconst M M₀⟩
    · push Not at hconst
      obtain ⟨M₀, a, c, hac, hMac, hM₀f, hM₀'t⟩ := exists_sensitive_twoSwitch_of_nonconst hconst
      set b := M₀.val a; set d := M₀.val c
      have hab : a ≠ b := (M₀.apply_ne a).symm
      have hcd : c ≠ d := (M₀.apply_ne c).symm
      have had : a ≠ d := fun h ↦ hMac (by change M₀.val a = c; rw [h, M₀.apply_apply])
      have hbc : b ≠ c := hMac
      have hbd : b ≠ d := fun h ↦ hac (M₀.val.injective h)
      obtain ⟨c₀, w₀, hsym₀, _, heval₀⟩ := exists_symm_weight_of_mem_matchingDegreeOne hdeg
      let Q : Finset (Fin (2 * n)) := {a, b, c, d}
      let R : Finset (Fin (2 * n)) := Finset.univ \ Q
      have hΔ1 : (w₀ a c + w₀ b d) - (w₀ a b + w₀ c d) = 1 := by
        have hsw := matchingEvalWeight_twoSwitch c₀ hsym₀ M₀ hac hMac
        rw [← heval₀, ← heval₀, hM₀f, hM₀'t] at hsw
        simpa [Cslib.BitString.bitVal, b, d] using hsw.symm
      have hMab_zero : ∀ M : TauCeti.PerfectMatching (Fin (2 * n)),
          M.val a = b → M.val c = d → matchingEvalWeight c₀ w₀ M = 0 := by
        intro M hMa hMc
        have hsw := matchingEvalWeight_twoSwitch c₀ hsym₀ M hac (by rw [hMa]; exact hbc)
        rw [hMa, hMc, hΔ1] at hsw
        have h1 : matchingEvalWeight c₀ w₀ M = 0 ∨ matchingEvalWeight c₀ w₀ M = 1 := by
          rw [← heval₀]; cases f M <;> simp [Cslib.BitString.bitVal]
        have h2 : matchingEvalWeight c₀ w₀ (matchingTwoSwitch M a c) = 0 ∨
            matchingEvalWeight c₀ w₀ (matchingTwoSwitch M a c) = 1 := by
          rw [← heval₀]; cases f (matchingTwoSwitch M a c) <;> simp [Cslib.BitString.bitVal]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
      have hΔR0 : ∀ x y z t, x ∈ R → y ∈ R → z ∈ R → t ∈ R →
          x ≠ y → x ≠ z → x ≠ t → y ≠ z → y ≠ t → z ≠ t →
          (w₀ x z + w₀ y t) - (w₀ x y + w₀ z t) = 0 := by
        intro x y z t hx hy hz ht hxy hxz hxt hyz hyt hzt
        have hneQ : ∀ u, u ∈ R → u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ u ≠ d := fun u hu ↦ by
          have h := (mem_sdiff.mp hu).2
          simp only [Q, mem_insert, mem_singleton, not_or] at h; exact h
        have hx' := hneQ x hx; have hy' := hneQ y hy
        have hz' := hneQ z hz; have ht' := hneQ t ht
        obtain ⟨M, hM⟩ := exists_matching_with_edges [(a, b), (c, d), (x, y), (z, t)] (by
          simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
            List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
            not_false_eq_true, and_true]
          exact ⟨⟨hab, hac, had, hx'.1.symm, hy'.1.symm, hz'.1.symm, ht'.1.symm⟩,
            ⟨hbc, hbd, hx'.2.1.symm, hy'.2.1.symm, hz'.2.1.symm, ht'.2.1.symm⟩,
            ⟨hcd, hx'.2.2.1.symm, hy'.2.2.1.symm, hz'.2.2.1.symm, ht'.2.2.1.symm⟩,
            ⟨hx'.2.2.2.symm, hy'.2.2.2.symm, hz'.2.2.2.symm, ht'.2.2.2.symm⟩,
            ⟨hxy, hxz, hxt⟩, ⟨hyz, hyt⟩, hzt⟩)
        have hMa : M.val a = b := hM (a, b) (by simp)
        have hMc : M.val c = d := hM (c, d) (by simp)
        have hMx : M.val x = y := hM (x, y) (by simp)
        have hMz : M.val z = t := hM (z, t) (by simp)
        have hM'a : (matchingTwoSwitch M x z).val a = b :=
          (matchingTwoSwitch_apply_other M hxz (hMx ▸ hyz) hx'.1.symm hz'.1.symm
            (hMx ▸ hy'.1.symm) (hMz ▸ ht'.1.symm)).trans hMa
        have hM'c : (matchingTwoSwitch M x z).val c = d :=
          (matchingTwoSwitch_apply_other M hxz (hMx ▸ hyz) hx'.2.2.1.symm hz'.2.2.1.symm
            (hMx ▸ hy'.2.2.1.symm) (hMz ▸ ht'.2.2.1.symm)).trans hMc
        have hsw := matchingEvalWeight_twoSwitch c₀ hsym₀ M hxz (by rw [hMx]; exact hyz)
        rw [hMx, hMz, hMab_zero M hMa hMc, hMab_zero _ hM'a hM'c, sub_self] at hsw
        linarith
      have hRcard : R.card = 2 * n - 4 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ Q), Finset.card_univ, Fintype.card_fin,
          Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
      have hex_φR : ∃ φR : Fin (2 * n) → ℝ,
          ∀ x ∈ R, ∀ y ∈ R, x ≠ y → w₀ x y = φR x + φR y := by
        by_cases hR2 : R.card = 2
        · obtain ⟨r₁, r₂, hr12, hReq⟩ := Finset.card_eq_two.mp hR2
          refine ⟨fun u ↦ if u = r₁ ∨ u = r₂ then w₀ r₁ r₂ / 2 else 0, fun x hx y hy hxy ↦ ?_⟩
          rw [hReq, mem_insert, mem_singleton] at hx hy
          rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
          · exact absurd (hx1.trans hy1.symm) hxy
          · rw [hx1, hy2]; simp
          · rw [hx2, hy1, hsym₀ r₂ r₁]; simp
          · exact absurd (hx2.trans hy2.symm) hxy
        · obtain ⟨r₁, hr₁⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
          obtain ⟨r₂, hr₂⟩ := Finset.card_pos.mp
            (by rw [Finset.card_erase_of_mem hr₁]; omega : 0 < (R.erase r₁).card)
          obtain ⟨r₃, hr₃⟩ := Finset.card_pos.mp
            (by rw [Finset.card_erase_of_mem hr₂, Finset.card_erase_of_mem hr₁]; omega :
              0 < ((R.erase r₁).erase r₂).card)
          have hr₂R : r₂ ∈ R := Finset.erase_subset _ _ hr₂
          have hr₃R : r₃ ∈ R := Finset.erase_subset _ _ (Finset.erase_subset _ _ hr₃)
          have h12 : r₁ ≠ r₂ := (mem_erase.mp hr₂).1.symm
          have h13 : r₁ ≠ r₃ := (mem_erase.mp (Finset.erase_subset _ _ hr₃)).1.symm
          have h23 : r₂ ≠ r₃ := (mem_erase.mp hr₃).1.symm
          let p₁ : ℝ := (w₀ r₁ r₂ + w₀ r₁ r₃ - w₀ r₂ r₃) / 2
          let p₂ : ℝ := (w₀ r₁ r₂ + w₀ r₂ r₃ - w₀ r₁ r₃) / 2
          let p₃ : ℝ := (w₀ r₁ r₃ + w₀ r₂ r₃ - w₀ r₁ r₂) / 2
          let φR : Fin (2 * n) → ℝ := fun u ↦
            if u = r₁ then p₁ else if u = r₂ then p₂ else if u = r₃ then p₃ else w₀ u r₁ - p₁
          refine ⟨φR, fun x hx y hy hxy ↦ ?_⟩
          have h_r1 : ∀ u ∈ R, u ≠ r₁ → w₀ u r₁ = φR u + p₁ := fun u hu hu1 ↦ by
            by_cases hu2 : u = r₂
            · rw [hu2]; simp [φR, h12.symm, p₁, p₂, hsym₀ r₂ r₁]; ring
            · by_cases hu3 : u = r₃
              · rw [hu3]; simp [φR, h13.symm, h23.symm, p₁, p₃, hsym₀ r₃ r₁]; ring
              · simp [φR, hu1, hu2, hu3]
          have h_r2 : ∀ u ∈ R, u ≠ r₂ → w₀ u r₂ = φR u + p₂ := fun u hu hu2 ↦ by
            by_cases hu1 : u = r₁
            · rw [hu1]; simp [φR, p₁, p₂]; ring
            · by_cases hu3 : u = r₃
              · rw [hu3]; simp [φR, h13.symm, h23.symm, p₂, p₃, hsym₀ r₃ r₂]; ring
              · have h0 := hΔR0 u r₁ r₂ r₃ hu hr₁ hr₂R hr₃R hu1 hu2 hu3 h12 h13 h23
                have hu1_eq := h_r1 u hu hu1
                simp only [φR, hu1, hu2, hu3, ↓reduceIte, p₁, p₂, p₃] at hu1_eq ⊢; linarith
          by_cases hx1 : x = r₁
          · rw [hx1, hsym₀ r₁ y, h_r1 y hy (by rw [← hx1]; exact hxy.symm)]; simp [φR]; ring
          · by_cases hy1 : y = r₁
            · rw [hy1, h_r1 x hx hx1]; simp [φR]
            · by_cases hx2 : x = r₂
              · rw [hx2, hsym₀ r₂ y, h_r2 y hy (by rw [← hx2]; exact hxy.symm)]
                simp [φR, h12.symm]; ring
              · by_cases hy2 : y = r₂
                · rw [hy2, h_r2 x hx hx2]; simp [φR, h12.symm]
                · have h0 := hΔR0 x y r₁ r₂ hx hy hr₁ hr₂R hxy hx1 hx2 hy1 hy2 h12
                  have hx1' := h_r1 x hx hx1
                  have hy2' := h_r2 y hy hy2
                  have h12' : w₀ r₁ r₂ = p₁ + p₂ := by simp [p₁, p₂]; ring
                  linarith
      obtain ⟨φR, hφR⟩ := hex_φR
      let pa0 : ℝ := w₀ a b
      let pd0 : ℝ := w₀ b d
      let pc0 : ℝ := w₀ c d - w₀ b d
      let t : ℝ := (w₀ a d - pa0 - pd0) / 2
      let φ : Fin (2 * n) → ℝ := fun u ↦
        if u = a then pa0 + t else if u = b then -t else if u = c then pc0 - t
        else if u = d then pd0 + t else φR u
      let w : Fin (2 * n) → Fin (2 * n) → ℝ := fun u v ↦
        if u = v then 0 else w₀ u v - φ u - φ v
      have hw_sym : ∀ u v, w u v = w v u := fun u v ↦ by
        by_cases huv : u = v
        · subst huv; simp [w]
        · simp [w, huv, Ne.symm huv, hsym₀ u v]; ring
      have hw_diag : ∀ u, w u u = 0 := fun u ↦ by simp [w]
      have hw_R : ∀ x y, x ∉ Q → y ∉ Q → w x y = 0 := fun x y hx hy ↦ by
        by_cases hxy : x = y
        · subst hxy; exact hw_diag x
        · have hx' : x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
            simp only [Q, mem_insert, mem_singleton, not_or] at hx; exact hx
          have hy' : y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ d := by
            simp only [Q, mem_insert, mem_singleton, not_or] at hy; exact hy
          simp only [w, hxy, ↓reduceIte, φ, hx'.1, hx'.2.1, hx'.2.2.1, hx'.2.2.2,
            hy'.1, hy'.2.1, hy'.2.2.1, hy'.2.2.2]
          linarith [hφR x (mem_sdiff.mpr ⟨mem_univ x, hx⟩) y (mem_sdiff.mpr ⟨mem_univ y, hy⟩) hxy]
      have hw_ab : w a b = 0 := by simp [w, φ, hab, hab.symm, pa0]
      have hw_cd : w c d = 0 := by
        simp [w, φ, hcd, hcd.symm, hac.symm, hbc.symm, had.symm, hbd.symm, pc0, pd0]; ring
      have hw_bd : w b d = 0 := by
        simp [w, φ, hbd, hbd.symm, hab.symm, had.symm, hcd.symm, pd0]
      have hw_ad : w a d = 0 := by
        simp [w, φ, had, had.symm, hbd.symm, hcd.symm, pa0, pd0, t]; ring
      have hw_ac : w a c = 1 := by
        simp only [w, φ, hac, hac.symm, ↓reduceIte, hbc.symm, pa0, pc0, pd0]; linarith
      have hc'_zero : c₀ + ∑ u : Fin (2 * n), φ u = 0 := by
        have h0 := hMab_zero M₀ rfl rfl
        rw [matchingEvalWeight_sub_potential c₀ w₀ φ M₀] at h0
        have hsum0 : ∑ u : Fin (2 * n),
            (if u = M₀.val u then (0 : ℝ) else w₀ u (M₀.val u) - φ u - φ (M₀.val u)) = 0 := by
          refine Finset.sum_eq_zero fun u _ ↦ ?_
          change w u (M₀.val u) = 0
          by_cases hua : u = a
          · subst hua; exact hw_ab
          · by_cases hub : u = b
            · subst hub; rw [show M₀.val b = a from M₀.apply_apply a, hw_sym]; exact hw_ab
            · by_cases huc : u = c
              · subst huc; exact hw_cd
              · by_cases hud : u = d
                · subst hud; rw [show M₀.val d = c from M₀.apply_apply c, hw_sym]; exact hw_cd
                · have huQ : u ∉ Q := by simp [Q, hua, hub, huc, hud]
                  have hMuQ : M₀.val u ∉ Q := by
                    simp only [Q, mem_insert, mem_singleton, not_or]
                    exact ⟨fun h ↦ hub (by change u = M₀.val a; rw [← h, M₀.apply_apply]),
                           fun h ↦ hua (M₀.val.injective h),
                           fun h ↦ hud (by change u = M₀.val c; rw [← h, M₀.apply_apply]),
                           fun h ↦ huc (M₀.val.injective h)⟩
                  exact hw_R u (M₀.val u) huQ hMuQ
        simp only [matchingEvalWeight_eq] at h0; linarith
      have hbit : ∀ M, Cslib.BitString.bitVal ℝ (f M) = matchingEvalWeight 0 w M := fun M ↦ by
        rw [heval₀ M, matchingEvalWeight_sub_potential c₀ w₀ φ M, hc'_zero]
      have hδ : w b c = 0 ∨ w b c = 1 := by
        obtain ⟨Mad, hMad⟩ := exists_matching_with_edges [(a, d), (b, c)] (by
          simp only [List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
            List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
            not_false_eq_true, and_true]
          exact ⟨⟨had, hab, hac⟩, ⟨hbd.symm, hcd.symm⟩, hbc⟩)
        have hMa : Mad.val a = d := hMad (a, d) (by simp)
        have hMb : Mad.val b = c := hMad (b, c) (by simp)
        have hMc : Mad.val c = b := by rw [← hMb, Mad.apply_apply]
        have hMd : Mad.val d = a := by rw [← hMa, Mad.apply_apply]
        have hv : matchingEvalWeight 0 w Mad = w b c := by
          simp only [matchingEvalWeight_eq, zero_add]
          rw [← Finset.sum_subset (Finset.subset_univ Q)]
          · rw [Finset.sum_insert (by simp [hab, hac, had]),
              Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd,
              hMa, hMb, hMc, hMd, hw_ad, hw_sym d a, hw_ad, hw_sym c b]; ring
          · intro u _ hu
            have hMuQ : Mad.val u ∉ Q := by
              simp only [Q, mem_insert, mem_singleton, not_or] at hu ⊢
              exact ⟨fun h ↦ hu.2.2.2 (Mad.val.injective (h.trans hMd.symm)),
                     fun h ↦ hu.2.2.1 (Mad.val.injective (h.trans hMc.symm)),
                     fun h ↦ hu.2.1 (Mad.val.injective (h.trans hMb.symm)),
                     fun h ↦ hu.1 (Mad.val.injective (h.trans hMa.symm))⟩
            exact hw_R u (Mad.val u) hu hMuQ
        rw [← hv, ← hbit Mad]; cases f Mad <;> simp [Cslib.BitString.bitVal]
      let D : NormalizedMatchingData n :=
        { a := a, b := b, c := c, d := d, hab := hab, hac := hac, had := had, hbc := hbc,
          hbd := hbd, hcd := hcd, δ := w b c, hδ := hδ, w := w, hsym := hw_sym, hdiag := hw_diag,
          hwR := hw_R, hw_ab := hw_ab, hw_cd := hw_cd, hw_bd := hw_bd, hw_ad := hw_ad,
          hw_ac := hw_ac, hw_bc := rfl, f := f, hbit := hbit }
      exact classify_normalized D hn3
  · -- Reverse direction
    rintro (⟨b, hb⟩ | ⟨v, S, hS⟩ | ⟨u, v, r, neg, h1, h2, h3, htri⟩)
    · have heq : (fun M ↦ Cslib.BitString.bitVal ℝ (f M)) =
          Cslib.BitString.bitVal ℝ b • (fun _ ↦ (1 : ℝ)) := by funext M; simp [hb M]
      rw [heq]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_union_left _ (Set.mem_singleton _)))
    · have heq : (fun M ↦ Cslib.BitString.bitVal ℝ (f M)) =
          ∑ u ∈ S, matchingEdgeIndicator v u := by
        funext M; rw [Finset.sum_apply, hS M]
        by_cases hm : M.val v ∈ S
        · rw [Finset.sum_eq_single (M.val v)]
          · simp [matchingEdgeIndicator_apply, hm, Cslib.BitString.bitVal]
          · intro u _ hu; simp [matchingEdgeIndicator_apply, Ne.symm hu]
          · intro h; exact absurd hm h
        · have h0 : ∑ u ∈ S, matchingEdgeIndicator v u M = 0 :=
            Finset.sum_eq_zero fun u hu ↦ by
              simp [matchingEdgeIndicator_apply, show M.val v ≠ u from fun heq ↦ hm (heq ▸ hu)]
          simp [h0, hm, Cslib.BitString.bitVal]
      rw [heq]
      exact Submodule.sum_mem _ fun u _ ↦
        Submodule.subset_span (Set.mem_union_right _ ⟨v, u, rfl⟩)
    · have hbase : (fun M : TauCeti.PerfectMatching (Fin (2 * n)) ↦
          Cslib.BitString.bitVal ℝ (decide (M.val u = v ∨ M.val v = r ∨ M.val r = u))) =
          matchingEdgeIndicator u v + matchingEdgeIndicator v r + matchingEdgeIndicator r u := by
        funext M; simp only [Pi.add_apply, matchingEdgeIndicator_apply]
        by_cases he1 : M.val u = v
        · have hv : M.val v = u := by rw [← he1, M.apply_apply]
          have h2' : M.val v ≠ r := by rw [hv]; exact h3
          have h3' : M.val r ≠ u := fun h ↦ h2.symm (M.val.injective (h.trans hv.symm))
          simp [he1, h2', h3', Cslib.BitString.bitVal]
        · by_cases he2 : M.val v = r
          · have hr : M.val r = v := by rw [← he2, M.apply_apply]
            have h3' : M.val r ≠ u := by rw [hr]; exact h1.symm
            simp [he1, he2, h3', Cslib.BitString.bitVal]
          · by_cases he3 : M.val r = u <;> simp [he1, he2, he3, Cslib.BitString.bitVal]
      have hmem_base : (fun M : TauCeti.PerfectMatching (Fin (2 * n)) ↦
          Cslib.BitString.bitVal ℝ (decide (M.val u = v ∨ M.val v = r ∨ M.val r = u))) ∈
          matchingDegreeOne n := by
        rw [hbase]
        exact Submodule.add_mem _
          (Submodule.add_mem _
            (Submodule.subset_span (Set.mem_union_right _ ⟨u, v, rfl⟩))
            (Submodule.subset_span (Set.mem_union_right _ ⟨v, r, rfl⟩)))
          (Submodule.subset_span (Set.mem_union_right _ ⟨r, u, rfl⟩))
      cases neg
      · have heq : (fun M ↦ Cslib.BitString.bitVal ℝ (f M)) = fun M ↦
            Cslib.BitString.bitVal ℝ (decide (M.val u = v ∨ M.val v = r ∨ M.val r = u)) := by
          funext M; simp [htri M]
        rw [heq]; exact hmem_base
      · have heq : (fun M ↦ Cslib.BitString.bitVal ℝ (f M)) = (fun _ ↦ (1 : ℝ)) - fun M ↦
            Cslib.BitString.bitVal ℝ (decide (M.val u = v ∨ M.val v = r ∨ M.val r = u)) := by
          funext M; simp only [htri M, Pi.sub_apply]
          cases decide (M.val u = v ∨ M.val v = r ∨ M.val r = u) <;>
            simp [Cslib.BitString.bitVal]
        rw [heq]
        exact Submodule.sub_mem _
          (Submodule.subset_span (Set.mem_union_left _ (Set.mem_singleton _))) hmem_base

/-! ## Non-vacuity witnesses for all three degree-1 classes on `M_{2n}` -/

/-- Non-vacuity witness: a non-trivial dictator `M ↦ decide (M.val 0 = 1)` on `M_6` has degree 1
and sensitivity at most 1. -/
theorem perfectMatching_dictator_witness :
    let f : TauCeti.PerfectMatching (Fin (2 * 3)) → Bool := fun M ↦ decide (M.val 0 = 1)
    (fun M ↦ Cslib.BitString.bitVal ℝ (f M)) ∈ matchingDegreeOne 3 ∧
      IsMatchingDictator f ∧ matchingSensitivity f ≤ 1 := by
  intro f
  have hdict : IsMatchingDictator f := ⟨0, {1}, fun M ↦ by simp [f]⟩
  have hdeg : (fun M ↦ Cslib.BitString.bitVal ℝ (f M)) ∈ matchingDegreeOne 3 :=
    (theorem_4_perfect_matching_degree_one_iff f).mpr (Or.inr (Or.inl hdict))
  exact ⟨hdeg, hdict, matchingSensitivity_le_one_of_degree_one f hdeg⟩

/-- Non-vacuity witness: the triangle indicator on `{0, 1, 2}` in `M_6` has degree 1 and
sensitivity at most 1. -/
theorem perfectMatching_triangle_witness :
    let f : TauCeti.PerfectMatching (Fin (2 * 3)) → Bool :=
      fun M ↦ decide (M.val 0 = 1 ∨ M.val 1 = 2 ∨ M.val 2 = 0)
    (fun M ↦ Cslib.BitString.bitVal ℝ (f M)) ∈ matchingDegreeOne 3 ∧
      IsMatchingTriangle f ∧ matchingSensitivity f ≤ 1 := by
  intro f
  have htri : IsMatchingTriangle f :=
    ⟨0, 1, 2, false, by decide, by decide, by decide, fun M ↦ by simp [f]⟩
  have hdeg : (fun M ↦ Cslib.BitString.bitVal ℝ (f M)) ∈ matchingDegreeOne 3 :=
    (theorem_4_perfect_matching_degree_one_iff f).mpr (Or.inr (Or.inr htri))
  exact ⟨hdeg, htri, matchingSensitivity_le_one_of_degree_one f hdeg⟩

end Papers.lipics_itcs_2021_87
