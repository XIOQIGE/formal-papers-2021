/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Coopman, Zachary Hamaker,
   "Involutions under Bruhat order and labeled Motzkin paths", arXiv:2106.06021v1,
   https://arxiv.org/abs/2106.06021v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Coxeter.InvolutionBruhatGraded
public import Papers.arxiv_2106_06021.Biane
public import Papers.arxiv_2106_06021.EthiopianBijection
public import Papers.arxiv_2106_06021.WatsonRook

import Mathlib.Tactic.FinCases
import PaperLib.GroupTheory.Coxeter.InvolutionBruhatDescent
import all Papers.arxiv_2106_06021.Motzkin
import all Papers.arxiv_2106_06021.Biane
import all Papers.arxiv_2106_06021.EthiopianGame
import all Papers.arxiv_2106_06021.EthiopianCount

/-!
# Graded Rank Generating Functions, Weak-Order Poset, and Ethiopian Bijection Coincidence

Completes the poset-level rank generating function connections for Theorem 1.1 (`t:main`) and
Equation (2.1) (`rankGenPoly_involutionBruhat_eq`, `rankGenPoly_fpfInvolutionBruhat_eq`), the
Section 2.1 visible-inversion example, odd-length Dyck path emptiness (`even_of_dyckPath`),
Remark 3.2 (`rem:poset`, covering relations and graded weak-order poset `(I_n, ≤_W)`), Corollary
4.2 (`fpfBianeEquiv = labeledDeltaA = toLabeledDyckPathHatB`), and Corollary 4.5
(`c:ethiopian_count`, fair permutations of length `2n` equal `(2n - 1)‼ ^ 2`).
-/

public section

namespace Papers.arxiv_2106_06021

open scoped Nat
open Combinatorics Equiv Equiv.Perm
open TauCeti.BraidGroup (transposition)

/-! ### Section 1 & 2.1: Graded poset rank generating functions and visible-inversion example -/

/-- Equation (2.1a) (`eq:rank-functions`, `arXiv1.tex:255`): the rank generating function of the
graded poset `(I_n, ≤)` equals `∑ σ ∈ I_n, q ^ ellHat(σ)`. -/
theorem rankGenPoly_involutionBruhat_eq (n : ℕ) {R : Type*} [CommSemiring R] (q : R) :
    Order.rankGenPoly (InvolutionBruhat n) q = ∑ σ : InvolutionBruhat n, q ^ σ.ellHat := by
  simp [Order.rankGenPoly_def]

/-- Equation (2.1b) (`eq:rank-functions`, `arXiv1.tex:255`): the rank generating function of the
graded poset `(I^{FPF}_{2n}, ≤)` equals `∑ τ ∈ I^{FPF}_{2n}, q ^ ellHatFPF(τ)`. -/
theorem rankGenPoly_fpfInvolutionBruhat_eq (n : ℕ) {R : Type*} [CommSemiring R] (q : R) :
    Order.rankGenPoly (FPFInvolutionBruhat n) q =
      ∑ τ : FPFInvolutionBruhat n, q ^ τ.ellHatFPF := by
  simp [Order.rankGenPoly_def]

/-- Theorem 1.1 (`t:main`, `arXiv1.tex:171-174`) stated directly in terms of the graded poset
rank generating function `Order.rankGenPoly (InvolutionBruhat n) q`. -/
theorem thm_main (n : ℕ) {R : Type*} [CommSemiring R] (q : R) :
    (∑ μ : MotzkinPath n 0 0, polyH μ q) = Order.rankGenPoly (InvolutionBruhat n) q := by
  rw [rankGenPoly_involutionBruhat_eq, sum_polyH_eq_sum_ellHat]

/-- Worked example of Section 2.1 (`arXiv1.tex:237-242`): `σ = (1,5)(2)(3,6)(4) = 526413`
(encoded `0`-based on `Fin 6` as `swap 0 4 * swap 2 5`) has `6` visible inversions, `10` total
inversions, `c(σ) = 2`, `ellHat(σ) = 6`, and `ellHatFPF(σ) = 4`. -/
def sec2Sigma : InvolutionBruhat 6 := ⟨Equiv.swap 0 4 * Equiv.swap 2 5, by decide⟩

/-- Explicit verification of the Section 2.1 visible-inversion example (`arXiv1.tex:237-242`). -/
theorem sec2Sigma_witness :
    sec2Sigma.val.visibleInversions = {(0, 4), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5)} ∧
    Finset.univ.inversions sec2Sigma.val =
      sec2Sigma.val.visibleInversions ∪ {(0, 1), (0, 3), (0, 5), (2, 3)} ∧
    sec2Sigma.cycCount = 2 ∧ sec2Sigma.ellHat = 6 ∧ sec2Sigma.ellHatFPF = 4 := by
  have hvis : sec2Sigma.val.visibleInversions =
      {(0, 4), (1, 4), (2, 4), (2, 5), (3, 4), (3, 5)} := by
    ext ⟨i, j⟩; rw [mem_visibleInversions_iff]; revert i j; decide
  have hinv : Finset.univ.inversions sec2Sigma.val =
      sec2Sigma.val.visibleInversions ∪ {(0, 1), (0, 3), (0, 5), (2, 3)} := by
    ext ⟨i, j⟩; rw [Finset.mem_union, Finset.mem_inversions, mem_visibleInversions_iff]
    revert i j; decide
  have hcyc : sec2Sigma.cycCount = 2 := by
    rw [InvolutionBruhat.cycCount_def, cycCount_def]
    have hc : sec2Sigma.val.cycPairs = {(0, 4), (2, 5)} := by
      ext ⟨i, j⟩; rw [mem_cycPairs_iff]; revert i j; decide
    rw [hc]; decide
  have hell : sec2Sigma.ellHat = 6 := by
    rw [InvolutionBruhat.ellHat_eq_card_visibleInversions, hvis]; decide
  have hfpf : sec2Sigma.ellHatFPF = 4 := by
    have hadd := ellHatFPF_add_cycCount_eq_ellHat sec2Sigma.involutive
    rw [← InvolutionBruhat.ellHatFPF_def, ← InvolutionBruhat.cycCount_def,
      ← InvolutionBruhat.ellHat_def, hcyc, hell] at hadd
    omega
  exact ⟨hvis, hinv, hcyc, hell, hfpf⟩

/-! ### Section 2.2: Even length of Dyck paths and cardinality of `LabeledDyckPath` -/

private lemma even_len_add_heights_of_isDyck {m j l : ℕ} (ω : MotzkinPath m j l)
    (hω : ω.IsDyck) : Even (m + j + l) := by
  induction ω with
  | nil j => exact ⟨j, by omega⟩
  | @cons m j k l s hs tail ih =>
    obtain ⟨hne, htail⟩ := (MotzkinPath.isDyck_cons s hs tail).mp hω
    obtain ⟨r, hr⟩ := ih htail
    cases s with
    | up =>
      obtain rfl : j + 1 = k := Option.some.inj hs
      exact ⟨r, by omega⟩
    | level => exact absurd rfl hne
    | down =>
      cases j with
      | zero => simp at hs
      | succ j' =>
        obtain rfl : j' = k := Option.some.inj hs
        exact ⟨r + 1, by omega⟩

/-- Every Dyck path from `(0, 0)` to `(m, 0)` has even length (`arXiv1.tex:373`). -/
theorem even_of_dyckPath {m : ℕ} (δ : DyckPath m 0 0) : Even m := by
  simpa using even_len_add_heights_of_isDyck δ.1 δ.2

/-- Odd-length Dyck paths from `(0, 0)` to `(2n + 1, 0)` do not exist (`arXiv1.tex:373`). -/
theorem isEmpty_dyckPath_odd (n : ℕ) : IsEmpty (DyckPath (2 * n + 1) 0 0) :=
  ⟨fun δ ↦ by obtain ⟨r, hr⟩ := even_of_dyckPath δ; omega⟩

/-- Cardinality of `LabeledDyckPath n` equals `(2n - 1)‼`. -/
theorem card_labeledDyckPath_eq_doubleFactorial (n : ℕ) :
    Fintype.card (LabeledDyckPath n) = (2 * n - 1)‼ := by
  rw [← Fintype.card_congr (fpfBianeEquiv n), FPFInvolutionBruhat.card_eq_doubleFactorial]

/-! ### Section 3 Remark 3.2: Bruhat covers and graded weak-order poset `(I_n, ≤_W)` -/

/-- Remark 3.2 (`rem:poset`, `arXiv1.tex:465`): for any cover relation `τ ⋖ σ` in
`InvolutionBruhat n`, Biane's bijection increases the Motzkin statistic `H` by `1`. -/
theorem statH_bianeEquiv_of_covBy {n : ℕ} {τ σ : InvolutionBruhat n} (h : τ ⋖ σ) :
    statH (bianeEquiv n σ) = statH (bianeEquiv n τ) + 1 := by
  have hg := ((covBy_iff_lt_covBy_grade (𝕆 := ℕ)).mp h).2
  rw [PaperLib.Equiv.Perm.InvolutionBruhat.grade_eq_ellHat,
    PaperLib.Equiv.Perm.InvolutionBruhat.grade_eq_ellHat,
    Nat.covBy_iff_add_one_eq] at hg
  rw [statH_bianeEquiv_eq_ellHat, statH_bianeEquiv_eq_ellHat, ← hg]

/-- Type wrapper equipping `InvolutionBruhat n` with the weak order `≤_W` (`arXiv1.tex:467`). -/
@[ext]
structure InvolutionWeakPoset (n : ℕ) where
  /-- Underlying involution in `I_n`. -/
  toBruhat : InvolutionBruhat n
  deriving DecidableEq

namespace InvolutionWeakPoset

/-- Canonical bijection between `InvolutionWeakPoset n` and `InvolutionBruhat n`. -/
def equivBruhat (n : ℕ) : InvolutionWeakPoset n ≃ InvolutionBruhat n where
  toFun := toBruhat
  invFun σ := ⟨σ⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype (n : ℕ) : Fintype (InvolutionWeakPoset n) :=
  Fintype.ofEquiv (InvolutionBruhat n) (equivBruhat n).symm

/-- Every weak-order relation `τ ≤_W σ` implies strong Bruhat order `τ ≤ σ`. -/
theorem toBruhat_le_of_weakLE {n : ℕ} {τ σ : InvolutionBruhat n}
    (h : InvolutionWeakLE τ σ) : τ ≤ σ := by
  induction h with
  | refl => exact le_rfl
  | tail _ hcov ih => exact ih.trans hcov.lt_and_ellHat.1.le

instance instPartialOrder (n : ℕ) : PartialOrder (InvolutionWeakPoset n) where
  le a b := InvolutionWeakLE a.toBruhat b.toBruhat
  le_refl _ := by rw [involutionWeakLE_def]
  le_trans _ _ _ h1 h2 := by
    rw [involutionWeakLE_def] at h1 h2 ⊢
    exact Relation.ReflTransGen.trans h1 h2
  le_antisymm a b h1 h2 := InvolutionWeakPoset.ext
    (le_antisymm (toBruhat_le_of_weakLE h1) (toBruhat_le_of_weakLE h2))

theorem le_iff {n : ℕ} (a b : InvolutionWeakPoset n) :
    a ≤ b ↔ InvolutionWeakLE a.toBruhat b.toBruhat := Iff.rfl

private lemma weakCover_reflStep {n : ℕ} {σ : InvolutionBruhat n} {i : Fin (n - 1)}
    (hdesc : (TauCeti.permCoxeterSystem n).IsRightDescent σ.val i) :
    InvolutionWeakCover (InvolutionBruhat.reflStep σ i) σ := by
  refine ⟨i, InvolutionBruhat.not_isRightDescent_reflStep hdesc, ?_⟩
  have hinv : InvolutionBruhat.reflStep (InvolutionBruhat.reflStep σ i) i = σ :=
    InvolutionBruhat.reflStep_invol σ i
  split_ifs with hcomm
  · conv_lhs => rw [← hinv]
    exact InvolutionBruhat.reflStep_val_of_comm (InvolutionBruhat.reflStep σ i) i hcomm
  · conv_lhs => rw [← hinv]
    exact InvolutionBruhat.reflStep_val_of_ne (InvolutionBruhat.reflStep σ i) i hcomm

private lemma one_weakLE {n : ℕ} (σ : InvolutionBruhat n) : InvolutionWeakLE 1 σ := by
  suffices H : ∀ k (σ : InvolutionBruhat n),
      (TauCeti.permCoxeterSystem n).length σ.val ≤ k → InvolutionWeakLE 1 σ from
    H _ σ le_rfl
  intro k; induction k with
  | zero =>
    intro σ h0
    have h1 : σ = 1 := InvolutionBruhat.ext
      ((TauCeti.permCoxeterSystem n).length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0))
    subst h1; exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro σ hlen
    by_cases h1 : σ.val = 1
    · exact (InvolutionBruhat.ext h1 : σ = 1) ▸ Relation.ReflTransGen.refl
    · obtain ⟨i, hdesc⟩ := (TauCeti.permCoxeterSystem n).exists_rightDescent_of_ne_one h1
      have hlt := InvolutionBruhat.reflStep_length_lt hdesc
      exact Relation.ReflTransGen.tail (ih _ (by omega)) (weakCover_reflStep hdesc)

instance instOrderBot (n : ℕ) : OrderBot (InvolutionWeakPoset n) where
  bot := ⟨1⟩
  bot_le a := by exact one_weakLE a.toBruhat

@[simp] theorem bot_toBruhat (n : ℕ) : (⊥ : InvolutionWeakPoset n).toBruhat = 1 := rfl

/-- Covering in `InvolutionWeakPoset n` coincides with `InvolutionWeakCover`. -/
theorem covBy_iff {n : ℕ} (a b : InvolutionWeakPoset n) :
    a ⋖ b ↔ InvolutionWeakCover a.toBruhat b.toBruhat := by
  rcases a with ⟨τ⟩; rcases b with ⟨σ⟩
  constructor
  · intro hcov
    obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp hcov.lt
    rw [le_iff, involutionWeakLE_def] at hle
    dsimp only at hle
    cases hle with
    | refl => exact absurd rfl hne
    | @tail c _ hstep hcb =>
      have hc_lt_b : (⟨c⟩ : InvolutionWeakPoset n) < ⟨σ⟩ :=
        lt_of_le_of_ne (Relation.ReflTransGen.single hcb)
          (fun heq ↦ hcb.lt_and_ellHat.1.ne (congrArg toBruhat heq))
      have hac : (⟨τ⟩ : InvolutionWeakPoset n) = ⟨c⟩ :=
        eq_of_le_of_not_lt hstep (fun hlt ↦ hcov.2 hlt hc_lt_b)
      have hτc : τ = c := congrArg toBruhat hac
      rwa [hτc]
  · intro hstep
    refine ⟨lt_of_le_of_ne (Relation.ReflTransGen.single hstep)
      (fun heq ↦ hstep.lt_and_ellHat.1.ne (congrArg toBruhat heq)), fun c hac hcb ↦ ?_⟩
    have h1 := (PaperLib.Equiv.Perm.InvolutionBruhat.exists_step_of_lt
      (lt_of_le_of_ne (toBruhat_le_of_weakLE hac.le)
        (fun heq ↦ hac.ne (InvolutionWeakPoset.ext heq)))).1
    have h2 := (PaperLib.Equiv.Perm.InvolutionBruhat.exists_step_of_lt
      (lt_of_le_of_ne (toBruhat_le_of_weakLE hcb.le)
        (fun heq ↦ hcb.ne (InvolutionWeakPoset.ext heq)))).1
    have h3 := hstep.lt_and_ellHat.2
    omega

noncomputable instance instGradeMinOrder (n : ℕ) : GradeMinOrder ℕ (InvolutionWeakPoset n) where
  grade a := a.toBruhat.ellHat
  grade_strictMono a b hlt := (PaperLib.Equiv.Perm.InvolutionBruhat.exists_step_of_lt
    (lt_of_le_of_ne (toBruhat_le_of_weakLE hlt.le)
      (fun heq ↦ hlt.ne (InvolutionWeakPoset.ext heq)))).1
  covBy_grade a b hcov := by
    rw [Nat.covBy_iff_add_one_eq]
    exact (((covBy_iff a b).mp hcov).lt_and_ellHat.2).symm
  isMin_grade a hmin := by
    rw [hmin.eq_bot, bot_toBruhat, InvolutionBruhat.ellHat_one]; exact isMin_bot

@[simp] theorem grade_eq_ellHat {n : ℕ} (a : InvolutionWeakPoset n) :
    grade ℕ a = a.toBruhat.ellHat := rfl

/-- Remark 3.2 (`rem:poset`, `arXiv1.tex:467`): the weak order `(I_n, ≤_W)` has the exact same
rank generating function `R_{I_n}(q)` as strong Bruhat order `(I_n, ≤)`. -/
theorem rankGenPoly_eq (n : ℕ) {R : Type*} [CommSemiring R] (q : R) :
    Order.rankGenPoly (InvolutionWeakPoset n) q = Order.rankGenPoly (InvolutionBruhat n) q := by
  rw [Order.rankGenPoly_def, rankGenPoly_involutionBruhat_eq]
  exact Fintype.sum_equiv (equivBruhat n) _ _ (fun _ ↦ rfl)

end InvolutionWeakPoset

/-! ### Section 4.2: Corollary 4.2 (coincidence with Biane) and Corollary 4.5 (`(2n - 1)‼ ^ 2`) -/

private lemma fpf_rev_closed_and_lt {n : ℕ} (τ : FPFInvolutionBruhat n) :
    ∀ r ≤ n, (∀ p ∈ aliceFirstRem τ.val r, τ.val p ∈ aliceFirstRem τ.val r) ∧
      ∀ rf : Fin n, rf.val < r →
        aliceFirstRevAlicePos τ.val rf = τ.val (aliceFirstRevBobPos τ.val rf) ∧
        τ.val (aliceFirstRevBobPos τ.val rf) < aliceFirstRevBobPos τ.val rf := by
  intro r; induction r with
  | zero =>
    intro _
    exact ⟨fun _ _ ↦ Finset.mem_univ _, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ r ih =>
    intro hr
    obtain ⟨hinv, hprev⟩ := ih (Nat.le_of_succ_le hr)
    let rf : Fin n := ⟨r, hr⟩
    have hsp := aliceFirstReverseStep_spec τ.val (aliceFirstRem τ.val r)
      (aliceFirstRem_card_ge_two τ.val rf)
    set b := aliceFirstRevBobPos τ.val rf
    set a := aliceFirstRevAlicePos τ.val rf
    have hb_eq : (aliceFirstReverseStep τ.val (aliceFirstRem τ.val r)
        (aliceFirstRem_card_ge_two τ.val rf)).2.1 = b := (aliceFirstRevBobPos_def τ.val rf).symm
    have ha_def : (aliceFirstReverseStep τ.val (aliceFirstRem τ.val r)
        (aliceFirstRem_card_ge_two τ.val rf)).1 = a := (aliceFirstRevAlicePos_def τ.val rf).symm
    have hb_mem : b ∈ aliceFirstRem τ.val r := aliceFirstRevBobPos_mem τ.val rf
    have hτb_mem : τ.val b ∈ aliceFirstRem τ.val r := hinv b hb_mem
    have hτb_le : ∀ y ∈ aliceFirstRem τ.val r, τ.val b ≤ y := fun y hy ↦ by
      have hmin := hsp.2.2.1 (τ.val y) (hinv y hy)
      rw [hb_eq, τ.involutive y] at hmin
      exact hmin
    have hτb_ne : τ.val b ≠ b := τ.isPerfectMatching.apply_ne b
    have hτb_lt : τ.val b < b := lt_of_le_of_ne (hτb_le b hb_mem) hτb_ne
    have ha_eq : a = τ.val b := le_antisymm
      (by
        have hmin := hsp.2.2.2.1 (τ.val b)
          (by rw [hb_eq]; exact Finset.mem_erase.mpr ⟨hτb_ne, hτb_mem⟩)
        rwa [ha_def] at hmin)
      (hτb_le a (aliceFirstRevAlicePos_mem τ.val rf))
    have hb_inv : τ.val a = b := by rw [ha_eq, τ.involutive]
    refine ⟨fun p hp ↦ ?_, fun rf' hlt ↦ ?_⟩
    · change p ∈ aliceFirstRem τ.val (rf.val + 1) at hp
      change τ.val p ∈ aliceFirstRem τ.val (rf.val + 1)
      rw [aliceFirstRem_succ_eq] at hp ⊢
      have hpa : p ≠ a := Finset.ne_of_mem_erase hp
      have hpb : p ≠ b := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
      have hpr : p ∈ aliceFirstRem τ.val r := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
      refine Finset.mem_erase.mpr ⟨fun heq ↦ hpb (τ.val.injective (heq.trans ha_eq)),
        Finset.mem_erase.mpr ⟨fun heq ↦ hpa (τ.val.injective (heq.trans hb_inv.symm)),
          hinv p hpr⟩⟩
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
      · exact hprev rf' hlt'
      · obtain rfl : rf' = rf := Fin.ext heq
        exact ⟨ha_eq, hτb_lt⟩

/-- Corollary 4.2 (`arXiv1.tex:922-924`): for any fixed-point-free involution `τ ∈ I^{FPF}_{2n}`,
Biane's bijection `φ(τ)` coincides with `(δ^A(τ), λ^A)` and `(δ̂^B(τ), λ^B)`. -/
theorem cor_biane_eq_ethiopian {n : ℕ} (τ : FPFInvolutionBruhat n) :
    fpfBianeEquiv n τ = labeledDeltaA τ.val ∧
    labeledDeltaA τ.val =
      toLabeledDyckPathHatB (isValidHatDeltaB_of_isPerfectMatching τ.isPerfectMatching) := by
  have h2 := labeledDeltaA_eq_hatB_of_isPerfectMatching τ.isPerfectMatching
  refine ⟨?_, h2⟩
  rw [h2]
  have hpair := (fpf_rev_closed_and_lt τ n le_rfl).2
  have hbob_iff : ∀ p : Fin (2 * n), ethiopianAlloc τ.val p = .bob ↔ τ.val p < p := fun p ↦ by
    rcases aliceFirstRev_cover τ.val p with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · obtain ⟨ha_eq, hlt⟩ := hpair r r.isLt
      have hal : ethiopianAlloc τ.val (aliceFirstRevAlicePos τ.val r) = .alice :=
        (ethiopianAlloc_eq_alice_iff τ.val _).mpr
          ((mem_range_aliceFirstAlicePos_iff τ.val _).mpr ⟨r, rfl⟩)
      have hgt : aliceFirstRevAlicePos τ.val r < τ.val (aliceFirstRevAlicePos τ.val r) := by
        rw [ha_eq, τ.involutive]; exact hlt
      exact ⟨fun hb ↦ absurd (hal.symm.trans hb) (by decide), fun hc ↦ absurd hc hgt.not_gt⟩
    · obtain ⟨_, hlt⟩ := hpair r r.isLt
      have hbo : ethiopianAlloc τ.val (aliceFirstRevBobPos τ.val r) = .bob :=
        (ethiopianAlloc_eq_bob_iff τ.val _).mpr
          ((mem_range_aliceFirstBobPos_iff τ.val _).mpr ⟨r, rfl⟩)
      exact ⟨fun _ ↦ hlt, fun _ ↦ hbo⟩
  have hstep : (fpfBianeEquiv n τ).path.1 =
      (toLabeledDyckPathHatB
        (isValidHatDeltaB_of_isPerfectMatching τ.isPerfectMatching)).path.1 := by
    apply MotzkinPath.step_injective; funext p
    rw [fpfBianeEquiv_path_coe, bianePath_step]
    change bianeStep (τ.toInvolutionBruhat n) p =
      (hatDeltaBPath (isValidHatDeltaB_of_isPerfectMatching τ.isPerfectMatching)).1.step p
    rw [hatDeltaBPath_step, hatDeltaBStep_def]
    by_cases hb : ethiopianAlloc τ.val p = .bob
    · simp only [hb, ↓reduceIte, bianeStep_eq_down_iff,
        FPFInvolutionBruhat.toInvolutionBruhat_apply_val]
      exact (hbob_iff p).mp hb
    · have hlt : p < τ.val p := lt_of_le_of_ne
        (not_lt.mp (mt (hbob_iff p).mpr hb)) (τ.isPerfectMatching.apply_ne p).symm
      simp only [hb, ↓reduceIte, bianeStep_eq_up_iff,
        FPFInvolutionBruhat.toInvolutionBruhat_apply_val]
      exact hlt
  refine labeledDyckPath_ext (congrArg MotzkinPath.step hstep) fun p h₁ h₂ ↦ ?_
  have h₁' : (bianePath (τ.toInvolutionBruhat n)).step p = .down := h₁
  change (bianeLabel (τ.toInvolutionBruhat n) p h₁').val = hatDeltaBLabel τ.val p
  rw [bianeLabel_val, hatDeltaBLabel_def]
  have hp_lt : τ.val p < p := by
    have hd : (bianePath (τ.toInvolutionBruhat n)).step p = .down := h₁
    rwa [bianePath_step, bianeStep_eq_down_iff,
      FPFInvolutionBruhat.toInvolutionBruhat_apply_val] at hd
  congr 1; ext ℓ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    FPFInvolutionBruhat.toInvolutionBruhat_apply_val, hbob_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (h2.trans hp_lt).trans h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Corollary 4.5 (`c:ethiopian_count`, `arXiv1.tex:960-963`): the number of fair permutations
of length `2n` equals `((2n - 1)‼) ^ 2`. -/
theorem cor_ethiopian_count (n : ℕ) :
    Fintype.card {π : Equiv.Perm (Fin (2 * n)) // IsFair π} = ((2 * n - 1)‼) ^ 2 := by
  rw [card_fairPerm_eq, card_labeledDyckPath_eq_doubleFactorial]

end Papers.arxiv_2106_06021
