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

public import Papers.arxiv_2106_06021.RankIdentities

import Mathlib.Tactic.Ring
import all Papers.arxiv_2106_06021.Motzkin
import all Papers.arxiv_2106_06021.Biane
import all Papers.arxiv_2106_06021.RankIdentities

/-!
# Recurrences, Closed-Form FPF Product, and the Deodhar–Srinivasan Identity

Completes the generating-function identities of Coopman–Hamaker (`arXiv:2106.06021v1`):
* The three-term recurrence `R_{I_{n+2}}(q) = R_{I_{n+1}}(q) + q [n+1]_q R_{I_n}(q)`
  (`arXiv1.tex:260-261`).
* The closed-form product `R_{I^{FPF}_{2n}}(q) = ∏_{k=1}^n [2k - 1]_q` (`arXiv1.tex:258`),
  completing the second equality of Corollary 1.2 (`c:watson`, `arXiv1.tex:185`), Equation (3.1)
  (`eq:BLM`, `arXiv1.tex:459`), and Equation (4.1) (`eq:watson`, `arXiv1.tex:482`).
* Section 4.3 (`ss:deodhar-srinivasan`, Equation (4.2) `eq:deodhar`, `arXiv1.tex:976-984`):
  both equalities of the Deodhar–Srinivasan `q`-binomial identity and its Motzkin-path
  translation.
-/

public section

namespace Papers.arxiv_2106_06021

open Combinatorics Equiv Equiv.Perm

/-! ### Part 1: `statHTilde`, Motzkin down-step count `s(μ)`, and Biane translation -/

/-- Step contribution `H̃_i(μ, λ)`: `λ_i - 1` on down steps, `h_i(μ) - 1` on up steps, and
`h_i(μ)` on level steps. -/
def statHTildeStep {n : ℕ} (p : LabeledMotzkinPath n) (i : Fin n) : ℕ :=
  if h : p.path.step i = .down then (p.label i h).val
  else if p.path.step i = .up then stepHeight p.path i - 1
  else stepHeight p.path i

/-- Total modified statistic `H̃(μ, λ) = ∑ i, H̃_i(μ, λ)`. -/
def statHTilde {n : ℕ} (p : LabeledMotzkinPath n) : ℕ :=
  ∑ i : Fin n, statHTildeStep p i

theorem statHTilde_def {n : ℕ} (p : LabeledMotzkinPath n) :
    statHTilde p = ∑ i : Fin n, statHTildeStep p i := by rfl

/-- Number of down steps `s(μ)` of a Motzkin path `μ` (`arXiv1.tex:982`). -/
def motzkinDownCount {n : ℕ} (μ : MotzkinPath n 0 0) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ μ.step i = .down).card

theorem motzkinDownCount_def {n : ℕ} (μ : MotzkinPath n 0 0) :
    motzkinDownCount μ = (Finset.univ.filter fun i : Fin n ↦ μ.step i = .down).card := by rfl

/-- Sum-over-labelings expansion of `H̃[μ; q]`: `polyHTilde μ q = ∑ λ, q ^ statHTilde ⟨μ, λ⟩`. -/
theorem polyHTilde_eq_sum {n : ℕ} {R : Type*} [CommSemiring R] (μ : MotzkinPath n 0 0)
    (q : R) : polyHTilde μ q = ∑ lam : MotzkinLabeling μ, q ^ statHTilde ⟨μ, lam⟩ := by
  classical
  have hexp : ∀ lam : MotzkinLabeling μ,
      q ^ statHTilde ⟨μ, lam⟩ = ∏ i : Fin n, q ^ statHTildeStep ⟨μ, lam⟩ i := fun lam ↦ by
    simp only [statHTilde_def, Finset.prod_pow_eq_pow_sum]
  simp_rw [hexp]
  let F : (i : Fin n) → (μ.step i = .down → Fin (stepHeight μ i)) → R :=
    fun i f ↦ if h : μ.step i = .down then q ^ (f h).val
      else if μ.step i = .up then q ^ (stepHeight μ i - 1)
      else q ^ stepHeight μ i
  have hF : ∀ lam : MotzkinLabeling μ,
      (∏ i : Fin n, q ^ statHTildeStep ⟨μ, lam⟩ i) = ∏ i : Fin n, F i (lam i) := fun lam ↦ by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hd : μ.step i = .down <;> simp [F, statHTildeStep, hd]
  simp_rw [hF, ← Fintype.prod_sum F, polyHTilde_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hd : μ.step i = .down
  · have heq : (∑ f : (μ.step i = .down → Fin (stepHeight μ i)), F i f) =
        ∑ k : Fin (stepHeight μ i), q ^ k.val :=
      Fintype.sum_equiv
        { toFun := fun f ↦ f hd
          invFun := fun k _ ↦ k
          left_inv := fun _ ↦ funext fun _ ↦ rfl
          right_inv := fun _ ↦ rfl } _ _ fun f ↦ by simp [F, hd]
    rw [heq, Fin.sum_univ_eq_sum_range, polyHTildeStep_def]
    simp [hd, QAnalogue.qInt_def]
  · have : Unique (μ.step i = .down → Fin (stepHeight μ i)) :=
      ⟨⟨fun h ↦ absurd h hd⟩, fun _ ↦ funext fun h ↦ absurd h hd⟩
    rw [polyHTildeStep_def]
    simp [F, hd]

private lemma card_step_cons_any {m j k l : ℕ} (s : MotzkinStep)
    (hs : MotzkinStep.nextHeight? j s = some k) (tail : MotzkinPath m k l) (c : MotzkinStep) :
    (Finset.univ.filter fun i : Fin (m + 1) ↦ (MotzkinPath.cons s hs tail).step i = c).card =
      (if s = c then 1 else 0) +
        (Finset.univ.filter fun i : Fin m ↦ tail.step i = c).card := by
  rw [Fin.univ_succ, Finset.filter_cons, MotzkinPath.step_cons_zero]
  split_ifs with hp
  · rw [Finset.card_cons, Finset.filter_map, Finset.card_map, add_comm]; rfl
  · rw [Finset.filter_map, Finset.card_map, zero_add]; rfl

private lemma up_sub_down_motzkin {m j l : ℕ} (ω : MotzkinPath m j l) :
    (j : ℤ) + ((Finset.univ.filter fun i : Fin m ↦ ω.step i = .up).card : ℤ) -
      ((Finset.univ.filter fun i : Fin m ↦ ω.step i = .down).card : ℤ) = l := by
  induction ω with
  | nil j => simp
  | @cons m j k l s hs tail ih =>
    rw [card_step_cons_any s hs tail .up, card_step_cons_any s hs tail .down]
    cases s with
    | up =>
      obtain rfl : j + 1 = k := Option.some.inj hs
      simp only [↓reduceIte, reduceCtorEq]; push_cast; omega
    | level =>
      obtain rfl : j = k := Option.some.inj hs
      simp only [reduceCtorEq, ↓reduceIte]; push_cast; omega
    | down =>
      cases j with
      | zero => simp at hs
      | succ j' =>
        obtain rfl : j' = k := Option.some.inj hs
        simp only [reduceCtorEq, ↓reduceIte]; push_cast; omega

/-- Every Motzkin path from `(0, 0)` to `(n, 0)` has equal numbers of up and down steps and
satisfies `2 * s(μ) ≤ n`. -/
theorem motzkin_up_eq_down_and_two_mul_le {n : ℕ} (μ : MotzkinPath n 0 0) :
    (Finset.univ.filter fun i : Fin n ↦ μ.step i = .up).card = motzkinDownCount μ ∧
    2 * motzkinDownCount μ ≤ n := by
  let U := Finset.univ.filter fun i : Fin n ↦ μ.step i = .up
  let D := Finset.univ.filter fun i : Fin n ↦ μ.step i = .down
  have hdiff := up_sub_down_motzkin μ
  have heq : U.card = D.card := by dsimp only [U, D] at *; omega
  have hdisj : Disjoint U D := Finset.disjoint_left.mpr fun i hU hD ↦ by
    have h1 := (Finset.mem_filter.mp hU).2; have h2 := (Finset.mem_filter.mp hD).2
    rw [h1] at h2; cases h2
  have hle : (U ∪ D).card ≤ n := by
    simpa using Finset.card_le_univ (U ∪ D)
  rw [Finset.card_union_of_disjoint hdisj, heq] at hle
  exact ⟨heq, by rw [motzkinDownCount_def]; change 2 * D.card ≤ n; omega⟩

/-- Under Biane's bijection, the number of down steps `s(bianePath σ)` equals `c(σ)`. -/
theorem motzkinDownCount_bianePath {n : ℕ} (σ : InvolutionBruhat n) :
    motzkinDownCount (bianePath σ) = σ.cycCount := by
  rw [ ← (motzkin_up_eq_down_and_two_mul_le (bianePath σ)).1, InvolutionBruhat.cycCount_def,
    cycCount_def]
  refine Finset.card_bij (fun i _ ↦ (i, σ.val i)) ?_ ?_ ?_
  · intro i hi
    have hup : i < σ.val i := by
      simpa [bianePath_step, bianeStep_eq_up_iff] using (Finset.mem_filter.mp hi).2
    exact mem_cycPairs_iff.mpr ⟨hup, rfl⟩
  · intro _ _ _ _ h; exact (Prod.mk.inj h).1
  · intro ⟨i, j⟩ hp
    obtain ⟨hlt, hσi⟩ := mem_cycPairs_iff.mp hp
    dsimp only at hlt hσi
    subst hσi
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hlt]⟩, rfl⟩

/-- For any involution `σ ∈ I_n`, `2 * c(σ) ≤ n`. -/
theorem two_mul_cycCount_le {n : ℕ} (σ : InvolutionBruhat n) : 2 * σ.cycCount ≤ n := by
  rw [← motzkinDownCount_bianePath]
  exact (motzkin_up_eq_down_and_two_mul_le (bianePath σ)).2

/-- Under Biane's bijection, `H̃(φ(σ)) = ellHatFPF(σ)` for every involution `σ ∈ I_n`. -/
theorem statHTilde_bianeEquiv_eq_ellHatFPF {n : ℕ} (σ : InvolutionBruhat n) :
    statHTilde (bianeEquiv n σ) = σ.ellHatFPF := by
  let p := bianeEquiv n σ
  have hstep : ∀ i : Fin n,
      statHTildeStep p i + (if p.path.step i = .up then 1 else 0) = statHStep p i := fun i ↦ by
    by_cases hd : p.path.step i = .down
    · rw [statHStep_of_down p hd]
      simp [statHTildeStep, hd]
    · rw [statHStep_of_ne_down p hd]
      by_cases hu : p.path.step i = .up
      · have hpos := pos_stepHeight_of_up hu
        simp only [statHTildeStep, hu, reduceCtorEq, ↓reduceDIte, ↓reduceIte]
        omega
      · simp [statHTildeStep, hd, hu]
  have hsum : statHTilde p + (Finset.univ.filter fun i : Fin n ↦ p.path.step i = .up).card =
      statH p := by
    rw [statH_def, statHTilde_def, Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hstep i
  have hup : (Finset.univ.filter fun i : Fin n ↦ p.path.step i = .up).card = σ.cycCount := by
    change (Finset.univ.filter fun i : Fin n ↦ (bianePath σ).step i = .up).card = _
    rw [(motzkin_up_eq_down_and_two_mul_le (bianePath σ)).1, motzkinDownCount_bianePath]
  have hell := ellHatFPF_add_cycCount_eq_ellHat σ.involutive
  rw [← InvolutionBruhat.ellHatFPF_def, ← InvolutionBruhat.cycCount_def,
    ← InvolutionBruhat.ellHat_def, ← statH_bianeEquiv_eq_ellHat] at hell
  dsimp only [p] at hsum hup; omega

/-! ### Part 2: Last-element decomposition of `InvolutionBruhat (n + 2)` -/

private def skipIdx {n : ℕ} (j : Fin (n + 1)) (x : Fin n) : Fin (n + 2) :=
  ⟨if x.val < j.val then x.val else x.val + 1, by split_ifs <;> omega⟩

private def unskipIdx {n : ℕ} (j : Fin (n + 1)) (z : Fin (n + 2))
    (hz1 : z ≠ j.castSucc) (hz2 : z ≠ Fin.last (n + 1)) : Fin n :=
  ⟨if z.val < j.val then z.val else z.val - 1, by
    have h1 : z.val ≠ j.val := fun h ↦ hz1 (Fin.ext h)
    have h2 : z.val ≠ n + 1 := fun h ↦ hz2 (Fin.ext h)
    split_ifs <;> omega⟩

private lemma skipIdx_ne_castSucc {n : ℕ} (j : Fin (n + 1)) (x : Fin n) :
    skipIdx j x ≠ j.castSucc := by
  intro h; have hv := congrArg Fin.val h; simp only [skipIdx, Fin.val_castSucc] at hv
  split_ifs at hv <;> omega

private lemma skipIdx_ne_last {n : ℕ} (j : Fin (n + 1)) (x : Fin n) :
    skipIdx j x ≠ Fin.last (n + 1) := by
  intro h; have hv := congrArg Fin.val h; simp only [skipIdx, Fin.val_last] at hv
  have := x.isLt; split_ifs at hv <;> omega

private lemma skipIdx_injective {n : ℕ} (j : Fin (n + 1)) : Function.Injective (skipIdx j) := by
  intro x y h; have hv := congrArg Fin.val h; simp only [skipIdx] at hv
  ext; split_ifs at hv <;> omega

private lemma unskipIdx_skipIdx {n : ℕ} (j : Fin (n + 1)) (x : Fin n) :
    unskipIdx j (skipIdx j x) (skipIdx_ne_castSucc j x) (skipIdx_ne_last j x) = x := by
  ext; simp only [unskipIdx, skipIdx]; split_ifs <;> omega

private lemma skipIdx_unskipIdx {n : ℕ} (j : Fin (n + 1)) (z : Fin (n + 2))
    (hz1 : z ≠ j.castSucc) (hz2 : z ≠ Fin.last (n + 1)) :
    skipIdx j (unskipIdx j z hz1 hz2) = z := by
  have h1 : z.val ≠ j.val := fun h ↦ hz1 (Fin.ext h)
  have h2 : z.val ≠ n + 1 := fun h ↦ hz2 (Fin.ext h)
  ext; simp only [skipIdx, unskipIdx]; split_ifs <;> omega

private lemma skipIdx_lt_iff {n : ℕ} (j : Fin (n + 1)) {x y : Fin n} :
    skipIdx j x < skipIdx j y ↔ x < y := by
  simp only [Fin.lt_def, skipIdx]; split_ifs <;> omega

private lemma skipIdx_le_iff {n : ℕ} (j : Fin (n + 1)) {x y : Fin n} :
    skipIdx j x ≤ skipIdx j y ↔ x ≤ y := by
  simp only [Fin.le_def, skipIdx]; split_ifs <;> omega

private lemma castSucc_lt_skipIdx_iff {n : ℕ} (j : Fin (n + 1)) {x : Fin n} :
    j.castSucc < skipIdx j x ↔ j.val ≤ x.val := by
  simp only [Fin.lt_def, Fin.val_castSucc, skipIdx]; split_ifs <;> omega

private def extFixFun {n : ℕ} (σ' : InvolutionBruhat (n + 1)) (z : Fin (n + 2)) : Fin (n + 2) :=
  if hz : z.val < n + 1 then (σ'.val ⟨z.val, hz⟩).castSucc else Fin.last (n + 1)

private lemma extFixFun_invol {n : ℕ} (σ' : InvolutionBruhat (n + 1)) :
    Function.Involutive (extFixFun σ') := fun z ↦ by
  by_cases hz : z.val < n + 1
  · let x : Fin (n + 1) := ⟨z.val, hz⟩
    have hx : extFixFun σ' z = (σ'.val x).castSucc := by simp only [extFixFun, hz, ↓reduceDIte]; rfl
    have hy : extFixFun σ' (σ'.val x).castSucc = (σ'.val (σ'.val x)).castSucc := by
      simp only [extFixFun, Fin.val_castSucc, (σ'.val x).isLt, ↓reduceDIte, Fin.eta]
    rw [hx, hy, σ'.involutive]
    exact Fin.ext rfl
  · have hlast : z = Fin.last (n + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
    subst hlast; simp [extFixFun]

private def extFix {n : ℕ} (σ' : InvolutionBruhat (n + 1)) : InvolutionBruhat (n + 2) where
  val := (extFixFun_invol σ').toPerm (extFixFun σ')
  mul_self := by ext z; simp [Perm.mul_apply, extFixFun_invol σ' z]

@[simp] private theorem extFix_apply_castSucc {n : ℕ} (σ' : InvolutionBruhat (n + 1))
    (x : Fin (n + 1)) : (extFix σ').val x.castSucc = (σ'.val x).castSucc := by
  change extFixFun σ' x.castSucc = _; simp [extFixFun, x.isLt]

@[simp] private theorem extFix_apply_last {n : ℕ} (σ' : InvolutionBruhat (n + 1)) :
    (extFix σ').val (Fin.last (n + 1)) = Fin.last (n + 1) := by
  change extFixFun σ' (Fin.last (n + 1)) = _; simp [extFixFun]

private def extSwapFun {n : ℕ} (j : Fin (n + 1)) (τ : InvolutionBruhat n)
    (z : Fin (n + 2)) : Fin (n + 2) :=
  if hz1 : z = j.castSucc then Fin.last (n + 1)
  else if hz2 : z = Fin.last (n + 1) then j.castSucc
  else skipIdx j (τ.val (unskipIdx j z hz1 hz2))

private lemma extSwapFun_invol {n : ℕ} (j : Fin (n + 1)) (τ : InvolutionBruhat n) :
    Function.Involutive (extSwapFun j τ) := fun z ↦ by
  have hjne : j.castSucc ≠ Fin.last (n + 1) := Fin.ne_of_lt (Fin.castSucc_lt_last j)
  by_cases hz1 : z = j.castSucc
  · subst hz1; simp [extSwapFun, hjne.symm]
  · by_cases hz2 : z = Fin.last (n + 1)
    · subst hz2; simp [extSwapFun]
    · have hs1 := skipIdx_ne_castSucc j (τ.val (unskipIdx j z hz1 hz2))
      have hs2 := skipIdx_ne_last j (τ.val (unskipIdx j z hz1 hz2))
      simp only [extSwapFun, hz1, hz2, ↓reduceDIte, hs1, hs2, unskipIdx_skipIdx]
      rw [τ.involutive, skipIdx_unskipIdx]

private def extSwap {n : ℕ} (j : Fin (n + 1)) (τ : InvolutionBruhat n) :
    InvolutionBruhat (n + 2) where
  val := (extSwapFun_invol j τ).toPerm (extSwapFun j τ)
  mul_self := by ext z; simp [Perm.mul_apply, extSwapFun_invol j τ z]

@[simp] private theorem extSwap_apply_castSucc {n : ℕ} (j : Fin (n + 1))
    (τ : InvolutionBruhat n) : (extSwap j τ).val j.castSucc = Fin.last (n + 1) := by
  change extSwapFun j τ j.castSucc = _; simp [extSwapFun]

@[simp] private theorem extSwap_apply_last {n : ℕ} (j : Fin (n + 1)) (τ : InvolutionBruhat n) :
    (extSwap j τ).val (Fin.last (n + 1)) = j.castSucc := by
  have hjne : Fin.last (n + 1) ≠ j.castSucc := (Fin.ne_of_lt (Fin.castSucc_lt_last j)).symm
  change extSwapFun j τ (Fin.last (n + 1)) = _; simp [extSwapFun, hjne]

@[simp] private theorem extSwap_apply_skipIdx {n : ℕ} (j : Fin (n + 1)) (τ : InvolutionBruhat n)
    (x : Fin n) : (extSwap j τ).val (skipIdx j x) = skipIdx j (τ.val x) := by
  change extSwapFun j τ (skipIdx j x) = _
  simp [extSwapFun, skipIdx_ne_castSucc j x, skipIdx_ne_last j x, unskipIdx_skipIdx]

private def restrictFix {n : ℕ} (σ : InvolutionBruhat (n + 2))
    (hfix : σ.val (Fin.last (n + 1)) = Fin.last (n + 1)) : InvolutionBruhat (n + 1) :=
  let f : Fin (n + 1) → Fin (n + 1) := fun x ↦
    ⟨(σ.val x.castSucc).val, by
      have hne : (σ.val x.castSucc).val ≠ n + 1 := fun h ↦
        (Fin.ne_of_lt (Fin.castSucc_lt_last x))
          (σ.val.injective ((Fin.ext h).trans hfix.symm))
      omega⟩
  have hinv : Function.Involutive f := fun x ↦ by
    apply Fin.castSucc_injective
    have hc : ∀ y : Fin (n + 1), (f y).castSucc = σ.val y.castSucc := fun _ ↦ Fin.ext rfl
    rw [hc, hc, σ.involutive]
  ⟨hinv.toPerm f, by ext x; simp [Perm.mul_apply, hinv x]⟩

private def restrictSwap {n : ℕ} (σ : InvolutionBruhat (n + 2)) {j : Fin (n + 1)}
    (hj : σ.val (Fin.last (n + 1)) = j.castSucc) : InvolutionBruhat n :=
  have hj_inv : σ.val j.castSucc = Fin.last (n + 1) := by rw [← hj, σ.involutive]
  let g : Fin n → Fin n := fun x ↦
    unskipIdx j (σ.val (skipIdx j x))
      (fun h ↦ skipIdx_ne_last j x (σ.val.injective (h.trans hj.symm)))
      (fun h ↦ skipIdx_ne_castSucc j x (σ.val.injective (h.trans hj_inv.symm)))
  have hinv : Function.Involutive g := fun x ↦ by
    apply skipIdx_injective j
    have hg : ∀ y : Fin n, skipIdx j (g y) = σ.val (skipIdx j y) :=
      fun y ↦ skipIdx_unskipIdx j _ _ _
    rw [hg, hg, σ.involutive]
  ⟨hinv.toPerm g, by ext x; simp [Perm.mul_apply, hinv x]⟩

private theorem skipIdx_restrictSwap_apply {n : ℕ} (σ : InvolutionBruhat (n + 2))
    {j : Fin (n + 1)} (hj : σ.val (Fin.last (n + 1)) = j.castSucc) (x : Fin n) :
    skipIdx j ((restrictSwap σ hj).val x) = σ.val (skipIdx j x) :=
  skipIdx_unskipIdx j (σ.val (skipIdx j x))
    (fun h ↦ skipIdx_ne_last j x (σ.val.injective (h.trans hj.symm)))
    (fun h ↦ skipIdx_ne_castSucc j x (σ.val.injective (by rw [h, ← hj, σ.involutive])))

private def involutionLastEquiv (n : ℕ) :
    InvolutionBruhat (n + 2) ≃
      InvolutionBruhat (n + 1) ⊕ (Fin (n + 1) × InvolutionBruhat n) where
  toFun σ :=
    if hfix : σ.val (Fin.last (n + 1)) = Fin.last (n + 1) then
      Sum.inl (restrictFix σ hfix)
    else
      let j : Fin (n + 1) := ⟨(σ.val (Fin.last (n + 1))).val, by
        have : (σ.val (Fin.last (n + 1))).val ≠ n + 1 := fun h ↦ hfix (Fin.ext h)
        omega⟩
      have hj : σ.val (Fin.last (n + 1)) = j.castSucc := Fin.ext rfl
      Sum.inr (j, restrictSwap σ hj)
  invFun
    | Sum.inl σ' => extFix σ'
    | Sum.inr ⟨j, τ⟩ => extSwap j τ
  left_inv σ := by
    by_cases hfix : σ.val (Fin.last (n + 1)) = Fin.last (n + 1)
    · simp only [hfix, ↓reduceDIte]
      refine InvolutionBruhat.ext (Perm.ext fun z ↦ ?_)
      by_cases hz : z.val < n + 1
      · have hzc : (⟨z.val, hz⟩ : Fin (n + 1)).castSucc = z := Fin.ext rfl
        rw [← hzc, extFix_apply_castSucc]
        exact Fin.ext rfl
      · have hzl : z = Fin.last (n + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [hzl, extFix_apply_last, hfix]
    · simp only [hfix, ↓reduceDIte]
      let j : Fin (n + 1) := ⟨(σ.val (Fin.last (n + 1))).val, by
        have : (σ.val (Fin.last (n + 1))).val ≠ n + 1 := fun h ↦ hfix (Fin.ext h)
        omega⟩
      have hj : σ.val (Fin.last (n + 1)) = j.castSucc := Fin.ext rfl
      refine InvolutionBruhat.ext (Perm.ext fun z ↦ ?_)
      by_cases hz1 : z = j.castSucc
      · rw [hz1, extSwap_apply_castSucc, ← hj, σ.involutive]
      · by_cases hz2 : z = Fin.last (n + 1)
        · rw [hz2, extSwap_apply_last]; exact hj.symm
        · have hxz : skipIdx j (unskipIdx j z hz1 hz2) = z := skipIdx_unskipIdx j z hz1 hz2
          rw [← hxz, extSwap_apply_skipIdx]
          apply skipIdx_unskipIdx
          · rw [hxz]; intro h; exact hz2 (σ.val.injective (h.trans hj.symm))
          · rw [hxz]; intro h; exact hz1 (σ.val.injective (by rw [h, ← hj, σ.involutive]))
  right_inv x := by
    rcases x with σ' | ⟨j, τ⟩
    · simp only [extFix_apply_last, ↓reduceDIte]
      congr 1; ext a
      have h := congrArg Fin.val (extFix_apply_castSucc σ' a)
      exact h
    · have hne : (extSwap j τ).val (Fin.last (n + 1)) ≠ Fin.last (n + 1) := by
        rw [extSwap_apply_last]; exact Fin.ne_of_lt (Fin.castSucc_lt_last j)
      simp only [hne, ↓reduceDIte]
      have hlt' : ((extSwap j τ).val (Fin.last (n + 1))).val < n + 1 := by
        rw [extSwap_apply_last]; exact j.isLt
      have hj_eq : (⟨((extSwap j τ).val (Fin.last (n + 1))).val, hlt'⟩ : Fin (n + 1)) = j := by
        ext; simp [extSwap_apply_last]
      congr 1
      refine Prod.ext hj_eq (InvolutionBruhat.ext (Perm.ext fun a ↦ ?_))
      apply skipIdx_injective (⟨((extSwap j τ).val (Fin.last (n + 1))).val, hlt'⟩ : Fin (n + 1))
      rw [skipIdx_restrictSwap_apply, hj_eq, extSwap_apply_skipIdx]

private theorem extFix_stats {n : ℕ} (σ' : InvolutionBruhat (n + 1)) :
    (extFix σ').cycCount = σ'.cycCount ∧
    (extFix σ').ellHat = σ'.ellHat ∧
    (extFix σ').ellHatFPF = σ'.ellHatFPF := by
  have hcyc : (extFix σ').cycCount = σ'.cycCount := by
    rw [InvolutionBruhat.cycCount_def, InvolutionBruhat.cycCount_def, cycCount_def, cycCount_def]
    refine (Finset.card_bij (fun p _ ↦ (p.1.castSucc, p.2.castSucc)) ?_ ?_ ?_).symm
    · intro ⟨a, b⟩ hp; obtain ⟨hab, hσ⟩ := mem_cycPairs_iff.mp hp
      exact mem_cycPairs_iff.mpr ⟨Fin.castSucc_lt_castSucc_iff.mpr hab, by simp [hσ]⟩
    · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h
      exact Prod.ext (Fin.castSucc_injective _ (Prod.mk.inj h).1)
        (Fin.castSucc_injective _ (Prod.mk.inj h).2)
    · intro ⟨u, v⟩ hp; obtain ⟨huv, hσ⟩ := mem_cycPairs_iff.mp hp
      have hu : u.val < n + 1 := lt_of_lt_of_le huv (Fin.le_last v)
      let a : Fin (n + 1) := ⟨u.val, hu⟩
      have hua : a.castSucc = u := Fin.ext rfl
      rw [← hua, extFix_apply_castSucc] at hσ
      exact ⟨(a, σ'.val a), mem_cycPairs_iff.mpr
        ⟨Fin.castSucc_lt_castSucc_iff.mp (hua ▸ hσ ▸ huv), rfl⟩, Prod.ext hua hσ⟩
  have hell : (extFix σ').ellHat = σ'.ellHat := by
    rw [InvolutionBruhat.ellHat_eq_card_visibleInversions,
      InvolutionBruhat.ellHat_eq_card_visibleInversions]
    refine (Finset.card_bij (fun p _ ↦ (p.1.castSucc, p.2.castSucc)) ?_ ?_ ?_).symm
    · intro ⟨a, b⟩ hp; obtain ⟨h1, h2, h3⟩ := mem_visibleInversions_iff.mp hp
      exact mem_visibleInversions_iff.mpr ⟨Fin.castSucc_lt_castSucc_iff.mpr h1,
        by simpa using Fin.castSucc_lt_castSucc_iff.mpr h2,
        by simpa using Fin.castSucc_le_castSucc_iff.mpr h3⟩
    · intro ⟨_, _⟩ _ ⟨_, _⟩ _ h
      exact Prod.ext (Fin.castSucc_injective _ (Prod.mk.inj h).1)
        (Fin.castSucc_injective _ (Prod.mk.inj h).2)
    · intro ⟨u, v⟩ hp; obtain ⟨h1, h2, h3⟩ := mem_visibleInversions_iff.mp hp
      dsimp only at h1 h2 h3
      have hu : u.val < n + 1 := lt_of_lt_of_le h1 (Fin.le_last v)
      have hv_ne : v ≠ Fin.last (n + 1) := fun hvl ↦ by
        rw [hvl, extFix_apply_last] at h3
        exact (not_le_of_gt (lt_of_lt_of_le h1 (Fin.le_last _))) h3
      let a : Fin (n + 1) := ⟨u.val, hu⟩
      let b : Fin (n + 1) := ⟨v.val, by
        have : v.val ≠ n + 1 := fun h ↦ hv_ne (Fin.ext h)
        omega⟩
      have hua : a.castSucc = u := Fin.ext rfl
      have hvb : b.castSucc = v := Fin.ext rfl
      simp only [← hua, ← hvb, extFix_apply_castSucc] at h2 h3
      exact ⟨(a, b), mem_visibleInversions_iff.mpr
        ⟨Fin.castSucc_lt_castSucc_iff.mp (hua ▸ hvb ▸ h1),
          Fin.castSucc_lt_castSucc_iff.mp h2, Fin.castSucc_le_castSucc_iff.mp h3⟩,
        Prod.ext hua hvb⟩
  have hfpf : (extFix σ').ellHatFPF = σ'.ellHatFPF := by
    have h1 := ellHat_sub_cycCount_eq_ellHatFPF (extFix σ').involutive
    have h2 := ellHat_sub_cycCount_eq_ellHatFPF σ'.involutive
    rw [InvolutionBruhat.ellHatFPF_def, InvolutionBruhat.ellHatFPF_def, ← h1, ← h2]
    rw [← InvolutionBruhat.ellHat_def, ← InvolutionBruhat.cycCount_def,
      ← InvolutionBruhat.ellHat_def, ← InvolutionBruhat.cycCount_def, hell, hcyc]
  exact ⟨hcyc, hell, hfpf⟩

private theorem extSwap_stats {n : ℕ} (j : Fin (n + 1)) (τ : InvolutionBruhat n) :
    (extSwap j τ).cycCount = τ.cycCount + 1 ∧
    (extSwap j τ).ellHat = τ.ellHat + (n - j.val) + 1 ∧
    (extSwap j τ).ellHatFPF = τ.ellHatFPF + (n - j.val) := by
  let σ := extSwap j τ
  let j₀ := j.castSucc
  let L := Fin.last (n + 1)
  have hjL : j₀ < L := Fin.castSucc_lt_last j
  have hcyc : σ.cycCount = τ.cycCount + 1 := by
    rw [InvolutionBruhat.cycCount_def, InvolutionBruhat.cycCount_def, cycCount_def, cycCount_def]
    let img := τ.val.cycPairs.image fun p ↦ (skipIdx j p.1, skipIdx j p.2)
    have hnot : (j₀, L) ∉ img := by
      rintro hp
      rcases Finset.mem_image.mp hp with ⟨⟨a, _⟩, _, heq⟩
      exact skipIdx_ne_castSucc j a (Prod.mk.inj heq).1
    have hinj : Function.Injective (fun p : Fin n × Fin n ↦ (skipIdx j p.1, skipIdx j p.2)) :=
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (skipIdx_injective j (Prod.mk.inj h).1)
        (skipIdx_injective j (Prod.mk.inj h).2)
    have heq : σ.val.cycPairs = insert (j₀, L) img := by
      ext ⟨u, v⟩
      simp only [img, Finset.mem_insert, Finset.mem_image, mem_cycPairs_iff]
      constructor
      · rintro ⟨huv, hσu⟩
        have huL : u ≠ L := Fin.ne_of_lt (lt_of_lt_of_le huv (Fin.le_last v))
        by_cases huj : u = j₀
        · subst huj
          have hvL : v = L := by rw [← hσu]; exact extSwap_apply_castSucc j τ
          exact Or.inl (Prod.ext rfl hvL)
        · let x := unskipIdx j u huj huL
          have hux : skipIdx j x = u := skipIdx_unskipIdx j u huj huL
          have hvx : skipIdx j (τ.val x) = v := by
            rw [← hσu, ← hux]; exact (extSwap_apply_skipIdx j τ x).symm
          exact Or.inr ⟨(x, τ.val x),
            ⟨(skipIdx_lt_iff j).mp (by rwa [hux, hvx]), rfl⟩, Prod.ext hux hvx⟩
      · rintro (heq' | ⟨⟨a, b⟩, ⟨hab, hτa⟩, heq'⟩)
        · cases heq'; exact ⟨hjL, extSwap_apply_castSucc j τ⟩
        · cases heq'
          exact ⟨(skipIdx_lt_iff j).mpr hab, by rw [← hτa]; exact extSwap_apply_skipIdx j τ a⟩
    rw [heq, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj, add_comm]
  have hell : σ.ellHat = τ.ellHat + (n - j.val) + 1 := by
    rw [InvolutionBruhat.ellHat_eq_card_visibleInversions,
      InvolutionBruhat.ellHat_eq_card_visibleInversions]
    let V₁ := τ.val.visibleInversions.image fun p ↦ (skipIdx j p.1, skipIdx j p.2)
    let φ : Fin n → Fin (n + 2) × Fin (n + 2) := fun x ↦
      if j₀ < skipIdx j (τ.val x) then (skipIdx j x, L) else (j₀, skipIdx j x)
    let S := Finset.univ.filter fun x : Fin n ↦ j.val ≤ x.val
    let V₂ := S.image φ
    have hinj₁ : Function.Injective (fun p : Fin n × Fin n ↦ (skipIdx j p.1, skipIdx j p.2)) :=
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (skipIdx_injective j (Prod.mk.inj h).1)
        (skipIdx_injective j (Prod.mk.inj h).2)
    have hinj₂ : Function.Injective φ := fun x y h ↦ by
      simp only [φ] at h
      split_ifs at h with hx hy hy
      · exact skipIdx_injective j (Prod.mk.inj h).1
      · exact absurd (Prod.mk.inj h).1 (skipIdx_ne_castSucc j x)
      · exact absurd (Prod.mk.inj h).1.symm (skipIdx_ne_castSucc j y)
      · exact skipIdx_injective j (Prod.mk.inj h).2
    have hScard : S.card = n - j.val := by
      rw [← Finset.card_range (n - j.val)]
      refine Finset.card_bij (fun x _ ↦ x.val - j.val) ?_ ?_ ?_
      · intro x hx; have := (Finset.mem_filter.mp hx).2; rw [Finset.mem_range]; omega
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
        ext; omega
      · intro k hk; have hkn := Finset.mem_range.mp hk
        exact ⟨⟨j.val + k, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
    have hdisj : Disjoint V₁ V₂ := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨⟨a, b⟩, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨x, _, hφ⟩
      simp only [φ] at hφ; split_ifs at hφ
      · exact skipIdx_ne_last j b (Prod.mk.inj hφ).2.symm
      · exact skipIdx_ne_castSucc j a (Prod.mk.inj hφ).1.symm
    have hnot0 : (j₀, L) ∉ V₁ ∪ V₂ := fun hm ↦ by
      rcases Finset.mem_union.mp hm with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨⟨a, _⟩, _, heq⟩
        exact skipIdx_ne_castSucc j a (Prod.mk.inj heq).1
      · rcases Finset.mem_image.mp h2 with ⟨x, _, hφ⟩
        simp only [φ] at hφ; split_ifs at hφ
        · exact skipIdx_ne_castSucc j x (Prod.mk.inj hφ).1
        · exact skipIdx_ne_last j x (Prod.mk.inj hφ).2
    have hunion : σ.val.visibleInversions = insert (j₀, L) (V₁ ∪ V₂) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_insert, Finset.mem_union, mem_visibleInversions_iff]
      constructor
      · rintro ⟨hab, hσba, hσba_le⟩
        have haL : a ≠ L := Fin.ne_of_lt (lt_of_lt_of_le hab (Fin.le_last b))
        have hbj : b ≠ j₀ := fun h ↦ by
          rw [h, show σ.val j₀ = L from extSwap_apply_castSucc j τ] at hσba_le
          exact (not_le_of_gt (lt_of_lt_of_le hab (Fin.le_last b))) hσba_le
        by_cases haj : a = j₀
        · subst haj
          by_cases hbL : b = L
          · subst hbL; exact Or.inl rfl
          · let x := unskipIdx j b hbj hbL
            have hbx : skipIdx j x = b := skipIdx_unskipIdx j b hbj hbL
            have hjx : j.val ≤ x.val := (castSucc_lt_skipIdx_iff j).mp (hbx ▸ hab)
            have hnot_gt : ¬ (j₀ < skipIdx j (τ.val x)) := by
              have hle : skipIdx j (τ.val x) ≤ j₀ := by
                have hs : σ.val b = skipIdx j (τ.val x) := by
                  rw [← hbx]; exact extSwap_apply_skipIdx j τ x
                rwa [hs] at hσba_le
              exact not_lt_of_ge hle
            refine Or.inr (Or.inr (Finset.mem_image.mpr ⟨x,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjx⟩, ?_⟩))
            simp [φ, hnot_gt, hbx]
        · let x := unskipIdx j a haj haL
          have hax : skipIdx j x = a := skipIdx_unskipIdx j a haj haL
          by_cases hbL : b = L
          · subst hbL
            have hσL : σ.val L = j₀ := extSwap_apply_last j τ
            have hσa : σ.val a = skipIdx j (τ.val x) := by
              rw [← hax]; exact extSwap_apply_skipIdx j τ x
            have hgt : j₀ < skipIdx j (τ.val x) := by rwa [hσL, hσa] at hσba
            have hjle : j₀ ≤ skipIdx j x := by rwa [hσL, ← hax] at hσba_le
            have hjx : j.val ≤ x.val := (castSucc_lt_skipIdx_iff j).mp
              (lt_of_le_of_ne hjle (skipIdx_ne_castSucc j x).symm)
            refine Or.inr (Or.inr (Finset.mem_image.mpr ⟨x,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjx⟩, ?_⟩))
            simp [φ, hgt, hax]
          · let y := unskipIdx j b hbj hbL
            have hby : skipIdx j y = b := skipIdx_unskipIdx j b hbj hbL
            have hσa : σ.val a = skipIdx j (τ.val x) := by
              rw [← hax]; exact extSwap_apply_skipIdx j τ x
            have hσb : σ.val b = skipIdx j (τ.val y) := by
              rw [← hby]; exact extSwap_apply_skipIdx j τ y
            refine Or.inr (Or.inl (Finset.mem_image.mpr ⟨(x, y),
              mem_visibleInversions_iff.mpr ⟨(skipIdx_lt_iff j).mp (by rwa [hax, hby]),
                (skipIdx_lt_iff j).mp (by rwa [← hσb, ← hσa]),
                (skipIdx_le_iff j).mp (by rwa [← hσb, hax])⟩, Prod.ext hax hby⟩))
      · rintro (heq | h1 | h2)
        · cases heq
          refine ⟨hjL, ?_, ?_⟩
          · rw [show σ.val L = j₀ from extSwap_apply_last j τ,
              show σ.val j₀ = L from extSwap_apply_castSucc j τ]
            exact hjL
          · rw [show σ.val L = j₀ from extSwap_apply_last j τ]
        · rcases Finset.mem_image.mp h1 with ⟨⟨x, y⟩, hxy, heq⟩
          cases heq
          obtain ⟨h1, h2, h3⟩ := mem_visibleInversions_iff.mp hxy
          refine ⟨(skipIdx_lt_iff j).mpr h1, ?_, ?_⟩
          · change (extSwap j τ).val (skipIdx j y) < (extSwap j τ).val (skipIdx j x)
            rw [extSwap_apply_skipIdx, extSwap_apply_skipIdx]
            exact (skipIdx_lt_iff j).mpr h2
          · change (extSwap j τ).val (skipIdx j y) ≤ skipIdx j x
            rw [extSwap_apply_skipIdx]
            exact (skipIdx_le_iff j).mpr h3
        · rcases Finset.mem_image.mp h2 with ⟨x, hxS, hφ⟩
          have hjx : j₀ < skipIdx j x :=
            (castSucc_lt_skipIdx_iff j).mpr (Finset.mem_filter.mp hxS).2
          simp only [φ] at hφ
          split_ifs at hφ with hgt
          · cases hφ
            have hσL : σ.val L = j₀ := extSwap_apply_last j τ
            refine ⟨lt_of_le_of_ne (Fin.le_last _) (skipIdx_ne_last j x), ?_, ?_⟩
            · rw [hσL]; change j₀ < (extSwap j τ).val (skipIdx j x)
              rwa [extSwap_apply_skipIdx]
            · rw [hσL]; exact hjx.le
          · cases hφ
            have hle : skipIdx j (τ.val x) ≤ j₀ := not_lt.mp hgt
            refine ⟨hjx, ?_, ?_⟩
            · change (extSwap j τ).val (skipIdx j x) < σ.val j₀
              rw [extSwap_apply_skipIdx, show σ.val j₀ = L from extSwap_apply_castSucc j τ]
              exact lt_of_le_of_lt hle hjL
            · change (extSwap j τ).val (skipIdx j x) ≤ j₀
              rwa [extSwap_apply_skipIdx]
    rw [hunion, Finset.card_insert_of_notMem hnot0, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hinj₁, Finset.card_image_of_injective _ hinj₂, hScard]
  have hfpf : σ.ellHatFPF = τ.ellHatFPF + (n - j.val) := by
    have h1 := ellHatFPF_add_cycCount_eq_ellHat σ.involutive
    have h2 := ellHatFPF_add_cycCount_eq_ellHat τ.involutive
    rw [← InvolutionBruhat.ellHatFPF_def, ← InvolutionBruhat.cycCount_def,
      ← InvolutionBruhat.ellHat_def] at h1 h2
    omega
  exact ⟨hcyc, hell, hfpf⟩

/-! ### Part 3: Recurrence for `R_{I_n}(q)` and Closed Form for `R_{I^{FPF}_{2n}}(q)` -/

private lemma sum_fin_pow_rev {R : Type*} [CommSemiring R] (m : ℕ) (q : R) :
    (∑ j : Fin (m + 1), q ^ (m - j.val)) = QAnalogue.qInt q (m + 1) := by
  rw [QAnalogue.qInt_def]
  refine Finset.sum_bij (fun j _ ↦ m - j.val) ?_ ?_ ?_ ?_
  · intro j _; rw [Finset.mem_range]; omega
  · intro j₁ _ j₂ _ h; have := j₁.isLt; have := j₂.isLt; ext; omega
  · intro r hr; have := Finset.mem_range.mp hr
    exact ⟨⟨m - r, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro _ _; rfl

private instance instUniqueInvolutionBruhatZero : Unique (InvolutionBruhat 0) where
  default := 1
  uniq σ := by ext x; exact x.elim0

private instance instUniqueInvolutionBruhatOne : Unique (InvolutionBruhat 1) where
  default := 1
  uniq σ := by ext x; fin_cases x; simp [Fin.eq_zero (σ.val 0)]

@[simp] theorem rankGenPoly_involutionBruhat_zero {R : Type*} [CommSemiring R] (q : R) :
    Order.rankGenPoly (InvolutionBruhat 0) q = 1 := by
  rw [rankGenPoly_involutionBruhat_eq, Fintype.sum_unique]
  change q ^ (1 : InvolutionBruhat 0).ellHat = 1
  simp

@[simp] theorem rankGenPoly_involutionBruhat_one {R : Type*} [CommSemiring R] (q : R) :
    Order.rankGenPoly (InvolutionBruhat 1) q = 1 := by
  rw [rankGenPoly_involutionBruhat_eq, Fintype.sum_unique]
  change q ^ (1 : InvolutionBruhat 1).ellHat = 1
  simp

/-- Three-term recurrence for `R_{I_n}(q)` (`arXiv1.tex:260-261`):
`R_{I_{n+2}}(q) = R_{I_{n+1}}(q) + q [n + 1]_q R_{I_n}(q)`. -/
theorem rankGenPoly_involutionBruhat_rec (n : ℕ) {R : Type*} [CommSemiring R] (q : R) :
    Order.rankGenPoly (InvolutionBruhat (n + 2)) q =
      Order.rankGenPoly (InvolutionBruhat (n + 1)) q +
        q * QAnalogue.qInt q (n + 1) * Order.rankGenPoly (InvolutionBruhat n) q := by
  rw [rankGenPoly_involutionBruhat_eq, rankGenPoly_involutionBruhat_eq,
    rankGenPoly_involutionBruhat_eq]
  rw [← Fintype.sum_equiv (involutionLastEquiv n).symm _ (fun σ ↦ q ^ σ.ellHat) (fun _ ↦ rfl),
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun σ' _ ↦ ?_
    change q ^ (extFix σ').ellHat = q ^ σ'.ellHat
    rw [(extFix_stats σ').2.1]
  · have hterm : ∀ (j : Fin (n + 1)) (τ : InvolutionBruhat n),
        q ^ ((involutionLastEquiv n).symm (Sum.inr (j, τ))).ellHat =
          q * q ^ (n - j.val) * q ^ τ.ellHat := fun j τ ↦ by
      change q ^ (extSwap j τ).ellHat = _
      rw [(extSwap_stats j τ).2.1, pow_add, pow_add, pow_one]; ring
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, sum_fin_pow_rev]

private lemma isPerfectMatching_of_cycCount_eq {m : ℕ} {σ : InvolutionBruhat (2 * m)}
    (hc : σ.cycCount = m) : TauCeti.IsPerfectMatching σ.val := by
  rw [TauCeti.isPerfectMatching_iff]
  refine ⟨σ.involutive, fun i hfix ↦ ?_⟩
  let U := Finset.univ.filter fun x : Fin (2 * m) ↦ (bianePath σ).step x = .up
  let D := Finset.univ.filter fun x : Fin (2 * m) ↦ (bianePath σ).step x = .down
  have hD : D.card = m := by
    change motzkinDownCount (bianePath σ) = m
    rw [motzkinDownCount_bianePath, hc]
  have hU : U.card = m := by
    rw [(motzkin_up_eq_down_and_two_mul_le (bianePath σ)).1, motzkinDownCount_bianePath, hc]
  have hdisj : Disjoint U D := Finset.disjoint_left.mpr fun x hxU hxD ↦ by
    have h1 := (Finset.mem_filter.mp hxU).2; have h2 := (Finset.mem_filter.mp hxD).2
    rw [h1] at h2; cases h2
  have hlev : (bianePath σ).step i = .level := by
    rw [bianePath_step, bianeStep_eq_level_iff]; exact hfix.symm
  have hni : i ∉ U ∪ D := fun hm ↦ by
    rcases Finset.mem_union.mp hm with h1 | h2
    · have := (Finset.mem_filter.mp h1).2; rw [hlev] at this; cases this
    · have := (Finset.mem_filter.mp h2).2; rw [hlev] at this; cases this
  have hle : (insert i (U ∪ D)).card ≤ 2 * m := by
    simpa using Finset.card_le_univ (insert i (U ∪ D))
  rw [Finset.card_insert_of_notMem hni, Finset.card_union_of_disjoint hdisj, hU, hD] at hle
  omega

private def fpfEquivMaxCycCount (m : ℕ) :
    FPFInvolutionBruhat m ≃ { σ : InvolutionBruhat (2 * m) // σ.cycCount = m } where
  toFun τ := ⟨τ.toInvolutionBruhat m, by
    rw [InvolutionBruhat.cycCount_def, FPFInvolutionBruhat.toInvolutionBruhat_apply_val]
    exact cycCount_eq_of_isPerfectMatching τ.isPerfectMatching⟩
  invFun s := ⟨s.1.val, isPerfectMatching_of_cycCount_eq s.2⟩
  left_inv _ := by refine FPFInvolutionBruhat.ext (Perm.ext fun x ↦ ?_); simp
  right_inv _ := by refine Subtype.ext (InvolutionBruhat.ext (Perm.ext fun x ↦ ?_)); simp

private lemma rankGenPoly_fpf_eq_filter_sum (m : ℕ) {R : Type*} [CommSemiring R] (q : R) :
    Order.rankGenPoly (FPFInvolutionBruhat m) q =
      ∑ σ : InvolutionBruhat (2 * m), if σ.cycCount = m then q ^ σ.ellHatFPF else 0 := by
  rw [rankGenPoly_fpfInvolutionBruhat_eq]
  have heq : (∑ τ : FPFInvolutionBruhat m, q ^ τ.ellHatFPF) =
      ∑ s : { σ : InvolutionBruhat (2 * m) // σ.cycCount = m }, q ^ s.1.ellHatFPF :=
    Fintype.sum_equiv (fpfEquivMaxCycCount m) _ _ fun τ ↦ by
      simp [fpfEquivMaxCycCount, FPFInvolutionBruhat.ellHatFPF_def,
        InvolutionBruhat.ellHatFPF_def]
  rw [heq, ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun σ : InvolutionBruhat (2 * m) ↦ σ.cycCount = m)
    (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
    (fun σ ↦ q ^ σ.ellHatFPF)).symm

/-- Closed-form product formula (`arXiv1.tex:258`):
`R_{I^{FPF}_{2n}}(q) = ∏_{k = 0}^{n - 1} [2k + 1]_q = [2n - 1]_q!!`. -/
theorem rankGenPoly_fpfInvolutionBruhat_eq_prod (n : ℕ) {R : Type*} [CommSemiring R] (q : R) :
    Order.rankGenPoly (FPFInvolutionBruhat n) q =
      ∏ k ∈ Finset.range n, QAnalogue.qInt q (2 * k + 1) := by
  induction n with
  | zero =>
    rw [rankGenPoly_fpf_eq_filter_sum, Finset.prod_range_zero]
    change (∑ σ : InvolutionBruhat 0, if σ.cycCount = 0 then q ^ σ.ellHatFPF else 0) = 1
    rw [Fintype.sum_unique]
    change (if (1 : InvolutionBruhat 0).cycCount = 0 then
      q ^ (1 : InvolutionBruhat 0).ellHatFPF else 0) = 1
    simp [InvolutionBruhat.cycCount_def]
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih, rankGenPoly_fpf_eq_filter_sum (m + 1),
      rankGenPoly_fpf_eq_filter_sum m]
    change (∑ σ : InvolutionBruhat (2 * m + 2), _) = _
    rw [← Fintype.sum_equiv (involutionLastEquiv (2 * m)).symm _
      (fun σ : InvolutionBruhat (2 * m + 2) ↦
        if σ.cycCount = m + 1 then q ^ σ.ellHatFPF else 0) (fun _ ↦ rfl),
      Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hleft : (∑ σ' : InvolutionBruhat (2 * m + 1),
        if ((involutionLastEquiv (2 * m)).symm (Sum.inl σ')).cycCount = m + 1 then
          q ^ ((involutionLastEquiv (2 * m)).symm (Sum.inl σ')).ellHatFPF else 0) = 0 := by
      refine Finset.sum_eq_zero fun σ' _ ↦ ?_
      change (if (extFix σ').cycCount = m + 1 then _ else 0) = 0
      rw [(extFix_stats σ').1]
      have hle := two_mul_cycCount_le σ'
      have hne : σ'.cycCount ≠ m + 1 := by omega
      simp [hne]
    rw [hleft, zero_add]
    have hright : ∀ (j : Fin (2 * m + 1)) (τ : InvolutionBruhat (2 * m)),
        (if ((involutionLastEquiv (2 * m)).symm (Sum.inr (j, τ))).cycCount = m + 1 then
          q ^ ((involutionLastEquiv (2 * m)).symm (Sum.inr (j, τ))).ellHatFPF else 0) =
          q ^ (2 * m - j.val) * (if τ.cycCount = m then q ^ τ.ellHatFPF else 0) := fun j τ ↦ by
      change (if (extSwap j τ).cycCount = m + 1 then q ^ (extSwap j τ).ellHatFPF else 0) = _
      rw [(extSwap_stats j τ).1, (extSwap_stats j τ).2.2]
      by_cases hc : τ.cycCount = m
      · simp [hc, pow_add, mul_comm]
      · simp [hc]
    simp_rw [hright, ← Finset.mul_sum, ← Finset.sum_mul, sum_fin_pow_rev, mul_comm]

/-- Full Corollary 1.2 (`c:watson`, `arXiv1.tex:181-187`): both equalities
`∑_{δ ∈ D_{2n}} H[δ; q] = q^n R_{I^{FPF}_{2n}}(q) = q^n ∏_{k=1}^n [2k - 1]_q`. -/
theorem cor_watson (n : ℕ) {R : Type*} [CommSemiring R] (q : R) :
    (∑ δ : DyckPath (2 * n) 0 0, polyH δ.1 q) =
      q ^ n * Order.rankGenPoly (FPFInvolutionBruhat n) q ∧
    q ^ n * Order.rankGenPoly (FPFInvolutionBruhat n) q =
      q ^ n * ∏ k ∈ Finset.range n, QAnalogue.qInt q (2 * k + 1) := by
  refine ⟨?_, by rw [rankGenPoly_fpfInvolutionBruhat_eq_prod]⟩
  rw [rankGenPoly_fpfInvolutionBruhat_eq, sum_dyck_polyH_eq_sum_ellHatFPF]

/-- Equation (3.1) (`eq:BLM`, `arXiv1.tex:458-460`):
`∑_{δ ∈ D_{2n}} H̃[δ; q] = R_{I^{FPF}_{2n}}(q) = ∏_{k=1}^n [2k - 1]_q`. -/
theorem eq_BLM (n : ℕ) {R : Type*} [CommSemiring R] (q : R) :
    (∑ δ : DyckPath (2 * n) 0 0, polyHTilde δ.1 q) =
      Order.rankGenPoly (FPFInvolutionBruhat n) q ∧
    Order.rankGenPoly (FPFInvolutionBruhat n) q =
      ∏ k ∈ Finset.range n, QAnalogue.qInt q (2 * k + 1) := by
  refine ⟨?_, rankGenPoly_fpfInvolutionBruhat_eq_prod n q⟩
  rw [rankGenPoly_fpfInvolutionBruhat_eq]
  simp_rw [polyHTilde_eq_sum]
  let e : (Σ δ : DyckPath (2 * n) 0 0, MotzkinLabeling δ.1) ≃ LabeledDyckPath n :=
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun p ↦ ⟨p.path, p.label⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [← Fintype.sum_sigma (f := fun x : Σ δ : DyckPath (2 * n) 0 0, MotzkinLabeling δ.1 ↦
    q ^ statHTilde ⟨x.1.1, x.2⟩)]
  refine Fintype.sum_equiv (e.trans (fpfBianeEquiv n).symm) _ _ fun ⟨δ, lam⟩ ↦ ?_
  have happ := (fpfBianeEquiv n).apply_symm_apply ⟨δ, lam⟩
  have h1 : (bianeEquiv (2 * n) (((fpfBianeEquiv n).symm ⟨δ, lam⟩).toInvolutionBruhat n)).path =
      δ.1 := congrArg (fun p : LabeledDyckPath n ↦ p.path.1) happ
  have hval : ∀ {a b : LabeledDyckPath n}, a = b →
      ∀ i ha hb, (a.label i ha).val = (b.label i hb).val := by rintro a _ rfl; simp
  have hs : bianeEquiv (2 * n) (((fpfBianeEquiv n).symm ⟨δ, lam⟩).toInvolutionBruhat n) =
      ⟨δ.1, lam⟩ := LabeledMotzkinPath.ext h1 (labeling_heq δ.1 h1 (hval happ))
  have hst := statHTilde_bianeEquiv_eq_ellHatFPF
    (((fpfBianeEquiv n).symm ⟨δ, lam⟩).toInvolutionBruhat n)
  rw [hs, InvolutionBruhat.ellHatFPF_def, FPFInvolutionBruhat.toInvolutionBruhat_apply_val,
    ← FPFInvolutionBruhat.ellHatFPF_def] at hst
  simp only [Equiv.trans_apply, Equiv.coe_fn_mk, e]
  exact congrArg (q ^ ·) hst

/-- Equation (4.1) (`eq:watson`, `arXiv1.tex:481-484`): Watson's full Dyck-path identity
`∑_{δ ∈ D_{2n}} ∏_{i ∈ [n]} q^{d_i(δ) - 2i} [d_i(δ) - 2i + 1]_q = ∏_{k=1}^n [2k - 1]_q`. -/
theorem eq_watson (n : ℕ) {R : Type*} [CommSemiring R] (q : R) :
    (∑ δ : DyckPath (2 * n) 0 0,
      ∏ r : Fin n, q ^ ((downStepPos δ r).val + 1 - 2 * (r.val + 1)) *
        QAnalogue.qInt q ((downStepPos δ r).val + 1 - 2 * (r.val + 1) + 1)) =
      ∏ k ∈ Finset.range n, QAnalogue.qInt q (2 * k + 1) := by
  simp_rw [← watson_polyHTilde_eq]
  exact (eq_BLM n q).1.trans (eq_BLM n q).2

/-! ### Part 4: Section 4.3 — Deodhar–Srinivasan `q`-Binomial Identity and Motzkin Form -/

private lemma mul_qInt_sub_one {R : Type*} [CommRing R] (M : ℕ) (q : R) :
    (q - 1) * QAnalogue.qInt q M = q ^ M - 1 := by
  rw [QAnalogue.qInt_def]
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma binom_guarded_succ {R : Type*} [CommRing R] {m c : ℕ} (hc2 : 2 * c ≤ m) (k : ℕ) :
    (if c ≤ k + 1 then (Nat.choose (m + 1 - 2 * c) (k + 1 - c) : R) else 0) =
      (if c ≤ k + 1 then (Nat.choose (m - 2 * c) (k + 1 - c) : R) else 0) +
      (if c ≤ k then (Nat.choose (m - 2 * c) (k - c) : R) else 0) := by
  have hm : m + 1 - 2 * c = (m - 2 * c) + 1 := by omega
  by_cases hc : c ≤ k
  · have hc1 : c ≤ k + 1 := by omega
    have hk : k + 1 - c = (k - c) + 1 := by omega
    simp only [hc, hc1, ↓reduceIte, hm, hk, Nat.choose_succ_succ, Nat.cast_add]
    ring
  · by_cases heq : c = k + 1
    · subst heq; simp [hc]
    · have hnc1 : ¬ (c ≤ k + 1) := by omega
      simp [hc, hnc1]

private lemma qBinom_three_term_rec {R : Type*} [CommRing R] (m k : ℕ) (q : R) :
    QAnalogue.qBinom q (m + 2) (k + 1) =
      QAnalogue.qBinom q (m + 1) (k + 1) + QAnalogue.qBinom q (m + 1) k +
        (q ^ (m + 1) - 1) * QAnalogue.qBinom q m k := by
  by_cases hgt : m + 1 < k
  · rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega : m + 2 < k + 1),
      QAnalogue.qBinom_eq_zero_of_lt q (by omega : m + 1 < k + 1),
      QAnalogue.qBinom_eq_zero_of_lt q hgt,
      QAnalogue.qBinom_eq_zero_of_lt q (by omega : m < k)]
    ring
  · rcases eq_or_lt_of_le (not_lt.mp hgt) with rfl | hlt
    · rw [QAnalogue.qBinom_self, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self (m + 1)),
        QAnalogue.qBinom_self, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self m)]
      ring
    · have h1 := QAnalogue.qBinom_succ_succ' q (m + 1) k
      have h2 := congrArg ((q - 1) * ·) (QAnalogue.qBinom_mul_qInt_sub q m k)
      have hL : (q - 1) * (QAnalogue.qBinom q (m + 1) k * QAnalogue.qInt q (m + 1 - k)) =
          QAnalogue.qBinom q (m + 1) k * (q ^ (m + 1 - k) - 1) := by
        calc (q - 1) * (QAnalogue.qBinom q (m + 1) k * QAnalogue.qInt q (m + 1 - k))
            = QAnalogue.qBinom q (m + 1) k * ((q - 1) * QAnalogue.qInt q (m + 1 - k)) := by ring
          _ = QAnalogue.qBinom q (m + 1) k * (q ^ (m + 1 - k) - 1) := by
              rw [mul_qInt_sub_one]
      have hR : (q - 1) * (QAnalogue.qInt q (m + 1) * QAnalogue.qBinom q m k) =
          (q ^ (m + 1) - 1) * QAnalogue.qBinom q m k := by
        rw [← mul_assoc, mul_qInt_sub_one]
      rw [hL, hR] at h2
      rw [h1, ← h2]
      ring

/-- Involution sum in the Deodhar–Srinivasan identity (`eq:deodhar`, `arXiv1.tex:980`):
`∑_{σ ∈ I_n} (q - 1)^{c(σ)} q^{ellHatFPF(σ)} C(n - 2 c(σ), k - c(σ))` (with standard convention
`C(m, r) = 0` when `r < 0`, i.e., `k < c(σ)`). -/
noncomputable def dsInvolutionSum {R : Type*} [CommRing R] (n k : ℕ) (q : R) : R :=
  ∑ σ : InvolutionBruhat n, (q - 1) ^ σ.cycCount * q ^ σ.ellHatFPF *
    (if σ.cycCount ≤ k then (Nat.choose (n - 2 * σ.cycCount) (k - σ.cycCount) : R) else 0)

/-- Motzkin-path sum in Equation (4.2) (`eq:deodhar`, `arXiv1.tex:980`):
`∑_{μ ∈ M_n} (q - 1)^{s(μ)} H̃[μ; q] C(n - 2 s(μ), k - s(μ))`. -/
def dsMotzkinSum {R : Type*} [CommRing R] (n k : ℕ) (q : R) : R :=
  ∑ μ : MotzkinPath n 0 0, (q - 1) ^ motzkinDownCount μ * polyHTilde μ q *
    (if motzkinDownCount μ ≤ k then
      (Nat.choose (n - 2 * motzkinDownCount μ) (k - motzkinDownCount μ) : R) else 0)

/-- First equality of Equation (4.2) (`[DS01, Thm. 1.2]`, `arXiv1.tex:980`):
`qBinom q n k = dsInvolutionSum n k q`. -/
theorem eq_deodhar_involution {R : Type*} [CommRing R] (n k : ℕ) (q : R) :
    QAnalogue.qBinom q n k = dsInvolutionSum n k q := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    match n with
    | 0 =>
      rw [dsInvolutionSum, Fintype.sum_unique]
      have hc : (default : InvolutionBruhat 0).cycCount = 0 := by
        change (1 : InvolutionBruhat 0).cycCount = 0
        simp [InvolutionBruhat.cycCount_def]
      have hf : (default : InvolutionBruhat 0).ellHatFPF = 0 := InvolutionBruhat.ellHatFPF_one 0
      rw [hc, hf]
      cases k with
      | zero => simp
      | succ k' => simp
    | 1 =>
      rw [dsInvolutionSum, Fintype.sum_unique]
      have hc : (default : InvolutionBruhat 1).cycCount = 0 := by
        change (1 : InvolutionBruhat 1).cycCount = 0
        simp [InvolutionBruhat.cycCount_def]
      have hf : (default : InvolutionBruhat 1).ellHatFPF = 0 := InvolutionBruhat.ellHatFPF_one 1
      rw [hc, hf]
      match k with
      | 0 => simp [QAnalogue.qBinom_zero_right]
      | 1 => simp [QAnalogue.qBinom_self]
      | k' + 2 =>
        rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega : 1 < k' + 2)]
        simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k' + 2)]
    | m + 2 =>
      cases k with
      | zero =>
        rw [QAnalogue.qBinom_zero_right, dsInvolutionSum,
          ← Fintype.sum_equiv (involutionLastEquiv m).symm _ _ (fun _ ↦ rfl),
          Fintype.sum_sum_type, Fintype.sum_prod_type]
        have hright : (∑ j : Fin (m + 1), ∑ τ : InvolutionBruhat m,
            (q - 1) ^ ((involutionLastEquiv m).symm (Sum.inr (j, τ))).cycCount *
              q ^ ((involutionLastEquiv m).symm (Sum.inr (j, τ))).ellHatFPF *
              (if ((involutionLastEquiv m).symm (Sum.inr (j, τ))).cycCount ≤ 0 then
                (Nat.choose (m + 2 - 2 * ((involutionLastEquiv m).symm (Sum.inr (j, τ))).cycCount)
                  (0 - ((involutionLastEquiv m).symm (Sum.inr (j, τ))).cycCount) : R)
              else 0)) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun τ _ ↦ ?_
          change _ * (if (extSwap j τ).cycCount ≤ 0 then _ else 0) = 0
          rw [(extSwap_stats j τ).1]
          simp
        have hleft : (∑ σ' : InvolutionBruhat (m + 1),
            (q - 1) ^ ((involutionLastEquiv m).symm (Sum.inl σ')).cycCount *
              q ^ ((involutionLastEquiv m).symm (Sum.inl σ')).ellHatFPF *
              (if ((involutionLastEquiv m).symm (Sum.inl σ')).cycCount ≤ 0 then
                (Nat.choose (m + 2 - 2 * ((involutionLastEquiv m).symm (Sum.inl σ')).cycCount)
                  (0 - ((involutionLastEquiv m).symm (Sum.inl σ')).cycCount) : R)
              else 0)) = dsInvolutionSum (m + 1) 0 q := by
          rw [dsInvolutionSum]
          refine Finset.sum_congr rfl fun σ' _ ↦ ?_
          change (q - 1) ^ (extFix σ').cycCount * q ^ (extFix σ').ellHatFPF *
            (if (extFix σ').cycCount ≤ 0 then
              (Nat.choose (m + 2 - 2 * (extFix σ').cycCount)
                (0 - (extFix σ').cycCount) : R) else 0) = _
          rw [(extFix_stats σ').1, (extFix_stats σ').2.2]
          by_cases hc0 : σ'.cycCount ≤ 0
          · have h0 : σ'.cycCount = 0 := Nat.eq_zero_of_le_zero hc0
            simp [h0]
          · simp [hc0]
        rw [hright, add_zero, hleft, ← ih (m + 1) (by omega) 0, QAnalogue.qBinom_zero_right]
      | succ k' =>
        rw [qBinom_three_term_rec m k' q, ih (m + 1) (by omega) (k' + 1),
          ih (m + 1) (by omega) k', ih m (by omega) k']
        conv_rhs =>
          rw [dsInvolutionSum,
            ← Fintype.sum_equiv (involutionLastEquiv m).symm _ _ (fun _ ↦ rfl),
            Fintype.sum_sum_type, Fintype.sum_prod_type]
        have hleft : (∑ σ' : InvolutionBruhat (m + 1),
            (q - 1) ^ ((involutionLastEquiv m).symm (Sum.inl σ')).cycCount *
              q ^ ((involutionLastEquiv m).symm (Sum.inl σ')).ellHatFPF *
              (if ((involutionLastEquiv m).symm (Sum.inl σ')).cycCount ≤ k' + 1 then
                (Nat.choose (m + 2 - 2 * ((involutionLastEquiv m).symm (Sum.inl σ')).cycCount)
                  (k' + 1 - ((involutionLastEquiv m).symm (Sum.inl σ')).cycCount) : R)
              else 0)) =
            dsInvolutionSum (m + 1) (k' + 1) q + dsInvolutionSum (m + 1) k' q := by
          rw [dsInvolutionSum, dsInvolutionSum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun σ' _ ↦ ?_
          rw [show (involutionLastEquiv m).symm (Sum.inl σ') = extFix σ' from rfl,
            (extFix_stats σ').1, (extFix_stats σ').2.2]
          have hbin := binom_guarded_succ (R := R) (two_mul_cycCount_le σ') k'
          have hm2 : m + 2 - 2 * σ'.cycCount = (m + 1) + 1 - 2 * σ'.cycCount := rfl
          rw [hm2, hbin, mul_add]
        have hright : (∑ j : Fin (m + 1), ∑ τ : InvolutionBruhat m,
            (q - 1) ^ ((involutionLastEquiv m).symm (Sum.inr (j, τ))).cycCount *
              q ^ ((involutionLastEquiv m).symm (Sum.inr (j, τ))).ellHatFPF *
              (if ((involutionLastEquiv m).symm (Sum.inr (j, τ))).cycCount ≤ k' + 1 then
                (Nat.choose (m + 2 - 2 * ((involutionLastEquiv m).symm (Sum.inr (j, τ))).cycCount)
                  (k' + 1 - ((involutionLastEquiv m).symm (Sum.inr (j, τ))).cycCount) : R)
              else 0)) =
            (q ^ (m + 1) - 1) * dsInvolutionSum m k' q := by
          have hterm : ∀ (j : Fin (m + 1)) (τ : InvolutionBruhat m),
              (q - 1) ^ ((involutionLastEquiv m).symm (Sum.inr (j, τ))).cycCount *
                q ^ ((involutionLastEquiv m).symm (Sum.inr (j, τ))).ellHatFPF *
                (if ((involutionLastEquiv m).symm (Sum.inr (j, τ))).cycCount ≤ k' + 1 then
                  (Nat.choose
                    (m + 2 - 2 * ((involutionLastEquiv m).symm (Sum.inr (j, τ))).cycCount)
                    (k' + 1 - ((involutionLastEquiv m).symm (Sum.inr (j, τ))).cycCount) : R)
                else 0) =
              ((q - 1) * q ^ (m - j.val)) *
                ((q - 1) ^ τ.cycCount * q ^ τ.ellHatFPF *
                  (if τ.cycCount ≤ k' then
                    (Nat.choose (m - 2 * τ.cycCount) (k' - τ.cycCount) : R) else 0)) :=
            fun j τ ↦ by
              rw [show (involutionLastEquiv m).symm (Sum.inr (j, τ)) = extSwap j τ from rfl,
                (extSwap_stats j τ).1, (extSwap_stats j τ).2.2]
              have hiff : (τ.cycCount + 1 ≤ k' + 1) ↔ (τ.cycCount ≤ k') := Nat.succ_le_succ_iff
              have hn : m + 2 - 2 * (τ.cycCount + 1) = m - 2 * τ.cycCount := by omega
              have hk : k' + 1 - (τ.cycCount + 1) = k' - τ.cycCount := by omega
              rw [ite_congr (propext hiff) (fun _ ↦ by rw [hn, hk]) (fun _ ↦ rfl),
                pow_succ, pow_add]
              ring
          simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
            sum_fin_pow_rev, mul_qInt_sub_one, dsInvolutionSum]
        rw [hleft, hright]

/-- Second equality of Equation (4.2) (`eq:deodhar`, `arXiv1.tex:980`): translation from
involutions to Motzkin paths via Biane's bijection. -/
theorem dsInvolutionSum_eq_dsMotzkinSum {R : Type*} [CommRing R] (n k : ℕ) (q : R) :
    dsInvolutionSum n k q = dsMotzkinSum n k q := by
  symm
  rw [dsMotzkinSum, dsInvolutionSum]
  simp_rw [polyHTilde_eq_sum, Finset.mul_sum, Finset.sum_mul]
  let e : (Σ μ : MotzkinPath n 0 0, MotzkinLabeling μ) ≃ LabeledMotzkinPath n :=
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun p ↦ ⟨p.path, p.label⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [← Fintype.sum_sigma (f := fun x : Σ μ : MotzkinPath n 0 0, MotzkinLabeling μ ↦
    (q - 1) ^ motzkinDownCount x.1 * q ^ statHTilde ⟨x.1, x.2⟩ *
      (if motzkinDownCount x.1 ≤ k then
        (Nat.choose (n - 2 * motzkinDownCount x.1) (k - motzkinDownCount x.1) : R) else 0))]
  refine Fintype.sum_equiv (e.trans (bianeEquiv n).symm) _ _ fun ⟨μ, lam⟩ ↦ ?_
  let σ := (bianeEquiv n).symm ⟨μ, lam⟩
  have happ : bianeEquiv n σ = ⟨μ, lam⟩ := (bianeEquiv n).apply_symm_apply ⟨μ, lam⟩
  have hpath : bianePath σ = μ := congrArg LabeledMotzkinPath.path happ
  have hdown : motzkinDownCount μ = σ.cycCount := by
    rw [← hpath, motzkinDownCount_bianePath]
  have htilde : statHTilde ⟨μ, lam⟩ = σ.ellHatFPF := by
    rw [← happ, statHTilde_bianeEquiv_eq_ellHatFPF]
  dsimp only [Equiv.trans_apply, Equiv.coe_fn_mk, e]
  by_cases hk : σ.cycCount ≤ k <;> simp [σ, hdown, htilde, hk]

/-- Full Equation (4.2) (`eq:deodhar`, `arXiv1.tex:980`): both equalities of the
Deodhar–Srinivasan identity and its Motzkin-path translation. -/
theorem eq_deodhar {R : Type*} [CommRing R] (n k : ℕ) (q : R) :
    QAnalogue.qBinom q n k = dsInvolutionSum n k q ∧
    dsInvolutionSum n k q = dsMotzkinSum n k q :=
  ⟨eq_deodhar_involution n k q, dsInvolutionSum_eq_dsMotzkinSum n k q⟩

/-- Motzkin-path form of Equation (4.2) (`eq:deodhar`, `arXiv1.tex:980`). -/
theorem eq_deodhar_motzkin {R : Type*} [CommRing R] (n k : ℕ) (q : R) :
    QAnalogue.qBinom q n k = dsMotzkinSum n k q :=
  (eq_deodhar_involution n k q).trans (dsInvolutionSum_eq_dsMotzkinSum n k q)

end Papers.arxiv_2106_06021
