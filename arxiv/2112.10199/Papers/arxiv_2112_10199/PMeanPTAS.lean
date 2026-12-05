module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Edin Husić, Aniket Murhekar,
   László Végh, "Tractable Fragments of the Maximum Nash Welfare Problem", arXiv:2112.10199,
   https://arxiv.org/abs/2112.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10199.PTAS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.3: Extensions (`p`-Mean Welfare PTAS and Exact `k`-ary Algorithm)

Formalizes Section 3.3 of `arXiv:2112.10199`:
* **Theorem 2** (`main.tex:378`): PTAS for maximizing symmetric `p`-mean welfare (`p ∈ ℝ`) under
  identical additive valuations (`pMeanPtasSolve`, `theorem_pMean_ptas`).
* **Theorem 3** (`thm:mnwkary`, `main.tex:383`): Exact polynomial-time dynamic programming
  algorithm for weighted Maximum Nash Welfare with identical `k`-ary valuations for constant `k`
  (`karySolve`, `theorem_mnw_kary`).
-/

public section

namespace Papers.arxiv_2112_10199

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Part 1: Theorem 2 (`main.tex:378`) — PTAS for Symmetric `p`-Mean Welfare -/

/-- `p`-mean welfare is invariant under permuting agents when valuations are identical. -/
theorem pMeanWelfare_relabel_identical {n m : ℕ} {I : WeightedInstance n m} (hid : I.IsIdentical)
    (p : ℝ) (x : BundleAllocation n m) (σ : Equiv.Perm (Fin n)) :
    I.pMeanWelfare p (x.relabel σ) = I.pMeanWelfare p x := by
  by_cases hn : 0 < n
  · by_cases hp0 : p = 0
    · subst hp0
      rw [I.pMeanWelfare_zero hn, I.pMeanWelfare_zero hn]
      exact WeightedInstance.nashWelfare_relabel_identical
        (I := WeightedInstance.mk I.val I.val_empty (fun _ => 1) (fun _ => zero_lt_one))
        hid x σ
    · by_cases hzero : p < 0 ∧ ∃ i : Fin n, I.val.val i (x.bundle i) = 0
      · obtain ⟨hp_neg, i, hi⟩ := hzero
        have hzero1 : ∃ j : Fin n, I.val.val j ((x.relabel σ).bundle j) = 0 := by
          refine ⟨σ.symm i, ?_⟩
          change I.val.val (σ.symm i) (x.bundle (σ (σ.symm i))) = 0
          rw [Equiv.apply_symm_apply, hid (σ.symm i) i (x.bundle i)]
          exact hi
        rw [I.pMeanWelfare_of_neg_zero hn hp_neg hzero1,
          I.pMeanWelfare_of_neg_zero hn hp_neg ⟨i, hi⟩]
      · have hzero1 : ¬ (p < 0 ∧ ∃ j : Fin n, I.val.val j ((x.relabel σ).bundle j) = 0) := by
          rintro ⟨hp_neg, j, hj⟩
          apply hzero
          refine ⟨hp_neg, σ j, ?_⟩
          rw [← hid j (σ j) (x.bundle (σ j))]
          exact hj
        rw [I.pMeanWelfare_of_ne_zero hn hp0 hzero1, I.pMeanWelfare_of_ne_zero hn hp0 hzero]
        congr 2
        have h1 : ∀ i : Fin n,
            I.val.val i ((x.relabel σ).bundle i) = I.val.val (σ i) (x.bundle (σ i)) :=
          fun i => hid i (σ i) (x.bundle (σ i))
        simp_rw [h1]
        exact Equiv.sum_comp σ (fun i => (I.val.val i (x.bundle i)) ^ p)
  · rw [I.pMeanWelfare_of_not_pos hn, I.pMeanWelfare_of_not_pos hn]

/-- `p`-mean welfare is monotone in individual agent utilities for every `p ∈ ℝ`. -/
theorem pMeanWelfare_mono {n m : ℕ} (I : WeightedInstance n m) (p : ℝ)
    {x y : BundleAllocation n m}
    (h : ∀ i : Fin n, I.val.val i (x.bundle i) ≤ I.val.val i (y.bundle i)) :
    I.pMeanWelfare p x ≤ I.pMeanWelfare p y := by
  by_cases hn : 0 < n
  · by_cases hp0 : p = 0
    · subst hp0
      rw [I.pMeanWelfare_zero hn, I.pMeanWelfare_zero hn]
      exact WeightedInstance.nashWelfare_mono
        (I := WeightedInstance.mk I.val I.val_empty (fun _ => 1) (fun _ => zero_lt_one)) h
    · by_cases hzx : p < 0 ∧ ∃ i : Fin n, I.val.val i (x.bundle i) = 0
      · rw [I.pMeanWelfare_of_neg_zero hn hzx.1 hzx.2]
        exact I.pMeanWelfare_nonneg p y
      · have hzy : ¬ (p < 0 ∧ ∃ i : Fin n, I.val.val i (y.bundle i) = 0) := by
          rintro ⟨hp_neg, i, hi⟩
          exact hzx ⟨hp_neg, i, le_antisymm ((h i).trans hi.le) (I.val_nonneg i _)⟩
        rw [I.pMeanWelfare_of_ne_zero hn hp0 hzx, I.pMeanWelfare_of_ne_zero hn hp0 hzy]
        rcases lt_or_gt_of_ne hp0 with hp_neg | hp_pos
        · have hx_pos : ∀ i : Fin n, 0 < I.val.val i (x.bundle i) := by
            intro i
            by_contra hle; push Not at hle
            exact hzx ⟨hp_neg, i, le_antisymm hle (I.val_nonneg i _)⟩
          have hy_pos : ∀ i : Fin n, 0 < I.val.val i (y.bundle i) :=
            fun i => lt_of_lt_of_le (hx_pos i) (h i)
          have hsum_ge : ∑ i : Fin n, (I.val.val i (y.bundle i)) ^ p ≤
              ∑ i : Fin n, (I.val.val i (x.bundle i)) ^ p :=
            Finset.sum_le_sum fun i _ =>
              Real.rpow_le_rpow_of_nonpos (hx_pos i) (h i) hp_neg.le
          have hy_sum_pos : 0 < (1 / (n : ℝ)) * ∑ i : Fin n, (I.val.val i (y.bundle i)) ^ p := by
            have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
            exact mul_pos (by positivity) (Finset.sum_pos
              (fun i _ => Real.rpow_pos_of_pos (hy_pos i) p)
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩))
          exact Real.rpow_le_rpow_of_nonpos hy_sum_pos
            (mul_le_mul_of_nonneg_left hsum_ge (by positivity))
            (div_nonpos_of_nonneg_of_nonpos zero_le_one hp_neg.le)
        · have hsum_le : ∑ i : Fin n, (I.val.val i (x.bundle i)) ^ p ≤
              ∑ i : Fin n, (I.val.val i (y.bundle i)) ^ p :=
            Finset.sum_le_sum fun i _ =>
              Real.rpow_le_rpow (I.val_nonneg i _) (h i) hp_pos.le
          exact Real.rpow_le_rpow
            (mul_nonneg (by positivity)
              (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (I.val_nonneg i _) p))
            (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity)
  · rw [I.pMeanWelfare_of_not_pos hn, I.pMeanWelfare_of_not_pos hn]

/-- Every instance with `0 < n` admits a `p`-mean-optimal complete allocation with non-decreasing
utilities when valuations are identical. -/
theorem exists_pMean_opt_nondecreasing {n m : ℕ} (I : WeightedInstance n m)
    (hn : 0 < n) (hid : I.IsIdentical) (p : ℝ) :
    ∃ x : BundleAllocation n m, x.IsComplete ∧
      (∀ y : BundleAllocation n m, y.IsComplete → I.pMeanWelfare p y ≤ I.pMeanWelfare p x) ∧
      Monotone (fun i : Fin n => I.val.val i (x.bundle i)) := by
  classical
  have hne : (BundleAllocation.completeAllocations n m).Nonempty :=
    ⟨BundleAllocation.ofAssignment fun _ => ⟨0, hn⟩,
      BundleAllocation.mem_completeAllocations_iff.mpr
        (BundleAllocation.isComplete_ofAssignment _)⟩
  obtain ⟨x₀, hx₀mem, hx₀max⟩ :=
    Finset.exists_max_image (BundleAllocation.completeAllocations n m) (I.pMeanWelfare p) hne
  have hx₀comp : x₀.IsComplete := BundleAllocation.mem_completeAllocations_iff.mp hx₀mem
  let b : Fin n → ℝ := fun i => I.val.val i (x₀.bundle i)
  let σ := (sortPerm b).val
  have hσ_mono : Monotone (b ∘ σ) := (sortPerm_spec b).1
  refine ⟨x₀.relabel σ, (BundleAllocation.isComplete_relabel σ).mpr hx₀comp, fun y hy => ?_, ?_⟩
  · rw [pMeanWelfare_relabel_identical hid p x₀ σ]
    exact hx₀max y (BundleAllocation.mem_completeAllocations_iff.mpr hy)
  · intro i j hij
    dsimp only [BundleAllocation.relabel]
    rw [hid i (σ i) (x₀.bundle (σ i)), hid j (σ j) (x₀.bundle (σ j))]
    exact hσ_mono hij

/-- Decidable check for a `p`-mean graph edge: for `p > 0` any edge in `G` is allowed; for `p < 0`
strictly positive `edgeDiffVal` is required. -/
private noncomputable def decidePMeanEdge (s : ℕ) (p : ℝ) (c₁ c₂ : Config (2 ^ s)) : Bool :=
  let _ := Classical.dec (ConfigGraphEdge s c₁ c₂ ∧ (p < 0 → 0 < edgeDiffVal s c₁ c₂))
  decide (ConfigGraphEdge s c₁ c₂ ∧ (p < 0 → 0 < edgeDiffVal s c₁ c₂))

private theorem decidePMeanEdge_eq_true_iff (s : ℕ) (p : ℝ) (c₁ c₂ : Config (2 ^ s)) :
    decidePMeanEdge s p c₁ c₂ = true ↔
      (ConfigGraphEdge s c₁ c₂ ∧ (p < 0 → 0 < edgeDiffVal s c₁ c₂)) := by
  unfold decidePMeanEdge
  simp only [decide_eq_true_eq]

/-- Comparison predicate for additive `p`-mean DP: larger score is better when `0 < p`, smaller
score is better when `p < 0`. -/
private def pBetter (p : ℝ) (a b : ℝ) : Prop :=
  if 0 < p then a ≤ b else b ≤ a

private theorem pBetter_refl (p a : ℝ) : pBetter p a a := by
  unfold pBetter; split_ifs <;> exact le_rfl

private theorem pBetter_trans {p a b c : ℝ} (h1 : pBetter p a b) (h2 : pBetter p b c) :
    pBetter p a c := by
  unfold pBetter at h1 h2 ⊢
  split_ifs at h1 h2 ⊢
  · exact h1.trans h2
  · exact h2.trans h1

private theorem pBetter_total (p a b : ℝ) : pBetter p a b ∨ pBetter p b a := by
  unfold pBetter; split_ifs <;> exact le_total _ _

private theorem pBetter_add_right {p a b c : ℝ} (h : pBetter p a b) :
    pBetter p (a + c) (b + c) := by
  unfold pBetter at h ⊢; split_ifs at h ⊢ <;> linarith

/-- One DP layer update for additive `p`-mean path cost (`∑ i, edgeDiffVal ^ p`). -/
private noncomputable def pMeanLayerStep (s : ℕ) (p : ℝ) (verts : List (Config (2 ^ s)))
    (prev : List (Config (2 ^ s) × ℝ × List (Config (2 ^ s)))) :
    StepM (List (Config (2 ^ s) × ℝ × List (Config (2 ^ s)))) :=
  let stepCost := configDim (2 ^ s) + 2
  StepM.foldlM (fun acc c' =>
    let best := StepM.foldlM (fun (cur : Option (ℝ × List (Config (2 ^ s)))) entry =>
      if decidePMeanEdge s p entry.1 c' then
        let candScore := entry.2.1 + (max (edgeDiffVal s entry.1 c') 0) ^ p
        let candPath := c' :: entry.2.2
        match cur with
        | none => StepM.tick stepCost (some (candScore, candPath))
        | some (curScore, curPath) =>
          let _ := Classical.dec (pBetter p curScore candScore)
          if pBetter p curScore candScore then
            StepM.tick stepCost (some (candScore, candPath))
          else
            StepM.tick stepCost (some (curScore, curPath))
      else
        StepM.tick stepCost cur
    ) none prev
    match best.val with
    | none => ⟨acc, best.steps + 1⟩
    | some (sc, pth) => ⟨(c', sc, pth) :: acc, best.steps + 1⟩
  ) [] verts

/-- Recursive `k`-layer DP for additive `p`-mean cost. -/
private noncomputable def pMeanDP (s : ℕ) (p : ℝ) (verts : List (Config (2 ^ s)))
    (c0 : Config (2 ^ s)) : ℕ → StepM (List (Config (2 ^ s) × ℝ × List (Config (2 ^ s))))
  | 0 => StepM.tick 1 [(c0, 0, [c0])]
  | k + 1 =>
    let prev := pMeanDP s p verts c0 k
    let next := pMeanLayerStep s p verts prev.val
    ⟨next.val, prev.steps + next.steps + 1⟩

/-- Select the `pBetter`-optimal entry matching `cT` from a `p`-mean DP layer. -/
private noncomputable def pickBestPMean {s : ℕ} (p : ℝ) (cT : Config (2 ^ s))
    (layer : List (Config (2 ^ s) × ℝ × List (Config (2 ^ s)))) :
    StepM (Option (ℝ × List (Config (2 ^ s)))) :=
  StepM.foldlM (fun cur entry =>
    if entry.1 = cT then
      match cur with
      | none => StepM.tick 1 (some (entry.2.1, entry.2.2))
      | some (sc, pth) =>
        let _ := Classical.dec (pBetter p sc entry.2.1)
        if pBetter p sc entry.2.1 then StepM.tick 1 (some (entry.2.1, entry.2.2))
        else StepM.tick 1 (some (sc, pth))
    else StepM.tick 1 cur
  ) none layer

private theorem pickBestPMean_spec {s : ℕ} (p : ℝ) (cT : Config (2 ^ s))
    (layer : List (Config (2 ^ s) × ℝ × List (Config (2 ^ s)))) :
    let res := pickBestPMean p cT layer
    res.steps ≤ 2 * layer.length + 1 ∧
    (∀ sc pth, res.val = some (sc, pth) → (cT, sc, pth) ∈ layer) ∧
    (∀ e ∈ layer, e.1 = cT → ∃ sc pth, res.val = some (sc, pth) ∧ pBetter p e.2.1 sc) := by
  let fn : Option (ℝ × List (Config (2 ^ s))) →
      Config (2 ^ s) × ℝ × List (Config (2 ^ s)) →
      StepM (Option (ℝ × List (Config (2 ^ s)))) := fun cur entry =>
    if entry.1 = cT then
      match cur with
      | none => StepM.tick 1 (some (entry.2.1, entry.2.2))
      | some (sc, pth) =>
        let _ := Classical.dec (pBetter p sc entry.2.1)
        if pBetter p sc entry.2.1 then StepM.tick 1 (some (entry.2.1, entry.2.2))
        else StepM.tick 1 (some (sc, pth))
    else StepM.tick 1 cur
  have hfn_steps : ∀ cur e, (fn cur e).steps ≤ 1 := by
    intro cur e; dsimp only [fn]
    split_ifs
    · cases cur with
      | none => simp
      | some q => rcases q with ⟨sc, pth⟩; dsimp only; split_ifs <;> simp
    · simp
  have hsteps := StepM.foldlM_steps_le fn 1 hfn_steps none layer
  have hinv : ∀ (ls : List (Config (2 ^ s) × ℝ × List (Config (2 ^ s))))
      (init : Option (ℝ × List (Config (2 ^ s)))),
      (∀ sc pth, init = some (sc, pth) → (cT, sc, pth) ∈ layer) →
      (∀ e ∈ ls, e ∈ layer) →
      let out := (StepM.foldlM fn init ls).val
      (∀ sc pth, out = some (sc, pth) → (cT, sc, pth) ∈ layer) ∧
      (∀ sc₀ pth₀, init = some (sc₀, pth₀) → ∃ sc pth, out = some (sc, pth) ∧ pBetter p sc₀ sc) ∧
      (∀ e ∈ ls, e.1 = cT → ∃ sc pth, out = some (sc, pth) ∧ pBetter p e.2.1 sc) := by
    intro ls
    induction ls with
    | nil =>
      intro init hinit _
      simp only [StepM.foldlM_nil, StepM.tick_val]
      exact ⟨hinit, fun sc₀ pth₀ h => ⟨sc₀, pth₀, h, pBetter_refl p _⟩,
        fun _ h => absurd h List.not_mem_nil⟩
    | cons e rest ih =>
      intro init hinit hsub
      have he_mem : e ∈ layer := hsub e List.mem_cons_self
      have hrest_sub : ∀ x ∈ rest, x ∈ layer := fun x hx => hsub x (List.mem_cons_of_mem e hx)
      have hmid_val : ∀ sc pth, (fn init e).val = some (sc, pth) → (cT, sc, pth) ∈ layer := by
        intro sc pth hv; dsimp only [fn] at hv
        by_cases heq : e.1 = cT
        · rw [ite_eq_left heq] at hv
          cases hinit_eq : init with
          | none =>
            rw [hinit_eq] at hv; simp only [StepM.tick_val, Option.some.injEq, Prod.mk.injEq] at hv
            rcases e with ⟨c, sc', pth'⟩; dsimp only at heq hv
            subst heq; rw [← hv.1, ← hv.2]; exact he_mem
          | some q =>
            rw [hinit_eq] at hv; rcases q with ⟨sc0, pth0⟩; dsimp only at hv
            by_cases hbet : pBetter p sc0 e.2.1
            · rw [ite_eq_left hbet] at hv
              simp only [StepM.tick_val, Option.some.injEq, Prod.mk.injEq] at hv
              rcases e with ⟨c, sc', pth'⟩; dsimp only at heq hv
              subst heq; rw [← hv.1, ← hv.2]; exact he_mem
            · rw [ite_eq_right hbet] at hv
              simp only [StepM.tick_val, Option.some.injEq, Prod.mk.injEq] at hv
              obtain ⟨rfl, rfl⟩ := hv; exact hinit sc0 pth0 hinit_eq
        · rw [ite_eq_right heq] at hv; exact hinit sc pth hv
      have hmid_init : ∀ sc₀ pth₀, init = some (sc₀, pth₀) →
          ∃ sc pth, (fn init e).val = some (sc, pth) ∧ pBetter p sc₀ sc := by
        intro sc₀ pth₀ hinit_eq; dsimp only [fn]
        by_cases heq : e.1 = cT
        · rw [ite_eq_left heq, hinit_eq]; dsimp only
          by_cases hbet : pBetter p sc₀ e.2.1
          · rw [ite_eq_left hbet]; exact ⟨_, _, rfl, hbet⟩
          · rw [ite_eq_right hbet]; exact ⟨sc₀, pth₀, rfl, pBetter_refl p _⟩
        · rw [ite_eq_right heq, hinit_eq]; exact ⟨sc₀, pth₀, rfl, pBetter_refl p _⟩
      have hmid_e : e.1 = cT → ∃ sc pth, (fn init e).val = some (sc, pth) ∧ pBetter p e.2.1 sc := by
        intro heq; dsimp only [fn]; rw [ite_eq_left heq]
        cases init with
        | none => exact ⟨_, _, rfl, pBetter_refl p _⟩
        | some q =>
          rcases q with ⟨sc0, pth0⟩; dsimp only
          by_cases hbet : pBetter p sc0 e.2.1
          · rw [ite_eq_left hbet]; exact ⟨_, _, rfl, pBetter_refl p _⟩
          · rw [ite_eq_right hbet]
            exact ⟨sc0, pth0, rfl, (pBetter_total p sc0 e.2.1).resolve_left hbet⟩
      obtain ⟨hv, hi, he_rest⟩ := ih (fn init e).val hmid_val hrest_sub
      simp only [StepM.foldlM_cons]
      refine ⟨hv, fun sc₀ pth₀ h0 => ?_, fun x hx hxc => ?_⟩
      · obtain ⟨sc1, pth1, h1, hle1⟩ := hmid_init sc₀ pth₀ h0
        obtain ⟨sc2, pth2, h2, hle2⟩ := hi sc1 pth1 h1
        exact ⟨sc2, pth2, h2, pBetter_trans hle1 hle2⟩
      · rcases List.mem_cons.mp hx with rfl | hxrest
        · obtain ⟨sc1, pth1, h1, hle1⟩ := hmid_e hxc
          obtain ⟨sc2, pth2, h2, hle2⟩ := hi sc1 pth1 h1
          exact ⟨sc2, pth2, h2, pBetter_trans hle1 hle2⟩
        · exact he_rest x hxrest hxc
  obtain ⟨hv, _, hopt⟩ := hinv layer none (fun _ _ h => by cases h) (fun _ h => h)
  exact ⟨by simpa [pickBestPMean, fn, mul_comm] using hsteps, hv, hopt⟩

private theorem pMeanLayerStep_spec {m s : ℕ} (hs : 2 ≤ s) {u : Fin m → ℝ} (hu : ∀ j, 0 < u j)
    (p : ℝ) (k : ℕ) (prev : List (Config (2 ^ s) × ℝ × List (Config (2 ^ s))))
    (hprev_valid : ∀ e ∈ prev,
      IsPrincipalConfig (2 ^ s) u e.1 ∧
      e.2.2.length = k + 1 ∧
      e.2.2.head? = some e.1 ∧
      e.2.2.getLast? = some (principalConfig (2 ^ s) u ∅)) :
    let verts := (enumPrincipalConfigs s u).val
    let res := pMeanLayerStep s p verts prev
    res.val.length ≤ verts.length ∧
    res.steps ≤ verts.length * (prev.length * (configDim (2 ^ s) + 3) + 3) + 1 ∧
    (∀ e ∈ res.val,
      IsPrincipalConfig (2 ^ s) u e.1 ∧
      e.2.2.length = k + 2 ∧
      e.2.2.head? = some e.1 ∧
      e.2.2.getLast? = some (principalConfig (2 ^ s) u ∅) ∧
      (∃ ep ∈ prev, ConfigGraphEdge s ep.1 e.1 ∧ (p < 0 → 0 < edgeDiffVal s ep.1 e.1) ∧
        e.2.2 = e.1 :: ep.2.2 ∧
        e.2.1 = ep.2.1 + (max (edgeDiffVal s ep.1 e.1) 0) ^ p)) ∧
    (∀ c' ∈ verts, ∀ ep ∈ prev, ConfigGraphEdge s ep.1 c' →
      (p < 0 → 0 < edgeDiffVal s ep.1 c') →
      ∃ e ∈ res.val, e.1 = c' ∧
        pBetter p (ep.2.1 + (max (edgeDiffVal s ep.1 c') 0) ^ p) e.2.1) := by
  let verts := (enumPrincipalConfigs s u).val
  let stepCost := configDim (2 ^ s) + 2
  let innerFn (c' : Config (2 ^ s)) :
      Option (ℝ × List (Config (2 ^ s))) →
      Config (2 ^ s) × ℝ × List (Config (2 ^ s)) →
      StepM (Option (ℝ × List (Config (2 ^ s)))) :=
    fun cur entry =>
      if decidePMeanEdge s p entry.1 c' then
        let candScore := entry.2.1 + (max (edgeDiffVal s entry.1 c') 0) ^ p
        let candPath := c' :: entry.2.2
        match cur with
        | none => StepM.tick stepCost (some (candScore, candPath))
        | some (curScore, curPath) =>
          let _ := Classical.dec (pBetter p curScore candScore)
          if pBetter p curScore candScore then
            StepM.tick stepCost (some (candScore, candPath))
          else
            StepM.tick stepCost (some (curScore, curPath))
      else
        StepM.tick stepCost cur
  have hinner : ∀ (c' : Config (2 ^ s))
      (ls : List (Config (2 ^ s) × ℝ × List (Config (2 ^ s))))
      (init : Option (ℝ × List (Config (2 ^ s)))),
      (∀ sc pth, init = some (sc, pth) →
        ∃ ep ∈ prev, ConfigGraphEdge s ep.1 c' ∧ (p < 0 → 0 < edgeDiffVal s ep.1 c') ∧
          pth = c' :: ep.2.2 ∧ sc = ep.2.1 + (max (edgeDiffVal s ep.1 c') 0) ^ p) →
      (∀ ep ∈ ls, ep ∈ prev) →
      let r := StepM.foldlM (innerFn c') init ls
      r.steps ≤ ls.length * (stepCost + 1) + 1 ∧
      (∀ sc pth, r.val = some (sc, pth) →
        ∃ ep ∈ prev, ConfigGraphEdge s ep.1 c' ∧ (p < 0 → 0 < edgeDiffVal s ep.1 c') ∧
          pth = c' :: ep.2.2 ∧ sc = ep.2.1 + (max (edgeDiffVal s ep.1 c') 0) ^ p) ∧
      (∀ sc₀ pth₀, init = some (sc₀, pth₀) →
        ∃ sc pth, r.val = some (sc, pth) ∧ pBetter p sc₀ sc) ∧
      (∀ ep ∈ ls, ConfigGraphEdge s ep.1 c' → (p < 0 → 0 < edgeDiffVal s ep.1 c') →
        ∃ sc pth, r.val = some (sc, pth) ∧
          pBetter p (ep.2.1 + (max (edgeDiffVal s ep.1 c') 0) ^ p) sc) := by
    intro c' ls
    induction ls with
    | nil =>
      intro init hinit _
      simp only [StepM.foldlM_nil, StepM.tick_val, StepM.tick_steps, List.length_nil]
      exact ⟨by omega, hinit, fun sc₀ pth₀ h => ⟨sc₀, pth₀, h, pBetter_refl p _⟩,
        fun _ h => absurd h List.not_mem_nil⟩
    | cons ep rest ih =>
      intro init hinit hsub
      have hep_prev : ep ∈ prev := hsub ep List.mem_cons_self
      have hrest_sub : ∀ e ∈ rest, e ∈ prev := fun e he => hsub e (List.mem_cons_of_mem ep he)
      have hstep_cost : ∀ cur e, (innerFn c' cur e).steps ≤ stepCost := by
        intro cur e; dsimp only [innerFn]
        split_ifs
        · cases cur with
          | none => simp
          | some q => rcases q with ⟨sc, pth⟩; dsimp only; split_ifs <;> simp
        · simp
      have hmid_val : ∀ sc pth, (innerFn c' init ep).val = some (sc, pth) →
          ∃ ep' ∈ prev, ConfigGraphEdge s ep'.1 c' ∧ (p < 0 → 0 < edgeDiffVal s ep'.1 c') ∧
            pth = c' :: ep'.2.2 ∧ sc = ep'.2.1 + (max (edgeDiffVal s ep'.1 c') 0) ^ p := by
        intro sc pth hval; dsimp only [innerFn] at hval
        by_cases hed : decidePMeanEdge s p ep.1 c' = true
        · rw [ite_eq_left hed] at hval
          obtain ⟨hed1, hed2⟩ := (decidePMeanEdge_eq_true_iff s p ep.1 c').mp hed
          cases hinit_eq : init with
          | none =>
            rw [hinit_eq] at hval
            simp only [StepM.tick_val, Option.some.injEq, Prod.mk.injEq] at hval
            exact ⟨ep, hep_prev, hed1, hed2, hval.2.symm, hval.1.symm⟩
          | some q =>
            rw [hinit_eq] at hval; rcases q with ⟨sc0, pth0⟩; dsimp only at hval
            by_cases hbet : pBetter p sc0 (ep.2.1 + (max (edgeDiffVal s ep.1 c') 0) ^ p)
            · rw [ite_eq_left hbet] at hval
              simp only [StepM.tick_val, Option.some.injEq, Prod.mk.injEq] at hval
              exact ⟨ep, hep_prev, hed1, hed2, hval.2.symm, hval.1.symm⟩
            · rw [ite_eq_right hbet] at hval
              simp only [StepM.tick_val, Option.some.injEq, Prod.mk.injEq] at hval
              obtain ⟨rfl, rfl⟩ := hval; exact hinit sc0 pth0 hinit_eq
        · rw [ite_eq_right hed] at hval; exact hinit sc pth hval
      have hmid_init : ∀ sc₀ pth₀, init = some (sc₀, pth₀) →
          ∃ sc pth, (innerFn c' init ep).val = some (sc, pth) ∧ pBetter p sc₀ sc := by
        intro sc₀ pth₀ hinit_eq; dsimp only [innerFn]
        by_cases hed : decidePMeanEdge s p ep.1 c' = true
        · rw [ite_eq_left hed, hinit_eq]; dsimp only
          by_cases hbet : pBetter p sc₀ (ep.2.1 + (max (edgeDiffVal s ep.1 c') 0) ^ p)
          · rw [ite_eq_left hbet]; exact ⟨_, _, rfl, hbet⟩
          · rw [ite_eq_right hbet]; exact ⟨sc₀, pth₀, rfl, pBetter_refl p _⟩
        · rw [ite_eq_right hed, hinit_eq]; exact ⟨sc₀, pth₀, rfl, pBetter_refl p _⟩
      have hmid_ep : ConfigGraphEdge s ep.1 c' → (p < 0 → 0 < edgeDiffVal s ep.1 c') →
          ∃ sc pth, (innerFn c' init ep).val = some (sc, pth) ∧
            pBetter p (ep.2.1 + (max (edgeDiffVal s ep.1 c') 0) ^ p) sc := by
        intro hed1 hed2
        have hed : decidePMeanEdge s p ep.1 c' = true :=
          (decidePMeanEdge_eq_true_iff s p ep.1 c').mpr ⟨hed1, hed2⟩
        dsimp only [innerFn]; rw [ite_eq_left hed]
        cases init with
        | none => exact ⟨_, _, rfl, pBetter_refl p _⟩
        | some q =>
          rcases q with ⟨sc0, pth0⟩; dsimp only
          by_cases hbet : pBetter p sc0 (ep.2.1 + (max (edgeDiffVal s ep.1 c') 0) ^ p)
          · rw [ite_eq_left hbet]; exact ⟨_, _, rfl, pBetter_refl p _⟩
          · rw [ite_eq_right hbet]
            exact ⟨sc0, pth0, rfl, (pBetter_total p sc0 _).resolve_left hbet⟩
      obtain ⟨hrest_steps, hrest_val, hrest_init, hrest_ep⟩ :=
        ih (innerFn c' init ep).val hmid_val hrest_sub
      simp only [StepM.foldlM_cons, List.length_cons]
      refine ⟨?_, hrest_val, ?_, ?_⟩
      · have := hstep_cost init ep
        have : (rest.length + 1) * (stepCost + 1) =
            rest.length * (stepCost + 1) + (stepCost + 1) := by ring
        omega
      · intro sc₀ pth₀ h0
        obtain ⟨sc1, pth1, h1, hle1⟩ := hmid_init sc₀ pth₀ h0
        obtain ⟨sc2, pth2, h2, hle2⟩ := hrest_init sc1 pth1 h1
        exact ⟨sc2, pth2, h2, pBetter_trans hle1 hle2⟩
      · intro e he hed1 hed2
        rcases List.mem_cons.mp he with rfl | herest
        · obtain ⟨sc1, pth1, h1, hle1⟩ := hmid_ep hed1 hed2
          obtain ⟨sc2, pth2, h2, hle2⟩ := hrest_init sc1 pth1 h1
          exact ⟨sc2, pth2, h2, pBetter_trans hle1 hle2⟩
        · exact hrest_ep e herest hed1 hed2
  let outerFn : List (Config (2 ^ s) × ℝ × List (Config (2 ^ s))) → Config (2 ^ s) →
      StepM (List (Config (2 ^ s) × ℝ × List (Config (2 ^ s)))) := fun acc c' =>
    let best := StepM.foldlM (innerFn c') none prev
    match best.val with
    | none => ⟨acc, best.steps + 1⟩
    | some (sc, pth) => ⟨(c', sc, pth) :: acc, best.steps + 1⟩
  have houter_steps : ∀ acc c', (outerFn acc c').steps ≤
      prev.length * (configDim (2 ^ s) + 3) + 2 := by
    intro acc c'
    have h1 : (StepM.foldlM (innerFn c') none prev).steps ≤
        prev.length * (configDim (2 ^ s) + 3) + 1 :=
      (hinner c' prev none (fun _ _ h => by cases h) (fun _ h => h)).1
    dsimp only [outerFn]
    cases (StepM.foldlM (innerFn c') none prev).val <;> dsimp only <;> omega
  have houter_inv : ∀ (vs : List (Config (2 ^ s)))
      (acc : List (Config (2 ^ s) × ℝ × List (Config (2 ^ s)))),
      (∀ c' ∈ vs, IsPrincipalConfig (2 ^ s) u c') →
      (∀ e ∈ acc,
        IsPrincipalConfig (2 ^ s) u e.1 ∧
        e.2.2.length = k + 2 ∧
        e.2.2.head? = some e.1 ∧
        e.2.2.getLast? = some (principalConfig (2 ^ s) u ∅) ∧
        (∃ ep ∈ prev, ConfigGraphEdge s ep.1 e.1 ∧ (p < 0 → 0 < edgeDiffVal s ep.1 e.1) ∧
          e.2.2 = e.1 :: ep.2.2 ∧
          e.2.1 = ep.2.1 + (max (edgeDiffVal s ep.1 e.1) 0) ^ p)) →
      let out := (StepM.foldlM outerFn acc vs).val
      out.length ≤ acc.length + vs.length ∧
      (∀ e ∈ acc, e ∈ out) ∧
      (∀ e ∈ out,
        IsPrincipalConfig (2 ^ s) u e.1 ∧
        e.2.2.length = k + 2 ∧
        e.2.2.head? = some e.1 ∧
        e.2.2.getLast? = some (principalConfig (2 ^ s) u ∅) ∧
        (∃ ep ∈ prev, ConfigGraphEdge s ep.1 e.1 ∧ (p < 0 → 0 < edgeDiffVal s ep.1 e.1) ∧
          e.2.2 = e.1 :: ep.2.2 ∧
          e.2.1 = ep.2.1 + (max (edgeDiffVal s ep.1 e.1) 0) ^ p)) ∧
      (∀ c' ∈ vs, ∀ ep ∈ prev, ConfigGraphEdge s ep.1 c' →
        (p < 0 → 0 < edgeDiffVal s ep.1 c') →
        ∃ e ∈ out, e.1 = c' ∧
          pBetter p (ep.2.1 + (max (edgeDiffVal s ep.1 c') 0) ^ p) e.2.1) := by
    intro vs
    induction vs with
    | nil =>
      intro acc _ hacc
      simp only [StepM.foldlM_nil, StepM.tick_val, List.length_nil]
      exact ⟨by omega, fun _ h => h, hacc, fun _ h => absurd h List.not_mem_nil⟩
    | cons c' rest ih =>
      intro acc hvs hacc
      have hc'_prin := hvs c' List.mem_cons_self
      have hrest_prin : ∀ v ∈ rest, IsPrincipalConfig (2 ^ s) u v :=
        fun v hv => hvs v (List.mem_cons_of_mem c' hv)
      have hi := hinner c' prev none (fun _ _ h => by cases h) (fun _ h => h)
      have hacc1_len : (outerFn acc c').val.length ≤ acc.length + 1 := by
        dsimp only [outerFn]; cases (StepM.foldlM (innerFn c') none prev).val <;> simp
      have hacc1_sub : ∀ e ∈ acc, e ∈ (outerFn acc c').val := by
        intro e he; dsimp only [outerFn]
        cases (StepM.foldlM (innerFn c') none prev).val
        · exact he
        · exact List.mem_cons_of_mem _ he
      have hacc1_ok : ∀ e ∈ (outerFn acc c').val,
          IsPrincipalConfig (2 ^ s) u e.1 ∧
          e.2.2.length = k + 2 ∧
          e.2.2.head? = some e.1 ∧
          e.2.2.getLast? = some (principalConfig (2 ^ s) u ∅) ∧
          (∃ ep ∈ prev, ConfigGraphEdge s ep.1 e.1 ∧ (p < 0 → 0 < edgeDiffVal s ep.1 e.1) ∧
            e.2.2 = e.1 :: ep.2.2 ∧
            e.2.1 = ep.2.1 + (max (edgeDiffVal s ep.1 e.1) 0) ^ p) := by
        intro e he; dsimp only [outerFn] at he
        cases hbv : (StepM.foldlM (innerFn c') none prev).val with
        | none => rw [hbv] at he; exact hacc e he
        | some q =>
          rw [hbv] at he; rcases q with ⟨sc, pth⟩
          rcases List.mem_cons.mp he with rfl | he_acc
          · obtain ⟨ep, hep_prev, hed1, hed2, rfl, rfl⟩ := hi.2.1 sc pth hbv
            obtain ⟨_, hep_len, _, hep_last⟩ := hprev_valid ep hep_prev
            refine ⟨hc'_prin, by simp [hep_len], rfl, ?_, ⟨ep, hep_prev, hed1, hed2, rfl, rfl⟩⟩
            rw [List.getLast?_cons, hep_last]; rfl
          · exact hacc e he_acc
      obtain ⟨hlen, hsub_out, hok_out, hopt_rest⟩ := ih (outerFn acc c').val hrest_prin hacc1_ok
      simp only [StepM.foldlM_cons, List.length_cons]
      refine ⟨by omega, fun e he => hsub_out e (hacc1_sub e he), hok_out,
        fun v hv ep hep hed1 hed2 => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv_rest
      · obtain ⟨sc, pth, hbv, hle⟩ := hi.2.2.2 ep hep hed1 hed2
        have hmem1 : (v, sc, pth) ∈ (outerFn acc v).val := by
          dsimp only [outerFn]; rw [hbv]; exact List.mem_cons_self
        exact ⟨(v, sc, pth), hsub_out _ hmem1, rfl, hle⟩
      · exact hopt_rest v hv_rest ep hep hed1 hed2
  have hverts_prin : ∀ c' ∈ verts, IsPrincipalConfig (2 ^ s) u c' :=
    fun c' hc' => (mem_enumPrincipalConfigs_iff hs hu c').mp hc'
  obtain ⟨hlen, _, hok, hopt⟩ :=
    houter_inv verts [] hverts_prin (fun _ h => absurd h List.not_mem_nil)
  have hsteps := StepM.foldlM_steps_le outerFn
    (prev.length * (configDim (2 ^ s) + 3) + 2) houter_steps [] verts
  change (StepM.foldlM outerFn [] verts).val.length ≤ verts.length ∧
    (StepM.foldlM outerFn [] verts).steps ≤
      verts.length * (prev.length * (configDim (2 ^ s) + 3) + 3) + 1 ∧ _ ∧ _
  exact ⟨by simpa using hlen, hsteps, hok, hopt⟩

/-- Find an optimal `p`-mean path in `G` (`p ≠ 0`), returning `none` only if `p < 0` and no path
with all positive edge values exists. -/
private noncomputable def pMeanFindPath {m : ℕ} (n s : ℕ) (u : Fin m → ℝ) (p : ℝ) :
    StepM (Option (Fin (n + 1) → Config (2 ^ s))) :=
  let enumRes := enumPrincipalConfigs s u
  let verts := enumRes.val
  let c0 := principalConfig (2 ^ s) u ∅
  let cT := principalConfig (2 ^ s) u Finset.univ
  let dpRes := pMeanDP s p verts c0 n
  let picked := pickBestPMean p cT dpRes.val
  let out : Option (Fin (n + 1) → Config (2 ^ s)) :=
    match picked.val with
    | some (_, revP) =>
      let fwd := revP.reverse
      some (fun k => fwd.getD k.val c0)
    | none => none
  ⟨out, enumRes.steps + dpRes.steps + picked.steps + n + 2⟩

private theorem pMeanFindPath_spec {n m s : ℕ} (hs : 2 ≤ s) {u : Fin m → ℝ}
    (hu : ∀ j, 0 < u j) (p : ℝ) :
    let res := pMeanFindPath n s u p
    res.steps ≤
      (6 * (2 ^ s * 2 ^ s + 1) + 6) * (m + 1) ^ (2 ^ s * 2 ^ s + 2) +
      (n + 1) * ((2 ^ s * 2 ^ s + 7) * (m + 1) ^ (2 * (2 ^ s * 2 ^ s)) + 8) ∧
    (∀ path, res.val = some path →
      IsConfigPath s u path ∧
      (p < 0 → ∀ i : Fin n, 0 < edgeDiffVal s (path i.castSucc) (path i.succ))) ∧
    (∀ pStar : Fin (n + 1) → Config (2 ^ s), IsConfigPath s u pStar →
      (p < 0 → ∀ i : Fin n, 0 < edgeDiffVal s (pStar i.castSucc) (pStar i.succ)) →
      ∃ path, res.val = some path ∧
        pBetter p
          (∑ i : Fin n, (max (edgeDiffVal s (pStar i.castSucc) (pStar i.succ)) 0) ^ p)
          (∑ i : Fin n, (max (edgeDiffVal s (path i.castSucc) (path i.succ)) 0) ^ p)) := by
  let verts := (enumPrincipalConfigs s u).val
  let c0 := principalConfig (2 ^ s) u ∅
  let cT := principalConfig (2 ^ s) u Finset.univ
  set P := (m + 1) ^ (2 ^ s * 2 ^ s)
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have hP2 : P ≤ P * P := Nat.le_mul_of_pos_right P hP1
  have hPsq : P * P = (m + 1) ^ (2 * (2 ^ s * 2 ^ s)) := by simp only [P, two_mul, pow_add]
  have hverts_len : verts.length ≤ P := length_enumPrincipalConfigs_le hs hu
  have hdim_le : configDim (2 ^ s) ≤ 2 ^ s * 2 ^ s :=
    configDim_le_sq (Nat.one_le_pow _ _ (by omega))
  let revSum (k : ℕ) (revP : List (Config (2 ^ s))) : ℝ :=
    let fwd := revP.reverse
    ∑ i : Fin k, (max (edgeDiffVal s (fwd.getD i.val c0) (fwd.getD (i.val + 1) c0)) 0) ^ p
  have hlayer : ∀ (k : ℕ),
      let res := pMeanDP s p verts c0 k
      res.val.length ≤ P ∧
      res.steps ≤ k * ((2 ^ s * 2 ^ s + 6) * (P * P) + 2) + 1 ∧
      (∀ e ∈ res.val,
        IsPrincipalConfig (2 ^ s) u e.1 ∧
        e.2.2.length = k + 1 ∧
        e.2.2.head? = some e.1 ∧
        e.2.2.getLast? = some c0 ∧
        e.2.1 = revSum k e.2.2 ∧
        (∀ c ∈ e.2.2, IsPrincipalConfig (2 ^ s) u c) ∧
        (∀ idx : ℕ, (hidx : idx + 1 < e.2.2.length) →
          ConfigGraphEdge s (e.2.2[idx + 1]'hidx) (e.2.2[idx]'(Nat.lt_of_succ_lt hidx)) ∧
          (p < 0 → 0 < edgeDiffVal s (e.2.2[idx + 1]'hidx)
            (e.2.2[idx]'(Nat.lt_of_succ_lt hidx))))) ∧
      (∀ (pStar : Fin (k + 1) → Config (2 ^ s)),
        pStar 0 = c0 →
        (∀ r, IsPrincipalConfig (2 ^ s) u (pStar r)) →
        (∀ i : Fin k, ConfigGraphEdge s (pStar i.castSucc) (pStar i.succ) ∧
          (p < 0 → 0 < edgeDiffVal s (pStar i.castSucc) (pStar i.succ))) →
        ∃ e ∈ res.val, e.1 = pStar (Fin.last k) ∧
          pBetter p
            (∑ i : Fin k, (max (edgeDiffVal s (pStar i.castSucc) (pStar i.succ)) 0) ^ p)
            e.2.1) := by
    intro k
    induction k with
    | zero =>
      simp only [pMeanDP, StepM.tick_val, StepM.tick_steps, List.length_singleton,
        List.mem_singleton]
      refine ⟨hP1, by omega, ?_, fun pStar hp0 _ _ => ⟨(c0, 0, [c0]), rfl, hp0.symm, by
        simp [pBetter_refl]⟩⟩
      rintro e rfl
      refine ⟨⟨∅, rfl⟩, rfl, rfl, rfl, by simp [revSum],
        fun c hc => by simp only [List.mem_singleton] at hc; subst hc; exact ⟨∅, rfl⟩,
        fun idx hidx => by simp at hidx⟩
    | succ k ih =>
      obtain ⟨hlen_k, hsteps_k, hvalid_k, hopt_k⟩ := ih
      set prev := pMeanDP s p verts c0 k
      have hstep := pMeanLayerStep_spec hs hu p k prev.val
        (fun e he => let h := hvalid_k e he; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      obtain ⟨hlen_s, hsteps_s, hok_s, hopt_s⟩ := hstep
      unfold pMeanDP; dsimp only
      refine ⟨hlen_s.trans hverts_len, ?_, ?_, ?_⟩
      · have hcost : (pMeanLayerStep s p verts prev.val).steps ≤
            (2 ^ s * 2 ^ s + 6) * (P * P) + 1 := by
          have hsteps_s' : (pMeanLayerStep s p verts prev.val).steps ≤
              verts.length * (prev.val.length * (configDim (2 ^ s) + 3) + 3) + 1 := hsteps_s
          have h1 : prev.val.length * (configDim (2 ^ s) + 3) + 3 ≤
              P * (2 ^ s * 2 ^ s + 3) + 3 * P := by
            have := Nat.mul_le_mul hlen_k (by omega : configDim (2 ^ s) + 3 ≤ 2 ^ s * 2 ^ s + 3)
            omega
          have h2 : verts.length * (prev.val.length * (configDim (2 ^ s) + 3) + 3) ≤
              P * (P * (2 ^ s * 2 ^ s + 3) + 3 * P) := Nat.mul_le_mul hverts_len h1
          have h3 : P * (P * (2 ^ s * 2 ^ s + 3) + 3 * P) =
              (2 ^ s * 2 ^ s + 6) * (P * P) := by ring
          omega
        change prev.steps + (pMeanLayerStep s p verts prev.val).steps + 1 ≤ _
        have hmul : (k + 1) * ((2 ^ s * 2 ^ s + 6) * (P * P) + 2) =
            k * ((2 ^ s * 2 ^ s + 6) * (P * P) + 2) + ((2 ^ s * 2 ^ s + 6) * (P * P) + 2) := by
          ring
        omega
      · intro e he
        obtain ⟨hprin, hlen_e, hhead_e, hlast_e, ep, hep_prev, hed1, hed2, hpth_eq, hsc_eq⟩ :=
          hok_s e he
        have hep_v := hvalid_k ep hep_prev
        refine ⟨hprin, hlen_e, hhead_e, hlast_e, ?_, ?_, ?_⟩
        · rw [hsc_eq, hep_v.2.2.2.2.1]
          simp only [revSum, hpth_eq, List.reverse_cons, Fin.sum_univ_castSucc]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            have hlt1 : i.val < ep.2.2.reverse.length := by
              rw [List.length_reverse, hep_v.2.1]; omega
            have hlt2 : i.val + 1 < ep.2.2.reverse.length := by
              rw [List.length_reverse, hep_v.2.1]; omega
            have hg1 : (ep.2.2.reverse ++ [e.1]).getD i.val c0 =
                ep.2.2.reverse.getD i.val c0 := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt1]
            have hg2 : (ep.2.2.reverse ++ [e.1]).getD (i.val + 1) c0 =
                ep.2.2.reverse.getD (i.val + 1) c0 := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt2]
            simp only [Fin.val_castSucc]; rw [hg1, hg2]
          · have hlen_rev : ep.2.2.reverse.length = k + 1 := by
              rw [List.length_reverse, hep_v.2.1]
            have hg_k : (ep.2.2.reverse ++ [e.1]).getD k c0 = ep.1 := by
              have hlt : k < ep.2.2.reverse.length := by omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
              have hget : ep.2.2.reverse[k]? = ep.2.2.head? := by
                rw [List.getElem?_reverse (by omega)]
                have : ep.2.2.length - 1 - k = 0 := by omega
                rw [this, List.head?_eq_getElem?]
              rw [hget, hep_v.2.2.1]; rfl
            have hg_k1 : (ep.2.2.reverse ++ [e.1]).getD (k + 1) c0 = e.1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
              have : k + 1 - ep.2.2.reverse.length = 0 := by omega
              rw [this]; simp
            simp only [Fin.val_last]; rw [hg_k, hg_k1]
        · intro c hc
          rw [hpth_eq] at hc
          rcases List.mem_cons.mp hc with rfl | hcep
          · exact hprin
          · exact hep_v.2.2.2.2.2.1 c hcep
        · intro idx hidx
          cases idx with
          | zero =>
            simp only [hpth_eq, List.getElem_cons_succ, List.getElem_cons_zero]
            have h0 : ep.2.2[0]'(by rw [hep_v.2.1]; omega) = ep.1 := by
              have h := hep_v.2.2.1
              rw [List.head?_eq_getElem?] at h
              rw [List.getElem?_eq_getElem (by rw [hep_v.2.1]; omega)] at h
              exact Option.some.inj h
            rw [h0]; exact ⟨hed1, hed2⟩
          | succ idx' =>
            simp only [hpth_eq, List.getElem_cons_succ]
            exact hep_v.2.2.2.2.2.2 idx' (by rw [hpth_eq, List.length_cons] at hidx; omega)
      · intro pStar hp0 hprin hedges
        let pPre : Fin (k + 1) → Config (2 ^ s) := fun r => pStar r.castSucc
        obtain ⟨ep, hep_mem, hep_eq, hep_sc⟩ := hopt_k pPre hp0 (fun r => hprin r.castSucc)
          (fun i => hedges i.castSucc)
        have hc'_mem : pStar (Fin.last (k + 1)) ∈ verts :=
          (mem_enumPrincipalConfigs_iff hs hu _).mpr (hprin (Fin.last (k + 1)))
        have hlast_eq : ep.1 = pStar (Fin.last k).castSucc := hep_eq
        have hlast_ed := hedges (Fin.last k)
        have hsucc_last : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext rfl
        rw [hsucc_last] at hlast_ed
        obtain ⟨e, he_mem, he_eq, he_sc⟩ :=
          hopt_s _ hc'_mem ep hep_mem (hlast_eq ▸ hlast_ed.1) (hlast_eq ▸ hlast_ed.2)
        refine ⟨e, he_mem, he_eq, ?_⟩
        rw [Fin.sum_univ_castSucc, hsucc_last]
        have h1 := pBetter_add_right
          (c := (max (edgeDiffVal s (pStar (Fin.last k).castSucc)
            (pStar (Fin.last (k + 1)))) 0) ^ p) hep_sc
        rw [hlast_eq] at he_sc
        exact pBetter_trans h1 he_sc
  obtain ⟨hlen_n, hsteps_n, hvalid_n, hopt_n⟩ := hlayer n
  set dpFinal := pMeanDP s p verts c0 n
  obtain ⟨hpick_steps, hpick_mem, hpick_opt⟩ := pickBestPMean_spec p cT dpFinal.val
  have henum_steps := steps_enumPrincipalConfigs_le hs hu
  have hsteps_bound : (enumPrincipalConfigs s u).steps + dpFinal.steps +
      (pickBestPMean p cT dpFinal.val).steps + n + 2 ≤
      (6 * (2 ^ s * 2 ^ s + 1) + 6) * (m + 1) ^ (2 ^ s * 2 ^ s + 2) +
      (n + 1) * ((2 ^ s * 2 ^ s + 7) * (m + 1) ^ (2 * (2 ^ s * 2 ^ s)) + 8) := by
    rw [← hPsq]
    have h1 : 2 * dpFinal.val.length + 1 ≤ 2 * (P * P) + 1 := by omega
    have h3 : 1 + (2 * (P * P) + 1) + n + 2 ≤ (2 ^ s * 2 ^ s + 7) * (P * P) + 8 + n := by
      have : 2 * (P * P) ≤ (2 ^ s * 2 ^ s + 7) * (P * P) := Nat.mul_le_mul_right (P * P) (by omega)
      omega
    have h4 : (n + 1) * ((2 ^ s * 2 ^ s + 7) * (P * P) + 8) =
        n * ((2 ^ s * 2 ^ s + 7) * (P * P) + 8) + ((2 ^ s * 2 ^ s + 7) * (P * P) + 8) := by ring
    have h5 : n ≤ n * (P * P) := Nat.le_mul_of_pos_right n (by positivity)
    have h6 : n * ((2 ^ s * 2 ^ s + 6) * (P * P) + 2) + n ≤
        n * ((2 ^ s * 2 ^ s + 7) * (P * P) + 8) := by
      have : n * ((2 ^ s * 2 ^ s + 7) * (P * P) + 8) =
          n * ((2 ^ s * 2 ^ s + 6) * (P * P) + 2) + n * (P * P) + 6 * n := by ring
      omega
    omega
  have hpath_ok : ∀ (bestSc : ℝ) (bestRev : List (Config (2 ^ s))),
      (pickBestPMean p cT dpFinal.val).val = some (bestSc, bestRev) →
      let path : Fin (n + 1) → Config (2 ^ s) := fun k => bestRev.reverse.getD k.val c0
      IsConfigPath s u path ∧
      (p < 0 → ∀ i : Fin n, 0 < edgeDiffVal s (path i.castSucc) (path i.succ)) ∧
      bestSc = ∑ i : Fin n, (max (edgeDiffVal s (path i.castSucc) (path i.succ)) 0) ^ p := by
    intro bestSc bestRev hpick_eq
    have hbest_in := hpick_mem bestSc bestRev hpick_eq
    obtain ⟨_, hrev_len, hrev_head, hrev_last, hrev_sum, hrev_prin, hrev_edges⟩ :=
      hvalid_n (cT, bestSc, bestRev) hbest_in
    dsimp only at hrev_len hrev_head hrev_last hrev_sum hrev_prin hrev_edges
    have hfwd_len : bestRev.reverse.length = n + 1 := by rw [List.length_reverse, hrev_len]
    have hfwd_get : ∀ k : Fin (n + 1),
        bestRev.reverse.getD k.val c0 = bestRev.reverse[k.val]'(by omega) := fun k => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · dsimp only; simp only [Fin.val_zero]
      rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega)]
      have hidx : bestRev.length - 1 - 0 = bestRev.length - 1 := by omega
      rw [hidx, ← List.getLast?_eq_getElem?, hrev_last]; rfl
    · dsimp only; simp only [Fin.val_last]
      rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega)]
      have hidx : bestRev.length - 1 - n = 0 := by omega
      rw [hidx, ← List.head?_eq_getElem?, hrev_head]; rfl
    · intro k; dsimp only; rw [hfwd_get k]
      exact hrev_prin _ (List.mem_reverse.mp (List.getElem_mem _))
    · intro i; dsimp only; rw [hfwd_get i.castSucc, hfwd_get i.succ]
      simp only [Fin.val_castSucc, Fin.val_succ]; rw [List.getElem_reverse, List.getElem_reverse]
      have hidx_eq : bestRev.length - 1 - i.val = (bestRev.length - 1 - (i.val + 1)) + 1 := by omega
      have hlt : (bestRev.length - 1 - (i.val + 1)) + 1 < bestRev.length := by omega
      have hed := (hrev_edges (bestRev.length - 1 - (i.val + 1)) hlt).1
      convert hed using 2
    · intro hp_neg i; dsimp only; rw [hfwd_get i.castSucc, hfwd_get i.succ]
      simp only [Fin.val_castSucc, Fin.val_succ]; rw [List.getElem_reverse, List.getElem_reverse]
      have hidx_eq : bestRev.length - 1 - i.val = (bestRev.length - 1 - (i.val + 1)) + 1 := by omega
      have hlt : (bestRev.length - 1 - (i.val + 1)) + 1 < bestRev.length := by omega
      have hed := (hrev_edges (bestRev.length - 1 - (i.val + 1)) hlt).2 hp_neg
      convert hed using 2
      simp only [hidx_eq]
    · exact hrev_sum
  unfold pMeanFindPath; dsimp only
  refine ⟨hsteps_bound, ?_, ?_⟩
  · intro path hpath_eq
    cases hpk : (pickBestPMean p cT dpFinal.val).val with
    | none => rw [hpk] at hpath_eq; cases hpath_eq
    | some q =>
      rw [hpk] at hpath_eq; rcases q with ⟨bestSc, bestRev⟩
      simp only [Option.some.injEq] at hpath_eq
      subst hpath_eq
      have h := hpath_ok bestSc bestRev hpk
      exact ⟨h.1, h.2.1⟩
  · intro pStar hpStar hpos_edges
    obtain ⟨eStar, heStar_mem, heStar_eq, heStar_sc⟩ :=
      hopt_n pStar hpStar.1 hpStar.2.2.1 (fun i => ⟨hpStar.2.2.2 i, fun hp => hpos_edges hp i⟩)
    obtain ⟨bestSc, bestRev, hpk, hbest_ge⟩ :=
      hpick_opt eStar heStar_mem (heStar_eq.trans hpStar.2.1)
    have h := hpath_ok bestSc bestRev hpk
    refine ⟨fun k => bestRev.reverse.getD k.val c0, by rw [hpk], ?_⟩
    rw [← h.2.2]
    exact pBetter_trans heStar_sc hbest_ge

/-- Lift an allocation on a `Nodup` sublist of goods back to `Fin m`. -/
private def liftPositiveAlloc {n m : ℕ} (posList : List (Fin m)) (hpos_nd : posList.Nodup)
    (x : BundleAllocation n posList.length) : BundleAllocation n m where
  bundle i := (x.bundle i).image fun idx : Fin posList.length => posList[idx.val]'idx.isLt
  pairwiseDisjoint := by
    intro a b hab
    refine Finset.disjoint_left.mpr fun g hga hgb => ?_
    obtain ⟨ia, hia, rfl⟩ := Finset.mem_image.mp hga
    obtain ⟨ib, hib, heq⟩ := Finset.mem_image.mp hgb
    have hidx_eq : ia = ib := Fin.ext ((List.Nodup.getElem_inj_iff hpos_nd).mp heq.symm)
    subst hidx_eq
    exact Finset.disjoint_left.mp (x.pairwiseDisjoint hab) hia hib

/-- Helper converting an optional configuration path into a complete allocation with step count. -/
private noncomputable def pMeanRecoverOpt {n m s : ℕ} (hs1 : 1 ≤ s) (hn : 0 < n)
    (posList : List (Fin m)) (hpos_nd : posList.Nodup)
    (u' : Fin posList.length → ℝ) (hu' : ∀ idx, 0 < u' idx) (findSteps : ℕ) :
    (opt : Option (Fin (n + 1) → Config (2 ^ s))) →
    (∀ path, opt = some path → IsConfigPath s u' path) →
    StepM (BundleAllocation n m)
  | none, _ => ⟨BundleAllocation.ofAssignment fun _ => ⟨0, hn⟩, findSteps + m + 2⟩
  | some path, hvalid =>
    let recRes := recoverFromPath hs1 hu' path (hvalid path rfl)
    let lifted := liftPositiveAlloc posList hpos_nd recRes.val
    ⟨WeightedInstance.completeByGiving lifted ⟨0, hn⟩, findSteps + recRes.steps + 2 * m + 3⟩

/-- **Algorithm for Theorem 2** (`main.tex:378`): PTAS for maximizing symmetric `p`-mean welfare
for all `p ∈ ℝ` under identical additive valuations. -/
noncomputable def pMeanPtasSolve {n m : ℕ} (I : WeightedInstance n m) (hn : 0 < n)
    (p ε : ℝ) : StepM (BundleAllocation n m) :=
  if p = 0 then
    let I_sym : WeightedInstance n m := ⟨I.val, I.val_empty, fun _ => 1, fun _ => zero_lt_one⟩
    ptasSolve I_sym hn ε
  else
    let u : Fin m → ℝ := fun j => I.singleVal ⟨0, hn⟩ j
    let posList : List (Fin m) := (List.finRange m).filter fun j =>
      let _ := Classical.dec (0 < u j)
      decide (0 < u j)
    let m' := posList.length
    if hm' : m' = 0 then
      ⟨BundleAllocation.ofAssignment fun _ => ⟨0, hn⟩, m + 2⟩
    else
      let u' : Fin m' → ℝ := fun idx => u (posList[idx.val]'idx.isLt)
      have hu' : ∀ idx : Fin m', 0 < u' idx := fun idx => by
        have hmem : posList[idx.val]'idx.isLt ∈ posList := List.getElem_mem _
        simp only [posList, List.mem_filter, decide_eq_true_eq] at hmem
        exact hmem.2
      let s := ptasPrecisionExp ε
      have hs4 : 4 ≤ s := ptasPrecisionExp_ge_four ε
      let findRes := pMeanFindPath n s u' p
      have hpos_nd : posList.Nodup := (List.nodup_finRange m).filter _
      pMeanRecoverOpt (by omega : 1 ≤ s) hn posList hpos_nd u' hu' findRes.steps findRes.val
        (fun path hval => (pMeanFindPath_spec (by omega) hu' p).2.1 path hval |>.1)

/-- **Theorem 2** (`main.tex:378`): The maximum `p`-mean welfare problem for symmetric agents
with identical, additive valuations admits a PTAS for every `p ∈ ℝ`: for any `ε ∈ (0, 1)`,
`pMeanPtasSolve` returns a complete allocation achieving `(1 - ε)` of the optimal `p`-mean welfare
in `poly(n, (m + 1)^(O(1 / ε^2)))` operations. -/
theorem theorem_pMean_ptas {n m : ℕ} (I : WeightedInstance n m) (hn : 0 < n)
    (hid : I.IsIdentical) (hadd : I.IsAdditive) (p : ℝ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let res := pMeanPtasSolve I hn p ε
    let s := ptasPrecisionExp ε
    res.val.IsComplete ∧
    (∀ y : BundleAllocation n m, y.IsComplete →
      (1 - ε) * I.pMeanWelfare p y ≤ I.pMeanWelfare p res.val) ∧
    2 ^ s ≤ max 16 (2 * ⌈(16 - 8 * ε) / ε⌉₊) ∧
    res.steps ≤
      (n + 1) * (n + 3) +
      (6 * (2 ^ s * 2 ^ s + 1) + 6) * (m + 1) ^ (2 ^ s * 2 ^ s + 2) +
      (n + 1) * ((2 ^ s * 2 ^ s + 7) * (m + 1) ^ (2 * (2 ^ s * 2 ^ s)) + 8) +
      n * ((configDim (2 ^ s) + 6) * (m + 3) + 5) + 3 * m + n + 6 := by
  classical
  intro res s
  obtain ⟨hs4, happrox_ε, hpow_bound⟩ := ptasPrecisionExp_spec hε0 hε1
  have hs2 : 2 ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have hlam : 0 < 2 ^ s := Nat.pow_pos (by omega)
  have hlam_ge16 : 16 ≤ 2 ^ s := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs4
  set δ := ((2 ^ s : ℕ) : ℝ)⁻¹
  have hδ_le : δ ≤ 1 / 16 := by
    dsimp only [δ]
    rw [inv_eq_one_div, one_div_le_one_div (Nat.cast_pos.mpr hlam) (by norm_num)]
    exact_mod_cast hlam_ge16
  dsimp only [res]; unfold pMeanPtasSolve; dsimp only
  by_cases hp0 : p = 0
  · rw [ite_eq_left hp0]
    let I_sym : WeightedInstance n m := ⟨I.val, I.val_empty, fun _ => 1, fun _ => zero_lt_one⟩
    have hptas := theorem_ptas I_sym hn hid hadd hε0 hε1
    have hp_eq : ∀ z : BundleAllocation n m, I.pMeanWelfare p z = I_sym.nashWelfare z := by
      intro z; subst hp0; exact I.pMeanWelfare_zero hn z
    refine ⟨hptas.1.1, fun y hy => ?_, hpow_bound, hptas.2.2⟩
    rw [hp_eq y, hp_eq]
    exact hptas.1.2 y hy
  · rw [ite_eq_right hp0]
    let u : Fin m → ℝ := fun j => I.singleVal ⟨0, hn⟩ j
    have hu_nn : ∀ j : Fin m, 0 ≤ u j := fun j => I.singleVal_nonneg ⟨0, hn⟩ j
    have hval_eq : ∀ (i : Fin n) (S : Finset (Fin m)), I.val.val i S = ∑ j ∈ S, u j := fun i S => by
      rw [hid i ⟨0, hn⟩ S, hadd ⟨0, hn⟩ S]
    let posList : List (Fin m) := (List.finRange m).filter fun j =>
      let _ := Classical.dec (0 < u j)
      decide (0 < u j)
    have hm'_le : posList.length ≤ m := (List.length_filter_le _ _).trans (by simp)
    have hpos_nd : posList.Nodup := (List.nodup_finRange m).filter _
    by_cases hm' : posList.length = 0
    · rw [dite_eq_left hm']; dsimp only
      have hall0 : ∀ j : Fin m, u j = 0 := by
        intro j
        have hnot : j ∉ posList := fun hmem => by have := List.length_pos_of_mem hmem; omega
        have hle0 : ¬ 0 < u j := fun hpos => hnot (by
          simp only [posList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          exact hpos)
        exact le_antisymm (not_lt.mp hle0) (hu_nn j)
      refine ⟨BundleAllocation.isComplete_ofAssignment _, fun y _ => ?_, hpow_bound, by omega⟩
      have hy0 : I.pMeanWelfare p y = 0 := by
        rcases lt_or_gt_of_ne hp0 with hp_neg | hp_pos
        · exact I.pMeanWelfare_of_neg_zero hn hp_neg ⟨⟨0, hn⟩, by rw [hval_eq]; simp [hall0]⟩
        · rw [I.pMeanWelfare_of_ne_zero hn hp0 (fun ⟨h, _⟩ => not_lt.mpr hp_pos.le h)]
          have hsum0 : ∑ i : Fin n, (I.val.val i (y.bundle i)) ^ p = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [hval_eq]; simp [hall0, Real.zero_rpow hp0]
          rw [hsum0, mul_zero, Real.zero_rpow (by positivity)]
      rw [hy0, mul_zero]; exact I.pMeanWelfare_nonneg p _
    · rw [dite_eq_right hm']
      let m' := posList.length
      let u' : Fin m' → ℝ := fun idx => u (posList[idx.val]'idx.isLt)
      have hu' : ∀ idx : Fin m', 0 < u' idx := fun idx => by
        have hmem : posList[idx.val]'idx.isLt ∈ posList := List.getElem_mem _
        simp only [posList, List.mem_filter, decide_eq_true_eq] at hmem
        exact hmem.2
      have hlift_inj : Function.Injective (fun idx : Fin m' => posList[idx.val]'idx.isLt) :=
        fun a b hab => Fin.ext ((List.Nodup.getElem_inj_iff hpos_nd).mp hab)
      let I' : WeightedInstance n m' := WeightedInstance.ofIdentical u' (fun idx => (hu' idx).le)
        (fun _ => 1) (fun _ => zero_lt_one)
      have hid' : I'.IsIdentical := WeightedInstance.isIdentical_ofIdentical _ _ _ _
      obtain ⟨xStar, hxStar_comp, hxStar_opt, hxStar_mono⟩ :=
        exists_pMean_opt_nondecreasing I' hn hid' p
      have hpStar : IsConfigPath s u' (principalPath s u' xStar) :=
        principalPath_isConfigPath hs4 hu' hxStar_comp fun a b hab => by
          have h := hxStar_mono hab
          dsimp only [I'] at h
          rwa [ofIdentical_val_eq_setVal, ofIdentical_val_eq_setVal] at h
      have hrep_star : PathRepresents s u' (principalPath s u' xStar) xStar := fun k =>
        represents_principalConfig hlam hu' (prefixGoods xStar k.val)
      have hloop_star : ∀ i : Fin n,
          principalPath s u' xStar i.castSucc = principalPath s u' xStar i.succ →
          xStar.bundle i = ∅ := by
        intro i heq; by_contra hne
        have hxi_ne : (xStar.bundle i).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
        set A := prefixGoods xStar i.val
        set B := prefixGoods xStar (i.val + 1)
        have hB_eq : B = A ∪ xStar.bundle i := prefixGoods_succ xStar i
        have hB_sdiff : B \ A = xStar.bundle i := prefixGoods_succ_sdiff xStar i
        have hAB_strict : A ⊂ B := Finset.ssubset_iff_subset_ne.mpr
          ⟨by rw [hB_eq]; exact Finset.subset_union_left, fun h => by
            have : B \ A = ∅ := by rw [h, Finset.sdiff_self]
            rw [hB_sdiff] at this; exact hne this⟩
        have hB_ne : B.Nonempty := hxi_ne.mono (by rw [hB_eq]; exact Finset.subset_union_right)
        obtain ⟨tB, htB, _, jMax, hjMax_B, hjMax_gt⟩ := principalScale_spec hu' hB_ne
        have hscale_B : (principalConfig (2 ^ s) u' B).scale = some tB := by
          rw [principalConfig_scale, htB]
        have hVi_gt : (2 : ℝ) ^ (tB - 1) < setVal u' (B \ A) := by
          rw [hB_sdiff]
          obtain ⟨i', hi'lt, hjMax_i'⟩ := mem_prefixGoods_iff.mp hjMax_B
          have hi'_le : i' ≤ i := Fin.le_def.mpr (Nat.lt_succ_iff.mp hi'lt)
          have hsingle : u' jMax ≤ setVal u' (xStar.bundle i') :=
            Finset.single_le_sum (fun j _ => (hu' j).le) hjMax_i'
          have hmono_i : setVal u' (xStar.bundle i') ≤ setVal u' (xStar.bundle i) := by
            have h := hxStar_mono hi'_le
            dsimp only [I'] at h
            rwa [ofIdentical_val_eq_setVal, ofIdentical_val_eq_setVal] at h
          exact lt_of_lt_of_le hjMax_gt (hsingle.trans hmono_i)
        have hmk : (⟨some tB, (principalConfig (2 ^ s) u' B).counts⟩ : Config (2 ^ s)) =
            principalConfig (2 ^ s) u' B := Config.ext hscale_B.symm rfl
        have hrepA : Represents (2 ^ s) u' ⟨some tB, (principalConfig (2 ^ s) u' B).counts⟩ A := by
          rw [hmk]; change Represents (2 ^ s) u' (principalPath s u' xStar i.succ) A
          rw [← heq]; exact represents_principalConfig hlam hu' A
        have hrepB : Represents (2 ^ s) u' ⟨some tB, (principalConfig (2 ^ s) u' B).counts⟩ B := by
          rw [hmk]; exact represents_principalConfig hlam hu' B
        have hlem5 := (successive_error_bounds hs1 hu' hAB_strict hrepA hrepB).1
        rw [configDiffValue_self, scaleVal_some] at hlem5
        have hhalf : (2 : ℝ) ^ (tB - 1) = (2 : ℝ) ^ tB / 2 := by
          rw [zpow_sub₀ two_ne_zero, zpow_one]
        have h2tB : (0 : ℝ) < (2 : ℝ) ^ tB := zpow_pos two_pos tB
        nlinarith
      -- Pullback lemma: any complete allocation `y` on `Fin m` maps to `y'` on `Fin m'` with same
      -- `M_p`.
      have hpullback : ∀ y : BundleAllocation n m, y.IsComplete →
          ∃ y' : BundleAllocation n m', y'.IsComplete ∧
            I'.pMeanWelfare p y' = I.pMeanWelfare p y := by
        intro y hy
        let y' : BundleAllocation n m' :=
          { bundle := fun i =>
              Finset.univ.filter fun idx : Fin m' => (posList[idx.val]'idx.isLt) ∈ y.bundle i
            pairwiseDisjoint := fun a b hab => by
              refine Finset.disjoint_left.mpr fun idx hia hib => ?_
              exact Finset.disjoint_left.mp (y.pairwiseDisjoint hab)
                (Finset.mem_filter.mp hia).2 (Finset.mem_filter.mp hib).2 }
        have hy'_comp : y'.IsComplete := fun idx => by
          obtain ⟨i, hi⟩ := hy (posList[idx.val]'idx.isLt)
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hi⟩⟩
        have hy'_val : ∀ i : Fin n, I'.val.val i (y'.bundle i) = I.val.val i (y.bundle i) := by
          intro i
          simp only [I', WeightedInstance.ofIdentical_val, y']
          rw [hval_eq]
          have himg : (Finset.univ.filter fun idx : Fin m' =>
              (posList[idx.val]'idx.isLt) ∈ y.bundle i).image
              (fun idx : Fin m' => posList[idx.val]'idx.isLt) =
              (y.bundle i).filter fun j => 0 < u j := by
            ext j
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨idx, hmem, rfl⟩; exact ⟨hmem, hu' idx⟩
            · rintro ⟨hjy, hjpos⟩
              have hj_posList : j ∈ posList := by
                simp only [posList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
                exact hjpos
              obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hj_posList
              exact ⟨⟨idx, hidx_lt⟩, hidx_eq.symm ▸ hjy, hidx_eq⟩
          change (∑ idx ∈ Finset.univ.filter (fun idx : Fin m' =>
              (posList[idx.val]'idx.isLt) ∈ y.bundle i), u (posList[idx.val]'idx.isLt)) =
            ∑ j ∈ y.bundle i, u j
          rw [← Finset.sum_image (fun a _ b _ h => hlift_inj h), himg]
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro j hj hnot
          simp only [Finset.mem_filter, not_and] at hnot
          exact le_antisymm (not_lt.mp (hnot hj)) (hu_nn j)
        refine ⟨y', hy'_comp, ?_⟩
        by_cases hz : p < 0 ∧ ∃ i : Fin n, I'.val.val i (y'.bundle i) = 0
        · rw [I'.pMeanWelfare_of_neg_zero hn hz.1 hz.2,
            I.pMeanWelfare_of_neg_zero hn hz.1 (hz.2.imp fun i hi => (hy'_val i).symm.trans hi)]
        · have hz2 : ¬ (p < 0 ∧ ∃ i : Fin n, I.val.val i (y.bundle i) = 0) := fun ⟨hp, i, hi⟩ =>
            hz ⟨hp, i, (hy'_val i).trans hi⟩
          rw [I'.pMeanWelfare_of_ne_zero hn hp0 hz, I.pMeanWelfare_of_ne_zero hn hp0 hz2]
          congr 2; exact Finset.sum_congr rfl fun i _ => by rw [hy'_val i]
      have hfind_spec := pMeanFindPath_spec (n := n) hs2 hu' p
      obtain ⟨hfind_steps, hfind_valid, hfind_opt⟩ := hfind_spec
      have hm'_pow1 : (m' + 1) ^ (2 ^ s * 2 ^ s + 2) ≤ (m + 1) ^ (2 ^ s * 2 ^ s + 2) :=
        Nat.pow_le_pow_left (by omega) _
      have hm'_pow2 : (m' + 1) ^ (2 * (2 ^ s * 2 ^ s)) ≤ (m + 1) ^ (2 * (2 ^ s * 2 ^ s)) :=
        Nat.pow_le_pow_left (by omega) _
      have hmul1 : (6 * (2 ^ s * 2 ^ s + 1) + 6) * (m' + 1) ^ (2 ^ s * 2 ^ s + 2) ≤
          (6 * (2 ^ s * 2 ^ s + 1) + 6) * (m + 1) ^ (2 ^ s * 2 ^ s + 2) :=
        Nat.mul_le_mul_left _ hm'_pow1
      have hmul2 : (n + 1) * ((2 ^ s * 2 ^ s + 7) * (m' + 1) ^ (2 * (2 ^ s * 2 ^ s)) + 8) ≤
          (n + 1) * ((2 ^ s * 2 ^ s + 7) * (m + 1) ^ (2 * (2 ^ s * 2 ^ s)) + 8) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hm'_pow2) _)
      have hmul3 : n * ((configDim (2 ^ s) + 6) * (m' + 3) + 5) ≤
          n * ((configDim (2 ^ s) + 6) * (m + 3) + 5) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
      suffices hmain : ∀ (opt : Option (Fin (n + 1) → Config (2 ^ s)))
          (hv : ∀ path, opt = some path → IsConfigPath s u' path),
          opt = (pMeanFindPath n s u' p).val →
          let r := pMeanRecoverOpt hs1 hn posList hpos_nd u' hu'
            (pMeanFindPath n s u' p).steps opt hv
          r.val.IsComplete ∧
          (∀ y : BundleAllocation n m, y.IsComplete →
            (1 - ε) * I.pMeanWelfare p y ≤ I.pMeanWelfare p r.val) ∧
          2 ^ s ≤ max 16 (2 * ⌈(16 - 8 * ε) / ε⌉₊) ∧
          r.steps ≤
            (n + 1) * (n + 3) +
            (6 * (2 ^ s * 2 ^ s + 1) + 6) * (m + 1) ^ (2 ^ s * 2 ^ s + 2) +
            (n + 1) * ((2 ^ s * 2 ^ s + 7) * (m + 1) ^ (2 * (2 ^ s * 2 ^ s)) + 8) +
            n * ((configDim (2 ^ s) + 6) * (m + 3) + 5) + 3 * m + n + 6 by
        exact hmain (pMeanFindPath n s u' p).val
          (fun path h => (pMeanFindPath_spec (by omega) hu' p).2.1 path h |>.1) rfl
      rintro (_ | path) hv hopt
      · dsimp only [pMeanRecoverOpt]
        have hval : (pMeanFindPath n s u' p).val = none := hopt.symm
        refine ⟨BundleAllocation.isComplete_ofAssignment _, fun y hy => ?_, hpow_bound, by omega⟩
        obtain ⟨y', hy'_comp, hy'_eq⟩ := hpullback y hy
        -- Since `findRes.val = none`, `xStar` cannot have all positive edge values when `p < 0`,
        -- hence `I'.pMeanWelfare p xStar = 0`, so `I.pMeanWelfare p y = 0`.
        have hxStar_zero : I'.pMeanWelfare p xStar = 0 := by
          by_contra hne
          have hpos_star : 0 < I'.pMeanWelfare p xStar :=
            lt_of_le_of_ne (I'.pMeanWelfare_nonneg p xStar) (Ne.symm hne)
          have hpos_ed : p < 0 → ∀ i : Fin n,
              0 < edgeDiffVal s (principalPath s u' xStar i.castSucc)
                (principalPath s u' xStar i.succ) := by
            intro hp_neg i
            have hxi_pos : 0 < setVal u' (xStar.bundle i) := by
              by_contra hle; push Not at hle
              have h0 : I'.val.val i (xStar.bundle i) = 0 := by
                simp only [I', WeightedInstance.ofIdentical_val]
                exact le_antisymm hle (Finset.sum_nonneg fun j _ => (hu' j).le)
              have hzero : I'.pMeanWelfare p xStar = 0 :=
                I'.pMeanWelfare_of_neg_zero hn hp_neg ⟨i, h0⟩
              exact hne hzero
            have ha := abs_le.mp (per_agent_approx_of_path hs4 hu' hpStar hrep_star hloop_star i)
            have h1p : 0 < 1 + 8 * δ := by positivity
            nlinarith
          obtain ⟨path, hsome, _⟩ := hfind_opt (principalPath s u' xStar) hpStar hpos_ed
          rw [hval] at hsome; cases hsome
        have hy0 : I.pMeanWelfare p y = 0 :=
          le_antisymm (hy'_eq ▸ (hxStar_opt y' hy'_comp).trans hxStar_zero.le)
            (I.pMeanWelfare_nonneg p y)
        rw [hy0, mul_zero]; exact I.pMeanWelfare_nonneg p _
      · dsimp only [pMeanRecoverOpt]
        have hval : (pMeanFindPath n s u' p).val = some path := hopt.symm
        have hpath := (hfind_valid path hval).1
        have hpath_pos := (hfind_valid path hval).2
        have hrec := recoverFromPath_spec hs1 hu' (hv path rfl)
        obtain ⟨hrep_rec, hloop_rec, hrec_steps⟩ := hrec
        set xRec := (recoverFromPath hs1 hu' path (hv path rfl)).val
        let lifted := liftPositiveAlloc posList hpos_nd xRec
        let finalAlloc := WeightedInstance.completeByGiving lifted ⟨0, hn⟩
        have hlift_val : ∀ i : Fin n,
            I'.val.val i (xRec.bundle i) = I.val.val i (lifted.bundle i) := by
          intro i
          simp only [I', WeightedInstance.ofIdentical_val, lifted, liftPositiveAlloc]
          rw [hval_eq, Finset.sum_image (fun a _ b _ h => hlift_inj h)]
        have hmp_lifted : I'.pMeanWelfare p xRec = I.pMeanWelfare p lifted := by
          by_cases hz : p < 0 ∧ ∃ i : Fin n, I'.val.val i (xRec.bundle i) = 0
          · rw [I'.pMeanWelfare_of_neg_zero hn hz.1 hz.2,
              I.pMeanWelfare_of_neg_zero hn hz.1 (hz.2.imp fun i hi => (hlift_val i).symm.trans hi)]
          · have hz2 : ¬ (p < 0 ∧ ∃ i : Fin n, I.val.val i (lifted.bundle i) = 0) :=
              fun ⟨hp, i, hi⟩ => hz ⟨hp, i, (hlift_val i).trans hi⟩
            rw [I'.pMeanWelfare_of_ne_zero hn hp0 hz, I.pMeanWelfare_of_ne_zero hn hp0 hz2]
            congr 2; exact Finset.sum_congr rfl fun i _ => by rw [hlift_val i]
        have hmp_final_ge : I'.pMeanWelfare p xRec ≤ I.pMeanWelfare p finalAlloc := by
          rw [hmp_lifted]
          exact pMeanWelfare_mono I p fun i => I.val.mono i
            (WeightedInstance.subset_completeByGiving lifted ⟨0, hn⟩ i)
        refine ⟨WeightedInstance.isComplete_completeByGiving lifted ⟨0, hn⟩, fun y hy => ?_,
          hpow_bound, by omega⟩
        obtain ⟨y', hy'_comp, hy'_eq⟩ := hpullback y hy
        -- Compare `I'.pMeanWelfare p xStar` with `I'.pMeanWelfare p xRec` via `1 ± 8δ`.
        have hmain : (1 - 8 * δ) * I'.pMeanWelfare p xStar ≤
          (1 + 8 * δ) * I'.pMeanWelfare p xRec := by
          by_cases hstar0 : I'.pMeanWelfare p xStar = 0
          · rw [hstar0, mul_zero]
            exact mul_nonneg (by positivity) (I'.pMeanWelfare_nonneg p xRec)
          · have h1m_pos : 0 < 1 - 8 * δ := by linarith
            have h1p_pos : 0 < 1 + 8 * δ := by positivity
            have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
            have hpos_ed_star : p < 0 → ∀ i : Fin n,
                0 < edgeDiffVal s (principalPath s u' xStar i.castSucc)
                  (principalPath s u' xStar i.succ) := by
              intro hp_neg i
              have hxi_pos : 0 < setVal u' (xStar.bundle i) := by
                by_contra hle; push Not at hle
                have h0 : I'.val.val i (xStar.bundle i) = 0 := by
                  simp only [I', WeightedInstance.ofIdentical_val]
                  exact le_antisymm hle (Finset.sum_nonneg fun j _ => (hu' j).le)
                have : I'.pMeanWelfare p xStar = 0 :=
                  I'.pMeanWelfare_of_neg_zero hn hp_neg ⟨i, h0⟩
                exact hstar0 this
              have ha := abs_le.mp (per_agent_approx_of_path hs4 hu' hpStar hrep_star hloop_star i)
              nlinarith
            obtain ⟨path', hpk', hopt_sum⟩ :=
              hfind_opt (principalPath s u' xStar) hpStar hpos_ed_star
            rw [hval] at hpk'; cases hpk'
            rcases lt_or_gt_of_ne hp0 with hp_neg | hp_pos
            · -- Case `p < 0`: all edges on `path` and `principalPath xStar` are positive.
              have hrec_pos : ∀ i : Fin n, 0 < I'.val.val i (xRec.bundle i) := by
                intro i
                have ha := abs_le.mp (per_agent_approx_of_path hs4 hu' hpath hrep_rec hloop_rec i)
                have hed_pos := hpath_pos hp_neg i
                simp only [I', WeightedInstance.ofIdentical_val]
                change 0 < setVal u' (xRec.bundle i); nlinarith
              have hstar_pos : ∀ i : Fin n, 0 < I'.val.val i (xStar.bundle i) := by
                intro i
                by_contra hle; push Not at hle
                have h0 : I'.val.val i (xStar.bundle i) = 0 :=
                  le_antisymm hle (I'.val_nonneg i _)
                have : I'.pMeanWelfare p xStar = 0 :=
                  I'.pMeanWelfare_of_neg_zero hn hp_neg ⟨i, h0⟩
                exact hstar0 this
              -- `∑ (xRec_i)^p ≤ (1 - 8δ)^p * ∑ (C'_i)^p ≤ (1 - 8δ)^p * ∑ (C*'_i)^p`
              -- and `∑ (xStar_i)^p ≥ (1 + 8δ)^p * ∑ (C*'_i)^p`.
              have hopt_le :
                  (∑ i : Fin n, (max (edgeDiffVal s (path i.castSucc) (path i.succ)) 0) ^ p) ≤
                  (∑ i : Fin n, (max (edgeDiffVal s (principalPath s u' xStar i.castSucc)
                    (principalPath s u' xStar i.succ)) 0) ^ p) := by
                unfold pBetter at hopt_sum; rwa [ite_eq_right (not_lt.mpr hp_neg.le)] at hopt_sum
              have hsum_rec_le :
                  ∑ i : Fin n, (I'.val.val i (xRec.bundle i)) ^ p ≤
                  (1 - 8 * δ) ^ p *
                    ∑ i : Fin n, (max (edgeDiffVal s (path i.castSucc) (path i.succ)) 0) ^ p := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun i _ => ?_
                have ha := abs_le.mp (per_agent_approx_of_path hs4 hu' hpath hrep_rec hloop_rec i)
                have hed_pos := hpath_pos hp_neg i
                rw [max_eq_left hed_pos.le, ← Real.mul_rpow h1m_pos.le hed_pos.le]
                exact Real.rpow_le_rpow_of_nonpos (mul_pos h1m_pos hed_pos)
                  (by simp only [I', WeightedInstance.ofIdentical_val]; change _ ≤
                    setVal u' _; linarith)
                  hp_neg.le
              have hsum_star_ge :
                  (1 + 8 * δ) ^ p *
                    ∑ i : Fin n, (max (edgeDiffVal s (principalPath s u' xStar i.castSucc)
                      (principalPath s u' xStar i.succ)) 0) ^ p ≤
                  ∑ i : Fin n, (I'.val.val i (xStar.bundle i)) ^ p := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun i _ => ?_
                have ha := abs_le.mp
                  (per_agent_approx_of_path hs4 hu' hpStar hrep_star hloop_star i)
                have hed_pos := hpos_ed_star hp_neg i
                rw [max_eq_left hed_pos.le, ← Real.mul_rpow h1p_pos.le hed_pos.le]
                exact Real.rpow_le_rpow_of_nonpos (hstar_pos i)
                  (by simp only [I', WeightedInstance.ofIdentical_val]; change setVal u' _ ≤
                    _; linarith)
                  hp_neg.le
              have hchain : (1 + 8 * δ) ^ p * ((1 / (n : ℝ)) *
                    ∑ i : Fin n, (I'.val.val i (xRec.bundle i)) ^ p) ≤
                  (1 - 8 * δ) ^ p * ((1 / (n : ℝ)) *
                    ∑ i : Fin n, (I'.val.val i (xStar.bundle i)) ^ p) := by
                have h1p_p : 0 < (1 + 8 * δ) ^ p := Real.rpow_pos_of_pos h1p_pos p
                have h1m_p : 0 < (1 - 8 * δ) ^ p := Real.rpow_pos_of_pos h1m_pos p
                have hA := mul_le_mul_of_nonneg_left hsum_rec_le h1p_p.le
                have hB := mul_le_mul_of_nonneg_left hopt_le (mul_pos h1p_p h1m_p).le
                have hC := mul_le_mul_of_nonneg_left hsum_star_ge h1m_p.le
                have hS : (1 + 8 * δ) ^ p * ∑ i : Fin n, (I'.val.val i (xRec.bundle i)) ^ p ≤
                    (1 - 8 * δ) ^ p * ∑ i : Fin n, (I'.val.val i (xStar.bundle i)) ^ p := by
                  linarith
                have := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 1 / (n : ℝ))
                linarith
              have hrec_sum_pos : 0 < (1 / (n : ℝ)) * ∑ i : Fin n,
                (I'.val.val i (xRec.bundle i)) ^ p :=
                mul_pos (by positivity)
                  (Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hrec_pos i) p)
                  (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩))
              have hstar_sum_pos : 0 < (1 / (n : ℝ)) * ∑ i : Fin n,
                (I'.val.val i (xStar.bundle i)) ^ p :=
                mul_pos (by positivity)
                  (Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos (hstar_pos i) p)
                  (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩))
              have hr := Real.rpow_le_rpow_of_nonpos
                (mul_pos (Real.rpow_pos_of_pos h1p_pos p) hrec_sum_pos) hchain
                (div_nonpos_of_nonneg_of_nonpos zero_le_one hp_neg.le)
              rw [Real.mul_rpow (Real.rpow_nonneg h1m_pos.le p) hstar_sum_pos.le,
                Real.mul_rpow (Real.rpow_nonneg h1p_pos.le p) hrec_sum_pos.le,
                ← Real.rpow_mul h1m_pos.le, ← Real.rpow_mul h1p_pos.le,
                mul_one_div_cancel hp0, Real.rpow_one, Real.rpow_one] at hr
              have hmp_rec_eq : I'.pMeanWelfare p xRec =
                  ((1 / (n : ℝ)) * ∑ i : Fin n, (I'.val.val i (xRec.bundle i)) ^ p) ^ (1 / p) :=
                I'.pMeanWelfare_of_ne_zero hn hp0 (fun ⟨_, i, hi⟩ => (hrec_pos i).ne' hi)
              have hmp_star_eq : I'.pMeanWelfare p xStar =
                  ((1 / (n : ℝ)) * ∑ i : Fin n, (I'.val.val i (xStar.bundle i)) ^ p) ^ (1 / p) :=
                I'.pMeanWelfare_of_ne_zero hn hp0 (fun ⟨_, i, hi⟩ => (hstar_pos i).ne' hi)
              rw [hmp_rec_eq, hmp_star_eq]; exact hr
            · -- Case `p > 0`: maximize `∑ (C'_i)^p`.
              have hopt_le :
                  (∑ i : Fin n, (max (edgeDiffVal s (principalPath s u' xStar i.castSucc)
                    (principalPath s u' xStar i.succ)) 0) ^ p) ≤
                  (∑ i : Fin n, (max (edgeDiffVal s (path i.castSucc) (path i.succ)) 0) ^ p) := by
                unfold pBetter at hopt_sum; rwa [ite_eq_left hp_pos] at hopt_sum
              have hsum_rec_ge :
                  (1 - 8 * δ) ^ p *
                    ∑ i : Fin n, (max (edgeDiffVal s (path i.castSucc) (path i.succ)) 0) ^ p ≤
                  ∑ i : Fin n, (I'.val.val i (xRec.bundle i)) ^ p := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun i _ => ?_
                have ha := abs_le.mp (per_agent_approx_of_path hs4 hu' hpath hrep_rec hloop_rec i)
                have hed_nn := edgeDiffVal_nonneg_of_edge (hpath.2.2.2 i)
                rw [max_eq_left hed_nn, ← Real.mul_rpow h1m_pos.le hed_nn]
                exact Real.rpow_le_rpow (mul_nonneg h1m_pos.le hed_nn)
                  (by simp only [I', WeightedInstance.ofIdentical_val]; change _ ≤
                    setVal u' _; linarith)
                  hp_pos.le
              have hsum_star_le :
                  ∑ i : Fin n, (I'.val.val i (xStar.bundle i)) ^ p ≤
                  (1 + 8 * δ) ^ p *
                    ∑ i : Fin n, (max (edgeDiffVal s (principalPath s u' xStar i.castSucc)
                      (principalPath s u' xStar i.succ)) 0) ^ p := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun i _ => ?_
                have ha := abs_le.mp
                  (per_agent_approx_of_path hs4 hu' hpStar hrep_star hloop_star i)
                have hed_nn := edgeDiffVal_nonneg_of_edge (hpStar.2.2.2 i)
                rw [max_eq_left hed_nn, ← Real.mul_rpow h1p_pos.le hed_nn]
                exact Real.rpow_le_rpow (I'.val_nonneg i _)
                  (by simp only [I', WeightedInstance.ofIdentical_val]; change setVal u' _ ≤
                    _; linarith)
                  hp_pos.le
              have hchain : (1 - 8 * δ) ^ p * ((1 / (n : ℝ)) *
                    ∑ i : Fin n, (I'.val.val i (xStar.bundle i)) ^ p) ≤
                  (1 + 8 * δ) ^ p * ((1 / (n : ℝ)) *
                    ∑ i : Fin n, (I'.val.val i (xRec.bundle i)) ^ p) := by
                have h1p_p : 0 < (1 + 8 * δ) ^ p := Real.rpow_pos_of_pos h1p_pos p
                have h1m_p : 0 < (1 - 8 * δ) ^ p := Real.rpow_pos_of_pos h1m_pos p
                have hA := mul_le_mul_of_nonneg_left hsum_star_le h1m_p.le
                have hB := mul_le_mul_of_nonneg_left hopt_le (mul_pos h1m_p h1p_p).le
                have hC := mul_le_mul_of_nonneg_left hsum_rec_ge h1p_p.le
                have hS : (1 - 8 * δ) ^ p * ∑ i : Fin n, (I'.val.val i (xStar.bundle i)) ^ p ≤
                    (1 + 8 * δ) ^ p * ∑ i : Fin n, (I'.val.val i (xRec.bundle i)) ^ p := by
                  linarith
                have := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ 1 / (n : ℝ))
                linarith
              have hrec_sum_nn : 0 ≤
                (1 / (n : ℝ)) * ∑ i : Fin n, (I'.val.val i (xRec.bundle i)) ^ p :=
                mul_nonneg (by positivity)
                  (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (I'.val_nonneg i _) p)
              have hstar_sum_nn : 0 ≤
                (1 / (n : ℝ)) * ∑ i : Fin n, (I'.val.val i (xStar.bundle i)) ^ p :=
                mul_nonneg (by positivity)
                  (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (I'.val_nonneg i _) p)
              have hr := Real.rpow_le_rpow
                (mul_nonneg (Real.rpow_nonneg h1m_pos.le p) hstar_sum_nn) hchain
                (by positivity : 0 ≤ 1 / p)
              rw [Real.mul_rpow (Real.rpow_nonneg h1m_pos.le p) hstar_sum_nn,
                Real.mul_rpow (Real.rpow_nonneg h1p_pos.le p) hrec_sum_nn,
                ← Real.rpow_mul h1m_pos.le, ← Real.rpow_mul h1p_pos.le,
                mul_one_div_cancel hp0, Real.rpow_one, Real.rpow_one] at hr
              have hmp_rec_eq : I'.pMeanWelfare p xRec =
                  ((1 / (n : ℝ)) * ∑ i : Fin n, (I'.val.val i (xRec.bundle i)) ^ p) ^ (1 / p) :=
                I'.pMeanWelfare_of_ne_zero hn hp0 (fun ⟨h, _⟩ => not_lt.mpr hp_pos.le h)
              have hmp_star_eq : I'.pMeanWelfare p xStar =
                  ((1 / (n : ℝ)) * ∑ i : Fin n, (I'.val.val i (xStar.bundle i)) ^ p) ^ (1 / p) :=
                I'.pMeanWelfare_of_ne_zero hn hp0 (fun ⟨h, _⟩ => not_lt.mpr hp_pos.le h)
              rw [hmp_rec_eq, hmp_star_eq]; exact hr
        have h1p_pos : 0 < 1 + 8 * δ := by positivity
        have h1m_nn : 0 ≤ 1 - 8 * δ := by linarith
        have h1 := mul_le_mul_of_nonneg_right happrox_ε (I.pMeanWelfare_nonneg p y)
        have h2 : (1 - 8 * δ) * I.pMeanWelfare p y ≤ (1 + 8 * δ) * I.pMeanWelfare p finalAlloc := by
          calc (1 - 8 * δ) * I.pMeanWelfare p y
              = (1 - 8 * δ) * I'.pMeanWelfare p y' := by rw [hy'_eq]
            _ ≤ (1 - 8 * δ) * I'.pMeanWelfare p xStar :=
                mul_le_mul_of_nonneg_left (hxStar_opt y' hy'_comp) h1m_nn
            _ ≤ (1 + 8 * δ) * I'.pMeanWelfare p xRec := hmain
            _ ≤ (1 + 8 * δ) * I.pMeanWelfare p finalAlloc :=
                mul_le_mul_of_nonneg_left hmp_final_ge h1p_pos.le
        have h3 : (1 + 8 * δ) * ((1 - ε) * I.pMeanWelfare p y) ≤
            (1 + 8 * δ) * I.pMeanWelfare p finalAlloc := by linarith
        exact le_of_mul_le_mul_left h3 h1p_pos

end Papers.arxiv_2112_10199
