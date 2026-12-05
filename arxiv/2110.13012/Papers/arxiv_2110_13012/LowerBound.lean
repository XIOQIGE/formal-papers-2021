module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhiruk Lahiri, Ilan Newman, Nithin Varma,
   "Parameterized Convexity Testing", arXiv:2110.13012, https://arxiv.org/abs/2110.13012.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2110_13012.StretchGlue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive Query Lower Bound for Parameterized Convexity Testing (Section 5)

This module proves Lemma 5.1 and Theorem 1.4 of Abhiruk Lahiri, Ilan Newman, and Nithin Varma,
*Parameterized Convexity Testing* (`arXiv:2110.13012`) unconditionally under standard Lean axioms,
covering all three parameter regimes (`1/32 ≤ ε ≤ 1/9`, `ε < 1/32 ∧ ε * s ≥ 1024`, and
`ε < 1/32 ∧ 1 ≤ ε * s < 1024`) for all `s ≥ 65536`, `ε ∈ [1/s, 1/9]`, and `n ≥ 10 * s`.

## Main results

* `lemma_lower_bound`: Lemma 5.1 (`main.tex:610-612`), proving
  `c * (1 + Real.log (ε * s)) / ε ≤ q` with `c = 1 / 4000` for `s ≥ 65536`, `ε ∈ [1/s, 1/9]`,
  `n ≥ 10 * s`.
* `thm_lower_bound`: Theorem 1.4 (`thm:lower-bound`, `main.tex:106-108`).
* `exists_trivial_convexity_tester`: joint non-vacuity witness for `IsConvexityTester`.
-/

public section

namespace Papers.arxiv_2110_13012

open Finset Cslib

/-! ### Regime 1: Large `ε` (`1 / 32 ≤ ε ≤ 1 / 9`) via Tiled Identical Blocks -/

/-- Simulate a deterministic algorithm `A : DetAlgo s` on identically tiled Faber–Schauder blocks
`glueFS L M s (fun _ => v)` using at most the same number of queries to `fsFunc L v`. -/
private noncomputable def simTileFS (L M s : ℕ) (A : DetAlgo s) :
    DetAlgo (2 ^ L + 1) :=
  Cslib.OracleComp.interpret (fun x =>
    if x.val < M * 2 ^ L then
      do
        let y ← Cslib.OracleComp.query (spec := funcSpec (2 ^ L + 1))
          ⟨x.val % 2 ^ L, by have := Nat.mod_lt x.val (by positivity : 0 < 2 ^ L); omega⟩
        pure (blockBase (2 ^ L) M x.val + y / (2 * (fsMaxSlope L : ℝ)))
    else
      pure (blockBase (2 ^ L) M x.val)) A

private theorem isQueryBounded_simTileFS {L M s q : ℕ} {A : DetAlgo s}
    (hA : A.IsQueryBounded q) : (simTileFS L M s A).IsQueryBounded q := by
  unfold simTileFS
  refine hA.interpret (fun x => ?_)
  split_ifs
  · exact ((Cslib.OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun _ =>
      .pure _ 0).mono (by omega)
  · exact (Cslib.OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private theorem detEval_simTileFS {L M s : ℕ} (A : DetAlgo s)
    (v : Fin L → ℤ) :
    detEval (simTileFS L M s A) (fsFunc L v) =
      detEval A (glueFS L M s (fun _ => v)) := by
  induction A using Cslib.OracleComp.induction with
  | pure b =>
    unfold simTileFS
    rw [Cslib.OracleComp.interpret_pure, detEval_pure, detEval_pure]
  | query_bind x cont ih =>
    have hstep : detEval (simTileFS L M s
          (PFunctor.FreeM.bind (Cslib.OracleComp.query x) cont)) (fsFunc L v) =
        detEval (simTileFS L M s (cont (glueFS L M s (fun _ => v) x))) (fsFunc L v) := by
      unfold simTileFS
      rw [PFunctor.FreeM.bind_eq_bind, Cslib.OracleComp.interpret_bind,
        Cslib.OracleComp.interpret_query]
      split_ifs with hx
      · rw [bind_assoc]
        simp_rw [pure_bind]
        rw [detEval_query_bind]
        have hval : glueFS L M s (fun _ => v) x =
            blockBase (2 ^ L) M x.val +
              fsFunc L v ⟨x.val % 2 ^ L, by
                have := Nat.mod_lt x.val (by positivity : 0 < 2 ^ L); omega⟩ /
              (2 * (fsMaxSlope L : ℝ)) :=
          glueFS_of_lt (fun _ => v) hx
        rw [hval]
      · rw [pure_bind]
        have hval : glueFS L M s (fun _ => v) x = blockBase (2 ^ L) M x.val :=
          glueFS_of_ge (fun _ => v) (by omega)
        rw [hval]
    rw [hstep, PFunctor.FreeM.bind_eq_bind, detEval_query_bind, ih]

private theorem lower_bound_regime1 {s n q : ℕ} (hs : 65536 ≤ s) (hns : 10 * s ≤ n)
    {ε : ℝ} (hε_lo : 1 / 32 ≤ ε) (hε_hi : ε ≤ 1 / 9)
    {T : RandAlgo n} (hT : IsConvexityTester T s ε q) :
    (1 / 4000 : ℝ) * (1 + Real.log (ε * (s : ℝ))) / ε ≤ (q : ℝ) := by
  classical
  set L : ℕ := Nat.log 2 ((s - 1) / 4)
  set W : ℕ := 2 ^ L
  have h13 : 13 ≤ L := by
    refine Nat.le_log_of_pow_le (by decide) ?_
    have : 2 ^ 13 = 8192 := by norm_num
    omega
  have hW_le : W ≤ (s - 1) / 4 := Nat.pow_log_le_self 2 (by omega)
  have hW_gt : (s - 1) / 4 < 2 * W := by
    have h : (s - 1) / 4 < 2 ^ (L + 1) :=
      Nat.lt_pow_succ_log_self (b := 2) (by decide) ((s - 1) / 4)
    have : 2 ^ (L + 1) = 2 * W := by dsimp only [W]; ring
    omega
  have hW_pos : 0 < W := by positivity
  set M : ℕ := (s - 1) / W
  have hM_ge4 : 4 ≤ M := (Nat.le_div_iff_mul_le hW_pos).mpr (by omega)
  have hMW : M * W < s := by
    have : M * W ≤ s - 1 := Nat.div_mul_le_self (s - 1) W
    omega
  have hMW_ge : 3 * (s - 1) ≤ 4 * (M * W) := by
    have hdm : W * M + (s - 1) % W = s - 1 := Nat.div_add_mod (s - 1) W
    have hmod := Nat.mod_lt (s - 1) hW_pos
    have : M * W = W * M := Nat.mul_comm _ _
    omega
  let Tstar : Finset (Fin L) := Finset.univ.filter (fun t => 4 ≤ t.val)
  have hTcard : Tstar.card = L - 4 := by
    have h1 : Tstar = Finset.univ.filter (fun t : Fin L => 4 ≤ t.val ∧ t.val < L) := by
      ext t; simp [Tstar]
    rw [h1, card_filter_Ico_fin le_rfl]
  have hTne : Tstar.Nonempty := Finset.card_pos.mp (by omega)
  let I0 : Finset (Fin L → ℤ) := fsBox0 L
  have hI0_ne : I0.Nonempty := Finset.card_pos.mp (fsBox0_card_pos (by omega))
  let I1 : Finset ((_ : Fin L) × (Fin L → ℤ)) := Tstar.sigma (fun tStar => fsBox1 L tStar)
  have hI1_card : I1.card = Tstar.card * I0.card := by
    dsimp only [I1, I0]
    rw [Finset.card_sigma]
    calc ∑ tStar ∈ Tstar, (fsBox1 L tStar).card
        = ∑ _tStar ∈ Tstar, (fsBox0 L).card := sum_congr rfl fun t _ => fsBox1_card L t
      _ = Tstar.card * (fsBox0 L).card := by rw [sum_const, smul_eq_mul]
  have hI1_ne : I1.Nonempty := Finset.card_pos.mp (by
    rw [hI1_card]; exact Nat.mul_pos (by omega) (fsBox0_card_pos (by omega)))
  let F0 : (Fin L → ℤ) → Fin n → ℝ := fun v =>
    stretchFunc s n (by omega) (by omega) (glueFS L M s (fun _ => v))
  let F1 : ((_ : Fin L) × (Fin L → ℤ)) → Fin n → ℝ := fun p =>
    stretchFunc s n (by omega) (by omega) (glueFS L M s (fun _ => p.2))
  have hF1_far : ∀ p ∈ I1, IsFarFromConvex (F1 p) ε := by
    intro p hp
    obtain ⟨htStar_mem, hvp⟩ := Finset.mem_sigma.mp hp
    have htStar : 4 ≤ p.1.val := (mem_filter.mp htStar_mem).2
    refine isFarFromConvex_stretchFunc_of_slice_far (by omega) hns (by linarith)
      (D := (M : ℝ) * ((W : ℝ) / 4)) ?_ ?_
    · have h1 : (3 * ((s - 1 : ℕ) : ℝ)) ≤ 4 * ((M : ℝ) * (W : ℝ)) := by
        have hcast : ((3 * (s - 1) : ℕ) : ℝ) ≤ ((4 * (M * W) : ℕ) : ℝ) := by exact_mod_cast hMW_ge
        push_cast at hcast; exact hcast
      have hs1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hs_r : (65536 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      nlinarith
    · intro α hα0 hα1 h hh
      let Dblk : Fin M → Finset (Fin (s - 1)) := fun j =>
        Finset.univ.filter (fun i : Fin (s - 1) =>
          j.val * W ≤ i.val ∧ i.val < (j.val + 1) * W ∧
            (1 - α) * glueFS L M s (fun _ => p.2) ⟨i.val, by omega⟩ +
              α * glueFS L M s (fun _ => p.2) ⟨i.val + 1, by omega⟩ ≠ h i)
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M)) Dblk := by
        intro j1 _ j2 _ hne
        change Disjoint (Dblk j1) (Dblk j2)
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have h1 := (mem_filter.mp hi1).2
        have h2 := (mem_filter.mp hi2).2
        have hne_val : j1.val ≠ j2.val := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · have : (j1.val + 1) * W ≤ j2.val * W := Nat.mul_le_mul_right W hlt
          omega
        · have : (j2.val + 1) * W ≤ j1.val * W := Nat.mul_le_mul_right W hgt
          omega
      have hsub : Finset.univ.biUnion Dblk ⊆ Finset.univ.filter (fun i : Fin (s - 1) =>
          (1 - α) * glueFS L M s (fun _ => p.2) ⟨i.val, by omega⟩ +
            α * glueFS L M s (fun _ => p.2) ⟨i.val + 1, by omega⟩ ≠ h i) := by
        intro i hi
        obtain ⟨j, _, hij⟩ := mem_biUnion.mp hi
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hij).2.2.2⟩
      calc (M : ℝ) * ((W : ℝ) / 4) = ∑ _j : Fin M, (W : ℝ) / 4 := by
              rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j : Fin M, ((Dblk j).card : ℝ) :=
              sum_le_sum fun j _ => by
                have hblk := glueFS_slice_disagree_block (vs := fun _ => p.2) (j := j)
                  (by omega) hMW htStar hvp hα0 hα1 h hh
                have hWcast : (W : ℝ) = (2 ^ L : ℝ) := by dsimp only [W]; push_cast; rfl
                rw [hWcast]; exact hblk
        _ = ((Finset.univ.biUnion Dblk).card : ℝ) := by
              rw [card_biUnion hdisj]; push_cast; rfl
        _ ≤ _ := by exact_mod_cast card_le_card hsub
  obtain ⟨A, hAq, hYao⟩ := yao_distinguish_exists hT I0 hI0_ne F0
    (fun _ _ => hasAtMostDerivs_stretchFunc (by omega) (by omega) _)
    (fun v hv => isConvex_stretchFunc (by omega) (by omega)
      (isConvex_glueFS (by omega) (fun _ => hv)))
    I1 hI1_ne F1
    (fun _ _ => hasAtMostDerivs_stretchFunc (by omega) (by omega) _)
    hF1_far
  let B : DetAlgo (2 ^ L + 1) := simTileFS L M s (simStretch s n (by omega) (by omega) A)
  have hBq : B.IsQueryBounded (2 * q) :=
    isQueryBounded_simTileFS (isQueryBounded_simStretch (by omega) (by omega) hAq)
  have hBeval : ∀ v : Fin L → ℤ,
      detEval B (fsFunc L v) =
        detEval A (stretchFunc s n (by omega) (by omega) (glueFS L M s (fun _ => v))) := by
    intro v
    dsimp only [B]
    rw [detEval_simTileFS, detEval_simStretch]
  have hbound := fs_det_distinguish_bound (by omega : 5 ≤ L) B hBq
  dsimp only at hbound
  have hL0 : (∑ v ∈ I0, if detEval A (F0 v) then (1 : ℝ) else 0) / (I0.card : ℝ) =
      (((fsBox0 L).filter (fun v => detEval B (fsFunc L v) = true)).card : ℝ) /
        ((fsBox0 L).card : ℝ) := by
    congr 1
    have : ∀ v ∈ fsBox0 L, (if detEval A (F0 v) then (1 : ℝ) else 0) =
        (if detEval B (fsFunc L v) = true then (1 : ℝ) else 0) := by
      intro v _; simp only [F0, ← hBeval]
    rw [sum_congr rfl this, Finset.sum_boole]
  have hL1 : (∑ p ∈ I1, if detEval A (F1 p) then (1 : ℝ) else 0) / (I1.card : ℝ) =
      (∑ tStar ∈ Tstar,
        (((fsBox1 L tStar).filter (fun v => detEval B (fsFunc L v) = true)).card : ℝ) /
          ((fsBox0 L).card : ℝ)) / (Tstar.card : ℝ) := by
    dsimp only [I1]
    rw [hI1_card, Finset.sum_sigma, mul_comm Tstar.card, Nat.cast_mul, ← div_div]
    congr 1
    rw [Finset.sum_div]
    refine sum_congr rfl fun tStar _ => ?_
    congr 1
    have : ∀ v ∈ fsBox1 L tStar, (if detEval A (F1 ⟨tStar, v⟩) then (1 : ℝ) else 0) =
        (if detEval B (fsFunc L v) = true then (1 : ℝ) else 0) := by
      intro v _; simp only [F1, ← hBeval]
    rw [sum_congr rfl this, Finset.sum_boole]
  rw [hL0, hL1] at hYao
  have hadv : (1 / 3 : ℝ) ≤ ((2 * q : ℕ) : ℝ) / ((L - 4 : ℕ) : ℝ) + 1 / (32 * (L : ℝ)) :=
    le_trans hYao hbound
  have hL_r : (13 : ℝ) ≤ (L : ℝ) := by exact_mod_cast h13
  have hLm4_pos : (0 : ℝ) < ((L - 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < L - 4)
  have h1_32L : 1 / (32 * (L : ℝ)) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hq_ge : ((L - 4 : ℕ) : ℝ) / 8 ≤ (q : ℝ) := by
    have h1 : (1 / 4 : ℝ) ≤ ((2 * q : ℕ) : ℝ) / ((L - 4 : ℕ) : ℝ) := by linarith
    rw [le_div_iff₀ hLm4_pos] at h1
    push_cast at h1; linarith
  -- Compare `1 + Real.log (ε * s)` against `L - 4`.
  have hlog_le : 1 + Real.log (ε * (s : ℝ)) ≤ (L : ℝ) + 2 := by
    have hes_le : ε * (s : ℝ) ≤ 2 * (W : ℝ) := by
      have hs_r : (65536 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have hdiv : ((s - 1 : ℕ) : ℝ) - 3 ≤ 4 * (((s - 1) / 4 : ℕ) : ℝ) := by
        have hdm := Nat.div_add_mod (s - 1) 4
        have hmod := Nat.mod_lt (s - 1) (by decide : 0 < 4)
        have h1 : s - 1 ≤ 4 * ((s - 1) / 4) + 3 := by omega
        have h1r : ((s - 1 : ℕ) : ℝ) ≤ ((4 * ((s - 1) / 4) + 3 : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at h1r; linarith
      have hs1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hW_gt_r : (((s - 1) / 4 : ℕ) : ℝ) < 2 * (W : ℝ) := by exact_mod_cast hW_gt
      nlinarith
    have hlog1 : Real.log (ε * (s : ℝ)) ≤ Real.log ((2 : ℝ) ^ (L + 1)) := by
      refine Real.log_le_log (by positivity) ?_
      have hpow : ((2 : ℝ) ^ (L + 1)) = 2 * (W : ℝ) := by dsimp only [W]; push_cast; ring
      linarith
    rw [Real.log_pow] at hlog1
    have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have hmul : ((L + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((L + 1 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg _)
    push_cast at hmul hlog1
    linarith
  have hLm4_eq : ((L - 4 : ℕ) : ℝ) = (L : ℝ) - 4 := by rw [Nat.cast_sub (by omega)]; simp
  have hε_pos : 0 < ε := by linarith
  rw [div_le_iff₀ hε_pos]
  nlinarith

/-! ### Regime 2: Medium `ε` (`ε < 1 / 32`, `ε * s ≥ 1024`) via `M` Independent Blocks -/

/-- One-sided Markov-truncated restriction of `A : DetAlgo s` to block `jStar : Fin M`: queries
outside block `jStar` are answered from `vs` at zero cost, while queries inside block `jStar` are
forwarded to `Fin (2^L + 1)` up to `budget` times; a `(budget + 1)`-th query inside block `jStar`
aborts with `false`. -/
private noncomputable def restrictBlockAlgo {L M s : ℕ} (jStar : Fin M)
    (vs : Fin M → (Fin L → ℤ)) : DetAlgo s → ℕ → DetAlgo (2 ^ L + 1)
  | .pure b, _ => pure b
  | .liftBind x cont, budget =>
    if hx : jStar.val * 2 ^ L ≤ x.val ∧ x.val < (jStar.val + 1) * 2 ^ L then
      match budget with
      | 0 => pure false
      | t + 1 =>
        (Cslib.OracleComp.query (spec := funcSpec (2 ^ L + 1))
          ⟨x.val - jStar.val * 2 ^ L, by
            have : (jStar.val + 1) * 2 ^ L = jStar.val * 2 ^ L + 2 ^ L := by ring
            omega⟩) >>= fun y =>
          restrictBlockAlgo jStar vs
            (cont (blockBase (2 ^ L) M x.val + y / (2 * (fsMaxSlope L : ℝ)))) t
    else
      restrictBlockAlgo jStar vs (cont (glueFS L M s vs x)) budget

private theorem isQueryBounded_restrictBlockAlgo {L M s : ℕ}
    (jStar : Fin M) (vs : Fin M → (Fin L → ℤ)) (A : DetAlgo s) (budget : ℕ) :
    (restrictBlockAlgo jStar vs A budget).IsQueryBounded budget := by
  induction A using PFunctor.FreeM.rec generalizing budget with
  | pure b =>
    unfold restrictBlockAlgo
    exact .pure b budget
  | liftBind x cont ih =>
    unfold restrictBlockAlgo
    split_ifs with hx
    · cases budget with
      | zero => exact .pure false 0
      | succ t =>
        exact ((Cslib.OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind fun y =>
          ih _ t).mono (by omega)
    · exact ih _ budget

/-- Auxiliary evaluation identity for `glueFS` with one updated block `jStar ↦ v`. -/
private theorem glueFS_update_apply {L M s : ℕ}
    (vs : Fin M → (Fin L → ℤ)) (jStar : Fin M) (v : Fin L → ℤ) (x : Fin s) :
    glueFS L M s (Function.update vs jStar v) x =
      if hx : jStar.val * 2 ^ L ≤ x.val ∧ x.val < (jStar.val + 1) * 2 ^ L then
        blockBase (2 ^ L) M x.val +
          fsFunc L v ⟨x.val - jStar.val * 2 ^ L, by
            have : (jStar.val + 1) * 2 ^ L = jStar.val * 2 ^ L + 2 ^ L := by ring
            omega⟩ / (2 * (fsMaxSlope L : ℝ))
      else glueFS L M s vs x := by
  have hW_pos : 0 < 2 ^ L := by positivity
  by_cases hx : jStar.val * 2 ^ L ≤ x.val ∧ x.val < (jStar.val + 1) * 2 ^ L
  · rw [dite_eq_left hx]
    have hx_lt : x.val < M * 2 ^ L := by
      have : (jStar.val + 1) * 2 ^ L ≤ M * 2 ^ L := Nat.mul_le_mul_right (2 ^ L) jStar.isLt
      omega
    have hdiv : x.val / 2 ^ L = jStar.val := by
      have hcomm : jStar.val * 2 ^ L = 2 ^ L * jStar.val := Nat.mul_comm _ _
      have h1 : x.val = 2 ^ L * jStar.val + (x.val - jStar.val * 2 ^ L) := by omega
      have h2 : x.val - jStar.val * 2 ^ L < 2 ^ L := by
        have : (jStar.val + 1) * 2 ^ L = jStar.val * 2 ^ L + 2 ^ L := by ring
        omega
      conv_lhs => rw [h1]
      rw [Nat.mul_add_div hW_pos, Nat.div_eq_of_lt h2, add_zero]
    have hmod : x.val % 2 ^ L = x.val - jStar.val * 2 ^ L := by
      have h1 : x.val = jStar.val * 2 ^ L + (x.val - jStar.val * 2 ^ L) := by omega
      have h2 : x.val - jStar.val * 2 ^ L < 2 ^ L := by
        have : (jStar.val + 1) * 2 ^ L = jStar.val * 2 ^ L + 2 ^ L := by ring
        omega
      conv_lhs => rw [h1]
      exact Nat.mul_add_mod_of_lt h2
    rw [glueFS_of_lt (Function.update vs jStar v) hx_lt]
    have hfinJ : (⟨x.val / 2 ^ L, (Nat.div_lt_iff_lt_mul hW_pos).mpr hx_lt⟩ : Fin M) = jStar :=
      Fin.ext hdiv
    rw [hfinJ, Function.update_self]
    have hfinR : (⟨x.val % 2 ^ L, by
        have := Nat.mod_lt x.val hW_pos; omega⟩ : Fin (2 ^ L + 1)) =
        ⟨x.val - jStar.val * 2 ^ L, by
          have : (jStar.val + 1) * 2 ^ L = jStar.val * 2 ^ L + 2 ^ L := by ring
          omega⟩ := Fin.ext hmod
    rw [hfinR]
  · rw [dite_eq_right hx]
    by_cases hx_lt : x.val < M * 2 ^ L
    · rw [glueFS_of_lt (Function.update vs jStar v) hx_lt, glueFS_of_lt vs hx_lt]
      have hne : (⟨x.val / 2 ^ L, (Nat.div_lt_iff_lt_mul hW_pos).mpr hx_lt⟩ : Fin M) ≠ jStar := by
        intro heq
        have hdiv : x.val / 2 ^ L = jStar.val := congrArg Fin.val heq
        have hdm := Nat.div_add_mod x.val (2 ^ L)
        have hmod := Nat.mod_lt x.val hW_pos
        rw [hdiv] at hdm
        apply hx
        have hcomm : 2 ^ L * jStar.val = jStar.val * 2 ^ L := Nat.mul_comm _ _
        have : (jStar.val + 1) * 2 ^ L = jStar.val * 2 ^ L + 2 ^ L := by ring
        omega
      rw [Function.update_of_ne hne]
    · rw [glueFS_of_ge (Function.update vs jStar v) (by omega),
        glueFS_of_ge vs (by omega)]

/-- Truncation only ever flips `true` to `false`: if `restrictBlockAlgo` accepts `fsFunc L v`,
then `A` accepts `glueFS ... (Function.update vs jStar v)`. -/
private theorem detEval_restrictBlockAlgo_le {L M s : ℕ}
    (jStar : Fin M) (vs : Fin M → (Fin L → ℤ)) (v : Fin L → ℤ) (A : DetAlgo s) (budget : ℕ)
    (hacc : detEval (restrictBlockAlgo jStar vs A budget) (fsFunc L v) = true) :
    detEval A (glueFS L M s (Function.update vs jStar v)) = true := by
  induction A using PFunctor.FreeM.rec generalizing budget with
  | pure b =>
    unfold restrictBlockAlgo at hacc
    rw [detEval_pure] at hacc
    change detEval (pure b) _ = true
    rw [detEval_pure]; exact hacc
  | liftBind x cont ih =>
    have hdetA : detEval (PFunctor.FreeM.liftBind x cont)
          (glueFS L M s (Function.update vs jStar v)) =
        detEval (cont (glueFS L M s (Function.update vs jStar v) x))
          (glueFS L M s (Function.update vs jStar v)) :=
      detEval_query_bind x cont _
    rw [hdetA]
    unfold restrictBlockAlgo at hacc
    split_ifs at hacc with hx
    · cases budget with
      | zero => rw [detEval_pure] at hacc; exact absurd hacc (by decide)
      | succ t =>
        rw [detEval_query_bind] at hacc
        have hval := glueFS_update_apply vs jStar v x
        rw [dite_eq_left hx] at hval
        rw [hval]
        exact ih _ t hacc
    · have hval := glueFS_update_apply vs jStar v x
      rw [dite_eq_right hx] at hval
      rw [hval]
      exact ih _ budget hacc

/-- Predicate testing whether `x : Fin s` lies in block `j` (`[j * W, (j + 1) * W)`). -/
private def inBlock {s : ℕ} (W j : ℕ) (x : Fin s) : Bool :=
  decide (j * W ≤ x.val ∧ x.val < (j + 1) * W)

/-- When `A` makes at most `budget` queries inside block `jStar` on `glueFS ... vs`,
`restrictBlockAlgo` returns the exact same output as `A`. -/
private theorem detEval_restrictBlockAlgo_eq {L M s : ℕ}
    (jStar : Fin M) (vs : Fin M → (Fin L → ℤ)) (A : DetAlgo s) (budget : ℕ)
    (hcnt : (runQueries A (glueFS L M s vs)).countP (inBlock (2 ^ L) jStar.val) ≤ budget) :
    detEval (restrictBlockAlgo jStar vs A budget) (fsFunc L (vs jStar)) =
      detEval A (glueFS L M s vs) := by
  induction A using PFunctor.FreeM.rec generalizing budget with
  | pure b =>
    unfold restrictBlockAlgo
    change detEval (pure b) _ = detEval (pure b) _
    rw [detEval_pure, detEval_pure]
  | liftBind x cont ih =>
    have hdetA : detEval (PFunctor.FreeM.liftBind x cont) (glueFS L M s vs) =
        detEval (cont (glueFS L M s vs x)) (glueFS L M s vs) :=
      detEval_query_bind x cont _
    have hrunA : runQueries (PFunctor.FreeM.liftBind x cont) (glueFS L M s vs) =
        runQueries (cont (glueFS L M s vs x)) (glueFS L M s vs) ++ [x] :=
      runQueries_query_bind x cont _
    rw [hrunA, List.countP_append, List.countP_singleton] at hcnt
    rw [hdetA]
    unfold restrictBlockAlgo
    have hval := glueFS_update_apply vs jStar (vs jStar) x
    rw [Function.update_eq_self] at hval
    split_ifs with hx
    · have hin : inBlock (2 ^ L) jStar.val x = true := by
        unfold inBlock; exact decide_eq_true hx
      rw [hin] at hcnt
      simp only [↓reduceIte] at hcnt
      cases budget with
      | zero => omega
      | succ t =>
        rw [detEval_query_bind]
        rw [dite_eq_left hx] at hval
        rw [← hval]
        exact ih _ t (by omega)
    · exact ih _ budget (by omega)

/-- Disjoint blocks partition the query trace: `∑ j : Fin M, countP (inBlock W j) xs ≤ xs.length`.
-/
private theorem sum_countP_inBlock_le_length {s : ℕ} (W M : ℕ) (xs : List (Fin s)) :
    ∑ j : Fin M, xs.countP (inBlock W j.val) ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons, List.length_cons, sum_add_distrib]
    have hx_le : ∑ j : Fin M, (if inBlock W j.val x then 1 else 0) ≤ 1 := by
      by_cases hex : ∃ j0 : Fin M, inBlock W j0.val x = true
      · obtain ⟨j0, hj0⟩ := hex
        rw [← Finset.add_sum_erase _ _ (mem_univ j0)]
        have hzero : ∑ j ∈ Finset.univ.erase j0, (if inBlock W j.val x then 1 else 0) = 0 := by
          refine sum_eq_zero fun j hj => ?_
          have hne : j ≠ j0 := (mem_erase.mp hj).1
          have hnot : inBlock W j.val x = false := by
            unfold inBlock at hj0 ⊢
            have h0 := of_decide_eq_true hj0
            refine decide_eq_false fun h1 => hne (Fin.ext ?_)
            have hne_val : j.val ≠ j0.val → False := by
              intro hnv
              rcases lt_or_gt_of_ne hnv with hlt | hgt
              · have : (j.val + 1) * W ≤ j0.val * W := Nat.mul_le_mul_right W hlt
                omega
              · have : (j0.val + 1) * W ≤ j.val * W := Nat.mul_le_mul_right W hgt
                omega
            by_contra hnv; exact hne_val hnv
          simp [hnot]
        rw [hzero, add_zero, hj0]; simp
      · push Not at hex
        have hzero : ∑ j : Fin M, (if inBlock W j.val x then 1 else 0) = 0 :=
          sum_eq_zero fun j _ => by
            have : inBlock W j.val x = false := Bool.eq_false_iff.mpr (hex j)
            simp [this]
        omega
    omega

/-- Double-sum reindexing identity on `PiBox0 × fsBox0 L` via the coordinate-swap involution. -/
private theorem sum_piBox0_update {L M : ℕ} (jStar : Fin M)
    (G : (Fin M → (Fin L → ℤ)) → ℝ) :
    let Pi0 := Fintype.piFinset (fun _ : Fin M => fsBox0 L)
    ∑ vs0 ∈ Pi0, ∑ v ∈ fsBox0 L, G (Function.update vs0 jStar v) =
      ((fsBox0 L).card : ℝ) * ∑ vs0 ∈ Pi0, G vs0 := by
  classical
  intro Pi0
  have hswap : ∑ p ∈ Pi0 ×ˢ fsBox0 L, G (Function.update p.1 jStar p.2) =
      ∑ p ∈ Pi0 ×ˢ fsBox0 L, G p.1 := by
    refine Finset.sum_nbij'
      (fun p => (Function.update p.1 jStar p.2, p.1 jStar))
      (fun p => (Function.update p.1 jStar p.2, p.1 jStar)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hp
      refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, Fintype.mem_piFinset.mp hp1 _⟩
      dsimp only
      by_cases hj : j = jStar
      · subst hj; rwa [Function.update_self]
      · rw [Function.update_of_ne hj]; exact Fintype.mem_piFinset.mp hp1 j
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hp
      refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, Fintype.mem_piFinset.mp hp1 _⟩
      dsimp only
      by_cases hj : j = jStar
      · subst hj; rwa [Function.update_self]
      · rw [Function.update_of_ne hj]; exact Fintype.mem_piFinset.mp hp1 j
    · intro p _
      ext j
      · by_cases hj : j = jStar
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      · simp
    · intro p _
      ext j
      · by_cases hj : j = jStar
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      · simp
    · intro _ _; rfl
  rw [← Finset.sum_product', hswap, Finset.sum_product]
  simp_rw [sum_const, nsmul_eq_mul, ← mul_sum]

/-- Double-sum reindexing identity between `PiBox0 × fsBox1 L tStar` and
`PiBox1 jStar tStar × fsBox0 L`. -/
private theorem sum_piBox1_update {L M : ℕ} (jStar : Fin M) (tStar : Fin L)
    (G : (Fin M → (Fin L → ℤ)) → ℝ) :
    let Pi0 := Fintype.piFinset (fun _ : Fin M => fsBox0 L)
    let Pi1 := Fintype.piFinset (fun j : Fin M => if j = jStar then fsBox1 L tStar else fsBox0 L)
    ∑ vs0 ∈ Pi0, ∑ v ∈ fsBox1 L tStar, G (Function.update vs0 jStar v) =
      ((fsBox0 L).card : ℝ) * ∑ vs1 ∈ Pi1, G vs1 := by
  classical
  intro Pi0 Pi1
  have hbij : ∑ p ∈ Pi0 ×ˢ fsBox1 L tStar, G (Function.update p.1 jStar p.2) =
      ∑ p ∈ Pi1 ×ˢ fsBox0 L, G p.1 := by
    refine Finset.sum_nbij'
      (fun p => (Function.update p.1 jStar p.2, p.1 jStar))
      (fun p => (Function.update p.1 jStar p.2, p.1 jStar)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hp
      refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, Fintype.mem_piFinset.mp hp1 _⟩
      dsimp only
      by_cases hj : j = jStar
      · subst hj; simp only [↓reduceIte, Function.update_self]; exact hp2
      · simp only [hj, ↓reduceIte, Function.update_of_ne hj]; exact Fintype.mem_piFinset.mp hp1 j
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hp
      refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
      · dsimp only
        by_cases hj : j = jStar
        · subst hj; rwa [Function.update_self]
        · rw [Function.update_of_ne hj]
          have h := Fintype.mem_piFinset.mp hp1 j
          simpa only [hj, ↓reduceIte] using h
      · have h := Fintype.mem_piFinset.mp hp1 jStar
        simpa only [↓reduceIte] using h
    · intro p _
      ext j
      · by_cases hj : j = jStar
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      · simp
    · intro p _
      ext j
      · by_cases hj : j = jStar
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      · simp
    · intro _ _; rfl
  rw [← Finset.sum_product', hbij, Finset.sum_product]
  simp_rw [sum_const, nsmul_eq_mul, ← mul_sum]

private theorem div_sub_div_div_eq {A B M P N T : ℝ}
    (hM : M ≠ 0) (hP : P ≠ 0) (hN : N ≠ 0) (hT : T ≠ 0) :
    (A / N - B / N / T) / (M * P) = A / (M * N * P) - B / (M * T * N * P) := by
  field_simp [hM, hP, hN, hT]

private theorem mul_sub_div_eq {A B M N P : ℝ} (hM : M ≠ 0) (hN : N ≠ 0) (hP : P ≠ 0) :
    (M * N * A - B) / (M * N * P) = A / P - B / (M * N * P) := by
  field_simp [hM, hN, hP]

private theorem mul_div_cancel_middle {A M T N P : ℝ}
    (hM : M ≠ 0) (hT : T ≠ 0) (hN : N ≠ 0) (hP : P ≠ 0) :
    (N * A) / (M * T * N * P) = A / (M * T * P) := by
  field_simp [hM, hT, hN, hP]

private theorem regime2_markov_loss {L M s q Ttr : ℕ} (hL : 5 ≤ L) (hM : 1 ≤ M) (hTtr : 1 ≤ Ttr)
    {A : DetAlgo s} (hAq : A.IsQueryBounded (2 * q)) :
    let Pi0 := Fintype.piFinset (fun _ : Fin M => fsBox0 L)
    let accA : (Fin M → (Fin L → ℤ)) → ℝ := fun vs =>
      if detEval A (glueFS L M s vs) = true then 1 else 0
    let accTr : Fin M → (Fin M → (Fin L → ℤ)) → (Fin L → ℤ) → ℝ := fun jStar vs0 v =>
      if detEval (restrictBlockAlgo jStar vs0 A Ttr) (fsFunc L v) = true then 1 else 0
    (∑ vs0 ∈ Pi0, accA vs0) / (Pi0.card : ℝ) -
      (∑ jStar : Fin M, ∑ vs0 ∈ Pi0, ∑ v ∈ fsBox0 L, accTr jStar vs0 v) /
        ((M : ℝ) * ((fsBox0 L).card : ℝ) * (Pi0.card : ℝ)) ≤
      ((2 * q : ℕ) : ℝ) / ((M : ℝ) * (Ttr : ℝ)) := by
  classical
  intro Pi0 accA accTr
  have hN_r : (0 : ℝ) < ((fsBox0 L).card : ℝ) := by exact_mod_cast fsBox0_card_pos (by omega)
  have hPi0_pos : 0 < Pi0.card := by
    dsimp only [Pi0]
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    exact Nat.pow_pos (fsBox0_card_pos (by omega))
  have hPi0_r : (0 : ℝ) < (Pi0.card : ℝ) := by exact_mod_cast hPi0_pos
  have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hreidx : ∀ jStar : Fin M,
      ∑ vs0 ∈ Pi0, ∑ v ∈ fsBox0 L, accA (Function.update vs0 jStar v) =
        ((fsBox0 L).card : ℝ) * ∑ vs0 ∈ Pi0, accA vs0 :=
    fun jStar => sum_piBox0_update jStar accA
  have hdiff_per : ∀ (jStar : Fin M) (vs0 : Fin M → (Fin L → ℤ)) (v : Fin L → ℤ),
      accA (Function.update vs0 jStar v) - accTr jStar vs0 v ≤
        ((runQueries A (glueFS L M s (Function.update vs0 jStar v))).countP
          (inBlock (2 ^ L) jStar.val) : ℝ) / (Ttr : ℝ) := by
    intro jStar vs0 v
    by_cases hcnt : (runQueries A (glueFS L M s (Function.update vs0 jStar v))).countP
        (inBlock (2 ^ L) jStar.val) ≤ Ttr
    · have heq := detEval_restrictBlockAlgo_eq jStar (Function.update vs0 jStar v) A Ttr hcnt
      have htr_same : restrictBlockAlgo jStar (Function.update vs0 jStar v) A Ttr =
          restrictBlockAlgo jStar vs0 A Ttr := by
        have aux : ∀ (B : DetAlgo s) (b : ℕ),
            restrictBlockAlgo jStar (Function.update vs0 jStar v) B b =
              restrictBlockAlgo jStar vs0 B b := by
          intro B
          induction B using PFunctor.FreeM.rec with
          | pure res => intro b; rfl
          | liftBind x cont ih =>
            intro b
            unfold restrictBlockAlgo
            split_ifs with hx
            · cases b with
              | zero => rfl
              | succ t => dsimp only; congr 1; funext y; exact ih _ t
            · have hval := glueFS_update_apply vs0 jStar v x
              rw [dite_eq_right hx] at hval
              rw [hval]; exact ih _ b
        exact aux A Ttr
      rw [Function.update_self, htr_same] at heq
      have hzero : accA (Function.update vs0 jStar v) - accTr jStar vs0 v = 0 := by
        dsimp only [accA, accTr]; rw [heq, sub_self]
      rw [hzero]; positivity
    · have hgt : Ttr < (runQueries A (glueFS L M s (Function.update vs0 jStar v))).countP
          (inBlock (2 ^ L) jStar.val) := by omega
      have hge1 : (1 : ℝ) ≤
          ((runQueries A (glueFS L M s (Function.update vs0 jStar v))).countP
            (inBlock (2 ^ L) jStar.val) : ℝ) / (Ttr : ℝ) := by
        rw [one_le_div (by exact_mod_cast (by omega : 0 < Ttr))]
        exact_mod_cast le_of_lt hgt
      have ha_le : accA (Function.update vs0 jStar v) ≤ 1 := by
        dsimp only [accA]; split_ifs <;> norm_num
      have htr_ge : 0 ≤ accTr jStar vs0 v := by
        dsimp only [accTr]; split_ifs <;> norm_num
      linarith
  have hsum_diff :
      ∑ jStar : Fin M, ∑ vs0 ∈ Pi0, ∑ v ∈ fsBox0 L,
          (accA (Function.update vs0 jStar v) - accTr jStar vs0 v) ≤
        ((fsBox0 L).card : ℝ) * (Pi0.card : ℝ) * (((2 * q : ℕ) : ℝ) / (Ttr : ℝ)) := by
    calc ∑ jStar : Fin M, ∑ vs0 ∈ Pi0, ∑ v ∈ fsBox0 L,
            (accA (Function.update vs0 jStar v) - accTr jStar vs0 v)
        ≤ ∑ jStar : Fin M, ∑ vs0 ∈ Pi0, ∑ v ∈ fsBox0 L,
            ((runQueries A (glueFS L M s (Function.update vs0 jStar v))).countP
              (inBlock (2 ^ L) jStar.val) : ℝ) / (Ttr : ℝ) :=
          sum_le_sum fun j _ => sum_le_sum fun vs0 _ => sum_le_sum fun v _ => hdiff_per j vs0 v
      _ = ∑ jStar : Fin M, ((fsBox0 L).card : ℝ) *
            ∑ vs ∈ Pi0, ((runQueries A (glueFS L M s vs)).countP
              (inBlock (2 ^ L) jStar.val) : ℝ) / (Ttr : ℝ) :=
          sum_congr rfl fun j _ => sum_piBox0_update j
            (fun vs => ((runQueries A (glueFS L M s vs)).countP (inBlock (2 ^ L) j.val) : ℝ) /
              (Ttr : ℝ))
      _ = ((fsBox0 L).card : ℝ) * ∑ vs ∈ Pi0,
            (∑ jStar : Fin M,
              ((runQueries A (glueFS L M s vs)).countP (inBlock (2 ^ L) jStar.val) : ℝ)) /
              (Ttr : ℝ) := by
          rw [← mul_sum, sum_comm]
          congr 1; refine sum_congr rfl fun vs _ => by rw [Finset.sum_div]
      _ ≤ ((fsBox0 L).card : ℝ) * ∑ _vs ∈ Pi0, (((2 * q : ℕ) : ℝ) / (Ttr : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun vs _ => ?_) hN_r.le
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have h1 := sum_countP_inBlock_le_length (2 ^ L) M (runQueries A (glueFS L M s vs))
          have h2 := runQueries_length_le hAq (glueFS L M s vs)
          have h3 : ∑ j : Fin M, (runQueries A (glueFS L M s vs)).countP
              (inBlock (2 ^ L) j.val) ≤ 2 * q := le_trans h1 h2
          exact_mod_cast h3
      _ = ((fsBox0 L).card : ℝ) * (Pi0.card : ℝ) * (((2 * q : ℕ) : ℝ) / (Ttr : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]; ring
  have hsplit : ∑ jStar : Fin M, ∑ vs0 ∈ Pi0, ∑ v ∈ fsBox0 L,
        (accA (Function.update vs0 jStar v) - accTr jStar vs0 v) =
      (M : ℝ) * ((fsBox0 L).card : ℝ) * (∑ vs0 ∈ Pi0, accA vs0) -
        ∑ jStar : Fin M, ∑ vs0 ∈ Pi0, ∑ v ∈ fsBox0 L, accTr jStar vs0 v := by
    simp_rw [sum_sub_distrib, hreidx, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hsplit] at hsum_diff
  have hdiv := div_le_div_of_nonneg_right hsum_diff (mul_pos (mul_pos hM_r hN_r) hPi0_r).le
  have hL : ((M : ℝ) * ((fsBox0 L).card : ℝ) * (∑ vs0 ∈ Pi0, accA vs0) -
        ∑ jStar : Fin M, ∑ vs0 ∈ Pi0, ∑ v ∈ fsBox0 L, accTr jStar vs0 v) /
        ((M : ℝ) * ((fsBox0 L).card : ℝ) * (Pi0.card : ℝ)) =
      (∑ vs0 ∈ Pi0, accA vs0) / (Pi0.card : ℝ) -
        (∑ jStar : Fin M, ∑ vs0 ∈ Pi0, ∑ v ∈ fsBox0 L, accTr jStar vs0 v) /
          ((M : ℝ) * ((fsBox0 L).card : ℝ) * (Pi0.card : ℝ)) :=
    mul_sub_div_eq hM_r.ne' hN_r.ne' hPi0_r.ne'
  have hR : (((fsBox0 L).card : ℝ) * (Pi0.card : ℝ) * (((2 * q : ℕ) : ℝ) / (Ttr : ℝ))) /
        ((M : ℝ) * ((fsBox0 L).card : ℝ) * (Pi0.card : ℝ)) =
      ((2 * q : ℕ) : ℝ) / ((M : ℝ) * (Ttr : ℝ)) := by
    have hTtr_ne : (Ttr : ℝ) ≠ 0 := by exact_mod_cast (by omega : Ttr ≠ 0)
    field_simp [hM_r.ne', hN_r.ne', hPi0_r.ne', hTtr_ne]
  linarith

private theorem regime2_single_avg {L M s Ttr : ℕ} (hL : 5 ≤ L) (hM : 1 ≤ M) (A : DetAlgo s) :
    let Tstar : Finset (Fin L) := Finset.univ.filter (fun t => 4 ≤ t.val)
    let Pi0 := Fintype.piFinset (fun _ : Fin M => fsBox0 L)
    let accTr : Fin M → (Fin M → (Fin L → ℤ)) → (Fin L → ℤ) → ℝ := fun jStar vs0 v =>
      if detEval (restrictBlockAlgo jStar vs0 A Ttr) (fsFunc L v) = true then 1 else 0
    (∑ jStar : Fin M, ∑ vs0 ∈ Pi0, ∑ v ∈ fsBox0 L, accTr jStar vs0 v) /
        ((M : ℝ) * ((fsBox0 L).card : ℝ) * (Pi0.card : ℝ)) -
      (∑ jStar : Fin M, ∑ tStar ∈ Tstar, ∑ vs0 ∈ Pi0, ∑ v ∈ fsBox1 L tStar, accTr jStar vs0 v) /
        ((M : ℝ) * (Tstar.card : ℝ) * ((fsBox0 L).card : ℝ) * (Pi0.card : ℝ)) ≤
      (Ttr : ℝ) / ((L - 4 : ℕ) : ℝ) + 1 / (32 * (L : ℝ)) := by
  classical
  intro Tstar Pi0 accTr
  have hTcard : Tstar.card = L - 4 := by
    have h1 : Tstar = Finset.univ.filter (fun t : Fin L => 4 ≤ t.val ∧ t.val < L) := by
      ext t; simp [Tstar]
    rw [h1, card_filter_Ico_fin le_rfl]
  have hN_r : (0 : ℝ) < ((fsBox0 L).card : ℝ) := by exact_mod_cast fsBox0_card_pos (by omega)
  have hPi0_pos : 0 < Pi0.card := by
    dsimp only [Pi0]
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    exact Nat.pow_pos (fsBox0_card_pos (by omega))
  have hPi0_r : (0 : ℝ) < (Pi0.card : ℝ) := by exact_mod_cast hPi0_pos
  have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hTstar_r : (0 : ℝ) < (Tstar.card : ℝ) := by
    rw [hTcard]; exact_mod_cast (by omega : 0 < L - 4)
  have hper : ∀ (jStar : Fin M) (vs0 : Fin M → (Fin L → ℤ)),
      (∑ v ∈ fsBox0 L, accTr jStar vs0 v) / ((fsBox0 L).card : ℝ) -
        (∑ tStar ∈ Tstar, (∑ v ∈ fsBox1 L tStar, accTr jStar vs0 v) / ((fsBox0 L).card : ℝ)) /
          (Tstar.card : ℝ) ≤
        (Ttr : ℝ) / ((L - 4 : ℕ) : ℝ) + 1 / (32 * (L : ℝ)) := by
    intro jStar vs0
    have hb := fs_det_distinguish_bound hL
      (restrictBlockAlgo jStar vs0 A Ttr)
      (isQueryBounded_restrictBlockAlgo jStar vs0 A Ttr)
    dsimp only at hb
    have heq0 : ∑ v ∈ fsBox0 L, accTr jStar vs0 v =
        (((fsBox0 L).filter (fun v =>
          detEval (restrictBlockAlgo jStar vs0 A Ttr) (fsFunc L v) = true)).card : ℝ) := by
      dsimp only [accTr]; rw [Finset.sum_boole]
    have heq1 : ∀ tStar, ∑ v ∈ fsBox1 L tStar, accTr jStar vs0 v =
        (((fsBox1 L tStar).filter (fun v =>
          detEval (restrictBlockAlgo jStar vs0 A Ttr) (fsFunc L v) = true)).card : ℝ) := by
      intro tStar; dsimp only [accTr]; rw [Finset.sum_boole]
    simp_rw [heq0, heq1]
    exact hb
  have hsum := sum_le_sum (s := (Finset.univ : Finset (Fin M))) fun jStar _ =>
    sum_le_sum (s := Pi0) fun vs0 _ => hper jStar vs0
  have hR : ∑ _jStar : Fin M, ∑ _vs0 ∈ Pi0,
        ((Ttr : ℝ) / ((L - 4 : ℕ) : ℝ) + 1 / (32 * (L : ℝ))) =
      (M : ℝ) * (Pi0.card : ℝ) * ((Ttr : ℝ) / ((L - 4 : ℕ) : ℝ) + 1 / (32 * (L : ℝ))) := by
    simp_rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hR] at hsum
  have hL_eq : (∑ jStar : Fin M, ∑ vs0 ∈ Pi0,
        ((∑ v ∈ fsBox0 L, accTr jStar vs0 v) / ((fsBox0 L).card : ℝ) -
          (∑ tStar ∈ Tstar, (∑ v ∈ fsBox1 L tStar, accTr jStar vs0 v) / ((fsBox0 L).card : ℝ)) /
            (Tstar.card : ℝ))) / ((M : ℝ) * (Pi0.card : ℝ)) =
      (∑ jStar : Fin M, ∑ vs0 ∈ Pi0, ∑ v ∈ fsBox0 L, accTr jStar vs0 v) /
          ((M : ℝ) * ((fsBox0 L).card : ℝ) * (Pi0.card : ℝ)) -
        (∑ jStar : Fin M, ∑ tStar ∈ Tstar, ∑ vs0 ∈ Pi0, ∑ v ∈ fsBox1 L tStar,
            accTr jStar vs0 v) /
          ((M : ℝ) * (Tstar.card : ℝ) * ((fsBox0 L).card : ℝ) * (Pi0.card : ℝ)) := by
    have hterm0 : ∑ jStar : Fin M, ∑ vs0 ∈ Pi0,
          (∑ v ∈ fsBox0 L, accTr jStar vs0 v) / ((fsBox0 L).card : ℝ) =
        (∑ jStar : Fin M, ∑ vs0 ∈ Pi0, ∑ v ∈ fsBox0 L, accTr jStar vs0 v) /
          ((fsBox0 L).card : ℝ) := by
      simp_rw [← Finset.sum_div]
    have hterm1 : ∑ jStar : Fin M, ∑ vs0 ∈ Pi0,
          (∑ tStar ∈ Tstar, (∑ v ∈ fsBox1 L tStar, accTr jStar vs0 v) / ((fsBox0 L).card : ℝ)) /
            (Tstar.card : ℝ) =
        (∑ jStar : Fin M, ∑ tStar ∈ Tstar, ∑ vs0 ∈ Pi0, ∑ v ∈ fsBox1 L tStar,
            accTr jStar vs0 v) / ((fsBox0 L).card : ℝ) / (Tstar.card : ℝ) := by
      simp_rw [← Finset.sum_div]
      congr 2
      refine sum_congr rfl fun jStar _ => sum_comm
    simp_rw [sum_sub_distrib]
    rw [hterm0, hterm1]
    exact div_sub_div_div_eq hM_r.ne' hPi0_r.ne' hN_r.ne' hTstar_r.ne'
  have hdiv := div_le_div_of_nonneg_right hsum (mul_pos hM_r hPi0_r).le
  rw [hL_eq] at hdiv
  have hRdiv : ((M : ℝ) * (Pi0.card : ℝ) *
        ((Ttr : ℝ) / ((L - 4 : ℕ) : ℝ) + 1 / (32 * (L : ℝ)))) / ((M : ℝ) * (Pi0.card : ℝ)) =
      (Ttr : ℝ) / ((L - 4 : ℕ) : ℝ) + 1 / (32 * (L : ℝ)) :=
    mul_div_cancel_left₀ _ (mul_ne_zero hM_r.ne' hPi0_r.ne')
  linarith

private theorem lower_bound_regime2 {s n q : ℕ} (hs : 65536 ≤ s) (hns : 10 * s ≤ n)
    {ε : ℝ} (hε_hi : ε < 1 / 32) (hεs_lo : 1024 ≤ ε * (s : ℝ))
    {T : RandAlgo n} (hT : IsConvexityTester T s ε q) :
    (1 / 4000 : ℝ) * (1 + Real.log (ε * (s : ℝ))) / ε ≤ (q : ℝ) := by
  classical
  have hε0 : 0 < ε := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    nlinarith
  set N5 : ℕ := ⌊5 * ε * (s : ℝ)⌋₊
  have hN5_ge : 5120 ≤ N5 := Nat.le_floor (by push_cast; linarith)
  set L : ℕ := Nat.log 2 N5 + 1
  set W : ℕ := 2 ^ L
  have hL13 : 13 ≤ L := by
    have hlog12 : 12 ≤ Nat.log 2 N5 := by
      refine Nat.le_log_of_pow_le (by decide) ?_
      have : 2 ^ 12 = 4096 := by norm_num
      omega
    omega
  have hW_gt : 5 * ε * (s : ℝ) < (W : ℝ) := by
    have h1 : N5 < W := Nat.lt_pow_succ_log_self (by decide) N5
    have h2 : 5 * ε * (s : ℝ) < (N5 : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1r : (N5 : ℝ) + 1 ≤ (W : ℝ) := by exact_mod_cast h1
    linarith
  have hW_le : (W : ℝ) ≤ 10 * ε * (s : ℝ) := by
    have h1 : 2 ^ Nat.log 2 N5 ≤ N5 := Nat.pow_log_le_self 2 (by omega)
    have h2 : (N5 : ℝ) ≤ 5 * ε * (s : ℝ) := Nat.floor_le (by positivity)
    have h1r : ((2 ^ Nat.log 2 N5 : ℕ) : ℝ) ≤ (N5 : ℝ) := by exact_mod_cast h1
    have hW2 : (W : ℝ) = 2 * ((2 ^ Nat.log 2 N5 : ℕ) : ℝ) := by
      dsimp only [W, L]; push_cast; ring
    linarith
  have hW_pos : 0 < W := by positivity
  set M : ℕ := (s - 1) / W
  have hM_ge_real : 1 / (16 * ε) ≤ (M : ℝ) := by
    have hs_r : (65536 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hs1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hdm : ((s - 1 : ℕ) : ℝ) < ((M : ℝ) + 1) * (W : ℝ) := by
      have h1 : W * M + (s - 1) % W = s - 1 := Nat.div_add_mod (s - 1) W
      have h2 := Nat.mod_lt (s - 1) hW_pos
      have h3 : s - 1 < (M + 1) * W := by nlinarith
      have h3r : ((s - 1 : ℕ) : ℝ) < (((M + 1) * W : ℕ) : ℝ) := by exact_mod_cast h3
      push_cast at h3r; exact h3r
    have hW_pos_r : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
    have hM1 : ((s : ℝ) - 1) / (10 * ε * (s : ℝ)) < (M : ℝ) + 1 := by
      have h1 : ((s : ℝ) - 1) / (W : ℝ) < (M : ℝ) + 1 := by
        rw [div_lt_iff₀ hW_pos_r]; linarith
      have h2 : ((s : ℝ) - 1) / (10 * ε * (s : ℝ)) ≤ ((s : ℝ) - 1) / (W : ℝ) :=
        div_le_div_of_nonneg_left (by linarith) hW_pos_r hW_le
      linarith
    have h16 : 1 / (16 * ε) + 1 ≤ ((s : ℝ) - 1) / (10 * ε * (s : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hdiv : 1 / (16 * ε) * (10 * ε * (s : ℝ)) = (5 / 8 : ℝ) * (s : ℝ) := by
        field_simp [hε0.ne']; ring
      nlinarith
    linarith
  have hM_ge2 : 2 ≤ M := by
    have h1 : (2 : ℝ) < 1 / (16 * ε) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have : (2 : ℝ) < (M : ℝ) := lt_of_lt_of_le h1 hM_ge_real
    have hnat : 2 < M := by exact_mod_cast this
    omega
  have hMW : M * W < s := by
    have : M * W ≤ s - 1 := Nat.div_mul_le_self (s - 1) W; omega
  let Tstar : Finset (Fin L) := Finset.univ.filter (fun t => 4 ≤ t.val)
  have hTcard : Tstar.card = L - 4 := by
    have h1 : Tstar = Finset.univ.filter (fun t : Fin L => 4 ≤ t.val ∧ t.val < L) := by
      ext t; simp [Tstar]
    rw [h1, card_filter_Ico_fin le_rfl]
  let Pi0 : Finset (Fin M → (Fin L → ℤ)) := Fintype.piFinset (fun _ : Fin M => fsBox0 L)
  have hPi0_card : Pi0.card = (fsBox0 L).card ^ M := by
    dsimp only [Pi0]
    rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  have hPi0_pos : 0 < Pi0.card := by
    rw [hPi0_card]; exact Nat.pow_pos (fsBox0_card_pos (by omega))
  let Pi1 : Fin M → Fin L → Finset (Fin M → (Fin L → ℤ)) := fun jStar tStar =>
    Fintype.piFinset (fun j : Fin M => if j = jStar then fsBox1 L tStar else fsBox0 L)
  have hPi1_card : ∀ jStar tStar, (Pi1 jStar tStar).card = Pi0.card := by
    intro jStar tStar
    rw [hPi0_card]
    dsimp only [Pi1]
    rw [Fintype.card_piFinset]
    calc ∏ j : Fin M, (if j = jStar then fsBox1 L tStar else fsBox0 L).card
        = ∏ _j : Fin M, (fsBox0 L).card := prod_congr rfl fun j _ => by
            split_ifs
            · exact fsBox1_card L tStar
            · rfl
      _ = (fsBox0 L).card ^ M := by rw [prod_const, card_univ, Fintype.card_fin]
  let I1 : Finset ((_ : Fin M × Fin L) × (Fin M → (Fin L → ℤ))) :=
    (Finset.univ ×ˢ Tstar).sigma (fun p => Pi1 p.1 p.2)
  have hI1_card : I1.card = (M * Tstar.card) * Pi0.card := by
    dsimp only [I1]
    rw [Finset.card_sigma]
    calc ∑ p ∈ Finset.univ ×ˢ Tstar, (Pi1 p.1 p.2).card
        = ∑ _p ∈ Finset.univ ×ˢ Tstar, Pi0.card := sum_congr rfl fun p _ => hPi1_card p.1 p.2
      _ = (Finset.univ ×ˢ Tstar).card * Pi0.card := by rw [sum_const, smul_eq_mul]
      _ = (M * Tstar.card) * Pi0.card := by rw [card_product, card_univ, Fintype.card_fin]
  have hI1_ne : I1.Nonempty := Finset.card_pos.mp (by
    rw [hI1_card]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hPi0_pos)
  let F0 : (Fin M → (Fin L → ℤ)) → Fin n → ℝ := fun vs =>
    stretchFunc s n (by omega) (by omega) (glueFS L M s vs)
  let F1 : ((_ : Fin M × Fin L) × (Fin M → (Fin L → ℤ))) → Fin n → ℝ := fun p =>
    stretchFunc s n (by omega) (by omega) (glueFS L M s p.2)
  have hF1_far : ∀ p ∈ I1, IsFarFromConvex (F1 p) ε := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
    have htStar : 4 ≤ p.1.2.val := (mem_filter.mp (mem_product.mp hp1).2).2
    have hvj : p.2 p.1.1 ∈ fsBox1 L p.1.2 := by
      have h := Fintype.mem_piFinset.mp hp2 p.1.1
      simpa only [↓reduceIte] using h
    refine isFarFromConvex_stretchFunc_of_slice_far (by omega) hns hε0 (D := (W : ℝ) / 4)
      (by linarith) (fun α hα0 hα1 h hh => ?_)
    have hblk := glueFS_slice_disagree_block (by omega) hMW htStar hvj hα0 hα1 h hh
    have hsub : Finset.univ.filter (fun i : Fin (s - 1) =>
          p.1.1.val * W ≤ i.val ∧ i.val < (p.1.1.val + 1) * W ∧
            (1 - α) * glueFS L M s p.2 ⟨i.val, by omega⟩ +
              α * glueFS L M s p.2 ⟨i.val + 1, by omega⟩ ≠ h i) ⊆
        Finset.univ.filter (fun i : Fin (s - 1) =>
          (1 - α) * glueFS L M s p.2 ⟨i.val, by omega⟩ +
            α * glueFS L M s p.2 ⟨i.val + 1, by omega⟩ ≠ h i) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.2.2⟩
    have hle : ((Finset.univ.filter (fun i : Fin (s - 1) =>
          p.1.1.val * W ≤ i.val ∧ i.val < (p.1.1.val + 1) * W ∧
            (1 - α) * glueFS L M s p.2 ⟨i.val, by omega⟩ +
              α * glueFS L M s p.2 ⟨i.val + 1, by omega⟩ ≠ h i)).card : ℝ) ≤
        ((Finset.univ.filter (fun i : Fin (s - 1) =>
          (1 - α) * glueFS L M s p.2 ⟨i.val, by omega⟩ +
            α * glueFS L M s p.2 ⟨i.val + 1, by omega⟩ ≠ h i)).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    have hWcast : (W : ℝ) = (2 ^ L : ℝ) := by dsimp only [W]; push_cast; rfl
    rw [hWcast]; exact le_trans hblk hle
  obtain ⟨A0, hA0q, hYao⟩ := yao_distinguish_exists hT Pi0 (Finset.card_pos.mp hPi0_pos) F0
    (fun _ _ => hasAtMostDerivs_stretchFunc (by omega) (by omega) _)
    (fun vs hvs => isConvex_stretchFunc (by omega) (by omega)
      (isConvex_glueFS (by omega) (fun j => Fintype.mem_piFinset.mp hvs j)))
    I1 hI1_ne F1
    (fun _ _ => hasAtMostDerivs_stretchFunc (by omega) (by omega) _)
    hF1_far
  let A : DetAlgo s := simStretch s n (by omega) (by omega) A0
  have hAq : A.IsQueryBounded (2 * q) := isQueryBounded_simStretch (by omega) (by omega) hA0q
  have hAeval : ∀ vs, detEval A (glueFS L M s vs) =
      detEval A0 (stretchFunc s n (by omega) (by omega) (glueFS L M s vs)) :=
    fun vs => detEval_simStretch (by omega) (by omega) A0 _
  -- One-sided Markov truncation threshold `T_tr = (L - 4) / 8 ≥ 1`.
  set Ttr : ℕ := (L - 4) / 8
  have hTtr_pos : 1 ≤ Ttr := by omega
  have hPi0_r : (0 : ℝ) < (Pi0.card : ℝ) := by exact_mod_cast hPi0_pos
  have hN_r : (0 : ℝ) < ((fsBox0 L).card : ℝ) := by exact_mod_cast fsBox0_card_pos (by omega)
  have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hTstar_r : (0 : ℝ) < (Tstar.card : ℝ) := by
    rw [hTcard]; exact_mod_cast (by omega : 0 < L - 4)
  let accA : (Fin M → (Fin L → ℤ)) → ℝ := fun vs =>
    if detEval A (glueFS L M s vs) = true then 1 else 0
  let accTr : Fin M → (Fin M → (Fin L → ℤ)) → (Fin L → ℤ) → ℝ := fun jStar vs0 v =>
    if detEval (restrictBlockAlgo jStar vs0 A Ttr) (fsFunc L v) = true then 1 else 0
  -- Step 1: On `Pi0`, truncation loses at most `(2 * q) / (M * Ttr)` averaged over `(jStar, vs0)`.
  have hMarkov := regime2_markov_loss (by omega : 5 ≤ L) (by omega : 1 ≤ M) hTtr_pos hAq
  -- Step 2: Single-block `fs_det_distinguish_bound` averaged over `(jStar, vs0)`.
  have hSingleAvg := regime2_single_avg (by omega : 5 ≤ L) (by omega : 1 ≤ M) (Ttr := Ttr) A
  -- Step 3: On `I1`, truncation only reduces acceptance probability.
  have hP1_mono :
      (∑ jStar : Fin M, ∑ tStar ∈ Tstar, ∑ vs0 ∈ Pi0, ∑ v ∈ fsBox1 L tStar, accTr jStar vs0 v) /
          ((M : ℝ) * (Tstar.card : ℝ) * ((fsBox0 L).card : ℝ) * (Pi0.card : ℝ)) ≤
        (∑ p ∈ I1, if detEval A0 (F1 p) then (1 : ℝ) else 0) / (I1.card : ℝ) := by
    have hpt : ∀ jStar vs0 v,
        accTr jStar vs0 v ≤ accA (Function.update vs0 jStar v) := by
      intro jStar vs0 v
      dsimp only [accTr, accA]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (detEval_restrictBlockAlgo_le jStar vs0 v A Ttr h1) h2
      · norm_num
      · exact le_rfl
    have hsum_le :
        ∑ jStar : Fin M, ∑ tStar ∈ Tstar, ∑ vs0 ∈ Pi0, ∑ v ∈ fsBox1 L tStar, accTr jStar vs0 v ≤
          ((fsBox0 L).card : ℝ) *
            ∑ jStar : Fin M, ∑ tStar ∈ Tstar, ∑ vs1 ∈ Pi1 jStar tStar, accA vs1 := by
      calc ∑ jStar : Fin M, ∑ tStar ∈ Tstar, ∑ vs0 ∈ Pi0, ∑ v ∈ fsBox1 L tStar, accTr jStar vs0 v
          ≤ ∑ jStar : Fin M, ∑ tStar ∈ Tstar, ∑ vs0 ∈ Pi0, ∑ v ∈ fsBox1 L tStar,
              accA (Function.update vs0 jStar v) :=
            sum_le_sum fun j _ => sum_le_sum fun _ _ => sum_le_sum fun vs0 _ =>
              sum_le_sum fun v _ => hpt j vs0 v
        _ = ∑ jStar : Fin M, ∑ tStar ∈ Tstar,
              ((fsBox0 L).card : ℝ) * ∑ vs1 ∈ Pi1 jStar tStar, accA vs1 :=
            sum_congr rfl fun j _ => sum_congr rfl fun t _ => sum_piBox1_update j t accA
        _ = ((fsBox0 L).card : ℝ) *
              ∑ jStar : Fin M, ∑ tStar ∈ Tstar, ∑ vs1 ∈ Pi1 jStar tStar, accA vs1 := by
            simp_rw [← mul_sum]
    have hI1_sum : ∑ p ∈ I1, (if detEval A0 (F1 p) then (1 : ℝ) else 0) =
        ∑ jStar : Fin M, ∑ tStar ∈ Tstar, ∑ vs1 ∈ Pi1 jStar tStar, accA vs1 := by
      dsimp only [I1]
      rw [Finset.sum_sigma, Finset.sum_product]
      refine sum_congr rfl fun j _ => sum_congr rfl fun t _ => sum_congr rfl fun vs1 _ => ?_
      simp only [accA, F1, ← hAeval]
    rw [hI1_sum, hI1_card]
    push_cast
    have hdiv := div_le_div_of_nonneg_right hsum_le
      (mul_pos (mul_pos (mul_pos hM_r hTstar_r) hN_r) hPi0_r).le
    have hR : (((fsBox0 L).card : ℝ) *
          ∑ jStar : Fin M, ∑ tStar ∈ Tstar, ∑ vs1 ∈ Pi1 jStar tStar, accA vs1) /
          ((M : ℝ) * (Tstar.card : ℝ) * ((fsBox0 L).card : ℝ) * (Pi0.card : ℝ)) =
        (∑ jStar : Fin M, ∑ tStar ∈ Tstar, ∑ vs1 ∈ Pi1 jStar tStar, accA vs1) /
          ((M : ℝ) * (Tstar.card : ℝ) * (Pi0.card : ℝ)) :=
      mul_div_cancel_middle hM_r.ne' hTstar_r.ne' hN_r.ne' hPi0_r.ne'
    linarith
  have hP0_eq : (∑ vs0 ∈ Pi0, if detEval A0 (F0 vs0) then (1 : ℝ) else 0) / (Pi0.card : ℝ) =
      (∑ vs0 ∈ Pi0, accA vs0) / (Pi0.card : ℝ) := by
    congr 1; refine sum_congr rfl fun vs0 _ => by simp only [accA, F0, ← hAeval]
  rw [hP0_eq] at hYao
  have hcomb : (1 / 3 : ℝ) ≤
      ((2 * q : ℕ) : ℝ) / ((M : ℝ) * (Ttr : ℝ)) +
        (Ttr : ℝ) / ((L - 4 : ℕ) : ℝ) + 1 / (32 * (L : ℝ)) := by
    linarith
  -- Step 4: Numeric arithmetic giving `q ≥ (1 / 4000) * (1 + Real.log (ε * s)) / ε`.
  have hTtr_le : (Ttr : ℝ) / ((L - 4 : ℕ) : ℝ) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < L - 4))]
    have h1 : 8 * Ttr ≤ L - 4 := Nat.mul_div_le (L - 4) 8
    have h1r : ((8 * Ttr : ℕ) : ℝ) ≤ ((L - 4 : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h1r; linarith
  have h1_32L : 1 / (32 * (L : ℝ)) ≤ 1 / 24 := by
    have hL_r : (13 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL13
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hq_ge : (M : ℝ) * (Ttr : ℝ) / 12 ≤ (q : ℝ) := by
    have h1 : (1 / 6 : ℝ) ≤ ((2 * q : ℕ) : ℝ) / ((M : ℝ) * (Ttr : ℝ)) := by linarith
    rw [le_div_iff₀ (by positivity)] at h1
    push_cast at h1; linarith
  have hL_le_19T : (L : ℝ) ≤ 19 * (Ttr : ℝ) := by
    have hdm : 8 * Ttr + (L - 4) % 8 = L - 4 := Nat.div_add_mod (L - 4) 8
    have hmod := Nat.mod_lt (L - 4) (by decide : 0 < 8)
    have hnat : L ≤ 19 * Ttr := by omega
    exact_mod_cast hnat
  have hlog_le_L : 1 + Real.log (ε * (s : ℝ)) ≤ (L : ℝ) := by
    have h5 : Real.exp 1 < 5 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog5 : (1 : ℝ) < Real.log 5 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr h5
    have hlog_prod : Real.log (5 * (ε * (s : ℝ))) = Real.log 5 + Real.log (ε * (s : ℝ)) :=
      Real.log_mul (by norm_num) (by positivity)
    have hlog_W : Real.log (5 * (ε * (s : ℝ))) ≤ Real.log ((2 : ℝ) ^ L) := by
      refine Real.log_le_log (by positivity) ?_
      have hWpow : ((2 : ℝ) ^ L) = (W : ℝ) := by dsimp only [W]; push_cast; rfl
      linarith
    rw [Real.log_pow] at hlog_W
    have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hmul : (L : ℝ) * Real.log 2 ≤ (L : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg L)
    linarith
  have hM_Ttr : (1 / (304 * ε)) * (1 + Real.log (ε * (s : ℝ))) ≤ (M : ℝ) * (Ttr : ℝ) := by
    have h1 : (1 / (16 * ε)) * ((L : ℝ) / 19) ≤ (M : ℝ) * (Ttr : ℝ) :=
      mul_le_mul hM_ge_real (by linarith) (by positivity) (by positivity)
    have h2 : (1 / (16 * ε)) * ((1 + Real.log (ε * (s : ℝ))) / 19) ≤
        (1 / (16 * ε)) * ((L : ℝ) / 19) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : (1 / (16 * ε)) * ((1 + Real.log (ε * (s : ℝ))) / 19) =
        (1 / (304 * ε)) * (1 + Real.log (ε * (s : ℝ))) := by ring
    linarith
  have h1log_pos : 0 ≤ 1 + Real.log (ε * (s : ℝ)) := by
    have h1 : (0 : ℝ) ≤ Real.log (ε * (s : ℝ)) := Real.log_nonneg (by linarith)
    linarith
  rw [div_le_iff₀ hε0]
  have hmul_ε : (1 / 304 : ℝ) * (1 + Real.log (ε * (s : ℝ))) ≤ ε * ((M : ℝ) * (Ttr : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hM_Ttr hε0.le
    have hsimp : ε * ((1 / (304 * ε)) * (1 + Real.log (ε * (s : ℝ)))) =
        (1 / 304 : ℝ) * (1 + Real.log (ε * (s : ℝ))) := by field_simp [hε0.ne']
    linarith
  nlinarith

/-! ### Regime 3: Small `ε * s` (`ε < 1 / 32`, `1 ≤ ε * s < 1024`) via Single-Tent Blocks -/

/-- Piecewise-linear tent `min r (4 * d - r)` of support `[0, 4 * d]`, vanishing at `0` and `4 * d`.
-/
private def singleTent (d r : ℕ) : ℝ :=
  ((min r (4 * d - r) : ℕ) : ℝ)

/-- Base convex function `blockBase (4 * d) M` perturbed by a single tent on block `jStar`. -/
private noncomputable def tentBlockFunc (d M s : ℕ) (jStar : Fin M) : Fin s → ℝ := fun x =>
  blockBase (4 * d) M x.val +
    if jStar.val * (4 * d) ≤ x.val ∧ x.val < (jStar.val + 1) * (4 * d) then
      singleTent d (x.val - jStar.val * (4 * d))
    else 0

private theorem isConvex_blockBase_fin {W M s : ℕ} (hW : 1 ≤ W) :
    IsConvex (fun x : Fin s => blockBase W M x.val) := by
  rw [isConvex_iff_monotone_discreteDeriv]
  intro i j hij
  rw [discreteDeriv_apply, discreteDeriv_apply, blockBase_step hW, blockBase_step hW]
  have hle : min (i.val / W) M ≤ min (j.val / W) M := min_le_min_right M (Nat.div_le_div_right hij)
  have hler : ((min (i.val / W) M : ℕ) : ℝ) ≤ ((min (j.val / W) M : ℕ) : ℝ) := by exact_mod_cast hle
  linarith

private theorem tentBlockFunc_slice_far {d M s : ℕ} (hd : 2 ≤ d) (hMW : M * (4 * d) < s)
    (jStar : Fin M) {α : ℝ} (hα0 : 0 ≤ α)
    (h : Fin (s - 1) → ℝ) (hh : IsConvex h) :
    (d : ℝ) ≤ ((Finset.univ.filter (fun i : Fin (s - 1) =>
      (1 - α) * tentBlockFunc d M s jStar ⟨i.val, by omega⟩ +
        α * tentBlockFunc d M s jStar ⟨i.val + 1, by omega⟩ ≠ h i)).card : ℝ) := by
  classical
  set W := 4 * d
  have hW : 1 ≤ W := by omega
  have hjW_le : (jStar.val + 1) * W ≤ M * W := Nat.mul_le_mul_right W jStar.isLt
  let emb : Fin W → Fin (s - 1) := fun r => ⟨jStar.val * W + r.val, by
    have : jStar.val * W + r.val < (jStar.val + 1) * W := by have := r.isLt; nlinarith
    omega⟩
  let c0 : ℝ := (jStar.val : ℝ) * ((jStar.val : ℝ) - 1) * (W : ℝ) + 2 * (jStar.val : ℝ) * α
  let Tα : Fin W → ℝ := fun r =>
    if r.val < 2 * d then (r.val : ℝ) + α else (4 * (d : ℝ)) - ((r.val : ℝ) + α)
  have hslice_eq : ∀ r : Fin W,
      (1 - α) * tentBlockFunc d M s jStar ⟨(emb r).val, by omega⟩ +
        α * tentBlockFunc d M s jStar ⟨(emb r).val + 1, by omega⟩ =
      c0 + 2 * (jStar.val : ℝ) * (r.val : ℝ) + Tα r := by
    intro r
    have hr_lt : r.val < W := r.isLt
    have h0 : tentBlockFunc d M s jStar ⟨(emb r).val, by omega⟩ =
        (jStar.val : ℝ) * ((jStar.val : ℝ) - 1) * (W : ℝ) + 2 * (jStar.val : ℝ) * (r.val : ℝ) +
          singleTent d r.val := by
      unfold tentBlockFunc
      dsimp only [emb]
      change blockBase W M (jStar.val * W + r.val) +
          (if jStar.val * W ≤ jStar.val * W + r.val ∧
              jStar.val * W + r.val < (jStar.val + 1) * W then
            singleTent d (jStar.val * W + r.val - jStar.val * W) else 0) = _
      have hx : jStar.val * W ≤ jStar.val * W + r.val ∧
          jStar.val * W + r.val < (jStar.val + 1) * W := ⟨by omega, by nlinarith⟩
      simp only [hx, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [blockBase_block_eq hW jStar.isLt (le_of_lt hr_lt)]
    have h1 : tentBlockFunc d M s jStar ⟨(emb r).val + 1, by omega⟩ =
        (jStar.val : ℝ) * ((jStar.val : ℝ) - 1) * (W : ℝ) +
          2 * (jStar.val : ℝ) * ((r.val : ℝ) + 1) +
          singleTent d (r.val + 1) := by
      have hfin_eq : (⟨(emb r).val + 1, by omega⟩ : Fin s) =
          ⟨jStar.val * W + (r.val + 1), by
            have := (emb r).isLt; dsimp [emb] at this ⊢; omega⟩ :=
        Fin.ext (by dsimp [emb]; omega)
      rw [hfin_eq]
      unfold tentBlockFunc
      change blockBase W M (jStar.val * W + (r.val + 1)) +
          (if jStar.val * W ≤ jStar.val * W + (r.val + 1) ∧
              jStar.val * W + (r.val + 1) < (jStar.val + 1) * W then
            singleTent d (jStar.val * W + (r.val + 1) - jStar.val * W) else 0) = _
      rw [blockBase_block_eq hW jStar.isLt (by omega)]
      push_cast; congr 1
      by_cases hr1 : r.val + 1 < W
      · have hx : jStar.val * W ≤ jStar.val * W + (r.val + 1) ∧
            jStar.val * W + (r.val + 1) < (jStar.val + 1) * W := ⟨by omega, by nlinarith⟩
        simp only [hx, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
      · have hr_eq : r.val + 1 = W := by omega
        have hnot : ¬ (jStar.val * W ≤ jStar.val * W + (r.val + 1) ∧
            jStar.val * W + (r.val + 1) < (jStar.val + 1) * W) := by
          intro hc; have : (jStar.val + 1) * W = jStar.val * W + W := by ring
          omega
        rw [ite_eq_right hnot]
        simp only [singleTent, hr_eq, W, Nat.sub_self,
          Nat.min_eq_right (Nat.zero_le _), Nat.cast_zero]
    rw [h0, h1]
    have hT_eq : (1 - α) * singleTent d r.val + α * singleTent d (r.val + 1) = Tα r := by
      dsimp only [Tα, singleTent]
      split_ifs with hlt
      · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
        push_cast; ring
      · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega),
          Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; ring
    dsimp only [c0]; linarith
  -- Three disjoint intervals of size `d`: `L = [0, d)`, `M = [d, 2d)`, `R = [2d+1, 3d+1)`.
  let Lset : Finset (Fin W) := Finset.univ.filter (fun r => r.val < d)
  let Mset : Finset (Fin W) := Finset.univ.filter (fun r => d ≤ r.val ∧ r.val < 2 * d)
  let Rset : Finset (Fin W) := Finset.univ.filter (fun r => 2 * d + 1 ≤ r.val ∧ r.val < 3 * d + 1)
  have hno_triple : ¬ (∃ r1 ∈ Lset, ∃ r2 ∈ Mset, ∃ r3 ∈ Rset,
      c0 + 2 * (jStar.val : ℝ) * (r1.val : ℝ) + Tα r1 = h (emb r1) ∧
      c0 + 2 * (jStar.val : ℝ) * (r2.val : ℝ) + Tα r2 = h (emb r2) ∧
      c0 + 2 * (jStar.val : ℝ) * (r3.val : ℝ) + Tα r3 = h (emb r3)) := by
    rintro ⟨r1, hr1, r2, hr2, r3, hr3, h1, h2, h3⟩
    have h1I := (mem_filter.mp hr1).2
    have h2I := (mem_filter.mp hr2).2
    have h3I := (mem_filter.mp hr3).2
    have h12 : emb r1 < emb r2 := by change jStar.val * W + r1.val < jStar.val * W + r2.val; omega
    have h23 : emb r2 < emb r3 := by change jStar.val * W + r2.val < jStar.val * W + r3.val; omega
    have hcv := (isConvex_iff_mul.mp hh) (emb r1) (emb r2) (emb r3) h12 h23
    rw [← h1, ← h2, ← h3] at hcv
    have hd1 : ((emb r3).val : ℝ) - ((emb r2).val : ℝ) = (r3.val : ℝ) - (r2.val : ℝ) := by
      dsimp only [emb]; push_cast; ring
    have hd2 : ((emb r2).val : ℝ) - ((emb r1).val : ℝ) = (r2.val : ℝ) - (r1.val : ℝ) := by
      dsimp only [emb]; push_cast; ring
    rw [hd1, hd2] at hcv
    have hT1 : Tα r1 = (r1.val : ℝ) + α := by dsimp only [Tα]; simp [show r1.val < 2 * d by omega]
    have hT2 : Tα r2 = (r2.val : ℝ) + α := by dsimp only [Tα]; simp [h2I.2]
    have hT3 : Tα r3 = 4 * (d : ℝ) - ((r3.val : ℝ) + α) := by
      dsimp only [Tα]; simp [show ¬ (r3.val < 2 * d) by omega]
    rw [hT1, hT2, hT3] at hcv
    have hident : (((r2.val : ℝ) + α) - ((r1.val : ℝ) + α)) * ((r3.val : ℝ) - (r2.val : ℝ)) -
        ((4 * (d : ℝ) - ((r3.val : ℝ) + α)) - ((r2.val : ℝ) + α)) * ((r2.val : ℝ) - (r1.val : ℝ)) =
        ((r2.val : ℝ) - (r1.val : ℝ)) * (2 * ((r3.val : ℝ) + α) - 4 * (d : ℝ)) := by ring
    have hpos1 : (0 : ℝ) < (r2.val : ℝ) - (r1.val : ℝ) := by
      have : (r1.val : ℝ) < (r2.val : ℝ) := by exact_mod_cast (by omega : r1.val < r2.val)
      linarith
    have hpos2 : (0 : ℝ) < 2 * ((r3.val : ℝ) + α) - 4 * (d : ℝ) := by
      have : ((2 * d + 1 : ℕ) : ℝ) ≤ (r3.val : ℝ) := by exact_mod_cast h3I.1
      push_cast at this; linarith
    have hprod : 0 < ((r2.val : ℝ) - (r1.val : ℝ)) * (2 * ((r3.val : ℝ) + α) - 4 * (d : ℝ)) :=
      mul_pos hpos1 hpos2
    linarith
  have hcardL : Lset.card = d := by
    have h1 : Lset = Finset.univ.filter (fun r : Fin W => 0 ≤ r.val ∧ r.val < d) := by
      ext r; simp [Lset]
    rw [h1, card_filter_Ico_fin (by omega)]; omega
  have hcardM : Mset.card = d := by dsimp only [Mset]; rw [card_filter_Ico_fin (by omega)]; omega
  have hcardR : Rset.card = d := by dsimp only [Rset]; rw [card_filter_Ico_fin (by omega)]; omega
  have hinj : Function.Injective emb := fun a b hab => by
    have : jStar.val * W + a.val = jStar.val * W + b.val := congrArg Fin.val hab
    exact Fin.ext (by omega)
  have hex_all : ∃ S : Finset (Fin W), S.card = d ∧
      ∀ r ∈ S, c0 + 2 * (jStar.val : ℝ) * (r.val : ℝ) + Tα r ≠ h (emb r) := by
    by_cases hL : ∀ r ∈ Lset, c0 + 2 * (jStar.val : ℝ) * (r.val : ℝ) + Tα r ≠ h (emb r)
    · exact ⟨Lset, hcardL, hL⟩
    · by_cases hM : ∀ r ∈ Mset, c0 + 2 * (jStar.val : ℝ) * (r.val : ℝ) + Tα r ≠ h (emb r)
      · exact ⟨Mset, hcardM, hM⟩
      · refine ⟨Rset, hcardR, fun r3 hr3 h3 => ?_⟩
        push Not at hL hM
        obtain ⟨r1, hr1, h1⟩ := hL
        obtain ⟨r2, hr2, h2⟩ := hM
        exact hno_triple ⟨r1, hr1, r2, hr2, r3, hr3, h1, h2, h3⟩
  obtain ⟨S, hScard, hSne⟩ := hex_all
  have hle : d ≤ (Finset.univ.filter (fun i : Fin (s - 1) =>
      (1 - α) * tentBlockFunc d M s jStar ⟨i.val, by omega⟩ +
        α * tentBlockFunc d M s jStar ⟨i.val + 1, by omega⟩ ≠ h i)).card := by
    calc d = S.card := hScard.symm
      _ = (S.image emb).card := (card_image_of_injective S hinj).symm
      _ ≤ _ := by
          refine card_le_card fun i hi => ?_
          obtain ⟨r, hr, rfl⟩ := mem_image.mp hi
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [hslice_eq r]
          exact hSne r hr
  exact_mod_cast hle

private theorem lower_bound_regime3 {s n q : ℕ} (hs : 65536 ≤ s) (hns : 10 * s ≤ n)
    {ε : ℝ} (hε_lo : 1 / (s : ℝ) ≤ ε) (hε_hi : ε < 1 / 32) (hεs_hi : ε * (s : ℝ) < 1024)
    {T : RandAlgo n} (hT : IsConvexityTester T s ε q) :
    (1 / 4000 : ℝ) * (1 + Real.log (ε * (s : ℝ))) / ε ≤ (q : ℝ) := by
  classical
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hε0 : 0 < ε := lt_of_lt_of_le (by positivity) hε_lo
  have hεs_ge1 : 1 ≤ ε * (s : ℝ) := by
    have := mul_le_mul_of_nonneg_right hε_lo hs_pos.le
    rwa [one_div_mul_cancel hs_pos.ne'] at this
  set M : ℕ := ⌊1 / (16 * ε)⌋₊
  have hM_ge2 : 2 ≤ M := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (by positivity)]
    push_cast; linarith
  have hM_le : (M : ℝ) ≤ 1 / (16 * ε) := Nat.floor_le (by positivity)
  have hM_ge_real : 1 / (32 * ε) ≤ (M : ℝ) := by
    have h1 : 1 / (16 * ε) - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (1 : ℝ) ≤ 1 / (32 * ε) := by rw [one_le_div (by positivity)]; linarith
    have h3 : 1 / (16 * ε) = 2 * (1 / (32 * ε)) := by ring
    linarith
  set Wraw : ℕ := (s - 1) / M
  set d : ℕ := Wraw / 4
  have hWraw_ge : 14 * ε * (s : ℝ) ≤ (Wraw : ℝ) := by
    have hM_pos : 0 < M := by omega
    have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have hdm : ((s - 1 : ℕ) : ℝ) < ((Wraw : ℝ) + 1) * (M : ℝ) := by
      have h1 : M * Wraw + (s - 1) % M = s - 1 := Nat.div_add_mod (s - 1) M
      have h2 := Nat.mod_lt (s - 1) hM_pos
      have h3 : s - 1 < (Wraw + 1) * M := by nlinarith
      have h3r : ((s - 1 : ℕ) : ℝ) < (((Wraw + 1) * M : ℕ) : ℝ) := by exact_mod_cast h3
      push_cast at h3r; exact h3r
    have hs1 : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hs_r : (65536 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have hprod : (14 * ε * (s : ℝ) + 1) * (M : ℝ) ≤ (s : ℝ) - 1 := by
      have h1 : (14 * ε * (s : ℝ) + 1) * (M : ℝ) ≤ (14 * ε * (s : ℝ) + 1) * (1 / (16 * ε)) :=
        mul_le_mul_of_nonneg_left hM_le (by positivity)
      have h2 : (14 * ε * (s : ℝ) + 1) * (1 / (16 * ε)) =
          (14 / 16 : ℝ) * (s : ℝ) + 1 / (16 * ε) := by
        field_simp [hε0.ne']
      have h3 : 1 / (16 * ε) ≤ (s : ℝ) / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    nlinarith
  have hd_ge_real : (11 / 10 : ℝ) * ε * (s : ℝ) ≤ (d : ℝ) := by
    have h1 : (Wraw : ℝ) < 4 * ((d : ℝ) + 1) := by
      have hdm : 4 * d + Wraw % 4 = Wraw := Nat.div_add_mod Wraw 4
      have hmod := Nat.mod_lt Wraw (by decide : 0 < 4)
      have h3 : Wraw < 4 * (d + 1) := by omega
      have h3r : (Wraw : ℝ) < ((4 * (d + 1) : ℕ) : ℝ) := by exact_mod_cast h3
      push_cast at h3r; exact h3r
    linarith
  have hd_ge2 : 2 ≤ d := by
    have h14 : 14 ≤ Wraw := by
      have : (14 : ℝ) ≤ (Wraw : ℝ) := by linarith
      exact_mod_cast this
    omega
  have hMW : M * (4 * d) < s := by
    have h1 : 4 * d ≤ Wraw := Nat.mul_div_le Wraw 4
    have h2 : M * Wraw ≤ s - 1 := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self (s - 1) M
    have h3 : M * (4 * d) ≤ M * Wraw := Nat.mul_le_mul_left M h1
    omega
  let g0 : Fin s → ℝ := fun x => blockBase (4 * d) M x.val
  let F0 : Unit → Fin n → ℝ := fun _ => stretchFunc s n (by omega) (by omega) g0
  let F1 : Fin M → Fin n → ℝ := fun j =>
    stretchFunc s n (by omega) (by omega) (tentBlockFunc d M s j)
  obtain ⟨A0, hA0q, hYao⟩ := yao_distinguish_exists hT
    ({()} : Finset Unit) (Finset.singleton_nonempty ()) F0
    (fun _ _ => hasAtMostDerivs_stretchFunc (by omega) (by omega) _)
    (fun _ _ => isConvex_stretchFunc (by omega) (by omega) (isConvex_blockBase_fin (by omega)))
    (Finset.univ : Finset (Fin M)) (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) F1
    (fun _ _ => hasAtMostDerivs_stretchFunc (by omega) (by omega) _)
    (fun j _ => isFarFromConvex_stretchFunc_of_slice_far (by omega) hns hε0 hd_ge_real
      (fun α hα0 _ h hh => tentBlockFunc_slice_far hd_ge2 hMW j hα0 h hh))
  let A : DetAlgo s := simStretch s n (by omega) (by omega) A0
  have hAq : A.IsQueryBounded (2 * q) := isQueryBounded_simStretch (by omega) (by omega) hA0q
  have hA0_eq : detEval A g0 = detEval A0 (F0 ()) := detEval_simStretch (by omega) (by omega) A0 g0
  have hA1_eq : ∀ j : Fin M, detEval A (tentBlockFunc d M s j) = detEval A0 (F1 j) :=
    fun j => detEval_simStretch (by omega) (by omega) A0 _
  -- Every block `j` not hit by `runQueries A g0` yields the same output as `g0`.
  let Hit : Finset (Fin M) := Finset.univ.filter (fun j : Fin M =>
    ∃ x ∈ runQueries A g0, inBlock (4 * d) j.val x = true)
  have hHit_le : Hit.card ≤ 2 * q := by
    have h1 : Hit.card ≤ ∑ j : Fin M, (runQueries A g0).countP (inBlock (4 * d) j.val) := by
      have hcard : Hit.card = ∑ j : Fin M, (if j ∈ Hit then 1 else 0) := by
        rw [Finset.sum_boole]; simp
      rw [hcard]
      refine sum_le_sum fun j _ => ?_
      split_ifs with hj
      · obtain ⟨x, hx, hbx⟩ := (mem_filter.mp hj).2
        exact List.countP_pos_iff.mpr ⟨x, hx, hbx⟩
      · exact Nat.zero_le _
    exact le_trans h1
      (le_trans (sum_countP_inBlock_le_length (4 * d) M _) (runQueries_length_le hAq g0))
  have hnotHit_eq : ∀ j : Fin M, j ∉ Hit → detEval A (tentBlockFunc d M s j) = detEval A g0 := by
    intro j hj
    refine (runQueries_eq_and_detEval_eq_of_eq_on_runQueries A (f := g0)
      (g := tentBlockFunc d M s j) fun x hx => ?_).2
    have hnot : ¬ (j.val * (4 * d) ≤ x.val ∧ x.val < (j.val + 1) * (4 * d)) := by
      intro hmem
      apply hj
      exact mem_filter.mpr ⟨mem_univ j, x, hx, by unfold inBlock; exact decide_eq_true hmem⟩
    unfold tentBlockFunc
    simp only [hnot, ↓reduceIte, add_zero, g0]
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hadv_le : (1 / 3 : ℝ) ≤ ((2 * q : ℕ) : ℝ) / (M : ℝ) := by
    simp only [sum_singleton, card_singleton, Nat.cast_one, div_one, card_univ,
      Fintype.card_fin] at hYao
    have hdiff :
        (if detEval A0 (F0 ()) then (1 : ℝ) else 0) -
          (∑ j : Fin M, if detEval A0 (F1 j) then (1 : ℝ) else 0) / (M : ℝ) ≤
        (Hit.card : ℝ) / (M : ℝ) := by
      rw [← hA0_eq]
      have hsum_eq : ∑ j : Fin M, (if detEval A0 (F1 j) then (1 : ℝ) else 0) =
          ∑ j : Fin M, (if detEval A (tentBlockFunc d M s j) then (1 : ℝ) else 0) :=
        sum_congr rfl fun j _ => by rw [hA1_eq j]
      rw [hsum_eq]
      have hterm : ∀ j : Fin M,
          (if detEval A g0 then (1 : ℝ) else 0) -
            (if detEval A (tentBlockFunc d M s j) then (1 : ℝ) else 0) ≤
          if j ∈ Hit then 1 else 0 := by
        intro j
        by_cases hj : j ∈ Hit
        · simp only [hj, ↓reduceIte]
          split_ifs <;> norm_num
        · simp only [hj, ↓reduceIte, hnotHit_eq j hj, sub_self, le_rfl]
      have hsum_bd := sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin M))) => hterm j
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_bd
      have hHit_sum : ∑ j : Fin M, (if j ∈ Hit then (1 : ℝ) else 0) = (Hit.card : ℝ) := by
        rw [Finset.sum_boole]; simp
      rw [hHit_sum] at hsum_bd
      have hdiv := div_le_div_of_nonneg_right hsum_bd hM_pos.le
      rw [sub_div, mul_div_cancel_left₀ _ hM_pos.ne'] at hdiv
      exact hdiv
    have hHit_r : (Hit.card : ℝ) / (M : ℝ) ≤ ((2 * q : ℕ) : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hHit_le) hM_pos.le
    linarith
  have hq_ge : (M : ℝ) / 6 ≤ (q : ℝ) := by
    rw [le_div_iff₀ hM_pos] at hadv_le
    push_cast at hadv_le; linarith
  have hlog_lt : 1 + Real.log (ε * (s : ℝ)) ≤ 8 := by
    have h1 : Real.log (ε * (s : ℝ)) ≤ Real.log ((2 : ℝ) ^ 10) :=
      Real.log_le_log (by positivity) (by norm_num; linarith)
    rw [Real.log_pow] at h1
    have h2 := Real.log_two_lt_d9
    push_cast at h1; linarith
  rw [div_le_iff₀ hε0]
  have hMε : (1 / 32 : ℝ) ≤ ε * (M : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hM_ge_real hε0.le
    have hsimp : ε * (1 / (32 * ε)) = (1 / 32 : ℝ) := by field_simp [hε0.ne']
    linarith
  nlinarith

/-! ### Lemma 5.1 and Theorem 1.4 (`main.tex:610-612`, `main.tex:106-108`) -/

/-- **Lemma 5.1** (`main.tex:610-612`): For every sufficiently large `s` (`s ≥ 65536`), every
`ε ∈ [1/s, 1/9]`, and every sufficiently large `n ≥ s` (`n ≥ 10 * s`), every (possibly adaptive,
two-sided error) `ε`-tester for convexity of functions `f : Fin n → ℝ` having at most `s` distinct
discrete derivatives has query complexity `q ≥ c * (1 + Real.log (ε * s)) / ε` (in particular
`Ω((log (ε * s)) / ε)`), with explicit constant `c = 1 / 4000`. -/
theorem lemma_lower_bound :
    ∃ (c : ℝ) (s₀ : ℕ), 0 < c ∧ 1 ≤ s₀ ∧
      ∀ {s : ℕ}, s₀ ≤ s →
        ∀ {ε : ℝ}, (1 : ℝ) / (s : ℝ) ≤ ε → ε ≤ 1 / 9 →
          ∀ {n q : ℕ}, 10 * s ≤ n →
            ∀ {T : RandAlgo n}, IsConvexityTester T s ε q →
              c * (1 + Real.log (ε * (s : ℝ))) / ε ≤ (q : ℝ) := by
  refine ⟨1 / 4000, 65536, by norm_num, by omega, ?_⟩
  intro s hs ε hε_lo hε_hi n q hns T hT
  by_cases h1 : 1 / 32 ≤ ε
  · exact lower_bound_regime1 hs hns h1 hε_hi hT
  · push Not at h1
    by_cases h2 : 1024 ≤ ε * (s : ℝ)
    · exact lower_bound_regime2 hs hns h1 h2 hT
    · push Not at h2
      exact lower_bound_regime3 hs hns hε_lo h1 h2 hT

/-- **Theorem 1.4** (`thm:lower-bound`, `main.tex:106-108`): For every sufficiently large `s ∈ ℕ`,
every `ε ∈ [1/s, 1/9]`, and every sufficiently large `n ≥ s`, every `ε`-tester for convexity of
functions `f : Fin n → ℝ` having at most `s` distinct discrete derivatives has query complexity
`Ω((log (ε * s)) / ε)`. -/
theorem thm_lower_bound :
    ∃ (c : ℝ) (s₀ : ℕ), 0 < c ∧
      ∀ {s : ℕ}, s₀ ≤ s →
        ∀ {ε : ℝ}, (1 : ℝ) / (s : ℝ) ≤ ε → ε ≤ 1 / 9 →
          ∃ n₀ : ℕ, s ≤ n₀ ∧
            ∀ {n q : ℕ}, n₀ ≤ n →
              ∀ {T : RandAlgo n}, IsConvexityTester T s ε q →
                c * Real.log (ε * (s : ℝ)) / ε ≤ (q : ℝ) := by
  obtain ⟨c, s₀, hc, hs₀, hlem⟩ := lemma_lower_bound
  refine ⟨c, s₀, hc, fun {s} hs {ε} hε_lo hε_hi => ⟨10 * s, by omega, fun {n q} hn {T} hT => ?_⟩⟩
  have hε0 : 0 < ε := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    exact lt_of_lt_of_le (by positivity) hε_lo
  have hstrong := hlem hs hε_lo hε_hi hn hT
  have hmono : c * Real.log (ε * (s : ℝ)) / ε ≤ c * (1 + Real.log (ε * (s : ℝ))) / ε :=
    div_le_div_of_nonneg_right (by linarith) hε0.le
  exact le_trans hmono hstrong

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `lemma_lower_bound` and `thm_lower_bound`: for any `n ≥ 1`, `s`, and
`ε > 0`, querying the entire domain deterministically yields an `IsConvexityTester` with `n`
queries, showing the tester predicate in Theorem 1.4 is jointly satisfiable on intended domains. -/
theorem exists_trivial_convexity_tester {n : ℕ} (hn : 0 < n) (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : RandAlgo n, IsConvexityTester T s ε n := by
  classical
  let Q : Fin n → Fin n := id
  let output : (Fin n → ℝ) → Bool := fun f => decide (IsConvex f)
  refine ⟨(detNonadaptive Q output).toRandAlgo,
    DetAlgo.isQueryBounded_toRandAlgo (isQueryBounded_detNonadaptive Q output), ?_, ?_⟩
  · intro f _ hcv
    rw [DetAlgo.acceptProb_toRandAlgo, detEval_detNonadaptive]
    have : output (f ∘ Q) = true := decide_eq_true hcv
    rw [this]; norm_num
  · intro f _ hfar
    rw [DetAlgo.acceptProb_toRandAlgo, detEval_detNonadaptive]
    by_cases hcv : IsConvex f
    · exfalso
      have hdist := isFarFromConvex_iff_hammingDist.mp hfar f hcv
      have h0 : hammingDist f f = 0 := by simp [hammingDist]
      rw [h0, Nat.cast_zero] at hdist
      have hpos : (0 : ℝ) < ε * (n : ℝ) := by positivity
      linarith
    · have : output (f ∘ Q) = false := decide_eq_false hcv
      rw [this]; norm_num

end Papers.arxiv_2110_13012
