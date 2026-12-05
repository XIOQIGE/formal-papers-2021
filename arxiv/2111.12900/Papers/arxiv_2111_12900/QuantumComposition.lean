module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Huang, Jingquan Luo, Lvzhou Li,
   "Quantum Speedup and Limitations on Matroid Property Problems", arXiv:2111.12900,
   https://arxiv.org/abs/2111.12900. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Composition
public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
public import Papers.arxiv_2111_12900.QuantumTools

/-!
# Adaptive Sequential and Iterative Composition of Quantum Query Algorithms

This module provides multi-stage adaptive composition combinators in the `Cslib.Quantum.run`
query model for the quantum upper bounds of `arXiv:2111.12900`:

- **`seqComp`**: adaptive two-stage composition (`T₁ + T₂` queries) saving the stage-1
  computational-basis outcome `q₁ : QueryBasis N W` in the workspace and running a `q₁`-dependent
  stage-2 algorithm.
- **`iterComp`**: adaptive `K`-stage iteration (`K * T` queries) saving each stage's outcome in a
  classical transcript `Fin K → QueryBasis N W`, with an exact product-probability law
  `measureProb_run_iterComp`.
- **`repeatOrStage`**: `k`-fold repetition of `Cslib.Quantum.orStage M` with one-sided error at
  most `(9 / 16) ^ k` (`repeatOrStage_spec`).
-/

public section

namespace Papers.arxiv_2111_12900

open Finset Cslib.Quantum

/-! ### Two-Stage Adaptive Sequential Composition (`seqComp`) -/

section SequentialComposition

variable {N : ℕ} {W : Type*} [Fintype W] [DecidableEq W]

/-- Initial state for `seqComp`: places `ψ₁` in the active register and `q₀` in the copy slot. -/
noncomputable def seqCompInit (ψ₁ : State N W) (q₀ : QueryBasis N W) :
    State N (W × QueryBasis N W) :=
  WithLp.toLp 2 fun (i, b, w, q) => if q = q₀ then ψ₁.ofLp (i, b, w) else 0

omit [Fintype W] in
/-- The `q`-slice of `seqCompInit ψ₁ q₀` is `ψ₁` at `q = q₀` and `0` otherwise. -/
theorem slice_seqCompInit (ψ₁ : State N W) (q₀ q : QueryBasis N W) :
    slice q (seqCompInit ψ₁ q₀) = if q = q₀ then ψ₁ else 0 := by
  ext ⟨i, b, w⟩
  by_cases h : q = q₀ <;> simp [seqCompInit, h]

/-- `seqCompInit` preserves norms. -/
theorem norm_seqCompInit (ψ₁ : State N W) (q₀ : QueryBasis N W) :
    ‖seqCompInit ψ₁ q₀‖ = ‖ψ₁‖ := by
  have h : ‖seqCompInit ψ₁ q₀‖ ^ 2 = ‖ψ₁‖ ^ 2 := by
    rw [norm_sq_eq_sum_slice]
    simp only [slice_seqCompInit]
    rw [Fintype.sum_eq_single q₀ (fun q hq => by simp [hq])]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Adaptive two-stage composition: runs `U₁` for `T₁` queries, saves its outcome `q₁` into the
workspace register, prepares `ψ₂ q₁` from `|q₀⟩`, and runs `U₂ q₁` for `T₂` queries. -/
noncomputable def seqComp (T₁ : ℕ) (U₁ : ℕ → State N W →ₗᵢ[ℂ] State N W)
    (U₂ : QueryBasis N W → ℕ → State N W →ₗᵢ[ℂ] State N W)
    (ψ₂ : QueryBasis N W → State N W) (q₀ : QueryBasis N W) :
    ℕ → State N (W × QueryBasis N W) →ₗᵢ[ℂ] State N (W × QueryBasis N W) := fun t =>
  if t < T₁ then controlled fun _ => U₁ t
  else if t = T₁ then
    (controlled fun q₁ =>
      (U₂ q₁ 0).comp (unitaryMapUnit (ket (QueryBasis.equiv q₀)) (ψ₂ q₁))).comp
      ((permute swapCopy).toLinearIsometry.comp (controlled fun _ => U₁ T₁))
  else controlled fun q₁ => U₂ q₁ (t - T₁)

/-- After `T₁ + T₂` queries, the slice at `q₁` of `seqComp` equals the amplitude of `q₁` after
stage 1 times the final state of stage 2 conditioned on `q₁`. -/
theorem run_seqComp (T₁ T₂ : ℕ) (U₁ : ℕ → State N W →ₗᵢ[ℂ] State N W)
    (U₂ : QueryBasis N W → ℕ → State N W →ₗᵢ[ℂ] State N W)
    (ψ₁ : State N W) (ψ₂ : QueryBasis N W → State N W) (hψ₂ : ∀ q, ‖ψ₂ q‖ = 1)
    (q₀ : QueryBasis N W) (x : Fin N → Bool) (q₁ : QueryBasis N W) :
    slice q₁ (run (seqComp T₁ U₁ U₂ ψ₂ q₀) (seqCompInit ψ₁ q₀) x (T₁ + T₂)) =
      (run U₁ ψ₁ x T₁).ofLp (QueryBasis.equiv q₁) • run (U₂ q₁) (ψ₂ q₁) x T₂ := by
  set F₁ := run U₁ ψ₁ x T₁
  have hfirst (q : QueryBasis N W) :
      slice q (run (fun s => controlled fun _ : QueryBasis N W => U₁ s)
        (seqCompInit ψ₁ q₀) x T₁) = if q = q₀ then F₁ else 0 := by
    rw [slice_run (fun _ s => U₁ s), slice_seqCompInit]
    split_ifs
    · rfl
    · simpa using run_smul U₁ 0 (0 : State N W) x T₁
  have hswap : run (seqComp T₁ U₁ U₂ ψ₂ q₀) (seqCompInit ψ₁ q₀) x T₁ =
      (controlled fun q => (U₂ q 0).comp (unitaryMapUnit (ket (QueryBasis.equiv q₀)) (ψ₂ q)))
        (permute swapCopy (run (fun s => controlled fun _ : QueryBasis N W => U₁ s)
          (seqCompInit ψ₁ q₀) x T₁)) := by
    cases T₁ with
    | zero => simp [run, seqComp]
    | succ T₁ =>
      rw [run, run, run_congr (U' := fun s => controlled fun _ : QueryBasis N W => U₁ s)
        (fun s hs => by simp [seqComp, show s < T₁ + 1 by omega])]
      simp [seqComp]
  have hmid (q : QueryBasis N W) :
      slice q (run (seqComp T₁ U₁ U₂ ψ₂ q₀) (seqCompInit ψ₁ q₀) x T₁) =
        F₁.ofLp (QueryBasis.equiv q) • U₂ q 0 (ψ₂ q) := by
    rw [hswap, slice_controlled, LinearIsometry.coe_comp, Function.comp_apply]
    have hsw : slice q (permute swapCopy (run (fun s => controlled fun _ : QueryBasis N W => U₁ s)
        (seqCompInit ψ₁ q₀) x T₁)) = F₁.ofLp (QueryBasis.equiv q) • ket (QueryBasis.equiv q₀) := by
      ext ⟨i', b', w'⟩
      have h1 := congrArg (fun φ => φ.ofLp (QueryBasis.equiv q)) (hfirst ⟨i', b', w'⟩)
      simp only [slice_apply, permute_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
        show swapCopy.symm (i', b', w', q) = (q.index, q.ctrl, q.work, ⟨i', b', w'⟩) from rfl]
      change (slice ⟨i', b', w'⟩ (run (fun s => controlled fun _ : QueryBasis N W => U₁ s)
        (seqCompInit ψ₁ q₀) x T₁)).ofLp (QueryBasis.equiv q) = _
      rw [h1]
      by_cases hq : (⟨i', b', w'⟩ : QueryBasis N W) = q₀
      · cases hq; simp
      · have hne : (i', b', w') ≠ (q₀.index, q₀.ctrl, q₀.work) := fun he => by
          apply hq
          rcases q₀ with ⟨i₀, b₀, w₀⟩
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj he
          rfl
        simp [hq, hne]
    rw [hsw, map_smul, unitaryMapUnit_apply _ _ (norm_ket _) (hψ₂ q), map_smul]
  have hsecond : run (seqComp T₁ U₁ U₂ ψ₂ q₀) (seqCompInit ψ₁ q₀) x (T₁ + T₂) =
      run (fun r => controlled fun q : QueryBasis N W =>
        if r = 0 then LinearIsometry.id else U₂ q r)
        (run (seqComp T₁ U₁ U₂ ψ₂ q₀) (seqCompInit ψ₁ q₀) x T₁) x T₂ :=
    run_add (by simp) (fun r => by simp [seqComp, Nat.add_assoc]) _ _ _
  have hU₂ : run (fun r => if r = 0 then LinearIsometry.id else U₂ q₁ r) (U₂ q₁ 0 (ψ₂ q₁)) x T₂ =
      run (U₂ q₁) (ψ₂ q₁) x T₂ := by
    simpa [run] using (run_add (U := U₂ q₁) (T := 0) (by simp) (fun _ => by simp) (ψ₂ q₁) x T₂).symm
  rw [hsecond, slice_run (fun q r => if r = 0 then LinearIsometry.id else U₂ q r), hmid,
    run_smul, hU₂]

/-- Exact total-probability formula for `seqComp`. -/
theorem measureProb_run_seqComp (T₁ T₂ : ℕ) (U₁ : ℕ → State N W →ₗᵢ[ℂ] State N W)
    (U₂ : QueryBasis N W → ℕ → State N W →ₗᵢ[ℂ] State N W)
    (ψ₁ : State N W) (ψ₂ : QueryBasis N W → State N W) (hψ₂ : ∀ q, ‖ψ₂ q‖ = 1)
    (q₀ : QueryBasis N W) (x : Fin N → Bool) (S : Finset (Fin N × Bool × (W × QueryBasis N W))) :
    measureProb (run (seqComp T₁ U₁ U₂ ψ₂ q₀) (seqCompInit ψ₁ q₀) x (T₁ + T₂)) S =
      ∑ q₁ : QueryBasis N W, ‖(run U₁ ψ₁ x T₁).ofLp (QueryBasis.equiv q₁)‖ ^ 2 *
        measureProb (run (U₂ q₁) (ψ₂ q₁) x T₂)
          (Finset.univ.filter fun p : Fin N × Bool × W => (p.1, p.2.1, p.2.2, q₁) ∈ S) := by
  rw [measureProb_eq_sum_slice]
  refine sum_congr rfl fun q₁ _ => ?_
  rw [run_seqComp T₁ T₂ U₁ U₂ ψ₁ ψ₂ hψ₂, measureProb_smul]

end SequentialComposition

/-! ### `K`-Step Adaptive Iteration (`iterComp`) and Repeated `orStage` -/

section IterativeComposition

variable {N : ℕ} {W : Type*} [Fintype W] [DecidableEq W]

/-- Basis permutation swapping the active register with slot `s` of a `K`-entry transcript. -/
def swapSlot {K : ℕ} (s : Fin K) :
    Equiv.Perm (Fin N × Bool × (W × (Fin K → QueryBasis N W))) where
  toFun := fun ⟨i, b, w, h⟩ =>
    ((h s).index, (h s).ctrl, (h s).work, Function.update h s ⟨i, b, w⟩)
  invFun := fun ⟨i, b, w, h⟩ =>
    ((h s).index, (h s).ctrl, (h s).work, Function.update h s ⟨i, b, w⟩)
  left_inv := fun ⟨i, b, w, h⟩ => by simp
  right_inv := fun ⟨i, b, w, h⟩ => by simp

/-- Initial state of `iterComp`: active register and all `K` transcript slots set to `q₀`. -/
noncomputable def iterCompInit (K : ℕ) (q₀ : QueryBasis N W) :
    State N (W × (Fin K → QueryBasis N W)) :=
  ket (q₀.index, q₀.ctrl, q₀.work, fun _ => q₀)

/-- `iterCompInit` is a unit vector. -/
theorem norm_iterCompInit (K : ℕ) (q₀ : QueryBasis N W) :
    ‖iterCompInit K q₀‖ = 1 :=
  norm_ket _

/-- Helper: prepare `ψ_step s h` from `|q₀⟩` and apply `U_step s h 0`. -/
noncomputable def iterPrep {K : ℕ}
    (U_step : Fin K → (Fin K → QueryBasis N W) → ℕ → State N W →ₗᵢ[ℂ] State N W)
    (ψ_step : Fin K → (Fin K → QueryBasis N W) → State N W)
    (q₀ : QueryBasis N W) (s : Fin K) (h : Fin K → QueryBasis N W) :
    State N W →ₗᵢ[ℂ] State N W :=
  (U_step s h 0).comp (unitaryMapUnit (ket (QueryBasis.equiv q₀)) (ψ_step s h))

/-- `K`-step adaptive quantum query iteration where each step makes `T > 0` queries and records
its final computational-basis state in slot `s : Fin K` of the classical transcript register. -/
noncomputable def iterComp (K T : ℕ) (hT : 0 < T)
    (U_step : Fin K → (Fin K → QueryBasis N W) → ℕ → State N W →ₗᵢ[ℂ] State N W)
    (ψ_step : Fin K → (Fin K → QueryBasis N W) → State N W) (q₀ : QueryBasis N W) :
    ℕ → State N (W × (Fin K → QueryBasis N W)) →ₗᵢ[ℂ] State N (W × (Fin K → QueryBasis N W)) :=
  fun t =>
    if hK : K = 0 then LinearIsometry.id
    else if ht0 : t = 0 then controlled fun h => iterPrep U_step ψ_step q₀ ⟨0, by omega⟩ h
    else if hlt : t < K * T then
      if hmod : t % T = 0 then
        have hs_pos : 0 < t / T :=
          Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) (Nat.dvd_of_mod_eq_zero hmod)) hT
        have hs_lt : t / T < K := (Nat.div_lt_iff_lt_mul hT).mpr hlt
        (controlled fun h => iterPrep U_step ψ_step q₀ ⟨t / T, hs_lt⟩ h).comp
          ((permute (swapSlot ⟨t / T - 1, by omega⟩)).toLinearIsometry.comp
            (controlled fun h => U_step ⟨t / T - 1, by omega⟩ h T))
      else
        have hs_lt : t / T < K := (Nat.div_lt_iff_lt_mul hT).mpr hlt
        controlled fun h => U_step ⟨t / T, hs_lt⟩ h (t % T)
    else if t = K * T then
      (permute (swapSlot ⟨K - 1, by omega⟩)).toLinearIsometry.comp
        (controlled fun h => U_step ⟨K - 1, by omega⟩ h T)
    else LinearIsometry.id

/-- Pre-step invariant state after `s ≤ K` completed stages of `iterComp`. -/
private noncomputable def iterPreState {K T : ℕ}
    (U_step : Fin K → (Fin K → QueryBasis N W) → ℕ → State N W →ₗᵢ[ℂ] State N W)
    (ψ_step : Fin K → (Fin K → QueryBasis N W) → State N W)
    (q₀ : QueryBasis N W) (x : Fin N → Bool) (s : ℕ) :
    State N (W × (Fin K → QueryBasis N W)) :=
  WithLp.toLp 2 fun (i, b, w, h) =>
    if ⟨i, b, w⟩ = q₀ ∧ ∀ j : Fin K, s ≤ j.val → h j = q₀ then
      ∏ j ∈ Finset.univ.filter (fun j : Fin K => j.val < s),
        (run (U_step j h) (ψ_step j h) x T).ofLp (QueryBasis.equiv (h j))
    else 0

/-- Exact amplitude formula after `K * T` queries of `iterComp`, assuming causal dependence:
stage `s` depends only on transcript entries `h j` with `j < s`. -/
theorem run_iterComp (K T : ℕ) (hT : 0 < T)
    (U_step : Fin K → (Fin K → QueryBasis N W) → ℕ → State N W →ₗᵢ[ℂ] State N W)
    (ψ_step : Fin K → (Fin K → QueryBasis N W) → State N W)
    (hψ_step : ∀ s h, ‖ψ_step s h‖ = 1)
    (hcausal : ∀ (s : Fin K) (h₁ h₂ : Fin K → QueryBasis N W),
      (∀ j : Fin K, j < s → h₁ j = h₂ j) →
        U_step s h₁ = U_step s h₂ ∧ ψ_step s h₁ = ψ_step s h₂)
    (q₀ : QueryBasis N W) (x : Fin N → Bool)
    (i : Fin N) (b : Bool) (w : W) (h : Fin K → QueryBasis N W) :
    (run (iterComp K T hT U_step ψ_step q₀) (iterCompInit K q₀) x (K * T)).ofLp
        (i, b, w, h) =
      if (⟨i, b, w⟩ : QueryBasis N W) = q₀ then
        ∏ j : Fin K, (run (U_step j h) (ψ_step j h) x T).ofLp (QueryBasis.equiv (h j))
      else 0 := by
  by_cases hK : K = 0
  · subst hK
    simp only [Nat.zero_mul, run, iterComp, dite_true, LinearIsometry.id_apply, iterCompInit,
      ket_apply, Finset.univ_eq_empty, prod_empty]
    have hfun : h = fun _ : Fin 0 => q₀ := funext fun j => Fin.elim0 j
    by_cases hq : (⟨i, b, w⟩ : QueryBasis N W) = q₀
    · have hp : (i, b, w, h) = (q₀.index, q₀.ctrl, q₀.work, fun _ : Fin 0 => q₀) := by
        cases hq; simp [hfun]
      simp [hq, hp]
    · have hp : (i, b, w, h) ≠ (q₀.index, q₀.ctrl, q₀.work, fun _ : Fin 0 => q₀) := by
        intro he
        apply hq
        obtain ⟨rfl, rfl, rfl, _⟩ := Prod.mk.inj he
        rfl
      simp [hq, hp]
  set alg := iterComp K T hT U_step ψ_step q₀
  have hpre0 : iterPreState (T := T) U_step ψ_step q₀ x 0 = iterCompInit K q₀ := by
    ext ⟨i', b', w', h'⟩
    simp only [iterPreState, iterCompInit, ket_apply, Nat.not_lt_zero, filter_false, prod_empty]
    by_cases hcond : (⟨i', b', w'⟩ : QueryBasis N W) = q₀ ∧ ∀ j : Fin K, 0 ≤ j.val → h' j = q₀
    · have hfun : h' = fun _ => q₀ := funext fun j => hcond.2 j (Nat.zero_le _)
      have hp : (i', b', w', h') = (q₀.index, q₀.ctrl, q₀.work, fun _ => q₀) := by
        cases hcond.1; simp [hfun]
      simp [hcond, hp]
    · have hp : (i', b', w', h') ≠ (q₀.index, q₀.ctrl, q₀.work, fun _ => q₀) := by
        intro he
        apply hcond
        obtain ⟨rfl, rfl, rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨rfl, fun _ _ => rfl⟩
      simp only [hcond, hp, ↓reduceIte]
  have hinv : ∀ s : ℕ, s ≤ K →
      run alg (iterCompInit K q₀) x (s * T) =
        if hlt : s < K then
          (controlled fun h' => iterPrep U_step ψ_step q₀ ⟨s, hlt⟩ h')
            (iterPreState (T := T) U_step ψ_step q₀ x s)
        else
          iterPreState (T := T) U_step ψ_step q₀ x s := by
    intro s hs
    induction s with
    | zero =>
      have h0K : 0 < K := Nat.pos_of_ne_zero hK
      simp only [Nat.zero_mul, run, alg, iterComp, hK, ↓reduceDIte, h0K, hpre0]
    | succ s ih =>
      have hsK : s < K := by omega
      have hprev := ih (Nat.le_of_lt hsK)
      simp only [hsK, ↓reduceDIte] at hprev
      set sFin : Fin K := ⟨s, hsK⟩
      have hinner : ∀ r : ℕ, r < T →
          ∀ h' : Fin K → QueryBasis N W,
            slice h' (run alg (iterCompInit K q₀) x (s * T + r)) =
              if ∀ j : Fin K, s ≤ j.val → h' j = q₀ then
                (∏ j ∈ Finset.univ.filter (fun j : Fin K => j.val < s),
                  (run (U_step j h') (ψ_step j h') x T).ofLp (QueryBasis.equiv (h' j))) •
                  run (U_step sFin h') (ψ_step sFin h') x r
              else 0 := by
        intro r hr
        induction r with
        | zero =>
          intro h'
          rw [Nat.add_zero, hprev, slice_controlled]
          have hpre_slice : slice h' (iterPreState (T := T) U_step ψ_step q₀ x s) =
              if ∀ j : Fin K, s ≤ j.val → h' j = q₀ then
                (∏ j ∈ Finset.univ.filter (fun j : Fin K => j.val < s),
                  (run (U_step j h') (ψ_step j h') x T).ofLp (QueryBasis.equiv (h' j))) •
                  ket (QueryBasis.equiv q₀)
              else 0 := by
            ext ⟨i', b', w'⟩
            rw [slice_apply]
            by_cases hall : ∀ j : Fin K, s ≤ j.val → h' j = q₀
            · rw [ite_eq_left hall]
              dsimp only [iterPreState]
              by_cases hq : (⟨i', b', w'⟩ : QueryBasis N W) = q₀
              · rw [ite_eq_left ⟨hq, hall⟩]
                cases hq
                simp
              · rw [ite_eq_right (fun h => hq h.1)]
                have hne : (i', b', w') ≠ (q₀.index, q₀.ctrl, q₀.work) := fun he => by
                  apply hq
                  rcases q₀ with ⟨i₀, b₀, w₀⟩
                  obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj he
                  rfl
                simp [ket_apply, hne]
            · rw [ite_eq_right hall]
              dsimp only [iterPreState]
              rw [ite_eq_right (fun h => hall h.2)]
              rfl
          rw [hpre_slice]
          split_ifs
          · rw [map_smul]
            simp only [iterPrep, LinearIsometry.coe_comp, Function.comp_apply,
              unitaryMapUnit_apply _ _ (norm_ket _) (hψ_step sFin h'), run]
          · simp
        | succ r ihr =>
          intro h'
          have hltKT : s * T + (r + 1) < K * T := by
            calc s * T + (r + 1) < s * T + T := by omega
              _ = (s + 1) * T := by ring
              _ ≤ K * T := Nat.mul_le_mul_right T hs
          have hdiv : (s * T + (r + 1)) / T = s := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt hr,
              zero_add]
          have hmod : (s * T + (r + 1)) % T = r + 1 := by
            rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
          have hstep_eq : alg (s * T + (r + 1)) =
              controlled fun h'' => U_step sFin h'' (r + 1) := by
            have hne0 : s * T + (r + 1) ≠ 0 := by omega
            have hmodne : (s * T + (r + 1)) % T ≠ 0 := by omega
            simp only [alg, iterComp, hK, hne0, hltKT, hmodne, ↓reduceDIte]
            have hfin : (⟨(s * T + (r + 1)) / T, (Nat.div_lt_iff_lt_mul hT).mpr hltKT⟩ : Fin K) =
                sFin := Fin.ext hdiv
            rw [hfin, hmod]
          rw [show s * T + (r + 1) = (s * T + r) + 1 by omega, run,
            show s * T + r + 1 = s * T + (r + 1) by omega, hstep_eq, slice_controlled,
            slice_phaseOracle, ihr (by omega) h']
          split_ifs
          · simp only [map_smul, run]
          · simp
      have hsucc_eq : (s + 1) * T = (s * T + (T - 1)) + 1 := by
        have : (s + 1) * T = s * T + T := by ring
        omega
      have hbefore : ∀ h' : Fin K → QueryBasis N W,
          slice h' ((controlled fun h'' => U_step sFin h'' T)
            (phaseOracle x (run alg (iterCompInit K q₀) x (s * T + (T - 1))))) =
            if ∀ j : Fin K, s ≤ j.val → h' j = q₀ then
              (∏ j ∈ Finset.univ.filter (fun j : Fin K => j.val < s),
                (run (U_step j h') (ψ_step j h') x T).ofLp (QueryBasis.equiv (h' j))) •
                run (U_step sFin h') (ψ_step sFin h') x T
            else 0 := by
        intro h'
        rw [slice_controlled, slice_phaseOracle, hinner (T - 1) (by omega) h']
        split_ifs
        · rw [map_smul, map_smul]
          congr 1
          have hT' : T = (T - 1) + 1 := by omega
          conv_rhs => rw [hT', run]
          rw [← hT']
        · simp
      have hswap_eq : permute (swapSlot sFin) ((controlled fun h'' => U_step sFin h'' T)
          (phaseOracle x (run alg (iterCompInit K q₀) x (s * T + (T - 1))))) =
          iterPreState (T := T) U_step ψ_step q₀ x (s + 1) := by
        ext ⟨i', b', w', h'⟩
        set hupd := Function.update h' sFin ⟨i', b', w'⟩
        have hval := congrArg (fun φ => φ.ofLp (QueryBasis.equiv (h' sFin))) (hbefore hupd)
        simp only [permute_apply, swapSlot, Equiv.coe_fn_symm_mk]
        change (slice hupd ((controlled fun h'' => U_step sFin h'' T)
            (phaseOracle x (run alg (iterCompInit K q₀) x (s * T + (T - 1)))))).ofLp
              (QueryBasis.equiv (h' sFin)) = _
        rw [hval]
        have hcond_iff : (∀ j : Fin K, s ≤ j.val → hupd j = q₀) ↔
            (⟨i', b', w'⟩ : QueryBasis N W) = q₀ ∧ ∀ j : Fin K, s + 1 ≤ j.val → h' j = q₀ := by
          constructor
          · intro hall
            refine ⟨?_, fun j hj => ?_⟩
            · simpa [hupd] using hall sFin (le_refl s)
            · have hne : j ≠ sFin := fun hje => by
                have := congrArg Fin.val hje; dsimp [sFin] at this; omega
              simpa [hupd, Function.update_of_ne hne] using hall j (by omega)
          · rintro ⟨hq, hall⟩ j hj
            by_cases hjs : j = sFin
            · subst hjs; simpa [hupd] using hq
            · have hj' : s + 1 ≤ j.val := by
                have : j.val ≠ s := fun hv => hjs (Fin.ext hv)
                omega
              simpa [hupd, Function.update_of_ne hjs] using hall j hj'
        have hagree : ∀ j : Fin K, j < sFin → hupd j = h' j := fun j hj =>
          Function.update_of_ne (ne_of_lt hj) _ _
        have hstep_eq : U_step sFin hupd = U_step sFin h' ∧ ψ_step sFin hupd = ψ_step sFin h' :=
          hcausal sFin hupd h' hagree
        have hprod_eq : (∏ j ∈ Finset.univ.filter (fun j : Fin K => j.val < s),
            (run (U_step j hupd) (ψ_step j hupd) x T).ofLp (QueryBasis.equiv (hupd j))) =
            ∏ j ∈ Finset.univ.filter (fun j : Fin K => j.val < s),
              (run (U_step j h') (ψ_step j h') x T).ofLp (QueryBasis.equiv (h' j)) := by
          refine Finset.prod_congr rfl fun j hj => ?_
          have hjs : j < sFin := (mem_filter.mp hj).2
          have hc := hcausal j hupd h' (fun k hk => hagree k (hk.trans hjs))
          rw [hc.1, hc.2, hagree j hjs]
        have hfilt_succ : Finset.univ.filter (fun j : Fin K => j.val < s + 1) =
            insert sFin (Finset.univ.filter (fun j : Fin K => j.val < s)) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_insert]
          constructor
          · intro hj
            by_cases hje : j.val = s
            · exact Or.inl (Fin.ext hje)
            · exact Or.inr (by omega)
          · rintro (rfl | hj)
            · exact Nat.lt_succ_self s
            · omega
        have hsnotmem : sFin ∉ Finset.univ.filter (fun j : Fin K => j.val < s) := by
          simp [sFin]
        dsimp only [iterPreState]
        by_cases hc : (⟨i', b', w'⟩ : QueryBasis N W) = q₀ ∧
            ∀ j : Fin K, s + 1 ≤ j.val → h' j = q₀
        · have hc' : ∀ j : Fin K, s ≤ j.val → hupd j = q₀ := hcond_iff.mpr hc
          rw [ite_eq_left hc', ite_eq_left hc]
          simp only [PiLp.smul_apply, smul_eq_mul, hprod_eq, hstep_eq.1, hstep_eq.2, hfilt_succ,
            Finset.prod_insert hsnotmem, mul_comm]
        · have hc' : ¬ ∀ j : Fin K, s ≤ j.val → hupd j = q₀ := fun h => hc (hcond_iff.mp h)
          rw [ite_eq_right hc', ite_eq_right hc]
          rfl
      have hne0 : (s + 1) * T ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero s) hT.ne'
      have hdiv : ((s + 1) * T) / T = s + 1 := Nat.mul_div_cancel (s + 1) hT
      have hmod : ((s + 1) * T) % T = 0 := Nat.mul_mod_left (s + 1) T
      by_cases hs1 : s + 1 < K
      · have hltKT : (s + 1) * T < K * T := Nat.mul_lt_mul_of_pos_right hs1 hT
        have halg_eq : alg ((s + 1) * T) =
            (controlled fun h' => iterPrep U_step ψ_step q₀ ⟨s + 1, hs1⟩ h').comp
              ((permute (swapSlot sFin)).toLinearIsometry.comp
                (controlled fun h' => U_step sFin h' T)) := by
          simp only [alg, iterComp, hK, hne0, hltKT, hmod, ↓reduceDIte]
          have hfin1 : (⟨((s + 1) * T) / T, (Nat.div_lt_iff_lt_mul hT).mpr hltKT⟩ : Fin K) =
              ⟨s + 1, hs1⟩ := Fin.ext hdiv
          have hfin2 : (⟨((s + 1) * T) / T - 1, by omega⟩ : Fin K) = sFin :=
            Fin.ext (by dsimp [sFin]; omega)
          rw [hfin1, hfin2]
        rw [hsucc_eq, run, ← hsucc_eq, halg_eq]
        simp only [hs1, ↓reduceDIte, LinearIsometry.coe_comp, Function.comp_apply,
          LinearIsometryEquiv.coe_toLinearIsometry]
        exact congrArg (controlled fun h' => iterPrep U_step ψ_step q₀ ⟨s + 1, hs1⟩ h')
          hswap_eq
      · have hs1eq : s + 1 = K := by omega
        have hkeq : (s + 1) * T = K * T := by rw [hs1eq]
        have hne0' : K * T ≠ 0 := by rw [← hkeq]; exact hne0
        have halg_eq : alg ((s + 1) * T) =
            (permute (swapSlot sFin)).toLinearIsometry.comp
              (controlled fun h' => U_step sFin h' T) := by
          simp only [alg, iterComp, hK, hkeq, hne0', lt_irrefl, ↓reduceDIte, ↓reduceIte]
          have hfin : (⟨K - 1, by omega⟩ : Fin K) = sFin := Fin.ext (by dsimp [sFin]; omega)
          rw [hfin]
        rw [hsucc_eq, run, ← hsucc_eq, halg_eq]
        simp only [hs1, ↓reduceDIte, LinearIsometry.coe_comp, Function.comp_apply,
          LinearIsometryEquiv.coe_toLinearIsometry]
        exact hswap_eq
  have hfinal := hinv K (le_refl K)
  simp only [lt_irrefl K, ↓reduceDIte] at hfinal
  rw [hfinal]
  dsimp only [iterPreState]
  have hvac : ∀ j : Fin K, K ≤ j.val → h j = q₀ := fun j hj => absurd j.isLt (not_lt_of_ge hj)
  have hfilt_all : Finset.univ.filter (fun j : Fin K => j.val < K) = Finset.univ := by
    ext j; simp
  by_cases hq : (⟨i, b, w⟩ : QueryBasis N W) = q₀
  · rw [ite_eq_left ⟨hq, hvac⟩, ite_eq_left hq, hfilt_all]
  · rw [ite_eq_right (fun h => hq h.1), ite_eq_right hq]

/-- Exact transcript probability law for `iterComp`: the probability that the recorded transcript
`h : Fin K → QueryBasis N W` satisfies `P h` equals the sum over `h` with `P h` of the product
of single-stage transition probabilities. -/
theorem measureProb_run_iterComp (K T : ℕ) (hT : 0 < T)
    (U_step : Fin K → (Fin K → QueryBasis N W) → ℕ → State N W →ₗᵢ[ℂ] State N W)
    (ψ_step : Fin K → (Fin K → QueryBasis N W) → State N W)
    (hψ_step : ∀ s h, ‖ψ_step s h‖ = 1)
    (hcausal : ∀ (s : Fin K) (h₁ h₂ : Fin K → QueryBasis N W),
      (∀ j : Fin K, j < s → h₁ j = h₂ j) →
        U_step s h₁ = U_step s h₂ ∧ ψ_step s h₁ = ψ_step s h₂)
    (q₀ : QueryBasis N W) (x : Fin N → Bool)
    (P : (Fin K → QueryBasis N W) → Prop) [DecidablePred P] :
    measureProb (run (iterComp K T hT U_step ψ_step q₀) (iterCompInit K q₀) x (K * T))
        (Finset.univ.filter fun p : Fin N × Bool × (W × (Fin K → QueryBasis N W)) => P p.2.2.2) =
      ∑ h ∈ Finset.univ.filter P,
        ∏ j : Fin K,
          ‖(run (U_step j h) (ψ_step j h) x T).ofLp (QueryBasis.equiv (h j))‖ ^ 2 := by
  classical
  rw [measureProb_eq_sum_slice]
  have hslice : ∀ h : Fin K → QueryBasis N W,
      measureProb (slice h (run (iterComp K T hT U_step ψ_step q₀)
          (iterCompInit K q₀) x (K * T)))
        (Finset.univ.filter fun p : Fin N × Bool × W =>
          (p.1, p.2.1, p.2.2, h) ∈
            Finset.univ.filter fun q : Fin N × Bool × (W × (Fin K → QueryBasis N W)) =>
              P q.2.2.2) =
      if P h then
        ∏ j : Fin K,
          ‖(run (U_step j h) (ψ_step j h) x T).ofLp (QueryBasis.equiv (h j))‖ ^ 2
      else 0 := by
    intro h
    by_cases hP : P h
    · simp only [hP, ↓reduceIte]
      have hfilt : (Finset.univ.filter fun p : Fin N × Bool × W =>
          (p.1, p.2.1, p.2.2, h) ∈
            Finset.univ.filter fun q : Fin N × Bool × (W × (Fin K → QueryBasis N W)) =>
              P q.2.2.2) = Finset.univ := by
        ext p; simp [hP]
      rw [hfilt, measureProb]
      rw [Finset.sum_eq_single (QueryBasis.equiv q₀)]
      · simp only [slice_apply, QueryBasis.equiv_apply,
          run_iterComp K T hT U_step ψ_step hψ_step hcausal q₀ x, ↓reduceIte, norm_prod,
          Finset.prod_pow]
      · rintro ⟨i, b, w⟩ _ hp
        have hne : (⟨i, b, w⟩ : QueryBasis N W) ≠ q₀ := fun he =>
          hp (by rw [← he]; rfl)
        simp only [slice_apply, run_iterComp K T hT U_step ψ_step hψ_step hcausal q₀ x,
          hne, ↓reduceIte, norm_zero, zero_pow two_ne_zero]
      · intro hmem; exact (hmem (mem_univ _)).elim
    · simp only [hP, ↓reduceIte]
      have hfilt : (Finset.univ.filter fun p : Fin N × Bool × W =>
          (p.1, p.2.1, p.2.2, h) ∈
            Finset.univ.filter fun q : Fin N × Bool × (W × (Fin K → QueryBasis N W)) =>
              P q.2.2.2) = ∅ := by
        ext p; simp [hP]
      rw [hfilt, measureProb, sum_empty]
  simp_rw [hslice, ← Finset.sum_filter]

/-- Workspace for `k`-fold repetition of `Cslib.Quantum.orStage M`. -/
abbrev RepeatOrWork (M k : ℕ) :=
  (Unit × Fin (orRange M)) × (Fin k → QueryBasis M (Unit × Fin (orRange M)))

private theorem orRange_pos' (M : ℕ) : 0 < orRange M :=
  Nat.mul_pos (by decide) (Nat.succ_pos _)

/-- Default basis state for `orStage M` when `0 < M`. -/
def orStageDefault {M : ℕ} (hM : 0 < M) : QueryBasis M (Unit × Fin (orRange M)) :=
  ⟨⟨0, hM⟩, false, ((), ⟨0, orRange_pos' M⟩)⟩

/-- `k`-fold repetition of `Cslib.Quantum.orStage M`, using `k * orRange M` queries. -/
noncomputable def repeatOrStage {M : ℕ} (hM : 0 < M) (k : ℕ) :
    ℕ → State M (RepeatOrWork M k) →ₗᵢ[ℂ] State M (RepeatOrWork M k) :=
  iterComp k (orRange M) (orRange_pos' M)
    (fun _ _ => orStage M) (fun _ _ => randomGroverInit M (orRange M)) (orStageDefault hM)

/-- Initial state for `repeatOrStage`. -/
noncomputable def repeatOrStageInit {M : ℕ} (hM : 0 < M) (k : ℕ) :
    State M (RepeatOrWork M k) :=
  iterCompInit k (orStageDefault hM)

/-- `repeatOrStageInit` is a unit vector. -/
theorem norm_repeatOrStageInit {M : ℕ} (hM : 0 < M) (k : ℕ) :
    ‖repeatOrStageInit hM k‖ = 1 :=
  norm_iterCompInit k (orStageDefault hM)

/-- Acceptance predicate for `repeatOrStage`: at least one of the `k` stages produced control bit
`true`. -/
def repeatOrStageAccept {M k : ℕ} (h : Fin k → QueryBasis M (Unit × Fin (orRange M))) : Bool :=
  decide (∃ j : Fin k, (h j).ctrl = true)

/-- Exact acceptance probability of `repeatOrStage`: `1 - (1 - P)^k` where `P` is the single-stage
success probability of `orStage M`. -/
theorem measureProb_run_repeatOrStage {M : ℕ} (hM : 0 < M) (k : ℕ) (x : Fin M → Bool) :
    measureProb (run (repeatOrStage hM k) (repeatOrStageInit hM k) x (k * orRange M))
        (Finset.univ.filter fun p : Fin M × Bool × RepeatOrWork M k =>
          repeatOrStageAccept p.2.2.2 = true) =
      1 - (1 - measureProb (run (orStage M) (randomGroverInit M (orRange M)) x (orRange M))
        (Finset.univ.filter fun q : Fin M × Bool × (Unit × Fin (orRange M)) =>
          q.2.1 = true)) ^ k := by
  classical
  set ψF := run (orStage M) (randomGroverInit M (orRange M)) x (orRange M)
  set S_acc : Finset (Fin M × Bool × (Unit × Fin (orRange M))) :=
    Finset.univ.filter fun q => q.2.1 = true
  have hnormF : ‖ψF‖ = 1 := by
    rw [norm_run, norm_randomGroverInit hM (orRange_pos' M)]
  have hsum_rej : (∑ q ∈ Finset.univ.filter
      (fun q : QueryBasis M (Unit × Fin (orRange M)) => q.ctrl ≠ true),
      ‖ψF.ofLp (QueryBasis.equiv q)‖ ^ 2) = 1 - measureProb ψF S_acc := by
    rw [← one_pow 2, ← hnormF, ← measureProb_compl ψF S_acc, measureProb]
    refine Finset.sum_bij' (fun q _ => QueryBasis.equiv q)
      (fun p _ => QueryBasis.equiv.symm p)
      (fun q hq => by
        simp only [mem_compl, mem_filter, mem_univ, true_and, S_acc] at hq ⊢
        exact hq)
      (fun p hp => by
        simp only [mem_compl, mem_filter, mem_univ, true_and, S_acc] at hp ⊢
        exact hp)
      (fun q _ => QueryBasis.equiv.symm_apply_apply q)
      (fun p _ => QueryBasis.equiv.apply_symm_apply p)
      (fun _ _ => rfl)
  have hcompl_set : (Finset.univ.filter fun p : Fin M × Bool × RepeatOrWork M k =>
      repeatOrStageAccept p.2.2.2 = true)ᶜ =
      Finset.univ.filter fun p : Fin M × Bool × RepeatOrWork M k =>
        ∀ j : Fin k, (p.2.2.2 j).ctrl ≠ true := by
    ext p
    simp [repeatOrStageAccept]
  have htot : ‖run (repeatOrStage hM k) (repeatOrStageInit hM k) x (k * orRange M)‖ = 1 := by
    rw [norm_run, repeatOrStageInit, norm_iterCompInit]
  have hrej_prob : measureProb (run (repeatOrStage hM k) (repeatOrStageInit hM k) x (k * orRange M))
      (Finset.univ.filter fun p : Fin M × Bool × RepeatOrWork M k =>
        ∀ j : Fin k, (p.2.2.2 j).ctrl ≠ true) = (1 - measureProb ψF S_acc) ^ k := by
    have hiter := measureProb_run_iterComp k (orRange M) (orRange_pos' M)
      (fun _ _ => orStage M) (fun _ _ => randomGroverInit M (orRange M))
      (fun _ _ => norm_randomGroverInit hM (orRange_pos' M))
      (fun _ _ _ _ => ⟨rfl, rfl⟩) (orStageDefault hM) x
      (fun h => ∀ j : Fin k, (h j).ctrl ≠ true)
    rw [repeatOrStage, repeatOrStageInit]
    have hlhs_eq : measureProb (run (iterComp k (orRange M) (orRange_pos' M) (fun _ _ => orStage M)
          (fun _ _ => randomGroverInit M (orRange M)) (orStageDefault hM))
          (iterCompInit k (orStageDefault hM)) x (k * orRange M))
        (Finset.univ.filter fun p : Fin M × Bool × RepeatOrWork M k =>
          ∀ j : Fin k, (p.2.2.2 j).ctrl ≠ true) =
        ∑ h ∈ Finset.univ.filter (fun h : Fin k → QueryBasis M (Unit × Fin (orRange M)) =>
          ∀ j : Fin k, (h j).ctrl ≠ true),
          ∏ j : Fin k, ‖ψF.ofLp (QueryBasis.equiv (h j))‖ ^ 2 := by
      convert hiter
    rw [hlhs_eq]
    set F : Finset (QueryBasis M (Unit × Fin (orRange M))) :=
      Finset.univ.filter fun q => q.ctrl ≠ true
    have hprod_sum : (∏ _j : Fin k, ∑ q : QueryBasis M (Unit × Fin (orRange M)),
        if q ∈ F then ‖ψF.ofLp (QueryBasis.equiv q)‖ ^ 2 else 0) =
        ∑ h : Fin k → QueryBasis M (Unit × Fin (orRange M)),
          ∏ j : Fin k, if h j ∈ F then ‖ψF.ofLp (QueryBasis.equiv (h j))‖ ^ 2 else 0 :=
      Fintype.prod_sum fun _ q => if q ∈ F then ‖ψF.ofLp (QueryBasis.equiv q)‖ ^ 2 else 0
    have hlhs : (∏ _j : Fin k, ∑ q : QueryBasis M (Unit × Fin (orRange M)),
        if q ∈ F then ‖ψF.ofLp (QueryBasis.equiv q)‖ ^ 2 else 0) =
        (1 - measureProb ψF S_acc) ^ k := by
      simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hsum_rej,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← hlhs, hprod_sum, Finset.sum_filter]
    refine sum_congr rfl fun h _ => ?_
    by_cases hall : ∀ j : Fin k, (h j).ctrl ≠ true
    · rw [ite_eq_left hall]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hj : h j ∈ F := mem_filter.mpr ⟨mem_univ _, hall j⟩
      simp [hj]
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have hnot : h j₀ ∉ F := by simp [F, hj₀]
      symm
      exact Finset.prod_eq_zero (mem_univ j₀) (by simp [hnot])
  have hmc := measureProb_compl
    (run (repeatOrStage hM k) (repeatOrStageInit hM k) x (k * orRange M))
    (Finset.univ.filter fun p : Fin M × Bool × RepeatOrWork M k =>
      repeatOrStageAccept p.2.2.2 = true)
  rw [hcompl_set, hrej_prob, htot, one_pow] at hmc
  linarith

/-- One-sided error bound for `repeatOrStage`: accepts with probability `0` when `x` is all-false,
and with probability at least `1 - (9 / 16) ^ k` whenever `∃ i, x i = true`. -/
theorem repeatOrStage_spec {M : ℕ} (hM : 0 < M) (k : ℕ) (x : Fin M → Bool) :
    ((∀ i, x i = false) →
      measureProb (run (repeatOrStage hM k) (repeatOrStageInit hM k) x (k * orRange M))
        (Finset.univ.filter fun p : Fin M × Bool × RepeatOrWork M k =>
          repeatOrStageAccept p.2.2.2 = true) = 0) ∧
    ((∃ i, x i = true) →
      1 - (9 / 16 : ℝ) ^ k ≤
        measureProb (run (repeatOrStage hM k) (repeatOrStageInit hM k) x (k * orRange M))
          (Finset.univ.filter fun p : Fin M × Bool × RepeatOrWork M k =>
            repeatOrStageAccept p.2.2.2 = true)) := by
  rw [measureProb_run_repeatOrStage hM k x, measureProb_run_orStage hM x]
  set a := ∑ i with x i = true, regProb (run (randomGrover M (orRange M))
    (randomGroverInit M (orRange M)) x (orRange M - 1)) i
  have ha1 : a ≤ 1 := by
    simpa only [measureProb_univ, norm_run, norm_randomGroverInit hM (orRange_pos' M), one_pow,
      measureProb_run_orStage hM] using measureProb_le_measureProb_univ
        (run (orStage M) (randomGroverInit M (orRange M)) x (orRange M))
        (Finset.univ.filter fun (_, b, _) => b = true)
  constructor
  · intro hall
    have ha0 : a = 0 := sum_eq_zero fun i hi => by
      have h1 := (mem_filter.mp hi).2
      have h2 := hall i
      simp [h2] at h1
    simp [ha0]
  · intro hx
    have h7 : (7 / 16 : ℝ) ≤ a :=
      (by norm_num : (7 / 16 : ℝ) ≤ 1 / 2 - 1 / (4 * 4)).trans <|
        le_sum_regProb_run_randomGrover hM (m := orRange M) (by norm_num)
          (by
            have h' : (M : ℝ) ≤ ((Nat.sqrt M + 1 : ℕ) : ℝ) ^ 2 := by
              exact_mod_cast (Nat.lt_succ_sqrt' M).le
            calc (4 : ℝ) ^ 2 * M ≤ 4 ^ 2 * ((Nat.sqrt M + 1 : ℕ) : ℝ) ^ 2 := by gcongr
              _ = (orRange M : ℝ) ^ 2 := by simp only [orRange, Nat.cast_mul, Nat.cast_ofNat]; ring)
          x hx
    have hpow : (1 - a) ^ k ≤ (9 / 16 : ℝ) ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) k
    linarith

end IterativeComposition

end Papers.arxiv_2111_12900
