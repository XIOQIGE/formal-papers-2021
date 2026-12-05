module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew M. Mironov, "Verification of MPI
   programs", arXiv:2110.08537, https://arxiv.org/abs/2110.08537. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08537.Invariants
import Mathlib.Algebra.BigOperators.Fin

/-!
# Deadlock Freedom (Theorem 3), Termination (Theorem 4), and Matrix-Multiplication Correctness

This module proves the main verification theorems of Section 5.2 of `arXiv:2110.08537` for both
the augmented DP `matMulAugDP` and the unaugmented MPI DP `matMulDP`, together with explicit
counterexamples documenting the boundary hypotheses noted in `README.md` (`## Formalization Notes`)
and a concrete nontrivial `2 × 2` matrix multiplication witness over `ℤ`.

## Main results

- `theorem3_no_deadlock_aug`, `theorem3_no_deadlock`: **Theorem 3**,
  absence of deadlocks in reachable states when `1 ≤ n`.
- `theorem4_boundedUpTo_aug`, `theorem4_bounded_aug`, `theorem4_terminating_aug`,
  `theorem4_no_omegaExecution_aug`, `theorem4_step_bound`, `theorem4_boundedUpTo`,
  `theorem4_bounded`, `theorem4_terminating`, `theorem4_no_omegaExecution`: **Theorem 4**,
  finite termination and explicit step bound
  `4 * N + 3 * n + min n N + 3` for all `n : ℕ`.
- `matmul_spec_terminal_aug`, `matmul_spec_terminal`, `matmul_canReach_terminal_aug`,
  `matmul_canReach_terminal`, `matmul_matrix_correctness`: final specification correctness,
  proving `C_j = A_j B` for all `j ∈ {1, ..., N}` and
  `C = A * B` in Mathlib's `Matrix` type.
- `counterexample_zero_workers_theorem2_4`, `counterexample_zero_workers_deadlock`:
  explicit `n = 0, N = 1` counterexamples showing why `1 ≤ n` is needed for Theorem 2(4) and
  Theorem 3.
- `counterexample_shutdown_beta_overlap`: explicit `n = 2, N = 1` counterexample showing that
  during the shutdown phase (`at_{P_0} = 3`) worker 2 inserts `0` into `β` while `0 ∈ β`.
- `nonvacuity_matmul_2x2_execution`: concrete nontrivial `2 × 2` integer matrix multiplication
  witness executing from initial to terminal state with `C = A * B`.
-/

namespace Papers.arxiv_2110_08537

public section

universe u

section Theorem3

variable {R : Type u} [Semiring R] {L M n : ℕ}

/-- **Theorem 3** (`\label{d2e2132q}`, augmented model): when there is at least one worker
(`1 ≤ n`), no reachable state of `matMulAugDP` is a deadlock. -/
theorem theorem3_no_deadlock_aug (hn : 1 ≤ n) {s : MMState R L M n}
    (hreach : (matMulAugDP R L M n).Reachable s) :
    ¬ (matMulAugDP R L M n).IsDeadlock s := by
  rw [DistProcess.isDeadlock_iff]
  rintro ⟨hnonterm, hnotr⟩
  have hnostep : ∀ s', ¬ MatMulAugStep s s' := fun s' hstep ↦ by
    obtain ⟨μ, htr⟩ := (matMulAugDP_unlabelledTr_iff s s').mpr hstep
    exact hnotr μ s' htr
  rcases fullInv_reachable hreach with h1 | h2
  · have hlt := h1.at0_lt
    rcases hv : at0 s with ⟨v, hvlt⟩
    match v with
    | 0 =>
      have hat0 : at0 s = 0 := by rw [hv]; rfl
      rcases le_or_gt (iVal s) (min (nWorkersVar s) (nRows s)) with hle | hgt
      · exact hnostep _ (MatMulAugStep.m00 hat0 hle rfl)
      · exact hnostep _ (MatMulAugStep.m01 hat0 hgt rfl)
    | 1 =>
      have hat0 : at0 s = 1 := by rw [hv]; rfl
      rcases lt_or_ge (kVal s) (nRows s) with hklt | hkge
      · cases hc0 : s.chan (.indexed 0) with
        | cons m rest =>
          obtain ⟨idx, r, _, _, rfl⟩ :=
            h1.managerChan_spec m (by rw [hc0]; exact List.mem_cons_self)
          exact hnostep _ (MatMulAugStep.m12 hat0 hklt _ _ _ rest hc0 rfl)
        | nil =>
          have hki : kVal s < iVal s - 1 := h1.at0_one_lt hn hat0 hklt
          have hcard : (gamma s).card < (Finset.Icc 1 (iVal s - 1)).card := by
            rw [h1.gamma_card, Nat.card_Icc]; omega
          obtain ⟨j, hjIcc, hjnotγ⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
          have hjrange : 1 ≤ j ∧ j < iVal s := by
            have := Finset.mem_Icc.mp hjIcc; have := h1.iVal_pos; omega
          have hrt := h1.rowTokens_eq j
          simp only [hjrange, and_self, ↓reduceIte] at hrt
          rcases rowTokens_eq_one_cases hrt with ⟨r, hr⟩ | ⟨r, h1r, _⟩ | hc0_mem | hγ_mem
          · have hne_nil : s.chan (.indexed (r.val + 1)) ≠ [] := by
              obtain ⟨m, hm, _⟩ := (mem_chanTags_iff _ _ _).mp hr
              intro hnil; simp [hnil] at hm
            have hsp := h1.workerChan_spec r
            have hα_mem : r.val + 1 ∈ alpha s := by
              by_contra hnot; simp only [hnot, ↓reduceIte] at hsp; exact hne_nil hsp
            simp only [hα_mem, ↓reduceIte] at hsp
            obtain ⟨idx, _, _, hchW⟩ := hsp
            have hne1 : atW s r ≠ 1 := fun h1r ↦
              workerTokens_alpha_atW_false (h1.workerTokens_le r) hα_mem h1r
            have hne2 := h1.atW_ne_two r
            have hatW0 : atW s r = 0 := by
              rcases hwr : atW s r with ⟨w, hwlt⟩
              match w with
              | 0 => rfl
              | 1 => exact absurd (by rw [hwr]; rfl) hne1
              | 2 => exact absurd (by rw [hwr]; rfl) hne2
            exact hnostep _ (MatMulAugStep.w01 r hatW0 _ _ [] hchW rfl)
          · have hj1 := (h1.workerActive_spec r h1r).1
            exact hnostep _ (MatMulAugStep.w10 r h1r (by omega) rfl)
          · obtain ⟨m, hm, _⟩ := (mem_chanTags_iff _ _ _).mp hc0_mem
            simp [hc0] at hm
          · exact absurd hγ_mem hjnotγ
      · exact hnostep _ (MatMulAugStep.m13 hat0 hkge rfl)
    | 2 =>
      have hat0 : at0 s = 2 := by rw [hv]; rfl
      rcases le_or_gt (iVal s) (nRows s) with hle | hgt
      · exact hnostep _ (MatMulAugStep.m21Le hat0 hle rfl)
      · exact hnostep _ (MatMulAugStep.m21Gt hat0 hgt rfl)
    | _ + 3 => rw [hv] at hlt; simp at hlt
  · have hge := h2.at0_ge
    rcases hv : at0 s with ⟨v, hvlt⟩
    match v with
    | 0 => rw [hv] at hge; simp at hge
    | 1 => rw [hv] at hge; simp at hge
    | 2 => rw [hv] at hge; simp at hge
    | 3 =>
      have hat0 : at0 s = 3 := by rw [hv]; rfl
      rcases le_or_gt (lVal s) (nWorkersVar s) with hle | hgt
      · exact hnostep _ (MatMulAugStep.m33 hat0 hle rfl)
      · exact hnostep _ (MatMulAugStep.m34 hat0 hgt rfl)
    | 4 =>
      have hat0 : at0 s = 4 := by rw [hv]; rfl
      have hl_eq : lVal s = n + 1 := h2.at0_four_l hat0
      rw [matMulAugDP_isTerminal_iff] at hnonterm
      have hex : ∃ r : Fin n, atW s r ≠ 2 := by
        by_contra hall
        push Not at hall
        exact hnonterm ⟨hat0, hall⟩
      obtain ⟨r, hne2⟩ := hex
      have hsent := h2.worker_sent r (by have := r.isLt; omega)
      rcases hsent with ⟨h0, hch⟩ | ⟨h1r, hj0, _⟩ | ⟨h2r, _⟩
      · exact hnostep _ (MatMulAugStep.w01 r h0 none 0 [] hch rfl)
      · exact hnostep _ (MatMulAugStep.w12 r h1r hj0 rfl)
      · exact hne2 h2r

/-- **Theorem 3** (`\label{d2e2132q}`, unaugmented model `matMulDP`): when `1 ≤ n`, no reachable
state of the unaugmented matrix multiplication distributed process is a deadlock. -/
theorem theorem3_no_deadlock (hn : 1 ≤ n) {s : MMState R L M n}
    (hreach : (matMulDP R L M n).Reachable s) :
    ¬ (matMulDP R L M n).IsDeadlock s :=
  (matMul_auxExtension R L M n).no_deadlock
    (fun _ hr ↦ theorem3_no_deadlock_aug hn hr) s hreach

end Theorem3

section Theorem4

variable {R : Type u} [Semiring R] {L M n : ℕ}

/-- Input variable `nRows` is preserved by every transition of `matMulAugDP`. -/
theorem nRows_preserved_tr_aug {s s' : MMState R L M n}
    {μ : DPLabel _ (matMulAugDP R L M n)}
    (htr : (matMulAugDP R L M n).lts.Tr s μ s') : nRows s' = nRows s := by
  have hstep := (matMulAugDP_unlabelledTr_iff s s').mp ⟨μ, htr⟩
  cases hstep <;> (subst_vars; simp [ProcessState.mk_val_update, ProcessState.mk_chan_update])

/-- Along any multistep execution of `matMulAugDP` from a `FullInv` state, `FullInv` and `nRows`
are preserved and `totalSteps` increases by exactly the number of transitions `μs.length`. -/
theorem totalSteps_mtr {s₁ s₂ : MMState R L M n}
    {μs : List (DPLabel _ (matMulAugDP R L M n))}
    (hinv : FullInv s₁) (hmtr : (matMulAugDP R L M n).lts.MTr s₁ μs s₂) :
    FullInv s₂ ∧ totalSteps s₂ = totalSteps s₁ + μs.length ∧ nRows s₂ = nRows s₁ := by
  induction hmtr with
  | refl => exact ⟨hinv, by simp, rfl⟩
  | stepL htr _ ih =>
    obtain ⟨hinv', hstep⟩ := fullInv_and_steps_step hinv htr
    obtain ⟨hinv₂, hlen₂, hN₂⟩ := ih hinv'
    have hN' := nRows_preserved_tr_aug htr
    exact ⟨hinv₂, by simp [hlen₂, hstep]; omega, hN₂.trans hN'⟩

/-- Every finite execution of `matMulAugDP` starting from an initial state `s₀` has length at most
`4 * nRows s₀ + 3 * n + min n (nRows s₀) + 3` (valid for all `n : ℕ`). -/
theorem theorem4_step_bound_aug {s₀ s : MMState R L M n}
    {μs : List (DPLabel _ (matMulAugDP R L M n))}
    (hinit : (matMulAugDP R L M n).IsInitial s₀)
    (hmtr : (matMulAugDP R L M n).lts.MTr s₀ μs s) :
    μs.length ≤ 4 * nRows s₀ + 3 * n + min n (nRows s₀) + 3 := by
  obtain ⟨hinv, hlen, hN⟩ := totalSteps_mtr (fullInv_init hinit) hmtr
  have hbound := totalSteps_le_bound hinv
  have h0 := totalSteps_init hinit
  omega

/-- Every finite execution of the unaugmented model `matMulDP` starting from an initial state `s₀`
has length at most `4 * nRows s₀ + 3 * n + min n (nRows s₀) + 3` (valid for all `n : ℕ`). -/
theorem theorem4_step_bound {s₀ s : MMState R L M n}
    {μs : List (DPLabel _ (matMulDP R L M n))}
    (hinit : (matMulDP R L M n).IsInitial s₀)
    (hmtr : (matMulDP R L M n).lts.MTr s₀ μs s) :
    μs.length ≤ 4 * nRows s₀ + 3 * n + min n (nRows s₀) + 3 :=
  (matMul_auxExtension R L M n).bounded_of_init
    (B := fun x ↦ 4 * nRows x + 3 * n + min n (nRows x) + 3)
    (fun s t hag ↦ by
      rw [matMulAugDP_auxVars] at hag
      rw [(auxAgree_nonaux_eq hag).2.2.1])
    (fun _ _ _ h₀ h ↦ theorem4_step_bound_aug h₀ h) s₀ μs s hinit hmtr

private theorem generatedBy_mtr_to_base {State Label : Type*} {lts : Cslib.LTS State Label}
    {s₀ : State} {a b : {s' // lts.CanReach s₀ s'}} {μs : List Label}
    (hmtr : (lts.generatedBy s₀).MTr a μs b) : lts.MTr a.val μs b.val := by
  induction hmtr with
  | refl => exact .refl
  | stepL htr _ ih => exact .stepL htr.2.2 ih

/-- Constructive helper: any LTS satisfying `Cslib.LTS.BoundedUpTo B` is `Cslib.LTS.Terminating`. -/
private theorem terminating_of_boundedUpTo {State Label : Type*} {lts : Cslib.LTS State Label}
    {B : ℕ} (hb : lts.BoundedUpTo B) : lts.Terminating := by
  refine ⟨⟨fun s ↦ ?_⟩⟩
  have hacc : ∀ k (x : State), (∀ μs y, lts.MTr x μs y → μs.length < k) →
      Acc (flip lts.UnlabelledTr) x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      exact absurd (hx [] x .refl) (by simp)
    | succ k ih =>
      intro x hx
      refine Acc.intro x fun y ⟨μ, htr⟩ ↦ ih y fun μs z hmtr ↦ ?_
      have h := hx (μ :: μs) z (.stepL htr hmtr)
      simp only [List.length_cons] at h
      omega
  exact hacc B s (fun μs y hmtr ↦ hb s μs y hmtr)

/-- **Theorem 4** (`\label{d2e24561q}`, Cslib `BoundedUpTo` form for `matMulAugDP`):
the LTS generated by any initial state `s₀` of `matMulAugDP` is strictly bounded in execution
length by `4 * nRows s₀ + 3 * n + min n (nRows s₀) + 4`. -/
theorem theorem4_boundedUpTo_aug {s₀ : MMState R L M n}
    (hinit : (matMulAugDP R L M n).IsInitial s₀) :
    ((matMulAugDP R L M n).lts.generatedBy s₀).BoundedUpTo
      (4 * nRows s₀ + 3 * n + min n (nRows s₀) + 4) := by
  intro a μs b hmtr
  obtain ⟨μs₀, hmtr₀⟩ := a.property
  have hbase := generatedBy_mtr_to_base hmtr
  have hle := theorem4_step_bound_aug hinit (hmtr₀.comp _ hbase)
  rw [List.length_append] at hle
  omega

/-- **Theorem 4** (`\label{d2e24561q}`, Cslib `Bounded` form for `matMulAugDP`). -/
theorem theorem4_bounded_aug {s₀ : MMState R L M n}
    (hinit : (matMulAugDP R L M n).IsInitial s₀) :
    ((matMulAugDP R L M n).lts.generatedBy s₀).Bounded :=
  ⟨⟨_, theorem4_boundedUpTo_aug hinit⟩⟩

/-- **Theorem 4** (`\label{d2e24561q}`, Cslib `Terminating` form for `matMulAugDP`). -/
theorem theorem4_terminating_aug {s₀ : MMState R L M n}
    (hinit : (matMulAugDP R L M n).IsInitial s₀) :
    ((matMulAugDP R L M n).lts.generatedBy s₀).Terminating :=
  terminating_of_boundedUpTo (theorem4_boundedUpTo_aug hinit)

/-- **Theorem 4** (`\label{d2e24561q}`, no infinite execution for `matMulAugDP`):
`matMulAugDP` admits no infinite execution (`Cslib.LTS.OmegaExecution`) from any initial state. -/
theorem theorem4_no_omegaExecution_aug :
    ¬ ∃ ss μs, (matMulAugDP R L M n).IsInitial (ss 0) ∧
      (matMulAugDP R L M n).lts.OmegaExecution ss μs := by
  rintro ⟨ss, μs, hinit, hω⟩
  let B := 4 * nRows (ss 0) + 3 * n + min n (nRows (ss 0)) + 4
  have hmtr := hω.extract_mTr (n := 0) (m := B) (Nat.zero_le B)
  have hle := theorem4_step_bound_aug hinit hmtr
  rw [Cslib.ωSequence.length_extract] at hle
  omega

/-- **Theorem 4** (`\label{d2e24561q}`, Cslib `BoundedUpTo` form for unaugmented `matMulDP`). -/
theorem theorem4_boundedUpTo {s₀ : MMState R L M n}
    (hinit : (matMulDP R L M n).IsInitial s₀) :
    ((matMulDP R L M n).lts.generatedBy s₀).BoundedUpTo
      (4 * nRows s₀ + 3 * n + min n (nRows s₀) + 4) := by
  intro a μs b hmtr
  obtain ⟨μs₀, hmtr₀⟩ := a.property
  have hbase := generatedBy_mtr_to_base hmtr
  have hle := theorem4_step_bound hinit (hmtr₀.comp _ hbase)
  rw [List.length_append] at hle
  omega

/-- **Theorem 4** (`\label{d2e24561q}`, Cslib `Bounded` form for unaugmented `matMulDP`). -/
theorem theorem4_bounded {s₀ : MMState R L M n}
    (hinit : (matMulDP R L M n).IsInitial s₀) :
    ((matMulDP R L M n).lts.generatedBy s₀).Bounded :=
  ⟨⟨_, theorem4_boundedUpTo hinit⟩⟩

/-- **Theorem 4** (`\label{d2e24561q}`, Cslib `Terminating` form for unaugmented `matMulDP`). -/
theorem theorem4_terminating {s₀ : MMState R L M n}
    (hinit : (matMulDP R L M n).IsInitial s₀) :
    ((matMulDP R L M n).lts.generatedBy s₀).Terminating :=
  terminating_of_boundedUpTo (theorem4_boundedUpTo hinit)

/-- **Theorem 4** (`\label{d2e24561q}`, no infinite execution for unaugmented `matMulDP`):
every execution of the unaugmented MPI matrix multiplication model `matMulDP` is finite. -/
theorem theorem4_no_omegaExecution :
    ¬ ∃ ss μs, (matMulDP R L M n).IsInitial (ss 0) ∧
      (matMulDP R L M n).lts.OmegaExecution ss μs :=
  (matMul_auxExtension R L M n).no_omegaExecution theorem4_no_omegaExecution_aug

end Theorem4

section SpecificationCorrectness

variable {R : Type u} [Semiring R] {L M n : ℕ}

/-- Specification correctness at every reachable terminal state of
`matMulAugDP`: for every row `j ∈ {1, ..., N}`, `C_j = A_j B`. -/
theorem matmul_spec_terminal_aug {s : MMState R L M n}
    (hreach : (matMulAugDP R L M n).Reachable s)
    (hterm : (matMulAugDP R L M n).IsTerminal s) :
    ∀ j ∈ Finset.Icc 1 (nRows s), rowC s j = Matrix.vecMul (rowA s j) (matB s) := by
  have hat0 : at0 s = 4 := ((matMulAugDP_isTerminal_iff s).mp hterm).1
  rcases fullInv_reachable hreach with h1 | h2
  · have hlt := h1.at0_lt; rw [hat0] at hlt; simp at hlt
  · exact h2.rowC_complete

/-- Specification correctness at every reachable terminal state of
the unaugmented model `matMulDP`: for every row `j ∈ {1, ..., N}`, `C_j = A_j B`. -/
theorem matmul_spec_terminal {s : MMState R L M n}
    (hreach : (matMulDP R L M n).Reachable s)
    (hterm : (matMulDP R L M n).IsTerminal s) :
    ∀ j ∈ Finset.Icc 1 (nRows s), rowC s j = Matrix.vecMul (rowA s j) (matB s) := by
  obtain ⟨t, htReach, hag⟩ := (matMul_auxExtension R L M n).reachable_lift hreach
  have htTerm := ((matMul_auxExtension R L M n).terminal_iff s t hag).mp hterm
  rw [matMulAugDP_auxVars] at hag
  obtain ⟨hA, hB, hN, _, hC, _, _, _, _, _, _, _, _⟩ := auxAgree_nonaux_eq hag
  intro j hj
  rw [hC, hA, hB]
  exact matmul_spec_terminal_aug htReach htTerm j (by rw [← hN]; exact hj)

/-- Every reachable state of `matMulAugDP` (when `1 ≤ n`) can be extended in finitely many steps to
a terminal state satisfying the specification `\label{sdfvdsgg3r435grasdv}`. -/
theorem matmul_canReach_terminal_aug (hn : 1 ≤ n) {s : MMState R L M n}
    (hreach : (matMulAugDP R L M n).Reachable s) :
    ∃ (sEnd : MMState R L M n) (μs : List (DPLabel _ (matMulAugDP R L M n))),
      (matMulAugDP R L M n).lts.MTr s μs sEnd ∧
      (matMulAugDP R L M n).IsTerminal sEnd ∧
      ∀ j ∈ Finset.Icc 1 (nRows sEnd), rowC sEnd j = Matrix.vecMul (rowA sEnd j) (matB sEnd) := by
  suffices h : ∀ rem (x : MMState R L M n), (matMulAugDP R L M n).Reachable x →
      4 * nRows x + 3 * n + min n (nRows x) + 3 - totalSteps x ≤ rem →
      ∃ (sEnd : MMState R L M n) (μs : List (DPLabel _ (matMulAugDP R L M n))),
        (matMulAugDP R L M n).lts.MTr x μs sEnd ∧ (matMulAugDP R L M n).IsTerminal sEnd by
    obtain ⟨sEnd, μs, hmtr, hterm⟩ := h _ s hreach le_rfl
    have hreachEnd : (matMulAugDP R L M n).Reachable sEnd := by
      rcases (DistProcess.reachable_iff _ _).mp hreach with ⟨s₀, hs₀, μs₀, hmtr₀⟩
      exact (DistProcess.reachable_iff _ _).mpr ⟨s₀, hs₀, μs₀ ++ μs, hmtr₀.comp _ hmtr⟩
    exact ⟨sEnd, μs, hmtr, hterm, matmul_spec_terminal_aug hreachEnd hterm⟩
  intro rem
  induction rem with
  | zero =>
    intro x hx hrem
    by_cases hterm : (matMulAugDP R L M n).IsTerminal x
    · exact ⟨x, [], .refl, hterm⟩
    · have hnd := theorem3_no_deadlock_aug hn hx
      rw [DistProcess.isDeadlock_iff] at hnd
      have hnotAll : ¬ ∀ μ x', ¬ (matMulAugDP R L M n).lts.Tr x μ x' :=
        fun hall ↦ hnd ⟨hterm, hall⟩
      push Not at hnotAll
      obtain ⟨μ, x', htr⟩ := hnotAll
      have hinv := fullInv_reachable hx
      obtain ⟨hinv', hstep⟩ := fullInv_and_steps_step hinv htr
      have hN := nRows_preserved_tr_aug htr
      have hle' := totalSteps_le_bound hinv'
      omega
  | succ rem ih =>
    intro x hx hrem
    by_cases hterm : (matMulAugDP R L M n).IsTerminal x
    · exact ⟨x, [], .refl, hterm⟩
    · have hnd := theorem3_no_deadlock_aug hn hx
      rw [DistProcess.isDeadlock_iff] at hnd
      have hnotAll : ¬ ∀ μ x', ¬ (matMulAugDP R L M n).lts.Tr x μ x' :=
        fun hall ↦ hnd ⟨hterm, hall⟩
      push Not at hnotAll
      obtain ⟨μ, x', htr⟩ := hnotAll
      have hinv := fullInv_reachable hx
      obtain ⟨hinv', hstep⟩ := fullInv_and_steps_step hinv htr
      have hN := nRows_preserved_tr_aug htr
      have hle' := totalSteps_le_bound hinv'
      have hx' : (matMulAugDP R L M n).Reachable x' := by
        rcases (DistProcess.reachable_iff _ _).mp hx with ⟨s₀, hs₀, μs₀, hmtr₀⟩
        exact (DistProcess.reachable_iff _ _).mpr
          ⟨s₀, hs₀, μs₀ ++ [μ], hmtr₀.comp _ (Cslib.LTS.MTr.single _ htr)⟩
      obtain ⟨sEnd, μs, hmtr, htermEnd⟩ := ih x' hx' (by omega)
      exact ⟨sEnd, μ :: μs, .stepL htr hmtr, htermEnd⟩

/-- Every reachable state of the unaugmented model `matMulDP` (when `1 ≤ n`) can be extended in
finitely many steps to a terminal state satisfying `\label{sdfvdsgg3r435grasdv}`. -/
theorem matmul_canReach_terminal (hn : 1 ≤ n) {s : MMState R L M n}
    (hreach : (matMulDP R L M n).Reachable s) :
    ∃ (sEnd : MMState R L M n) (μs : List (DPLabel _ (matMulDP R L M n))),
      (matMulDP R L M n).lts.MTr s μs sEnd ∧
      (matMulDP R L M n).IsTerminal sEnd ∧
      ∀ j ∈ Finset.Icc 1 (nRows sEnd), rowC sEnd j = Matrix.vecMul (rowA sEnd j) (matB sEnd) := by
  obtain ⟨t, htReach, hag⟩ := (matMul_auxExtension R L M n).reachable_lift hreach
  obtain ⟨tEnd, μs', hmtr', htTerm, _⟩ := matmul_canReach_terminal_aug hn htReach
  have hproj : ∀ {x y yEnd : MMState R L M n} {νs : List (DPLabel _ (matMulAugDP R L M n))},
      DistProcess.AuxAgree (matMulAugDP R L M n).auxVars x y →
      (matMulAugDP R L M n).lts.MTr y νs yEnd →
      ∃ (xEnd : MMState R L M n) (μs : List (DPLabel _ (matMulDP R L M n))),
        (matMulDP R L M n).lts.MTr x μs xEnd ∧
        DistProcess.AuxAgree (matMulAugDP R L M n).auxVars xEnd yEnd := by
    intro x y yEnd νs hag0 hmtr0
    induction hmtr0 generalizing x with
    | refl => exact ⟨x, [], .refl, hag0⟩
    | stepL htr _ ih =>
      obtain ⟨μ, xMid, htr', hagMid⟩ := (matMul_auxExtension R L M n).step_proj _ _ _ _ hag0 htr
      obtain ⟨xEnd, μs, hmtr, hagEnd⟩ := ih hagMid
      exact ⟨xEnd, μ :: μs, .stepL htr' hmtr, hagEnd⟩
  obtain ⟨sEnd, μs, hmtr, hagEnd⟩ := hproj hag hmtr'
  have hsTerm := ((matMul_auxExtension R L M n).terminal_iff sEnd tEnd hagEnd).mpr htTerm
  have hreachEnd : (matMulDP R L M n).Reachable sEnd := by
    rcases (DistProcess.reachable_iff _ _).mp hreach with ⟨s₀, hs₀, μs₀, hmtr₀⟩
    exact (DistProcess.reachable_iff _ _).mpr ⟨s₀, hs₀, μs₀ ++ μs, hmtr₀.comp _ hmtr⟩
  exact ⟨sEnd, μs, hmtr, hsTerm, matmul_spec_terminal hreachEnd hsTerm⟩

/-- Input variables `rowA`, `matB`, and `nRows` are preserved along any multistep execution of
`matMulDP`. -/
theorem matmul_inputs_preserved_mtr {s₁ s₂ : MMState R L M n}
    {μs : List (DPLabel _ (matMulDP R L M n))}
    (hmtr : (matMulDP R L M n).lts.MTr s₁ μs s₂) :
    rowA s₂ = rowA s₁ ∧ matB s₂ = matB s₁ ∧ nRows s₂ = nRows s₁ := by
  induction hmtr with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | @stepL a μ b _ _ htr _ ih =>
    have hstep := (matMulDP_unlabelledTr_iff a b).mp ⟨μ, htr⟩
    have h1 : rowA b = rowA a ∧ matB b = matB a ∧ nRows b = nRows a := by
      cases hstep <;> (subst_vars; simp [ProcessState.mk_val_update, ProcessState.mk_chan_update])
    exact ⟨ih.1.trans h1.1, ih.2.1.trans h1.2.1, ih.2.2.trans h1.2.2⟩

/-- End-to-end matrix multiplication correctness (Section 3.4 & Section 5.2, lines 501 & 1416–1417):
for any matrices `A : Matrix (Fin N) (Fin L) R` and `B : Matrix (Fin L) (Fin M) R` encoded in an
initial state `s₀` of `matMulDP`, every terminal state `s` reachable from `s₀` computes the exact
Mathlib matrix product `A * B`. -/
theorem matmul_matrix_correctness {N : ℕ}
    (A : Matrix (Fin N) (Fin L) R) (B : Matrix (Fin L) (Fin M) R)
    {s₀ s : MMState R L M n} {μs : List (DPLabel _ (matMulDP R L M n))}
    (hinit : (matMulDP R L M n).IsInitial s₀)
    (hN : nRows s₀ = N) (hA : ∀ j : Fin N, rowA s₀ (j.val + 1) = A j) (hB : matB s₀ = B)
    (hmtr : (matMulDP R L M n).lts.MTr s₀ μs s)
    (hterm : (matMulDP R L M n).IsTerminal s) :
    Matrix.of (fun (j : Fin N) (c : Fin M) ↦ rowC s (j.val + 1) c) = A * B := by
  obtain ⟨hAs, hBs, hNs⟩ := matmul_inputs_preserved_mtr hmtr
  have hspec :=
    matmul_spec_terminal ((DistProcess.reachable_iff _ _).mpr ⟨s₀, hinit, μs, hmtr⟩) hterm
  ext j c
  simp only [Matrix.of_apply]
  have hjmem : j.val + 1 ∈ Finset.Icc 1 (nRows s) := by
    rw [Finset.mem_Icc, hNs, hN]; exact ⟨by omega, j.isLt⟩
  have hrow := hspec (j.val + 1) hjmem
  have hval := congrFun hrow c
  rw [hAs, hBs, hA j, hB] at hval
  rw [hval, ← vecmat_eq_vecMul, ← mul_row_eq_vecmat]

end SpecificationCorrectness

section InitConstructorAndCounterexamples

/-- Canonical initial state of `matMulDP` / `matMulAugDP` encoding `n` workers, row count `N`,
input rows `A`, and right-hand matrix `B`, with all channels and auxiliary sets empty. -/
@[expose]
def mkInitState {R : Type u} [Semiring R] {L M : ℕ} (n N : ℕ)
    (A : ℕ → Fin L → R) (B : Matrix (Fin L) (Fin M) R) : MMState R L M n where
  val := {
    get := fun {_} x ↦
      match x with
      | .varA => A
      | .varB => B
      | .varN => ⟨N⟩
      | .varn => ⟨n⟩
      | .varC => fun _ _ ↦ 0
      | .varI => ⟨1⟩
      | .varJ => ⟨0⟩
      | .varK => ⟨0⟩
      | .varL => ⟨1⟩
      | .varP => ⟨0⟩
      | .varAt0 => ⟨0⟩
      | .varY _ => none
      | .varJW _ => ⟨0⟩
      | .varAtW _ => ⟨0⟩
      | .varAlpha => ⟨∅⟩
      | .varBeta => ⟨∅⟩
      | .varGamma => ⟨∅⟩
  }
  chan := fun _ ↦ []

@[simp] theorem nRows_mkInitState {R : Type u} [Semiring R] {L M : ℕ} (n N : ℕ)
    (A : ℕ → Fin L → R) (B : Matrix (Fin L) (Fin M) R) : nRows (mkInitState n N A B) = N := rfl
@[simp] theorem nWorkersVar_mkInitState {R : Type u} [Semiring R] {L M : ℕ} (n N : ℕ)
    (A : ℕ → Fin L → R) (B : Matrix (Fin L) (Fin M) R) :
    nWorkersVar (mkInitState n N A B) = n := rfl
@[simp] theorem iVal_mkInitState {R : Type u} [Semiring R] {L M : ℕ} (n N : ℕ)
    (A : ℕ → Fin L → R) (B : Matrix (Fin L) (Fin M) R) : iVal (mkInitState n N A B) = 1 := rfl
@[simp] theorem kVal_mkInitState {R : Type u} [Semiring R] {L M : ℕ} (n N : ℕ)
    (A : ℕ → Fin L → R) (B : Matrix (Fin L) (Fin M) R) : kVal (mkInitState n N A B) = 0 := rfl
@[simp] theorem lVal_mkInitState {R : Type u} [Semiring R] {L M : ℕ} (n N : ℕ)
    (A : ℕ → Fin L → R) (B : Matrix (Fin L) (Fin M) R) : lVal (mkInitState n N A B) = 1 := rfl
@[simp] theorem at0_mkInitState {R : Type u} [Semiring R] {L M : ℕ} (n N : ℕ)
    (A : ℕ → Fin L → R) (B : Matrix (Fin L) (Fin M) R) : at0 (mkInitState n N A B) = 0 := rfl
@[simp] theorem atW_mkInitState {R : Type u} [Semiring R] {L M : ℕ} (n N : ℕ)
    (A : ℕ → Fin L → R) (B : Matrix (Fin L) (Fin M) R) (r : Fin n) :
    atW (mkInitState n N A B) r = 0 := rfl

/-- `mkInitState n N A B` is initial in `matMulDP` whenever `1 ≤ N`. -/
theorem mkInitState_isInitial {R : Type u} [Semiring R] {L M : ℕ} (n N : ℕ) (hN : 1 ≤ N)
    (A : ℕ → Fin L → R) (B : Matrix (Fin L) (Fin M) R) :
    (matMulDP R L M n).IsInitial (mkInitState n N A B) := by
  rw [matMulDP_isInitial_iff]
  exact ⟨fun _ ↦ rfl, hN, rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩

/-- `mkInitState n N A B` is initial in `matMulAugDP` whenever `1 ≤ N`. -/
theorem mkInitState_isInitial_aug {R : Type u} [Semiring R] {L M : ℕ} (n N : ℕ) (hN : 1 ≤ N)
    (A : ℕ → Fin L → R) (B : Matrix (Fin L) (Fin M) R) :
    (matMulAugDP R L M n).IsInitial (mkInitState n N A B) := by
  rw [matMulAugDP_isInitial_iff]
  exact ⟨fun _ ↦ rfl, hN, rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl, rfl, rfl, rfl⟩

/-- **Formalization Note counterexample (`n = 0`, Theorem 2(4))**: under the paper's verbatim
initial condition `φ_{P_0} = (N ≥ 1) ∧ (i = 1) ∧ (k = 0) ∧ (l = 1)` (line 953) without `n ≥ 1`,
the system with `n = 0` workers and `N = 1` reaches a state `s₁` with `at_{P_0}^{s₁} = 1`,
`k^{s₁} = 0 < 1 = N`, and `i^{s₁} - 1 = 0`, refuting literal Theorem 2(4) (`k < i - 1`). -/
theorem counterexample_zero_workers_theorem2_4 (R : Type u) [Semiring R] (L M : ℕ) :
    ∃ s : MMState R L M 0,
      (matMulAugDP R L M 0).Reachable s ∧
      at0 s ≠ 3 ∧ at0 s ≠ 4 ∧ at0 s = 1 ∧ kVal s < nRows s ∧ ¬ (kVal s < iVal s - 1) := by
  let s₀ : MMState R L M 0 := mkInitState 0 1 (fun _ _ ↦ 0) 0
  let s₁ : MMState R L M 0 := s₀.updateVal .varAt0 ⟨1⟩
  have hinit : (matMulAugDP R L M 0).IsInitial s₀ :=
    mkInitState_isInitial_aug 0 1 le_rfl (fun _ _ ↦ 0) 0
  have hstep : MatMulAugStep s₀ s₁ :=
    MatMulAugStep.m01 rfl (by simp [s₀]) rfl
  obtain ⟨μ, htr⟩ := (matMulAugDP_unlabelledTr_iff s₀ s₁).mpr hstep
  have hreach : (matMulAugDP R L M 0).Reachable s₁ :=
    (DistProcess.reachable_iff _ _).mpr ⟨s₀, hinit, [μ], Cslib.LTS.MTr.single _ htr⟩
  have hat0 : at0 s₁ = 1 := by simp [s₁]
  have hk : kVal s₁ = 0 := by simp [s₁, s₀]
  have hN : nRows s₁ = 1 := by simp [s₁, s₀]
  have hi : iVal s₁ = 1 := by simp [s₁, s₀]
  exact ⟨s₁, hreach, by rw [hat0]; decide, by rw [hat0]; decide, hat0, by omega, by omega⟩

/-- **Formalization Note counterexample (`n = 0`, Theorem 3)**: under the paper's verbatim initial
condition without `n ≥ 1`, both `matMulAugDP` and `matMulDP` with `n = 0` workers and `N = 1`
reach a genuine **deadlock** state `s₁` (`at_{P_0}^{s₁} = 1`, `k = 0 < 1 = N`, `[c_0] = []`). -/
theorem counterexample_zero_workers_deadlock (R : Type u) [Semiring R] (L M : ℕ) :
    ∃ s : MMState R L M 0,
      (matMulAugDP R L M 0).Reachable s ∧ (matMulAugDP R L M 0).IsDeadlock s ∧
      (matMulDP R L M 0).Reachable s ∧ (matMulDP R L M 0).IsDeadlock s := by
  let s₀ : MMState R L M 0 := mkInitState 0 1 (fun _ _ ↦ 0) 0
  let s₁ : MMState R L M 0 := s₀.updateVal .varAt0 ⟨1⟩
  have hinitAug := mkInitState_isInitial_aug (R := R) (L := L) (M := M) 0 1 le_rfl (fun _ _ ↦ 0) 0
  have hinitUnaug := mkInitState_isInitial (R := R) (L := L) (M := M) 0 1 le_rfl (fun _ _ ↦ 0) 0
  have hgt0 : iVal s₀ > min (nWorkersVar s₀) (nRows s₀) := by simp [s₀]
  obtain ⟨μAug, htrAug⟩ := (matMulAugDP_unlabelledTr_iff s₀ s₁).mpr
    (MatMulAugStep.m01 rfl hgt0 rfl)
  obtain ⟨μUnaug, htrUnaug⟩ := (matMulDP_unlabelledTr_iff s₀ s₁).mpr
    (MatMulStep.m01 rfl hgt0 rfl)
  have hat0 : at0 s₁ = 1 := by simp [s₁]
  have hk : kVal s₁ = 0 := by simp [s₁, s₀]
  have hN : nRows s₁ = 1 := by simp [s₁, s₀]
  have hch : s₁.chan (.indexed 0) = [] := rfl
  have hdeadAug : (matMulAugDP R L M 0).IsDeadlock s₁ := by
    rw [DistProcess.isDeadlock_iff]
    refine ⟨fun hterm ↦ absurd (((matMulAugDP_isTerminal_iff s₁).mp hterm).1.symm.trans hat0)
      (by decide), fun μ s' htr ↦ ?_⟩
    have hstep := (matMulAugDP_unlabelledTr_iff s₁ s').mp ⟨μ, htr⟩
    cases hstep with
    | m00 h _ _ | m01 h _ _ | m21Gt h _ _ | m21Le h _ _ | m33 h _ _ | m34 h _ _ =>
      exact absurd (hat0.symm.trans h) (by decide)
    | m12 _ _ _ _ _ _ hc _ => rw [hch] at hc; exact List.cons_ne_nil _ _ hc.symm
    | m13 _ hg _ => omega
    | w01 r _ _ _ _ _ _ | w10 r _ _ _ | w12 r _ _ _ => exact Fin.elim0 r
  have hdeadUnaug : (matMulDP R L M 0).IsDeadlock s₁ := by
    rw [DistProcess.isDeadlock_iff]
    refine ⟨fun hterm ↦ absurd (((matMulDP_isTerminal_iff s₁).mp hterm).1.symm.trans hat0)
      (by decide), fun μ s' htr ↦ ?_⟩
    have hstep := (matMulDP_unlabelledTr_iff s₁ s').mp ⟨μ, htr⟩
    cases hstep with
    | m00 h _ _ | m01 h _ _ | m21Gt h _ _ | m21Le h _ _ | m33 h _ _ | m34 h _ _ =>
      exact absurd (hat0.symm.trans h) (by decide)
    | m12 _ _ _ _ _ _ hc _ => rw [hch] at hc; exact List.cons_ne_nil _ _ hc.symm
    | m13 _ hg _ => omega
    | w01 r _ _ _ _ _ _ | w10 r _ _ _ | w12 r _ _ _ => exact Fin.elim0 r
  exact ⟨s₁,
    (DistProcess.reachable_iff _ _).mpr ⟨s₀, hinitAug, [μAug], Cslib.LTS.MTr.single _ htrAug⟩,
    hdeadAug,
    (DistProcess.reachable_iff _ _).mpr ⟨s₀, hinitUnaug, [μUnaug], Cslib.LTS.MTr.single _ htrUnaug⟩,
    hdeadUnaug⟩

/-- **Formalization Note counterexample (Phase-2 `β ⊔ {j_i}` overlap, lines 1262 & 1280–1281)**:
with `n = 2` workers and `N = 1` row, `matMulAugDP` reaches a shutdown-phase state `s` where
worker 1 has already received `(none, 0, 0)` (inserting `0` into `β`) and worker 2 is enabled to
receive `(none, 0, 0)` on `P_2^{0 → 1}` (`β := β ⊔ {j_2}` with `j_2 = 0`) while `0 ∈ β^s`. -/
theorem counterexample_shutdown_beta_overlap (R : Type u) [Semiring R] (L M : ℕ) :
    ∃ s : MMState R L M 2,
      (matMulAugDP R L M 2).Reachable s ∧
      at0 s = 3 ∧ atW s ⟨1, by omega⟩ = 0 ∧
      s.chan (.indexed 2) = [mkWorkerMsg none 0 0] ∧
      0 ∈ beta s := by
  let s₀ : MMState R L M 2 := mkInitState 2 1 (fun _ _ ↦ 0) 0
  have hinit := mkInitState_isInitial_aug (R := R) (L := L) (M := M) 2 1 le_rfl (fun _ _ ↦ 0) 0
  have hreach_step : ∀ {a b : MMState R L M 2},
      (matMulAugDP R L M 2).Reachable a → MatMulAugStep a b →
      (matMulAugDP R L M 2).Reachable b := by
    intro a b ha hst
    obtain ⟨μ, htr⟩ := (matMulAugDP_unlabelledTr_iff a b).mpr hst
    rcases (DistProcess.reachable_iff _ _).mp ha with ⟨x₀, hx₀, μs, hmtr⟩
    exact (DistProcess.reachable_iff _ _).mpr
      ⟨x₀, hx₀, μs ++ [μ], hmtr.comp _ (Cslib.LTS.MTr.single _ htr)⟩
  have hr₀ : (matMulAugDP R L M 2).Reachable s₀ :=
    (DistProcess.reachable_iff _ _).mpr ⟨s₀, hinit, [], .refl⟩
  -- Step 1: m00 sends row 1 to worker 1 (c_1), i: 1 → 2
  let s₁ := ((s₀.updateChan (.indexed 1) [mkWorkerMsg (some (fun _ ↦ 0)) 0 1])
    |>.updateVal .varAlpha ⟨insert 1 ∅⟩
    |>.updateVal .varI ⟨2⟩
    |>.updateVal .varAt0 ⟨0⟩)
  have hr₁ : (matMulAugDP R L M 2).Reachable s₁ :=
    hreach_step hr₀ (MatMulAugStep.m00 rfl (by simp [s₀]) rfl)
  -- Step 2: m01 moves manager 0 → 1 (i = 2 > min 2 1 = 1)
  let s₂ := s₁.updateVal .varAt0 ⟨1⟩
  have hs₁_i : iVal s₁ = 2 := by simp [s₁]
  have hs₁_N : nRows s₁ = 1 := by simp [s₁, s₀]
  have hs₁_n : nWorkersVar s₁ = 2 := by simp [s₁, s₀]
  have hr₂ : (matMulAugDP R L M 2).Reachable s₂ :=
    hreach_step hr₁ (MatMulAugStep.m01 (by simp [s₁]) (by omega) rfl)
  -- Step 3: w01 for worker 0 pops c_1, sets Y_0 = some 0, j_0 = 1, β = {1}, α = ∅, atW 0 = 1
  let r0 : Fin 2 := ⟨0, by omega⟩
  have hs₂_c1 : s₂.chan (.indexed 1) = [mkWorkerMsg (some (fun _ ↦ 0)) 0 1] := by
    simp [s₂, s₁]
  let s₃ : MMState R L M 2 :=
    (((((s₂.updateChan (.indexed 1) []).updateVal (.varY r0) (some (fun _ ↦ 0))).updateVal
      (.varJW r0) ⟨1⟩).updateVal .varBeta ⟨insert 1 (beta s₂)⟩).updateVal
      .varAlpha ⟨(alpha s₂).erase 1⟩).updateVal (.varAtW r0) ⟨1⟩
  have hr₃ : (matMulAugDP R L M 2).Reachable s₃ :=
    hreach_step hr₂ (MatMulAugStep.w01 r0 (by simp [s₂, s₁, s₀]) (some (fun _ ↦ 0)) 1 [] hs₂_c1 rfl)
  -- Step 4: w10 for worker 0 sends result to c_0, β := β \ {1}, atW 0 := 0
  let s₄ := ((s₃.updateChan (.indexed 0)
    (s₃.chan (.indexed 0) ++ [mkManagerMsg (vecmatOpt (yW s₃ r0) (matB s₃)) 1 (jW s₃ r0)]))
    |>.updateVal .varBeta ⟨(beta s₃).erase (jW s₃ r0)⟩
    |>.updateVal (.varAtW r0) ⟨0⟩)
  have hr₄ : (matMulAugDP R L M 2).Reachable s₄ :=
    hreach_step hr₃ (MatMulAugStep.w10 r0 (by simp [s₃]) (by simp [s₃]) rfl)
  -- Step 5: m12 pops c_0, γ = {1}, k = 1, at0 = 2
  have hs₃_c0 : s₃.chan (.indexed 0) = [] := by
    simp [s₃, s₂, s₁]; rfl
  have hs₄_c0 : s₄.chan (.indexed 0) =
      [mkManagerMsg (vecmatOpt (yW s₃ r0) (matB s₃)) 1 (jW s₃ r0)] := by
    simp [s₄, hs₃_c0]
  let s₅ : MMState R L M 2 :=
    ((((((s₄.updateChan (.indexed 0) []).updateVal .varP ⟨1⟩).updateVal
      .varJ ⟨jW s₃ r0⟩).updateVal .varC
      (Function.update (rowC s₄) (jW s₃ r0) (vecmatOpt (yW s₃ r0) (matB s₃)))).updateVal
      .varGamma ⟨insert (jW s₃ r0) (gamma s₄)⟩).updateVal
      .varK ⟨kVal s₄ + 1⟩).updateVal .varAt0 ⟨2⟩
  have hs₄_at0 : at0 s₄ = 1 := by simp [s₄, s₃, s₂]
  have hs₄_k : kVal s₄ = 0 := by simp [s₄, s₃, s₂, s₁, s₀]
  have hs₄_N : nRows s₄ = 1 := by simp [s₄, s₃, s₂, s₁, s₀]
  have hr₅ : (matMulAugDP R L M 2).Reachable s₅ :=
    hreach_step hr₄ (MatMulAugStep.m12 hs₄_at0 (by omega) _ 1 (jW s₃ r0) [] hs₄_c0 rfl)
  -- Step 6: m21Gt moves manager 2 → 1 (i = 2 > 1 = N)
  let s₆ := s₅.updateVal .varAt0 ⟨1⟩
  have hr₆ : (matMulAugDP R L M 2).Reachable s₆ :=
    hreach_step hr₅ (MatMulAugStep.m21Gt (by simp [s₅])
      (by simp [s₅, s₄, s₃, s₂, s₁, s₀]) rfl)
  -- Step 7: m13 moves manager 1 → 3 (k = 1 ≥ 1 = N)
  let s₇ := s₆.updateVal .varAt0 ⟨3⟩
  have hs₆_k : kVal s₆ = kVal s₄ + 1 := by simp [s₆, s₅]
  have hs₆_N : nRows s₆ = nRows s₄ := by simp [s₆, s₅]
  have hr₇ : (matMulAugDP R L M 2).Reachable s₇ :=
    hreach_step hr₆ (MatMulAugStep.m13 (by simp [s₆]) (by omega) rfl)
  -- Step 8: m33 sends (none, 0, 0) to c_1, l: 1 → 2
  have hs₇_l : lVal s₇ = 1 := by simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, s₀]
  have hs₇_n : nWorkersVar s₇ = 2 := by simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, s₀]
  let s₈ := ((s₇.updateChan (.indexed 1) (s₇.chan (.indexed 1) ++ [mkWorkerMsg none 0 0]))
    |>.updateVal .varL ⟨2⟩
    |>.updateVal .varAt0 ⟨3⟩)
  have hr₈ : (matMulAugDP R L M 2).Reachable s₈ :=
    hreach_step hr₇ (MatMulAugStep.m33 (by simp [s₇]) (by omega) (by simp only [s₈, hs₇_l]))
  -- Step 9: m33 sends (none, 0, 0) to c_2, l: 2 → 3
  have hs₈_l : lVal s₈ = 2 := by simp [s₈]
  have hs₈_n : nWorkersVar s₈ = nWorkersVar s₇ := by simp [s₈]
  let s₉ := ((s₈.updateChan (.indexed 2) (s₈.chan (.indexed 2) ++ [mkWorkerMsg none 0 0]))
    |>.updateVal .varL ⟨3⟩
    |>.updateVal .varAt0 ⟨3⟩)
  have hr₉ : (matMulAugDP R L M 2).Reachable s₉ :=
    hreach_step hr₈ (MatMulAugStep.m33 (by simp [s₈]) (by omega) (by simp only [s₉, hs₈_l]))
  -- Step 10: w01 for worker 0 receives (none, 0, 0) from c_1, inserting 0 into β
  have hs₇_c1 : s₇.chan (.indexed 1) = [] := by
    simp [s₇, s₆, s₅, s₄, s₃]
  have hs₉_c1 : s₉.chan (.indexed 1) = [mkWorkerMsg none 0 0] := by
    simp [s₉, s₈, hs₇_c1]
  have hs₉_c2 : s₉.chan (.indexed 2) = [mkWorkerMsg none 0 0] := by
    have hs₈_c2 : s₈.chan (.indexed 2) = [] := by
      simp [s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁]; rfl
    simp [s₉, hs₈_c2]
  let s₁₀ : MMState R L M 2 :=
    (((((s₉.updateChan (.indexed 1) []).updateVal (.varY r0) none).updateVal
      (.varJW r0) ⟨0⟩).updateVal .varBeta ⟨insert 0 (beta s₉)⟩).updateVal
      .varAlpha ⟨(alpha s₉).erase 1⟩).updateVal (.varAtW r0) ⟨1⟩
  have hs₉_atW0 : atW s₉ r0 = 0 := by simp [s₉, s₈, s₇, s₆, s₅, s₄]
  have hr₁₀ : (matMulAugDP R L M 2).Reachable s₁₀ :=
    hreach_step hr₉ (MatMulAugStep.w01 r0 hs₉_atW0 none 0 [] hs₉_c1 rfl)
  refine ⟨s₁₀, hr₁₀, ?_, ?_, ?_, ?_⟩
  · simp [s₁₀, s₉]
  · simp [s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, s₀, r0]
  · simp [s₁₀, hs₉_c2]
  · simp [s₁₀]

end InitConstructorAndCounterexamples

section NonVacuityWitness

/-- Concrete nontrivial `2 × 2` integer matrix `A = [[1, 2], [3, 4]]` for the joint non-vacuity
witness (using `Matrix.of`). -/
def witnessA : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 0 => 3
    | _, _ => 4

/-- Concrete nontrivial `2 × 2` integer matrix `B = [[5, 6], [7, 8]]` for the joint non-vacuity
witness (using `Matrix.of`). -/
def witnessB : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 5
    | 0, 1 => 6
    | 1, 0 => 7
    | _, _ => 8

/-- Intended-domain joint non-vacuity witness: on concrete nontrivial `2 × 2` integer matrices
`A = [[1, 2], [3, 4]]` and `B = [[5, 6], [7, 8]]` with `n = 2` workers, there exists an initial
state `s₀` and a real multistep execution of `matMulDP ℤ 2 2 2` reaching a terminal state `sEnd`
whose output rows equal `A * B = [[19, 22], [43, 50]]`. -/
theorem nonvacuity_matmul_2x2_execution :
    ∃ (s₀ sEnd : MMState ℤ 2 2 2) (μs : List (DPLabel _ (matMulDP ℤ 2 2 2))),
      (matMulDP ℤ 2 2 2).IsInitial s₀ ∧
      (matMulDP ℤ 2 2 2).lts.MTr s₀ μs sEnd ∧
      (matMulDP ℤ 2 2 2).IsTerminal sEnd ∧
      Matrix.of (fun (j : Fin 2) (c : Fin 2) ↦ rowC sEnd (j.val + 1) c) = witnessA * witnessB ∧
      rowC sEnd 1 0 = 19 ∧ rowC sEnd 1 1 = 22 ∧
      rowC sEnd 2 0 = 43 ∧ rowC sEnd 2 1 = 50 := by
  let rowsA : ℕ → Fin 2 → ℤ := fun k ↦
    match k with
    | 1 => witnessA 0
    | 2 => witnessA 1
    | _ => fun _ ↦ 0
  let s₀ : MMState ℤ 2 2 2 := mkInitState 2 2 rowsA witnessB
  have hinit : (matMulDP ℤ 2 2 2).IsInitial s₀ :=
    mkInitState_isInitial 2 2 (by omega) rowsA witnessB
  obtain ⟨sEnd, μs, hmtr, hterm, _⟩ :=
    matmul_canReach_terminal (R := ℤ) (L := 2) (M := 2) (n := 2) (by omega)
      ((DistProcess.reachable_iff _ _).mpr ⟨s₀, hinit, [], .refl⟩)
  have hA : ∀ j : Fin 2, rowA s₀ (j.val + 1) = witnessA j := by
    intro j
    rcases j with ⟨_ | _ | _, hj⟩
    · rfl
    · rfl
    · omega
  have hmat : Matrix.of (fun (j : Fin 2) (c : Fin 2) ↦ rowC sEnd (j.val + 1) c) =
      witnessA * witnessB :=
    matmul_matrix_correctness witnessA witnessB hinit rfl hA rfl hmtr hterm
  have h00 : rowC sEnd 1 0 = (witnessA * witnessB) 0 0 := by
    have := congrFun (congrFun hmat 0) 0; simpa using this
  have h01 : rowC sEnd 1 1 = (witnessA * witnessB) 0 1 := by
    have := congrFun (congrFun hmat 0) 1; simpa using this
  have h10 : rowC sEnd 2 0 = (witnessA * witnessB) 1 0 := by
    have := congrFun (congrFun hmat 1) 0; simpa using this
  have h11 : rowC sEnd 2 1 = (witnessA * witnessB) 1 1 := by
    have := congrFun (congrFun hmat 1) 1; simpa using this
  have heval00 : (witnessA * witnessB) 0 0 = 19 := by
    simp [Matrix.mul_apply, witnessA, witnessB, Fin.sum_univ_two]
  have heval01 : (witnessA * witnessB) 0 1 = 22 := by
    simp [Matrix.mul_apply, witnessA, witnessB, Fin.sum_univ_two]
  have heval10 : (witnessA * witnessB) 1 0 = 43 := by
    simp [Matrix.mul_apply, witnessA, witnessB, Fin.sum_univ_two]
  have heval11 : (witnessA * witnessB) 1 1 = 50 := by
    simp [Matrix.mul_apply, witnessA, witnessB, Fin.sum_univ_two]
  exact ⟨s₀, sEnd, μs, hinit, hmtr, hterm, hmat,
    h00.trans heval00, h01.trans heval01, h10.trans heval10, h11.trans heval11⟩

end NonVacuityWitness

end

end Papers.arxiv_2110_08537
