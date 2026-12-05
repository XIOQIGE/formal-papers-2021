module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew M. Mironov, "Verification of MPI
   programs", arXiv:2110.08537, https://arxiv.org/abs/2110.08537. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08537.PhaseInv

/-!
# Full Inductive Invariant and Theorem 2 for `matMulAugDP`

This module completes the inductive preservation proof of `FullInv` across worker Phase-1
transitions and all Phase-2 shutdown transitions, proves exact `+1` progress (`totalSteps_step`),
derives **Theorem 2** (`\label{d2eq}`, all 12 statements in Section 5.2 of `arXiv:2110.08537`), and
establishes disjointness of all four `⊔` set-union operations during the computation phase
(`at_{P_0}^s ∉ {3, 4}`).

## Main results

- `fullInv_and_steps_step`: every transition of `matMulAugDP` preserves `FullInv` and increments
  `totalSteps` by `1`.
- `fullInv_step`, `fullInv_reachable`: every reachable state of `matMulAugDP` satisfies `FullInv`.
- `totalSteps_step`: exact `+1` progress of `totalSteps` across every transition from a `FullInv`
  state.
- `theorem2_invariants`: **Theorem 2** (`\label{d2eq}`, all 12 statements under `1 ≤ n`).
- `theorem2_invariants_uncond`: statements 1–3 and 5–12 of Theorem 2 for arbitrary `n : ℕ`.
- `disjoint_unions_phase1`: strict disjointness of all four `⊔` operations in diagrams (10)–(11)
  while `at_{P_0}^s ∉ {3, 4}`.
-/

namespace Papers.arxiv_2110_08537

public section

universe u

section WorkerAndPhase2Steps

variable {R : Type u} [Semiring R] {L M n : ℕ}

private theorem step_w01_phase1 {s s' : MMState R L M n} (hinv : Phase1Inv s)
    (r : Fin n) (hat : atW s r = 0) (yNew : Option (Fin L → R)) (jNew : ℕ)
    (rest : Queue (matMulSig R L M n))
    (hch : s.chan (.indexed (r.val + 1)) = mkWorkerMsg yNew 0 jNew :: rest)
    (hs' : s' = {
      val := ((((s.val.update (.varY r) yNew).update (.varJW r) ⟨jNew⟩).update
        .varBeta ⟨insert jNew (beta s)⟩).update
        .varAlpha ⟨(alpha s).erase (r.val + 1)⟩).update (.varAtW r) ⟨1⟩
      chan := Function.update s.chan (.indexed (r.val + 1)) rest
    }) :
    Phase1Inv s' ∧ totalSteps s' = totalSteps s + 1 := by
  have hsp := hinv.workerChan_spec r
  have hα_mem : r.val + 1 ∈ alpha s := by
    by_contra hnot
    simp only [hnot, ↓reduceIte] at hsp
    rw [hch] at hsp
    exact List.cons_ne_nil _ _ hsp
  simp only [hα_mem, ↓reduceIte] at hsp
  obtain ⟨idx, hidx1, hidx2, hq⟩ := hsp
  rw [hch] at hq
  obtain ⟨hmsg, hrest⟩ := List.cons.inj hq
  obtain ⟨hyNew, _, hjNew⟩ := mkWorkerMsg_inj hmsg
  subst jNew; subst hrest
  have hnotβ : idx ∉ beta s := by
    intro hmem
    rw [hinv.beta_eq, Finset.mem_image] at hmem
    obtain ⟨r', hr', hjr'⟩ := hmem
    rw [Finset.mem_filter] at hr'
    have hrt : rowTokens s idx ≤ 1 := by
      rw [hinv.rowTokens_eq idx]; split_ifs <;> omega
    have htag : idx ∈ chanTags s (.indexed (r.val + 1)) :=
      (mem_chanTags_iff _ _ _).mpr ⟨mkWorkerMsg yNew 0 idx, by rw [hch]; exact List.mem_cons_self,
        dynMsgTag_mkWorkerMsg _ _ _⟩
    exact rowTokens_le_one_not_workerChan_and_busy hrt htag hr'.2 hjr'
  have hs'_eq : s' = (((((s.updateChan (.indexed (r.val + 1)) []).updateVal (.varY r)
      yNew).updateVal (.varJW r) ⟨idx⟩).updateVal .varBeta ⟨insert idx (beta s)⟩).updateVal
      .varAlpha ⟨(alpha s).erase (r.val + 1)⟩).updateVal (.varAtW r) ⟨1⟩ := by
    rw [hs']; rfl
  have ⟨hA', hB', hN', hn', hC', hi', hk', hl', hp', hat0', hα', hβ', hγ'⟩ :
      rowA s' = rowA s ∧ matB s' = matB s ∧ nRows s' = nRows s ∧
      nWorkersVar s' = nWorkersVar s ∧ rowC s' = rowC s ∧ iVal s' = iVal s ∧
      kVal s' = kVal s ∧ lVal s' = lVal s ∧ pVal s' = pVal s ∧ at0 s' = at0 s ∧
      alpha s' = (alpha s).erase (r.val + 1) ∧ beta s' = insert idx (beta s) ∧
      gamma s' = gamma s := by
    simp [hs'_eq]
  have hyW' : ∀ q, yW s' q = if q = r then yNew else yW s q := fun q ↦ by
    by_cases hqr : q = r
    · subst hqr; simp [hs'_eq]
    · simp [hs'_eq, hqr]
  have hjW' : ∀ q, jW s' q = if q = r then idx else jW s q := fun q ↦ by
    by_cases hqr : q = r
    · subst hqr; simp [hs'_eq]
    · simp [hs'_eq, hqr]
  have hatW' : ∀ q, atW s' q = if q = r then 1 else atW s q := fun q ↦ by
    by_cases hqr : q = r
    · subst hqr; simp [hs'_eq]
    · simp [hs'_eq, hqr]
  have hc0' : s'.chan (.indexed 0) = s.chan (.indexed 0) := by
    rw [hs']; simp
  have hcW' : ∀ q : Fin n, s'.chan (.indexed (q.val + 1)) =
      if q = r then [] else s.chan (.indexed (q.val + 1)) := by
    intro q
    rw [hs']
    by_cases hqr : q = r
    · subst hqr; simp
    · have hne : Channel.indexed (q.val + 1) ≠ Channel.indexed (r.val + 1) := by
        intro heq; apply hqr; exact Fin.ext (by have := Channel.indexed.inj heq; omega)
      simp [hqr, Function.update_of_ne hne]
  have hwt' : ∀ q : Fin n, workerTokens s' q = workerTokens s q :=
    workerTokens_eq_of_w01 hα_mem hat hα' hatW' hc0' hat0' hp'
  have hrt' : ∀ j : ℕ, rowTokens s' j = rowTokens s j :=
    rowTokens_eq_of_w01 hat hch hcW' hatW' hjW' hc0' hγ'
  refine ⟨{
    at0_lt := hat0' ▸ hinv.at0_lt
    nRows_pos := hN' ▸ hinv.nRows_pos
    nWorkers_eq := hn' ▸ hinv.nWorkers_eq
    lVal_eq := hl' ▸ hinv.lVal_eq
    iVal_pos := hi' ▸ hinv.iVal_pos
    iVal_le := by rw [hi', hN']; exact hinv.iVal_le
    kVal_le := by rw [hk', hN']; exact hinv.kVal_le
    at0_zero_bounds := by rw [hat0', hi', hN', hk']; exact hinv.at0_zero_bounds
    at0_one_lt := by rw [hat0', hk', hN', hi']; exact hinv.at0_one_lt
    at0_two_p := by rw [hat0', hp', hi']; exact hinv.at0_two_p
    atW_ne_two := fun q ↦ by
      rw [hatW' q]
      split_ifs
      · decide
      · exact hinv.atW_ne_two q
    alpha_sub := by
      rw [hα', hi']; exact Finset.Subset.trans (Finset.erase_subset _ _) hinv.alpha_sub
    gamma_card := by rw [hγ', hk']; exact hinv.gamma_card
    beta_eq := by
      rw [hβ', hinv.beta_eq]
      ext j
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨q, hq1, hq2⟩)
        · exact ⟨r, by simp [hatW' r], by simp [hjW' r]⟩
        · have hne : q ≠ r := fun heq ↦ by subst heq; exact absurd (hat.symm.trans hq1) (by decide)
          exact ⟨q, by simp [hatW' q, hne, hq1], by simp [hjW' q, hne, hq2]⟩
      · rintro ⟨q, hq1, hq2⟩
        by_cases hqr : q = r
        · subst hqr; simp [hjW' q] at hq2; exact Or.inl hq2.symm
        · simp only [hatW' q, hjW' q, hqr, ↓reduceIte] at hq1 hq2
          exact Or.inr ⟨q, hq1, hq2⟩
    workerTokens_le := fun q ↦ by rw [hwt']; exact hinv.workerTokens_le q
    workerTokens_zero_ge := fun q hge ↦ by rw [hwt']; exact hinv.workerTokens_zero_ge q (hi' ▸ hge)
    rowTokens_eq := fun j ↦ by rw [hrt', hi']; exact hinv.rowTokens_eq j
    workerChan_spec := fun q ↦ by
      rw [hα', hcW' q]
      by_cases hqr : q = r
      · subst hqr; simp
      · have hne : q.val + 1 ≠ r.val + 1 := fun heq ↦ hqr (Fin.ext (by omega))
        simp only [hqr, ↓reduceIte, Finset.mem_erase, hne, ne_eq, not_false_eq_true, true_and,
          hi', hA']
        exact hinv.workerChan_spec q
    workerActive_spec := fun q hact ↦ by
      by_cases hqr : q = r
      · subst hqr
        simp only [hjW' q, ↓reduceIte, hi', hyW' q, hA']
        exact ⟨hidx1, hidx2, hyNew⟩
      · simp only [hatW' q, hjW' q, hyW' q, hqr, ↓reduceIte, hi', hA'] at hact ⊢
        exact hinv.workerActive_spec q hact
    managerChan_spec := fun m hm ↦ by
      simpa [hc0', hi', hA', hB'] using hinv.managerChan_spec m (hc0' ▸ hm)
    rowC_spec := fun j hj ↦ by
      simpa [hγ', hC', hA', hB'] using hinv.rowC_spec j (hγ' ▸ hj)
  }, ?_⟩
  exact totalSteps_add_one_of_phase1_worker hinv.at0_lt hat0' hN' hi' hk' hl' (by
    rw [hβ', hc0', hγ', Finset.card_insert_of_notMem hnotβ]; omega)

private theorem step_w10_phase1 {s s' : MMState R L M n} (hinv : Phase1Inv s)
    (r : Fin n) (hat : atW s r = 1)
    (hs' : s' = ((s.updateChan (.indexed 0)
      (s.chan (.indexed 0) ++ [mkManagerMsg (vecmatOpt (yW s r) (matB s)) (r.val + 1) (jW s r)]))
      |>.updateVal .varBeta ⟨(beta s).erase (jW s r)⟩
      |>.updateVal (.varAtW r) ⟨0⟩)) :
    Phase1Inv s' ∧ totalSteps s' = totalSteps s + 1 := by
  obtain ⟨hj1, hj2, hyW_eq⟩ := hinv.workerActive_spec r hat
  have hvec : vecmatOpt (yW s r) (matB s) = Matrix.vecMul (rowA s (jW s r)) (matB s) := by
    rw [hyW_eq, vecmatOpt_some]
  have hmemβ : jW s r ∈ beta s := by
    rw [hinv.beta_eq]
    exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hat⟩, rfl⟩
  have huniq : ∀ q : Fin n, q ≠ r → atW s q = 1 → jW s q ≠ jW s r := fun q hqr hq1 hjeq ↦
    rowTokens_le_one_unique_busy
      (by rw [hinv.rowTokens_eq (jW s r)]; split_ifs <;> omega) hqr hat rfl hq1 hjeq
  have ⟨hA', hB', hN', hn', hC', hi', hk', hl', hp', hat0', hα', hβ', hγ'⟩ :
      rowA s' = rowA s ∧ matB s' = matB s ∧ nRows s' = nRows s ∧
      nWorkersVar s' = nWorkersVar s ∧ rowC s' = rowC s ∧ iVal s' = iVal s ∧
      kVal s' = kVal s ∧ lVal s' = lVal s ∧ pVal s' = pVal s ∧ at0 s' = at0 s ∧
      alpha s' = alpha s ∧ beta s' = (beta s).erase (jW s r) ∧ gamma s' = gamma s := by
    simp [hs']
  have hyW' : ∀ q, yW s' q = yW s q := fun q ↦ by simp [hs']
  have hjW' : ∀ q, jW s' q = jW s q := fun q ↦ by simp [hs']
  have hatW' : ∀ q, atW s' q = if q = r then 0 else atW s q := fun q ↦ by
    by_cases hqr : q = r
    · subst hqr; simp [hs']
    · simp [hs', hqr]
  have hc0' : s'.chan (.indexed 0) = s.chan (.indexed 0) ++
      [mkManagerMsg (Matrix.vecMul (rowA s (jW s r)) (matB s)) (r.val + 1) (jW s r)] := by
    rw [hs', hvec]; simp
  have hcW' : ∀ q : Fin n, s'.chan (.indexed (q.val + 1)) = s.chan (.indexed (q.val + 1)) := by
    intro q
    rw [hs']; simp
  have hwt' : ∀ q : Fin n, workerTokens s' q = workerTokens s q :=
    workerTokens_eq_of_w10 hat hα' hatW' hc0' hat0' hp'
  have hrt' : ∀ j : ℕ, rowTokens s' j = rowTokens s j :=
    rowTokens_eq_of_w10 hat hcW' hatW' hjW' hc0' hγ'
  refine ⟨{
    at0_lt := hat0' ▸ hinv.at0_lt
    nRows_pos := hN' ▸ hinv.nRows_pos
    nWorkers_eq := hn' ▸ hinv.nWorkers_eq
    lVal_eq := hl' ▸ hinv.lVal_eq
    iVal_pos := hi' ▸ hinv.iVal_pos
    iVal_le := by rw [hi', hN']; exact hinv.iVal_le
    kVal_le := by rw [hk', hN']; exact hinv.kVal_le
    at0_zero_bounds := by rw [hat0', hi', hN', hk']; exact hinv.at0_zero_bounds
    at0_one_lt := by rw [hat0', hk', hN', hi']; exact hinv.at0_one_lt
    at0_two_p := by rw [hat0', hp', hi']; exact hinv.at0_two_p
    atW_ne_two := fun q ↦ by
      rw [hatW' q]
      split_ifs
      · decide
      · exact hinv.atW_ne_two q
    alpha_sub := by rw [hα', hi']; exact hinv.alpha_sub
    gamma_card := by rw [hγ', hk']; exact hinv.gamma_card
    beta_eq := by
      rw [hβ', hinv.beta_eq]
      ext j
      simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, q, hq1, rfl⟩
        have hqr : q ≠ r := fun heq ↦ hne (by subst heq; rfl)
        exact ⟨q, by simp [hatW' q, hqr, hq1], hjW' q⟩
      · rintro ⟨q, hq1, hq2⟩
        have hqr : q ≠ r := fun heq ↦ by subst heq; simp [hatW' q] at hq1
        simp only [hatW' q, hqr, ↓reduceIte] at hq1
        rw [hjW' q] at hq2
        exact ⟨hq2 ▸ huniq q hqr hq1, q, hq1, hq2⟩
    workerTokens_le := fun q ↦ by rw [hwt']; exact hinv.workerTokens_le q
    workerTokens_zero_ge := fun q hge ↦ by rw [hwt']; exact hinv.workerTokens_zero_ge q (hi' ▸ hge)
    rowTokens_eq := fun j ↦ by rw [hrt', hi']; exact hinv.rowTokens_eq j
    workerChan_spec := fun q ↦ by simpa [hα', hcW', hi', hA'] using hinv.workerChan_spec q
    workerActive_spec := fun q hact ↦ by
      have hqr : q ≠ r := fun heq ↦ by subst heq; simp [hatW' q] at hact
      simp only [hatW' q, hqr, ↓reduceIte] at hact
      simpa [hjW' q, hi', hyW' q, hA'] using hinv.workerActive_spec q hact
    managerChan_spec := fun m hm ↦ by
      rw [hc0', List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · obtain ⟨idx, q, ha, hb, heq⟩ := hinv.managerChan_spec m hm
        exact ⟨idx, q, ha, hi' ▸ hb, by rw [hA', hB']; exact heq⟩
      · exact ⟨jW s r, r, hj1, hi' ▸ hj2, by rw [hA', hB']⟩
    rowC_spec := fun j hj ↦ by
      simpa [hγ', hC', hA', hB'] using hinv.rowC_spec j (hγ' ▸ hj)
  }, ?_⟩
  have hpos : 1 ≤ (beta s).card := Finset.card_pos.mpr ⟨jW s r, hmemβ⟩
  exact totalSteps_add_one_of_phase1_worker hinv.at0_lt hat0' hN' hi' hk' hl' (by
    rw [hβ', hc0', List.length_append, List.length_singleton, hγ',
      Finset.card_erase_of_mem hmemβ]
    omega)

private theorem step_phase2 {s s' : MMState R L M n} (hinv : Phase2Inv s)
    (hstep : MatMulAugStep s s') :
    Phase2Inv s' ∧ totalSteps s' = totalSteps s + 1 := by
  have hat_ge := hinv.at0_ge
  cases hstep with
  | m00 hat _ _ | m01 hat _ _ | m12 hat _ _ _ _ _ _ _
  | m21Gt hat _ _ | m21Le hat _ _ | m13 hat _ _ =>
    rw [hat] at hat_ge; omega
  | m33 hat hg hs' =>
    have hn := hinv.nWorkers_eq
    have hl_le : lVal s ≤ n := by omega
    have hl_pos := hinv.lVal_pos
    let r₀ : Fin n := ⟨lVal s - 1, by omega⟩
    have hr₀_val : r₀.val + 1 = lVal s := by dsimp [r₀]; omega
    have hunsent := hinv.worker_unsent r₀ (by omega)
    have ⟨hA', hB', hN', hn', hC', hi', hk', hl', hat0', hγ'⟩ :
        rowA s' = rowA s ∧ matB s' = matB s ∧ nRows s' = nRows s ∧
        nWorkersVar s' = nWorkersVar s ∧ rowC s' = rowC s ∧ iVal s' = iVal s ∧
        kVal s' = kVal s ∧ lVal s' = lVal s + 1 ∧ at0 s' = 3 ∧ gamma s' = gamma s := by
      simp [hs']
    have hjW' : ∀ q, jW s' q = jW s q := fun q ↦ by simp [hs']
    have hatW' : ∀ q, atW s' q = atW s q := fun q ↦ by simp [hs']
    have hc0' : s'.chan (.indexed 0) = s.chan (.indexed 0) := by
      have hne : Channel.indexed 0 ≠ Channel.indexed (lVal s) := by
        intro h; have := Channel.indexed.inj h; omega
      rw [hs']; simp [Function.update_of_ne hne]
    have hcW' : ∀ q : Fin n, s'.chan (.indexed (q.val + 1)) =
        if q = r₀ then [mkWorkerMsg none 0 0] else s.chan (.indexed (q.val + 1)) := by
      intro q
      rw [hs']; simp only [ProcessState.updateVal_chan, ProcessState.updateChan_chan]
      by_cases hqr : q = r₀
      · subst hqr
        rw [hr₀_val, Function.update_self, ← hr₀_val, hunsent.2, List.nil_append]
        simp
      · have hne : Channel.indexed (q.val + 1) ≠ Channel.indexed (lVal s) := by
          intro heq; apply hqr; exact Fin.ext (by have := Channel.indexed.inj heq; omega)
        rw [Function.update_of_ne hne]
        simp [hqr]
    refine ⟨{
      at0_ge := by simp [hat0']
      nRows_pos := hN' ▸ hinv.nRows_pos
      nWorkers_eq := hn' ▸ hinv.nWorkers_eq
      kVal_eq := by rw [hk', hN']; exact hinv.kVal_eq
      iVal_eq := by rw [hi', hN']; exact hinv.iVal_eq
      lVal_pos := by omega
      lVal_le := by omega
      at0_four_l := fun h4 ↦ absurd (hat0'.symm.trans h4) (by decide)
      gamma_eq := by rw [hγ', hN']; exact hinv.gamma_eq
      rowC_complete := fun j hj ↦ by
        rw [hC', hA', hB']; exact hinv.rowC_complete j (hN' ▸ hj)
      managerChan_empty := by rw [hc0', hinv.managerChan_empty]
      worker_unsent := fun q hge ↦ by
        rw [hl'] at hge
        have hne : q ≠ r₀ := fun heq ↦ by subst heq; omega
        rw [hatW' q, hcW' q]
        simp only [hne, ↓reduceIte]
        exact hinv.worker_unsent q (by omega)
      worker_sent := fun q hlt ↦ by
        rw [hl'] at hlt
        by_cases hqr : q = r₀
        · subst hqr
          exact Or.inl ⟨hatW' r₀ ▸ hunsent.1, by simp [hcW' r₀]⟩
        · have hlt' : q.val + 1 < lVal s := by
            have : q.val + 1 ≠ lVal s := fun heq ↦ hqr (Fin.ext (by omega))
            omega
          simpa [hatW' q, hjW' q, hcW' q, hqr] using hinv.worker_sent q hlt'
    }, totalSteps_add_one_of_phase2_m33 hat hat0' hN' hl_pos hl' hatW'⟩
  | m34 hat hg hs' =>
    have hl_eq : lVal s = n + 1 := by
      have := hinv.lVal_le; have := hinv.nWorkers_eq; omega
    have ⟨hA', hB', hN', hn', hC', hi', hk', hl', hat0', hγ'⟩ :
        rowA s' = rowA s ∧ matB s' = matB s ∧ nRows s' = nRows s ∧
        nWorkersVar s' = nWorkersVar s ∧ rowC s' = rowC s ∧ iVal s' = iVal s ∧
        kVal s' = kVal s ∧ lVal s' = lVal s ∧ at0 s' = 4 ∧ gamma s' = gamma s := by
      simp [hs']
    have hjW' : ∀ q, jW s' q = jW s q := fun q ↦ by simp [hs']
    have hatW' : ∀ q, atW s' q = atW s q := fun q ↦ by simp [hs']
    have hch' : s'.chan = s.chan := by rw [hs']; simp
    refine ⟨{
      at0_ge := by simp [hat0']
      nRows_pos := hN' ▸ hinv.nRows_pos
      nWorkers_eq := hn' ▸ hinv.nWorkers_eq
      kVal_eq := by rw [hk', hN']; exact hinv.kVal_eq
      iVal_eq := by rw [hi', hN']; exact hinv.iVal_eq
      lVal_pos := hl' ▸ hinv.lVal_pos
      lVal_le := hl' ▸ hinv.lVal_le
      at0_four_l := fun _ ↦ hl' ▸ hl_eq
      gamma_eq := by rw [hγ', hN']; exact hinv.gamma_eq
      rowC_complete := fun j hj ↦ by
        rw [hC', hA', hB']; exact hinv.rowC_complete j (hN' ▸ hj)
      managerChan_empty := by rw [hch', hinv.managerChan_empty]
      worker_unsent := fun q hge ↦ by
        simpa [hatW' q, hch'] using hinv.worker_unsent q (hl' ▸ hge)
      worker_sent := fun q hlt ↦ by
        simpa [hatW' q, hjW' q, hch'] using hinv.worker_sent q (hl' ▸ hlt)
    }, totalSteps_add_one_of_phase2_m34 hat hat0' hN' hl_eq hatW'⟩
  | w01 r hat yNew jNew rest hch hs' =>
    have hr_lt : r.val + 1 < lVal s := by
      by_contra hge
      have h0 := (hinv.worker_unsent r (by omega)).2
      rw [hch] at h0; exact List.cons_ne_nil _ _ h0
    have hsent := hinv.worker_sent r hr_lt
    have hq : s.chan (.indexed (r.val + 1)) = [mkWorkerMsg none 0 0] := by
      rcases hsent with ⟨_, hq⟩ | ⟨_, _, hq⟩ | ⟨_, hq⟩
      · exact hq
      · rw [hch] at hq; exact absurd hq (List.cons_ne_nil _ _)
      · rw [hch] at hq; exact absurd hq (List.cons_ne_nil _ _)
    rw [hch] at hq
    obtain ⟨hmsg, hrest⟩ := List.cons.inj hq
    obtain ⟨_, _, hjNew⟩ := mkWorkerMsg_inj hmsg
    subst hjNew; subst hrest
    have hs'_eq : s' = (((((s.updateChan (.indexed (r.val + 1)) []).updateVal (.varY r)
        yNew).updateVal (.varJW r) ⟨0⟩).updateVal .varBeta ⟨insert 0 (beta s)⟩).updateVal
        .varAlpha ⟨(alpha s).erase (r.val + 1)⟩).updateVal (.varAtW r) ⟨1⟩ := by
      rw [hs']; rfl
    have ⟨hA', hB', hN', hn', hC', hi', hk', hl', hat0', hγ'⟩ :
        rowA s' = rowA s ∧ matB s' = matB s ∧ nRows s' = nRows s ∧
        nWorkersVar s' = nWorkersVar s ∧ rowC s' = rowC s ∧ iVal s' = iVal s ∧
        kVal s' = kVal s ∧ lVal s' = lVal s ∧ at0 s' = at0 s ∧ gamma s' = gamma s := by
      simp [hs'_eq]
    have hjW' : ∀ q, jW s' q = if q = r then 0 else jW s q := fun q ↦ by
      by_cases hqr : q = r
      · subst hqr; simp [hs'_eq]
      · simp [hs'_eq, hqr]
    have hatW' : ∀ q, atW s' q = if q = r then 1 else atW s q := fun q ↦ by
      by_cases hqr : q = r
      · subst hqr; simp [hs'_eq]
      · simp [hs'_eq, hqr]
    have hc0' : s'.chan (.indexed 0) = s.chan (.indexed 0) := by
      rw [hs']; simp
    have hcW' : ∀ q : Fin n, s'.chan (.indexed (q.val + 1)) =
        if q = r then [] else s.chan (.indexed (q.val + 1)) := by
      intro q
      rw [hs']
      by_cases hqr : q = r
      · subst hqr; simp
      · have hne : Channel.indexed (q.val + 1) ≠ Channel.indexed (r.val + 1) := by
          intro heq; apply hqr; exact Fin.ext (by have := Channel.indexed.inj heq; omega)
        simp [hqr, Function.update_of_ne hne]
    have hsum : ∑ q : Fin n, (atW s' q).val = (∑ q : Fin n, (atW s q).val) + 1 := by
      have h := sum_update_single (fun q : Fin n ↦ (atW s q).val)
        (fun q : Fin n ↦ (atW s' q).val) r (fun q hqr ↦ by simp [hatW' q, hqr])
      simp only [hat, hatW' r, ↓reduceIte, Fin.val_zero, Fin.val_one] at h
      omega
    refine ⟨{
      at0_ge := hat0' ▸ hinv.at0_ge
      nRows_pos := hN' ▸ hinv.nRows_pos
      nWorkers_eq := hn' ▸ hinv.nWorkers_eq
      kVal_eq := by rw [hk', hN']; exact hinv.kVal_eq
      iVal_eq := by rw [hi', hN']; exact hinv.iVal_eq
      lVal_pos := hl' ▸ hinv.lVal_pos
      lVal_le := hl' ▸ hinv.lVal_le
      at0_four_l := by rw [hat0', hl']; exact hinv.at0_four_l
      gamma_eq := by rw [hγ', hN']; exact hinv.gamma_eq
      rowC_complete := fun j hj ↦ by
        rw [hC', hA', hB']; exact hinv.rowC_complete j (hN' ▸ hj)
      managerChan_empty := by rw [hc0', hinv.managerChan_empty]
      worker_unsent := fun q hge ↦ by
        rw [hl'] at hge
        have hqr : q ≠ r := fun heq ↦ by subst heq; omega
        rw [hatW' q, hcW' q]
        simp only [hqr, ↓reduceIte]
        exact hinv.worker_unsent q hge
      worker_sent := fun q hlt ↦ by
        by_cases hqr : q = r
        · subst hqr
          exact Or.inr (Or.inl ⟨by simp [hatW' q], by simp [hjW' q], by simp [hcW' q]⟩)
        · simpa [hatW' q, hjW' q, hcW' q, hqr] using hinv.worker_sent q (hl' ▸ hlt)
    }, totalSteps_add_one_of_phase2_worker hat_ge hat0' hN' hi' hk' hl' hsum⟩
  | w10 r hat hg _ =>
    by_cases hr : lVal s ≤ r.val + 1
    · exact absurd ((hinv.worker_unsent r hr).1.symm.trans hat) (by decide)
    · rcases hinv.worker_sent r (by omega) with ⟨h0, _⟩ | ⟨_, hj0, _⟩ | ⟨h2, _⟩
      · exact absurd (h0.symm.trans hat) (by decide)
      · exact absurd hj0 hg
      · exact absurd (h2.symm.trans hat) (by decide)
  | w12 r hat _ hs' =>
    have hr_lt : r.val + 1 < lVal s := by
      by_contra hge
      exact absurd ((hinv.worker_unsent r (by omega)).1.symm.trans hat) (by decide)
    have hq_empty : s.chan (.indexed (r.val + 1)) = [] := by
      rcases hinv.worker_sent r hr_lt with ⟨h0, _⟩ | ⟨_, _, hq⟩ | ⟨h2, _⟩
      · exact absurd (h0.symm.trans hat) (by decide)
      · exact hq
      · exact absurd (h2.symm.trans hat) (by decide)
    have ⟨hA', hB', hN', hn', hC', hi', hk', hl', hat0', hγ'⟩ :
        rowA s' = rowA s ∧ matB s' = matB s ∧ nRows s' = nRows s ∧
        nWorkersVar s' = nWorkersVar s ∧ rowC s' = rowC s ∧ iVal s' = iVal s ∧
        kVal s' = kVal s ∧ lVal s' = lVal s ∧ at0 s' = at0 s ∧ gamma s' = gamma s := by
      simp [hs']
    have hjW' : ∀ q, jW s' q = jW s q := fun q ↦ by simp [hs']
    have hatW' : ∀ q, atW s' q = if q = r then 2 else atW s q := fun q ↦ by
      by_cases hqr : q = r
      · subst hqr; simp [hs']
      · simp [hs', hqr]
    have hch' : s'.chan = s.chan := by rw [hs']; simp
    have hsum : ∑ q : Fin n, (atW s' q).val = (∑ q : Fin n, (atW s q).val) + 1 := by
      have h := sum_update_single (fun q : Fin n ↦ (atW s q).val)
        (fun q : Fin n ↦ (atW s' q).val) r (fun q hqr ↦ by simp [hatW' q, hqr])
      simp only [hat, hatW' r, ↓reduceIte, Fin.val_one, Fin.val_two] at h
      omega
    refine ⟨{
      at0_ge := hat0' ▸ hinv.at0_ge
      nRows_pos := hN' ▸ hinv.nRows_pos
      nWorkers_eq := hn' ▸ hinv.nWorkers_eq
      kVal_eq := by rw [hk', hN']; exact hinv.kVal_eq
      iVal_eq := by rw [hi', hN']; exact hinv.iVal_eq
      lVal_pos := hl' ▸ hinv.lVal_pos
      lVal_le := hl' ▸ hinv.lVal_le
      at0_four_l := by rw [hat0', hl']; exact hinv.at0_four_l
      gamma_eq := by rw [hγ', hN']; exact hinv.gamma_eq
      rowC_complete := fun j hj ↦ by
        rw [hC', hA', hB']; exact hinv.rowC_complete j (hN' ▸ hj)
      managerChan_empty := by rw [hch', hinv.managerChan_empty]
      worker_unsent := fun q hge ↦ by
        rw [hl'] at hge
        have hqr : q ≠ r := fun heq ↦ by subst heq; omega
        rw [hatW' q, hch']
        simp only [hqr, ↓reduceIte]
        exact hinv.worker_unsent q hge
      worker_sent := fun q hlt ↦ by
        by_cases hqr : q = r
        · subst hqr
          exact Or.inr (Or.inr ⟨by simp [hatW' q], by rw [hch', hq_empty]⟩)
        · simpa [hatW' q, hjW' q, hch', hqr] using hinv.worker_sent q (hl' ▸ hlt)
    }, totalSteps_add_one_of_phase2_worker hat_ge hat0' hN' hi' hk' hl' hsum⟩

/-- Every transition of `matMulAugDP` preserves `FullInv` and increments `totalSteps` by `1`. -/
theorem fullInv_and_steps_step {s s' : MMState R L M n} {μ : DPLabel _ (matMulAugDP R L M n)}
    (hinv : FullInv s) (htr : (matMulAugDP R L M n).lts.Tr s μ s') :
    FullInv s' ∧ totalSteps s' = totalSteps s + 1 := by
  have hstep : MatMulAugStep s s' := (matMulAugDP_unlabelledTr_iff s s').mp ⟨μ, htr⟩
  rcases hinv with h1 | h2
  · cases hstep with
    | m00 hat hg hs' =>
      obtain ⟨h1', hst⟩ := phase1Inv_step_m00 h1 hat hg hs'
      exact ⟨Or.inl h1', hst⟩
    | m01 hat hg hs' =>
      obtain ⟨h1', hst⟩ := phase1Inv_step_m01 h1 hat hg hs'
      exact ⟨Or.inl h1', hst⟩
    | m12 hat hg row pNew jNew rest hch hs' =>
      obtain ⟨h1', hst⟩ := phase1Inv_step_m12 h1 hat hg row pNew jNew rest hch hs'
      exact ⟨Or.inl h1', hst⟩
    | m21Gt hat hg hs' =>
      obtain ⟨h1', hst⟩ := phase1Inv_step_m21Gt h1 hat hg hs'
      exact ⟨Or.inl h1', hst⟩
    | m21Le hat hg hs' =>
      obtain ⟨h1', hst⟩ := phase1Inv_step_m21Le h1 hat hg hs'
      exact ⟨Or.inl h1', hst⟩
    | m13 hat hg hs' =>
      obtain ⟨h2', hst⟩ := phase1Inv_step_m13 h1 hat hg hs'
      exact ⟨Or.inr h2', hst⟩
    | m33 hat _ _ | m34 hat _ _ =>
      have := h1.at0_lt; rw [hat] at this; omega
    | w01 r hat yNew jNew rest hch hs' =>
      obtain ⟨h1', hst⟩ := step_w01_phase1 h1 r hat yNew jNew rest hch hs'
      exact ⟨Or.inl h1', hst⟩
    | w10 r hat _ hs' =>
      obtain ⟨h1', hst⟩ := step_w10_phase1 h1 r hat hs'
      exact ⟨Or.inl h1', hst⟩
    | w12 r hat hg _ =>
      have hj1 := (h1.workerActive_spec r hat).1
      omega
  · obtain ⟨h2', hst⟩ := step_phase2 h2 hstep
    exact ⟨Or.inr h2', hst⟩

/-- Every transition of `matMulAugDP` preserves `FullInv`. -/
theorem fullInv_step : (matMulAugDP R L M n).lts.TrInv FullInv :=
  fun _ _ _ htr hinv ↦ (fullInv_and_steps_step hinv htr).1

/-- Every reachable state of `matMulAugDP` satisfies `FullInv`. -/
theorem fullInv_reachable {s : MMState R L M n}
    (hreach : (matMulAugDP R L M n).Reachable s) : FullInv s :=
  DistProcess.reachable_inv (matMulAugDP R L M n) (fun _ h ↦ fullInv_init h) fullInv_step s hreach

/-- Every transition from a `FullInv` state increases `totalSteps` by exactly `1`. -/
theorem totalSteps_step {s s' : MMState R L M n} {μ : DPLabel _ (matMulAugDP R L M n)}
    (hinv : FullInv s) (htr : (matMulAugDP R L M n).lts.Tr s μ s') :
    totalSteps s' = totalSteps s + 1 :=
  (fullInv_and_steps_step hinv htr).2

/-- On any reachable state with `at_{P_0}^s ∉ {3, 4}`, `Phase1Inv s` holds. -/
theorem phase1Inv_of_reachable {s : MMState R L M n}
    (hreach : (matMulAugDP R L M n).Reachable s) (h3 : at0 s ≠ 3) (h4 : at0 s ≠ 4) :
    Phase1Inv s := by
  rcases fullInv_reachable hreach with h1 | h2
  · exact h1
  · have hge := h2.at0_ge
    rcases hv : at0 s with ⟨v, hvlt⟩
    have hvval : (at0 s).val = v := congrArg Fin.val hv
    rw [hvval] at hge
    match v with
    | 3 => exact absurd (Fin.ext hvval) h3
    | 4 => exact absurd (Fin.ext hvval) h4

end WorkerAndPhase2Steps

section Theorem2

variable {R : Type u} [Semiring R] {L M n : ℕ}

/-- **Theorem 2** (`\label{d2eq}`, clauses 1–3 and 5–12) for any `n : ℕ`:
for every reachable state `s` of `matMulAugDP` with `at_{P_0}^s ∉ {3, 4}`, statements
(1)–(3) and (5)–(12) hold unconditionally (without requiring `1 ≤ n`). -/
theorem theorem2_invariants_uncond {s : MMState R L M n}
    (hreach : (matMulAugDP R L M n).Reachable s) (h3 : at0 s ≠ 3) (h4 : at0 s ≠ 4) :
    -- (1) α^s ⊆ {1, ..., i^s - 1}
    (alpha s ⊆ Finset.Icc 1 (iVal s - 1)) ∧
    -- (2) i^s - 1 ≤ N
    (iVal s - 1 ≤ nRows s) ∧
    -- (3) |γ^s| = k^s ≤ N
    ((gamma s).card = kVal s ∧ kVal s ≤ nRows s) ∧
    -- (5) [c_0]_2^s ∩ α^s = ∅
    (chanSenders s (.indexed 0) ∩ alpha s = ∅) ∧
    -- (6) ∀ r = 1..n: (a) |[c_r]^s| = 1 if r ∈ α^s else 0; (b) at_{P_r} = 1 → r ∉ α^s ∧ j_r ∉ γ^s
    (∀ r : Fin n,
      ((s.chan (.indexed (r.val + 1))).length = if r.val + 1 ∈ alpha s then 1 else 0) ∧
      (atW s r = 1 → r.val + 1 ∉ alpha s ∧ jW s r ∉ gamma s)) ∧
    -- (7) at_{P_0}^s = 2 → p^s ∉ α^s ∧ p^s ∈ {1, ..., i^s - 1}
    (at0 s = 2 → pVal s ∉ alpha s ∧ pVal s ∈ Finset.Icc 1 (iVal s - 1)) ∧
    -- (8) [c_1]_3^s ⊔ ... ⊔ [c_n]_3^s ⊔ β^s ⊔ [c_0]_3^s ⊔ γ^s = {1, ..., i^s - 1}
    ((Pairwise fun r₁ r₂ : Fin n ↦
        Disjoint (chanTags s (.indexed (r₁.val + 1))) (chanTags s (.indexed (r₂.val + 1)))) ∧
      (∀ r : Fin n,
        Disjoint (chanTags s (.indexed (r.val + 1))) (beta s) ∧
        Disjoint (chanTags s (.indexed (r.val + 1))) (chanTags s (.indexed 0)) ∧
        Disjoint (chanTags s (.indexed (r.val + 1))) (gamma s)) ∧
      Disjoint (beta s) (chanTags s (.indexed 0)) ∧
      Disjoint (beta s) (gamma s) ∧
      Disjoint (chanTags s (.indexed 0)) (gamma s) ∧
      ((Finset.univ.biUnion fun r : Fin n ↦ chanTags s (.indexed (r.val + 1))) ∪
        beta s ∪ chanTags s (.indexed 0) ∪ gamma s = Finset.Icc 1 (iVal s - 1))) ∧
    -- (9) ∀ p ∈ α^s, [c_p]^s = [(A_idx, 0, idx)] for some idx ∈ {1, ..., N}
    (∀ p ∈ alpha s, ∃ idx ∈ Finset.Icc 1 (nRows s),
      s.chan (.indexed p) = [mkWorkerMsg (some (rowA s idx)) 0 idx]) ∧
    -- (10) ∀ m ∈ [c_0]^s, ∃ idx ∈ {1, ..., N}, p ∈ {1, ..., n}, m = (A_idx B, p, idx)
    (∀ m ∈ s.chan (.indexed 0), ∃ idx ∈ Finset.Icc 1 (nRows s), ∃ p : ℕ,
      1 ≤ p ∧ p ≤ n ∧ m = mkManagerMsg (Matrix.vecMul (rowA s idx) (matB s)) p idx) ∧
    -- (11) ∀ j ∈ γ^s, C_j = A_j B
    (∀ j ∈ gamma s, rowC s j = Matrix.vecMul (rowA s j) (matB s)) ∧
    -- (12) k^s = N → γ^s = {1, ..., N}
    (kVal s = nRows s → gamma s = Finset.Icc 1 (nRows s)) := by
  have h1 := phase1Inv_of_reachable hreach h3 h4
  have hα_sub : alpha s ⊆ Finset.Icc 1 (iVal s - 1) := fun x hx ↦ by
    have hm := Finset.mem_Icc.mp (h1.alpha_sub hx)
    exact Finset.mem_Icc.mpr ⟨hm.1, le_trans hm.2 (Nat.min_le_right _ _)⟩
  have h5 : chanSenders s (.indexed 0) ∩ alpha s = ∅ := by
    ext p
    simp only [Finset.mem_inter, mem_chanSenders_iff, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨m, hm, hsend⟩ hα
    obtain ⟨idx, r, _, _, rfl⟩ := h1.managerChan_spec m hm
    rw [dynMsgSender_mkManagerMsg, Option.some.injEq] at hsend
    subst hsend
    have hc : 1 ≤ (s.chan (.indexed 0)).countP
        (fun x ↦ decide (dynMsgSender x = some (r.val + 1))) :=
      List.countP_pos_iff.mpr ⟨_, hm, by simp⟩
    exact workerTokens_alpha_chan0_false (h1.workerTokens_le r) hα hc
  have hrt_le1 : ∀ j, rowTokens s j ≤ 1 := fun j ↦ by
    rw [h1.rowTokens_eq j]; split_ifs <;> omega
  have h6 : ∀ r : Fin n,
      ((s.chan (.indexed (r.val + 1))).length = if r.val + 1 ∈ alpha s then 1 else 0) ∧
      (atW s r = 1 → r.val + 1 ∉ alpha s ∧ jW s r ∉ gamma s) := by
    intro r
    refine ⟨?_, ?_⟩
    · have hsp := h1.workerChan_spec r
      split_ifs at hsp ⊢ with hα
      · obtain ⟨idx, _, _, hq⟩ := hsp; simp [hq]
      · simp [hsp]
    · intro hact
      exact ⟨fun hα ↦ workerTokens_alpha_atW_false (h1.workerTokens_le r) hα hact,
        fun hγ ↦ rowTokens_le_one_not_busy_and_gamma (hrt_le1 (jW s r)) hact rfl hγ⟩
  have h7 : at0 s = 2 → pVal s ∉ alpha s ∧ pVal s ∈ Finset.Icc 1 (iVal s - 1) := by
    intro h2
    obtain ⟨hp1, hpn, hpi⟩ := h1.at0_two_p h2
    refine ⟨?_, Finset.mem_Icc.mpr ⟨hp1, hpi⟩⟩
    intro hα
    let r : Fin n := ⟨pVal s - 1, by omega⟩
    have hr : r.val + 1 = pVal s := by dsimp [r]; omega
    exact workerTokens_alpha_at0_two_false (h1.workerTokens_le r) (hr.symm ▸ hα) h2 hr.symm
  have hβ_witness : ∀ j ∈ beta s, ∃ r : Fin n, atW s r = 1 ∧ jW s r = j := by
    intro j hj
    rw [h1.beta_eq, Finset.mem_image] at hj
    obtain ⟨r, hr, rfl⟩ := hj
    rw [Finset.mem_filter] at hr
    exact ⟨r, hr.2, rfl⟩
  have h8 :
      (Pairwise fun r₁ r₂ : Fin n ↦
        Disjoint (chanTags s (.indexed (r₁.val + 1))) (chanTags s (.indexed (r₂.val + 1)))) ∧
      (∀ r : Fin n,
        Disjoint (chanTags s (.indexed (r.val + 1))) (beta s) ∧
        Disjoint (chanTags s (.indexed (r.val + 1))) (chanTags s (.indexed 0)) ∧
        Disjoint (chanTags s (.indexed (r.val + 1))) (gamma s)) ∧
      Disjoint (beta s) (chanTags s (.indexed 0)) ∧
      Disjoint (beta s) (gamma s) ∧
      Disjoint (chanTags s (.indexed 0)) (gamma s) ∧
      ((Finset.univ.biUnion fun r : Fin n ↦ chanTags s (.indexed (r.val + 1))) ∪
        beta s ∪ chanTags s (.indexed 0) ∪ gamma s = Finset.Icc 1 (iVal s - 1)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r₁ r₂ hne
      exact Finset.disjoint_left.mpr fun j hj1 hj2 ↦
        rowTokens_le_one_disjoint_workerChans hne (hrt_le1 j) hj1 hj2
    · intro r
      refine ⟨Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_,
        Finset.disjoint_left.mpr fun j hj1 hj2 ↦
          rowTokens_le_one_not_workerChan_and_managerChan (hrt_le1 j) hj1 hj2,
        Finset.disjoint_left.mpr fun j hj1 hj2 ↦
          rowTokens_le_one_not_workerChan_and_gamma (hrt_le1 j) hj1 hj2⟩
      obtain ⟨r', hact, hjr⟩ := hβ_witness j hj2
      exact rowTokens_le_one_not_workerChan_and_busy (hrt_le1 j) hj1 hact hjr
    · exact Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        obtain ⟨r, hact, hjr⟩ := hβ_witness j hj1
        exact rowTokens_le_one_not_busy_and_managerChan (hrt_le1 j) hact hjr hj2
    · exact Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        obtain ⟨r, hact, hjr⟩ := hβ_witness j hj1
        exact rowTokens_le_one_not_busy_and_gamma (hrt_le1 j) hact hjr hj2
    · exact Finset.disjoint_left.mpr fun j hj1 hj2 ↦
        rowTokens_le_one_not_managerChan_and_gamma (hrt_le1 j) hj1 hj2
    · ext j
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Icc]
      constructor
      · intro hj
        have hpos : 1 ≤ rowTokens s j := by
          rcases hj with ((⟨r, hr⟩ | hβ) | hc0) | hγ
          · exact rowTokens_pos_of_workerChan hr
          · obtain ⟨r, hact, hjr⟩ := hβ_witness j hβ
            exact rowTokens_pos_of_busy hact hjr
          · exact rowTokens_pos_of_managerChan hc0
          · exact rowTokens_pos_of_gamma hγ
        rw [h1.rowTokens_eq j] at hpos
        split_ifs at hpos with hrange
        · exact ⟨hrange.1, by omega⟩
        · omega
      · rintro ⟨hj1, hj2⟩
        have hrt := h1.rowTokens_eq j
        have hrange : 1 ≤ j ∧ j < iVal s := ⟨hj1, by have := h1.iVal_pos; omega⟩
        simp only [hrange, and_self, ↓reduceIte] at hrt
        rcases rowTokens_eq_one_cases hrt with ⟨r, hr⟩ | ⟨r, hact, hjr⟩ | hc0 | hγ
        · exact Or.inl (Or.inl (Or.inl ⟨r, hr⟩))
        · exact Or.inl (Or.inl (Or.inr (by
            rw [h1.beta_eq]
            exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hact⟩, hjr⟩)))
        · exact Or.inl (Or.inr hc0)
        · exact Or.inr hγ
  have h9 : ∀ p ∈ alpha s, ∃ idx ∈ Finset.Icc 1 (nRows s),
      s.chan (.indexed p) = [mkWorkerMsg (some (rowA s idx)) 0 idx] := by
    intro p hp
    have hpmem := Finset.mem_Icc.mp (h1.alpha_sub hp)
    have hpn : p ≤ n := le_trans hpmem.2 (Nat.min_le_left _ _)
    let r : Fin n := ⟨p - 1, by omega⟩
    have hr : r.val + 1 = p := by dsimp [r]; omega
    have hsp := h1.workerChan_spec r
    rw [hr] at hsp
    simp only [hp, ↓reduceIte] at hsp
    obtain ⟨idx, hidx1, hidx2, hq⟩ := hsp
    exact ⟨idx, Finset.mem_Icc.mpr ⟨hidx1, by have := h1.iVal_le; omega⟩, hq⟩
  have h10 : ∀ m ∈ s.chan (.indexed 0), ∃ idx ∈ Finset.Icc 1 (nRows s), ∃ p : ℕ,
      1 ≤ p ∧ p ≤ n ∧ m = mkManagerMsg (Matrix.vecMul (rowA s idx) (matB s)) p idx := by
    intro m hm
    obtain ⟨idx, r, hidx1, hidx2, heq⟩ := h1.managerChan_spec m hm
    exact ⟨idx, Finset.mem_Icc.mpr ⟨hidx1, by have := h1.iVal_le; omega⟩,
      r.val + 1, by omega, r.isLt, heq⟩
  have h12 : kVal s = nRows s → gamma s = Finset.Icc 1 (nRows s) := fun hk ↦
    (phase1_kVal_eq_nRows_imp h1 hk).2.1
  exact ⟨hα_sub, h1.iVal_le, ⟨h1.gamma_card, h1.kVal_le⟩, h5, h6, h7, h8, h9, h10,
    h1.rowC_spec, h12⟩

/-- **Theorem 2** (`\label{d2eq}`, Section 5.2): all 12 statements hold for every reachable state
`s` of `matMulAugDP` with `at_{P_0}^s ∉ {3, 4}` when there is at least one worker (`1 ≤ n`). -/
theorem theorem2_invariants (hn : 1 ≤ n) {s : MMState R L M n}
    (hreach : (matMulAugDP R L M n).Reachable s) (h3 : at0 s ≠ 3) (h4 : at0 s ≠ 4) :
    -- (1) α^s ⊆ {1, ..., i^s - 1}
    (alpha s ⊆ Finset.Icc 1 (iVal s - 1)) ∧
    -- (2) i^s - 1 ≤ N
    (iVal s - 1 ≤ nRows s) ∧
    -- (3) |γ^s| = k^s ≤ N
    ((gamma s).card = kVal s ∧ kVal s ≤ nRows s) ∧
    -- (4) at_{P_0}^s = 1 ∧ k^s < N → k^s < i^s - 1
    (at0 s = 1 → kVal s < nRows s → kVal s < iVal s - 1) ∧
    -- (5) [c_0]_2^s ∩ α^s = ∅
    (chanSenders s (.indexed 0) ∩ alpha s = ∅) ∧
    -- (6) ∀ r = 1..n: (a) |[c_r]^s| = 1 if r ∈ α^s else 0; (b) at_{P_r} = 1 → r ∉ α^s ∧ j_r ∉ γ^s
    (∀ r : Fin n,
      ((s.chan (.indexed (r.val + 1))).length = if r.val + 1 ∈ alpha s then 1 else 0) ∧
      (atW s r = 1 → r.val + 1 ∉ alpha s ∧ jW s r ∉ gamma s)) ∧
    -- (7) at_{P_0}^s = 2 → p^s ∉ α^s ∧ p^s ∈ {1, ..., i^s - 1}
    (at0 s = 2 → pVal s ∉ alpha s ∧ pVal s ∈ Finset.Icc 1 (iVal s - 1)) ∧
    -- (8) [c_1]_3^s ⊔ ... ⊔ [c_n]_3^s ⊔ β^s ⊔ [c_0]_3^s ⊔ γ^s = {1, ..., i^s - 1}
    ((Pairwise fun r₁ r₂ : Fin n ↦
        Disjoint (chanTags s (.indexed (r₁.val + 1))) (chanTags s (.indexed (r₂.val + 1)))) ∧
      (∀ r : Fin n,
        Disjoint (chanTags s (.indexed (r.val + 1))) (beta s) ∧
        Disjoint (chanTags s (.indexed (r.val + 1))) (chanTags s (.indexed 0)) ∧
        Disjoint (chanTags s (.indexed (r.val + 1))) (gamma s)) ∧
      Disjoint (beta s) (chanTags s (.indexed 0)) ∧
      Disjoint (beta s) (gamma s) ∧
      Disjoint (chanTags s (.indexed 0)) (gamma s) ∧
      ((Finset.univ.biUnion fun r : Fin n ↦ chanTags s (.indexed (r.val + 1))) ∪
        beta s ∪ chanTags s (.indexed 0) ∪ gamma s = Finset.Icc 1 (iVal s - 1))) ∧
    -- (9) ∀ p ∈ α^s, [c_p]^s = [(A_idx, 0, idx)] for some idx ∈ {1, ..., N}
    (∀ p ∈ alpha s, ∃ idx ∈ Finset.Icc 1 (nRows s),
      s.chan (.indexed p) = [mkWorkerMsg (some (rowA s idx)) 0 idx]) ∧
    -- (10) ∀ m ∈ [c_0]^s, ∃ idx ∈ {1, ..., N}, p ∈ {1, ..., n}, m = (A_idx B, p, idx)
    (∀ m ∈ s.chan (.indexed 0), ∃ idx ∈ Finset.Icc 1 (nRows s), ∃ p : ℕ,
      1 ≤ p ∧ p ≤ n ∧ m = mkManagerMsg (Matrix.vecMul (rowA s idx) (matB s)) p idx) ∧
    -- (11) ∀ j ∈ γ^s, C_j = A_j B
    (∀ j ∈ gamma s, rowC s j = Matrix.vecMul (rowA s j) (matB s)) ∧
    -- (12) k^s = N → γ^s = {1, ..., N}
    (kVal s = nRows s → gamma s = Finset.Icc 1 (nRows s)) := by
  have h1 := phase1Inv_of_reachable hreach h3 h4
  obtain ⟨c1, c2, c3, c5, c6, c7, c8, c9, c10, c11, c12⟩ :=
    theorem2_invariants_uncond hreach h3 h4
  exact ⟨c1, c2, c3, h1.at0_one_lt hn, c5, c6, c7, c8, c9, c10, c11, c12⟩

/-- Strict disjointness of all four `⊔` operations in diagrams (10) and (11) during the
computation phase (`at_{P_0}^s ∉ {3, 4}`, Remark before Theorem 2, lines 1280–1281):
1. On `P_0^{0 → 0}` (`α := α ⊔ {i}`): `i^s ∉ α^s`.
2. On `P_0^{1 → 2}` (`γ := γ ⊔ {j}`): the received row tag `jNew ∉ γ^s`.
3. On `P_0^{2 → 1}` (`α := α ⊔ {p}`): `p^s ∉ α^s`.
4. On `P_r^{0 → 1}` (`β := β ⊔ {j_r}`): the received row tag `jNew ∉ β^s`. -/
theorem disjoint_unions_phase1 {s : MMState R L M n}
    (hreach : (matMulAugDP R L M n).Reachable s) (h3 : at0 s ≠ 3) (h4 : at0 s ≠ 4) :
    (at0 s = 0 → iVal s ∉ alpha s) ∧
    (at0 s = 1 → ∀ row pNew jNew rest,
      s.chan (.indexed 0) = mkManagerMsg row pNew jNew :: rest → jNew ∉ gamma s) ∧
    (at0 s = 2 → pVal s ∉ alpha s) ∧
    (∀ (r : Fin n) yNew jNew rest,
      s.chan (.indexed (r.val + 1)) = mkWorkerMsg yNew 0 jNew :: rest → jNew ∉ beta s) := by
  obtain ⟨c1, _, _, _, _, c7, c8, _, _, _, _⟩ := theorem2_invariants_uncond hreach h3 h4
  refine ⟨?_, ?_, fun h2 ↦ (c7 h2).1, ?_⟩
  · intro _ hmem
    have hm := Finset.mem_Icc.mp (c1 hmem)
    have h1 := (phase1Inv_of_reachable hreach h3 h4).iVal_pos
    omega
  · intro _ row pNew jNew rest hch
    have hmem0 : jNew ∈ chanTags s (.indexed 0) :=
      (mem_chanTags_iff s (.indexed 0) jNew).mpr
        ⟨mkManagerMsg row pNew jNew, by rw [hch]; exact List.mem_cons_self,
          dynMsgTag_mkManagerMsg _ _ _⟩
    exact Finset.disjoint_left.mp c8.2.2.2.2.1 hmem0
  · intro r yNew jNew rest hch
    have hmemr : jNew ∈ chanTags s (.indexed (r.val + 1)) :=
      (mem_chanTags_iff s (.indexed (r.val + 1)) jNew).mpr
        ⟨mkWorkerMsg yNew 0 jNew, by rw [hch]; exact List.mem_cons_self,
          dynMsgTag_mkWorkerMsg _ _ _⟩
    exact Finset.disjoint_left.mp (c8.2.1 r).1 hmemr

end Theorem2

end

end Papers.arxiv_2110_08537
