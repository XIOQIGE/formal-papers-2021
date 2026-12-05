module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04112.LocalSeedFrontier

/-!
# Torus-Step Equivalence and Thinned Stub-Queue Step

This module defines the discrete torus nearest-neighbor step bijection (`torusBallStepEquiv`,
`torusStepToLattice`) and the thinned stub-queue step and root initializer (`popKeepStep`,
`initSubtreeRoot`) supporting Proposition 4.6 (``) of Ivan Kryven and
Rik Versendaal, *Giant component in the configuration model under geometric constraints*
(`arXiv:2108.04112`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_04112.torusBallStepEquiv`,
  `Papers.arxiv_2108_04112.torusStepToLattice`: bijection between `Option (Fin d × Bool)`
  lazy-walk increments and `torusBall i 1` when `3 ≤ k`.
- `Papers.arxiv_2108_04112.popKeepStep`, `Papers.arxiv_2108_04112.initSubtreeRoot`:
  stub-queue exploration step keeping `k_keep` frontier stubs while preserving `StubInv`,
  `StubCompInv`, and partial-matching fiber congruence.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal

/-! ### 1. Torus Nearest-Neighbor Step Equivalence -/

section TorusStepEquiv

private lemma sum_abs_lazyLatticeStep_le_one (d : ℕ) (s : Option (Fin d × Bool)) :
    ∑ j : Fin d, |ProbabilityTheory.lazyLatticeStep d s j| ≤ 1 := by
  cases s with
  | none => simp
  | some p =>
    rcases p with ⟨r, b⟩
    cases b <;>
      simp only [ProbabilityTheory.lazyLatticeStep_some_true,
        ProbabilityTheory.lazyLatticeStep_some_false, Pi.neg_apply, abs_neg, Pi.single_apply,
        apply_ite abs, abs_one, abs_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_rfl]

private lemma abs_lazyLatticeStep_apply_le_one (d : ℕ) (s : Option (Fin d × Bool)) (j : Fin d) :
    |ProbabilityTheory.lazyLatticeStep d s j| ≤ 1 :=
  (Finset.single_le_sum (fun r _ ↦ abs_nonneg (ProbabilityTheory.lazyLatticeStep d s r))
    (Finset.mem_univ j)).trans (sum_abs_lazyLatticeStep_le_one d s)

private lemma add_intToTorus_lazyLatticeStep_mem {d k : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    (i : CompartmentIdx d k) (s : Option (Fin d × Bool)) :
    i + ProbabilityTheory.intToTorus (L := k) (ProbabilityTheory.lazyLatticeStep d s) ∈
      ProbabilityTheory.torusBall i 1 := by
  rw [ProbabilityTheory.mem_torusBall]
  have hzero : ProbabilityTheory.intToTorus (L := k) (0 : Fin d → ℤ) = 0 := by
    ext j; simp
  have hd : ProbabilityTheory.torusLeeDist 0
      (ProbabilityTheory.intToTorus (L := k) (ProbabilityTheory.lazyLatticeStep d s)) =
      ∑ j : Fin d, (ProbabilityTheory.lazyLatticeStep d s j).natAbs := by
    rw [← hzero, ProbabilityTheory.torusDist_intToTorus_eq (m := 1) (by omega)
      (fun j ↦ by simpa using abs_lazyLatticeStep_apply_le_one d s j)]
    simp
  have hdist : ProbabilityTheory.torusLeeDist i
      (i + ProbabilityTheory.intToTorus (L := k) (ProbabilityTheory.lazyLatticeStep d s)) ≤ 1 := by
    nth_rw 1 [← add_zero i]
    rw [ProbabilityTheory.torusDist_add_left, hd]
    have hz : (∑ j : Fin d, (lazyLatticeStep d s j).natAbs) ≤ 1 := by
      have hz' : (∑ j : Fin d, ((lazyLatticeStep d s j).natAbs : ℤ)) ≤ 1 := by
        simpa [← Int.abs_eq_natAbs] using sum_abs_lazyLatticeStep_le_one d s
      exact_mod_cast hz'
    exact hz
  exact hdist

/-- Canonical bijection between lazy lattice increments `Option (Fin d × Bool)` and allowed
target compartments `torusBall i 1` whenever `3 ≤ k`. -/
noncomputable def torusBallStepEquiv {d k : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    (i : CompartmentIdx d k) :
    Option (Fin d × Bool) ≃ ↥(ProbabilityTheory.torusBall i 1) :=
  Equiv.ofBijective
    (fun s ↦ ⟨i + ProbabilityTheory.intToTorus (L := k) (ProbabilityTheory.lazyLatticeStep d s),
      add_intToTorus_lazyLatticeStep_mem hk3 i s⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun s₁ s₂ h ↦ by
        have heq := add_left_cancel (congrArg Subtype.val h)
        have hstep := ProbabilityTheory.injOn_intToTorus_l1Ball (d := d) (L := k) 1 (by omega)
          (sum_abs_lazyLatticeStep_le_one d s₁) (sum_abs_lazyLatticeStep_le_one d s₂) heq
        exact ProbabilityTheory.lazyLatticeStep_injective d hstep,
      by
        have hc : Fintype.card ↥(ProbabilityTheory.torusBall i 1) = 2 * d + 1 :=
          (Fintype.card_coe _).trans (torusBall_one_card_eq hk3 i)
        rw [hc]; simp [Fintype.card_option, Fintype.card_prod]; ring⟩)

@[simp]
theorem torusBallStepEquiv_apply {d k : ℕ} [NeZero k] (hk3 : 3 ≤ k) (i : CompartmentIdx d k)
    (s : Option (Fin d × Bool)) :
    (torusBallStepEquiv hk3 i s).1 =
      i + ProbabilityTheory.intToTorus (L := k) (ProbabilityTheory.lazyLatticeStep d s) := by
  rfl

/-- Integer lattice step corresponding to a nearest-neighbor torus compartment `j` from `i`. -/
noncomputable def torusStepToLattice {d k : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    (i j : CompartmentIdx d k) : Fin d → ℤ :=
  if hj : j ∈ ProbabilityTheory.torusBall i 1 then
    ProbabilityTheory.lazyLatticeStep d ((torusBallStepEquiv hk3 i).symm ⟨j, hj⟩)
  else 0

theorem torusStepToLattice_def {d k : ℕ} [NeZero k] (hk3 : 3 ≤ k) (i j : CompartmentIdx d k) :
    torusStepToLattice hk3 i j =
      if hj : j ∈ ProbabilityTheory.torusBall i 1 then
        ProbabilityTheory.lazyLatticeStep d ((torusBallStepEquiv hk3 i).symm ⟨j, hj⟩)
      else 0 := by rfl

theorem add_intToTorus_torusStepToLattice {d k : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {i j : CompartmentIdx d k} (hj : j ∈ ProbabilityTheory.torusBall i 1) :
    i + ProbabilityTheory.intToTorus (L := k) (torusStepToLattice hk3 i j) = j := by
  simp only [torusStepToLattice_def, hj, ↓reduceDIte]
  have h1 := congrArg Subtype.val ((torusBallStepEquiv hk3 i).apply_symm_apply ⟨j, hj⟩)
  simpa only [torusBallStepEquiv_apply] using h1

theorem torusStepToLattice_add_intToTorus {d k : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    (i : CompartmentIdx d k) (s : Option (Fin d × Bool)) :
    torusStepToLattice hk3 i
        (i + ProbabilityTheory.intToTorus (L := k) (ProbabilityTheory.lazyLatticeStep d s)) =
      ProbabilityTheory.lazyLatticeStep d s := by
  have hm := add_intToTorus_lazyLatticeStep_mem hk3 i s
  simp only [torusStepToLattice_def, hm, ↓reduceDIte]
  have hs : (⟨i + ProbabilityTheory.intToTorus (L := k) (ProbabilityTheory.lazyLatticeStep d s),
      hm⟩ : ↥(ProbabilityTheory.torusBall i 1)) = torusBallStepEquiv hk3 i s := rfl
  rw [hs, Equiv.symm_apply_apply]

theorem lazyLatticeStepMeasure_real_torusStepToLattice {d k : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {i j : CompartmentIdx d k} (hj : j ∈ ProbabilityTheory.torusBall i 1) :
    (ProbabilityTheory.lazyLatticeStepMeasure d).real {torusStepToLattice hk3 i j} =
      1 / (2 * (d : ℝ) + 1) := by
  simp only [torusStepToLattice_def, hj, ↓reduceDIte,
    ProbabilityTheory.lazyLatticeStepMeasure_real_step]

theorem torusStepToLattice_eq_lazyLatticeStep_iff {d k : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    (i : CompartmentIdx d k) {j : CompartmentIdx d k} (hj : j ∈ ProbabilityTheory.torusBall i 1)
    (s : Option (Fin d × Bool)) :
    torusStepToLattice hk3 i j = ProbabilityTheory.lazyLatticeStep d s ↔
      j = i + ProbabilityTheory.intToTorus (L := k) (ProbabilityTheory.lazyLatticeStep d s) := by
  constructor
  · intro h
    rw [← add_intToTorus_torusStepToLattice hk3 hj, h]
  · intro h
    subst h
    exact torusStepToLattice_add_intToTorus hk3 i s

theorem injOn_torusStepToLattice {d k : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    (i : CompartmentIdx d k) :
    Set.InjOn (torusStepToLattice hk3 i) (ProbabilityTheory.torusBall i 1) := by
  intro j₁ hj₁ j₂ hj₂ h
  have h1 := add_intToTorus_torusStepToLattice hk3 hj₁
  have h2 := add_intToTorus_torusStepToLattice hk3 hj₂
  rw [← h1, ← h2, h]

theorem sum_abs_torusStepToLattice_le_one {d k : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    (i j : CompartmentIdx d k) :
    ∑ r : Fin d, |torusStepToLattice hk3 i j r| ≤ 1 := by
  rw [torusStepToLattice_def]
  split_ifs
  · exact sum_abs_lazyLatticeStep_le_one d _
  · simp

end TorusStepEquiv

/-! ### 2. Thinned Stub-Queue Exploration Step and Root Initialization -/

section PopKeepAndInit

/-- Pop one stub `h'` from `st.Q_cur`, keeping `k_keep` fresh stubs of `σ h'` in `Q_next`
and moving the remaining `drop k_keep` stubs to `Q_abandoned`. -/
def popKeepStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} (k_keep : ℕ)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) : StubState deg :=
  match st.Q_cur with
  | [] => st
  | h' :: rest =>
    let u := σ h'
    let A' := insert h' (insert u st.A)
    let f' := fun x ↦ if x = h' then u else if x = u then h' else st.f x
    if u ≠ h' ∧ u.1 ∉ st.V_seen then
      let allOther := vertexHalfEdgesOther deg u
      ⟨A', f', insert u.1 st.V_seen, insert u.1 st.V_cur, rest,
        st.Q_next ++ allOther.take k_keep, st.Q_abandoned ++ allOther.drop k_keep, st.gen⟩
    else
      ⟨A', f', st.V_seen, st.V_cur, rest.erase u, st.Q_next.erase u,
        st.Q_abandoned.erase u, st.gen⟩

theorem popKeepStep_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} (k_keep : ℕ)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    popKeepStep k_keep σ st =
      match st.Q_cur with
      | [] => st
      | h' :: rest =>
        let u := σ h'
        let A' := insert h' (insert u st.A)
        let f' := fun x ↦ if x = h' then u else if x = u then h' else st.f x
        if u ≠ h' ∧ u.1 ∉ st.V_seen then
          let allOther := vertexHalfEdgesOther deg u
          ⟨A', f', insert u.1 st.V_seen, insert u.1 st.V_cur, rest,
            st.Q_next ++ allOther.take k_keep, st.Q_abandoned ++ allOther.drop k_keep, st.gen⟩
        else
          ⟨A', f', st.V_seen, st.V_cur, rest.erase u, st.Q_next.erase u,
            st.Q_abandoned.erase u, st.gen⟩ := by rfl

theorem popKeepStep_gen {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} (k_keep : ℕ)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    (popKeepStep k_keep σ st).gen = st.gen := by
  cases hQ : st.Q_cur with
  | nil => simp [popKeepStep_def, hQ]
  | cons h' rest => rw [popKeepStep_def, hQ]; dsimp only; split_ifs <;> rfl

theorem popKeepStep_eq_of_head_eq {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (k_keep : ℕ) {σ σ' : Equiv.Perm (SimpleGraph.HalfEdge deg)} {st : StubState deg}
    (hhead : ∀ h' rest, st.Q_cur = h' :: rest → σ' h' = σ h') :
    popKeepStep k_keep σ' st = popKeepStep k_keep σ st := by
  cases hQ : st.Q_cur with
  | nil => simp [popKeepStep_def, hQ]
  | cons h' rest => simp only [popKeepStep_def, hQ, hhead h' rest hQ]

theorem popKeepStep_congr_of_agreesOn {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (k_keep : ℕ) {σ σ' : Equiv.Perm (SimpleGraph.HalfEdge deg)} {st : StubState deg}
    {A_tot : Finset (SimpleGraph.HalfEdge deg)}
    {f_tot : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg}
    (hsub : (popKeepStep k_keep σ st).A ⊆ A_tot)
    (hagr : AgreesOn A_tot f_tot σ) (hagr' : AgreesOn A_tot f_tot σ') :
    popKeepStep k_keep σ' st = popKeepStep k_keep σ st := by
  cases hQ : st.Q_cur with
  | nil => simp [popKeepStep_def, hQ]
  | cons h' rest =>
    have hh'_mem : h' ∈ (popKeepStep k_keep σ st).A := by
      rw [popKeepStep_def, hQ]; dsimp only
      split_ifs <;> exact Finset.mem_insert_self _ _
    have hσeq : σ' h' = σ h' :=
      (agreesOn_iff.mp hagr' h' (hsub hh'_mem)).trans (agreesOn_iff.mp hagr h' (hsub hh'_mem)).symm
    simp only [popKeepStep_def, hQ, hσeq]

private lemma notMem_A_of_invol_sm {α : Type*} {A : Finset α} {f σ : α → α}
    (hinv : Function.Involutive σ) (hagr : AgreesOn A f σ) (hf : ∀ x ∈ A, f x ∈ A)
    {h' : α} (hh' : h' ∉ A) : σ h' ∉ A := fun hm ↦
  hh' (((hinv h').symm.trans (agreesOn_iff.mp hagr (σ h') hm)) ▸ hf (σ h') hm)

theorem StubInv.popKeepStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} (k_keep : ℕ)
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    {st : StubState deg} (hinv : StubInv st) (hagr : AgreesOn st.A st.f σ) :
    StubInv (popKeepStep k_keep σ st) := by
  cases hQ : st.Q_cur with
  | nil => simpa [popKeepStep_def, hQ] using hinv
  | cons h' rest =>
    have hh'_mem : h' ∈ st.Q_cur := hQ ▸ List.mem_cons_self
    have hh'_not_A : h' ∉ st.A := hinv.A_disj_Q_cur h' hh'_mem
    have hu_not_A : σ h' ∉ st.A := notMem_A_of_invol_sm hσ hagr hinv.f_closed hh'_not_A
    have hrest_nd := (List.nodup_cons.mp (hQ ▸ hinv.Q_cur_nodup)).2
    have hh'_not_rest : h' ∉ rest := (List.nodup_cons.mp (hQ ▸ hinv.Q_cur_nodup)).1
    have hf_cl : ∀ x ∈ insert h' (insert (σ h') st.A),
        (if x = h' then σ h' else if x = σ h' then h' else st.f x) ∈
          insert h' (insert (σ h') st.A) := fun x hx ↦ by
      split_ifs with h1 h2
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (hinv.f_closed x (by simpa [h1, h2] using hx)))
    have hmem_rest {x} (hx : x ∈ rest) : x ∈ st.Q_cur := hQ ▸ List.mem_cons_of_mem _ hx
    have hh'_V : h'.1 ∈ st.V_seen := (hinv.halfEdges_eq h').mpr (.inr (.inl hh'_mem))
    rw [popKeepStep_def, hQ]; dsimp only
    split_ifs with hfresh
    · let allOther := vertexHalfEdgesOther deg (σ h')
      have hall_nd : allOther.Nodup := nodup_vertexHalfEdgesOther deg (σ h')
      have htake_nd : (allOther.take k_keep).Nodup := hall_nd.sublist (List.take_sublist _ _)
      have hdrop_nd : (allOther.drop k_keep).Nodup := hall_nd.sublist (List.drop_sublist _ _)
      have htd_disj : ∀ x ∈ allOther.take k_keep, x ∉ allOther.drop k_keep := by
        have hnd := hall_nd; rw [← List.take_append_drop k_keep allOther, List.nodup_append] at hnd
        exact fun x hx1 hx2 ↦ hnd.2.2 x hx1 x hx2 rfl
      have hu_no (x : SimpleGraph.HalfEdge deg) (hx : x.1 = (σ h').1) :
          x ∉ st.A ∧ x ∉ st.Q_cur ∧ x ∉ st.Q_next ∧ x ∉ st.Q_abandoned := by
        have := (hinv.halfEdges_eq x).not.mp (hx ▸ hfresh.2); tauto
      refine
        { f_closed := hf_cl
          V_cur_sub := Finset.insert_subset_insert _ hinv.V_cur_sub
          Q_cur_nodup := hrest_nd
          Q_next_nodup := hinv.Q_next_nodup.append htake_nd fun x hx1 hx2 ↦
            (hu_no x (mem_vertexHalfEdgesOther.mp (List.mem_of_mem_take hx2)).1).2.2.1 hx1
          Q_ab_nodup := hinv.Q_ab_nodup.append hdrop_nd fun x hx1 hx2 ↦
            (hu_no x (mem_vertexHalfEdgesOther.mp (List.mem_of_mem_drop hx2)).1).2.2.2 hx1
          A_disj_Q_cur := fun x hx1 hx2 ↦ by
            simp only [Finset.mem_insert] at hx2; rcases hx2 with hxh | hxu | hA
            · exact hh'_not_rest (hxh ▸ hx1)
            · exact (hu_no (σ h') rfl).2.1 (hmem_rest (hxu ▸ hx1))
            · exact hinv.A_disj_Q_cur x (hmem_rest hx1) hA
          A_disj_Q_next := fun x hx1 hx2 ↦ by
            simp only [List.mem_append] at hx1; simp only [Finset.mem_insert] at hx2
            rcases hx1 with h1 | h2
            · rcases hx2 with hxh | hxu | hA
              · exact hinv.Q_cur_disj_next h' hh'_mem (hxh ▸ h1)
              · exact (hu_no (σ h') rfl).2.2.1 (hxu ▸ h1)
              · exact hinv.A_disj_Q_next x h1 hA
            · obtain ⟨h1, hne⟩ := mem_vertexHalfEdgesOther.mp (List.mem_of_mem_take h2)
              rcases hx2 with hxh | hxu | hA
              · exact (hu_no h' (hxh ▸ h1)).2.1 hh'_mem
              · exact hne hxu
              · exact (hu_no x h1).1 hA
          A_disj_Q_ab := fun x hx1 hx2 ↦ by
            simp only [List.mem_append] at hx1; simp only [Finset.mem_insert] at hx2
            rcases hx1 with h1 | h2
            · rcases hx2 with hxh | hxu | hA
              · exact hinv.Q_cur_disj_ab h' hh'_mem (hxh ▸ h1)
              · exact (hu_no (σ h') rfl).2.2.2 (hxu ▸ h1)
              · exact hinv.A_disj_Q_ab x h1 hA
            · obtain ⟨h1, hne⟩ := mem_vertexHalfEdgesOther.mp (List.mem_of_mem_drop h2)
              rcases hx2 with hxh | hxu | hA
              · exact (hu_no h' (hxh ▸ h1)).2.1 hh'_mem
              · exact hne hxu
              · exact (hu_no x h1).1 hA
          Q_cur_disj_next := fun x hx1 hx2 ↦ by
            rcases List.mem_append.mp hx2 with h1 | h2
            · exact hinv.Q_cur_disj_next x (hmem_rest hx1) h1
            · exact (hu_no x (mem_vertexHalfEdgesOther.mp (List.mem_of_mem_take h2)).1).2.1
                (hmem_rest hx1)
          Q_cur_disj_ab := fun x hx1 hx2 ↦ by
            rcases List.mem_append.mp hx2 with h1 | h2
            · exact hinv.Q_cur_disj_ab x (hmem_rest hx1) h1
            · exact (hu_no x (mem_vertexHalfEdgesOther.mp (List.mem_of_mem_drop h2)).1).2.1
                (hmem_rest hx1)
          Q_next_disj_ab := fun x hx1 hx2 ↦ by
            rcases List.mem_append.mp hx1 with h1 | h2 <;>
              rcases List.mem_append.mp hx2 with g1 | g2
            · exact hinv.Q_next_disj_ab x h1 g1
            · exact (hu_no x (mem_vertexHalfEdgesOther.mp (List.mem_of_mem_drop g2)).1).2.2.1 h1
            · exact (hu_no x (mem_vertexHalfEdgesOther.mp (List.mem_of_mem_take h2)).1).2.2.2 g1
            · exact htd_disj x h2 g2
          halfEdges_eq := fun x ↦ by
            simp only [Finset.mem_insert, List.mem_append]
            by_cases hxu : x.1 = (σ h').1
            · have hno := hu_no x hxu
              have hx_ne_h' : x ≠ h' := fun e ↦ hno.2.1 (e ▸ hh'_mem)
              constructor
              · rintro (hxu' | hV)
                · by_cases h1 : x = σ h'
                  · exact .inl (.inr (.inl h1))
                  · have hxall : x ∈ allOther := mem_vertexHalfEdgesOther.mpr ⟨hxu', h1⟩
                    rw [← List.take_append_drop k_keep allOther, List.mem_append] at hxall
                    rcases hxall with ht | hd
                    · exact .inr (.inr (.inl (.inr ht)))
                    · exact .inr (.inr (.inr (.inr hd)))
                · exact (hfresh.2 (hxu ▸ hV)).elim
              · rintro ((rfl | rfl | hA) | hr | (hn | ht) | (ha | hd))
                · exact (hx_ne_h' rfl).elim
                · exact .inl rfl
                · exact (hno.1 hA).elim
                · exact (hno.2.1 (hmem_rest hr)).elim
                · exact (hno.2.2.1 hn).elim
                · exact .inl (mem_vertexHalfEdgesOther.mp (List.mem_of_mem_take ht)).1
                · exact (hno.2.2.2 ha).elim
                · exact .inl (mem_vertexHalfEdgesOther.mp (List.mem_of_mem_drop hd)).1
            · rw [hinv.halfEdges_eq x, hQ, List.mem_cons]
              refine ⟨fun h ↦ ?_, fun h ↦ .inr ?_⟩
              · rcases h with e | hV
                · exact (hxu e).elim
                · tauto
              rcases h with (rfl | rfl | hA) | hr | (hn | ht) | (ha | hd)
              · exact .inr (.inl (.inl rfl))
              · exact (hxu rfl).elim
              · exact .inl hA
              · exact .inr (.inl (.inr hr))
              · exact .inr (.inr (.inl hn))
              · exact (hxu (mem_vertexHalfEdgesOther.mp (List.mem_of_mem_take ht)).1).elim
              · exact .inr (.inr (.inr ha))
              · exact (hxu (mem_vertexHalfEdgesOther.mp (List.mem_of_mem_drop hd)).1).elim
          Q_cur_in_V_cur := fun x hx ↦
            Finset.mem_insert_of_mem (hinv.Q_cur_in_V_cur x (hmem_rest hx))
          Q_next_in_V_cur := fun x hx ↦ by
            simp only [List.mem_append, Finset.mem_insert] at hx ⊢
            rcases hx with h1 | h2
            · exact .inr (hinv.Q_next_in_V_cur x h1)
            · exact .inl (mem_vertexHalfEdgesOther.mp (List.mem_of_mem_take h2)).1 }
    · refine
        { f_closed := hf_cl
          V_cur_sub := hinv.V_cur_sub
          Q_cur_nodup := hrest_nd.erase _
          Q_next_nodup := hinv.Q_next_nodup.erase _
          Q_ab_nodup := hinv.Q_ab_nodup.erase _
          A_disj_Q_cur := fun x hx1 hx2 ↦ by
            simp only [Finset.mem_insert] at hx2; rcases hx2 with hxh | hxu | hA
            · exact hh'_not_rest (List.mem_of_mem_erase (hxh ▸ hx1))
            · exact hrest_nd.not_mem_erase (hxu ▸ hx1)
            · exact hinv.A_disj_Q_cur x (hmem_rest (List.mem_of_mem_erase hx1)) hA
          A_disj_Q_next := fun x hx1 hx2 ↦ by
            simp only [Finset.mem_insert] at hx2; rcases hx2 with hxh | hxu | hA
            · exact hinv.Q_cur_disj_next h' hh'_mem (List.mem_of_mem_erase (hxh ▸ hx1))
            · exact hinv.Q_next_nodup.not_mem_erase (hxu ▸ hx1)
            · exact hinv.A_disj_Q_next x (List.mem_of_mem_erase hx1) hA
          A_disj_Q_ab := fun x hx1 hx2 ↦ by
            simp only [Finset.mem_insert] at hx2; rcases hx2 with hxh | hxu | hA
            · exact hinv.Q_cur_disj_ab h' hh'_mem (List.mem_of_mem_erase (hxh ▸ hx1))
            · exact hinv.Q_ab_nodup.not_mem_erase (hxu ▸ hx1)
            · exact hinv.A_disj_Q_ab x (List.mem_of_mem_erase hx1) hA
          Q_cur_disj_next := fun x hx1 hx2 ↦ hinv.Q_cur_disj_next x
            (hmem_rest (List.mem_of_mem_erase hx1)) (List.mem_of_mem_erase hx2)
          Q_cur_disj_ab := fun x hx1 hx2 ↦ hinv.Q_cur_disj_ab x
            (hmem_rest (List.mem_of_mem_erase hx1)) (List.mem_of_mem_erase hx2)
          Q_next_disj_ab := fun x hx1 hx2 ↦ hinv.Q_next_disj_ab x
            (List.mem_of_mem_erase hx1) (List.mem_of_mem_erase hx2)
          halfEdges_eq := fun x ↦ by
            rw [hinv.halfEdges_eq x, hQ, List.mem_cons]
            simp only [Finset.mem_insert]
            by_cases hxu : x = σ h'
            · subst hxu
              have huV : (σ h').1 ∈ st.V_seen := by
                rcases not_and_or.mp hfresh with h1 | h2
                · rw [not_not.mp h1]; exact hh'_V
                · exact not_not.mp h2
              rw [hinv.halfEdges_eq (σ h'), hQ, List.mem_cons] at huV; simp [huV]
            · simp [List.mem_erase_of_ne hxu]; tauto
          Q_cur_in_V_cur := fun x hx ↦
            hinv.Q_cur_in_V_cur x (hmem_rest (List.mem_of_mem_erase hx))
          Q_next_in_V_cur := fun x hx ↦
            hinv.Q_next_in_V_cur x (List.mem_of_mem_erase hx) }

theorem StubCompInv.popKeepStep {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (k_keep : ℕ) {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hallow : IsAllowedPartialMatching σ) {v₀ : CompartmentVertex d k m} {st : StubState deg}
    (hinv : StubInv st) (hcinv : StubCompInv σ v₀ st) :
    StubCompInv σ v₀ (popKeepStep k_keep σ st) := by
  have hσ : Function.Involutive σ := (isAllowedPartialMatching_iff.mp hallow).1
  cases hQ : st.Q_cur with
  | nil => simpa [popKeepStep_def, hQ] using hcinv
  | cons h' rest =>
    have hh'_mem : h' ∈ st.Q_cur := hQ ▸ List.mem_cons_self
    have hagr' : AgreesOn (insert h' (insert (σ h') st.A))
        (fun x ↦ if x = h' then σ h' else if x = σ h' then h' else st.f x) σ := by
      rw [agreesOn_iff]; intro x hx; simp only [Finset.mem_insert] at hx
      split_ifs with h1 h2
      · rw [h1]
      · rw [h2, hσ h']
      · exact agreesOn_iff.mp hcinv.agrees x (by simpa [h1, h2] using hx)
    have hdist_u : σ h' ≠ h' → ProbabilityTheory.torusLeeDist v₀.1 (σ h').1.1 ≤ st.gen + 1 :=
      fun hne ↦ (ProbabilityTheory.torusDist_triangle v₀.1 h'.1.1 (σ h').1.1).trans
        (Nat.add_le_add (hcinv.torusDist_cur h' hh'_mem)
          (areAllowedCompartments_iff.mp ((isAllowedPartialMatching_iff.mp hallow).2 h' hne)))
    have hmem_rest {x} (hx : x ∈ rest) : x ∈ st.Q_cur := hQ ▸ List.mem_cons_of_mem _ hx
    rw [popKeepStep_def, hQ]; dsimp only
    split_ifs with hfresh
    · refine
        { agrees := hagr'
          v₀_mem := Finset.mem_insert_of_mem hcinv.v₀_mem
          V_cur_sub_comp := Finset.insert_subset_iff.mpr ⟨?_, hcinv.V_cur_sub_comp⟩
          torusDist_cur := fun x hx ↦ hcinv.torusDist_cur x (hmem_rest hx)
          torusDist_next := fun x hx ↦ by
            rcases List.mem_append.mp hx with h1 | h2
            · exact hcinv.torusDist_next x h1
            · rw [(mem_vertexHalfEdgesOther.mp (List.mem_of_mem_take h2)).1]
              exact hdist_u hfresh.1 }
      have hh'c := hcinv.V_cur_sub_comp (hinv.Q_cur_in_V_cur h' hh'_mem)
      obtain ⟨_, he⟩ := (toCompartmentGraph_adj_of_involutive hσ _ _).mpr ⟨h', hfresh.1, rfl, rfl⟩
      exact mem_componentFinset.mpr ((mem_componentFinset.mp hh'c).trans he.reachable)
    · refine
        { agrees := hagr'
          v₀_mem := hcinv.v₀_mem
          V_cur_sub_comp := hcinv.V_cur_sub_comp
          torusDist_cur := fun x hx ↦
            hcinv.torusDist_cur x (hmem_rest (List.mem_of_mem_erase hx))
          torusDist_next := fun x hx ↦ hcinv.torusDist_next x (List.mem_of_mem_erase hx) }

theorem agreesOn_popKeepStep_of_agreesOn {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (k_keep : ℕ) {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    {st : StubState deg} (hagr : AgreesOn st.A st.f σ) :
    AgreesOn (popKeepStep k_keep σ st).A (popKeepStep k_keep σ st).f σ := by
  cases hQ : st.Q_cur with
  | nil => simpa [popKeepStep_def, hQ] using hagr
  | cons h' rest =>
    rw [popKeepStep_def, hQ]; dsimp only
    have ha' : AgreesOn (insert h' (insert (σ h') st.A))
        (fun x ↦ if x = h' then σ h' else if x = σ h' then h' else st.f x) σ := by
      rw [agreesOn_iff]; intro x hx; simp only [Finset.mem_insert] at hx
      split_ifs with h1 h2
      · rw [h1]
      · rw [h2, hσ h']
      · exact agreesOn_iff.mp hagr x (by simpa [h1, h2] using hx)
    split_ifs <;> exact ha'

theorem agreesOn_old_popKeepStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} (k_keep : ℕ)
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    {st : StubState deg} (hinv : StubInv st) (hagr : AgreesOn st.A st.f σ) :
    AgreesOn st.A st.f (popKeepStep k_keep σ st).f := by
  cases hQ : st.Q_cur with
  | nil => simp [popKeepStep_def, hQ, agreesOn_iff]
  | cons h' rest =>
    have hh'_not_A : h' ∉ st.A := hinv.A_disj_Q_cur h' (hQ ▸ List.mem_cons_self)
    have hu_not_A : σ h' ∉ st.A := notMem_A_of_invol_sm hσ hagr hinv.f_closed hh'_not_A
    rw [popKeepStep_def, hQ]; dsimp only
    split_ifs <;> exact agreesOn_iff.mpr fun x hx ↦ by
      simp [show x ≠ h' from fun e ↦ hh'_not_A (e ▸ hx),
        show x ≠ σ h' from fun e ↦ hu_not_A (e ▸ hx)]

theorem A_subset_popKeepStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} (k_keep : ℕ)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    st.A ⊆ (popKeepStep k_keep σ st).A := by
  cases hQ : st.Q_cur with
  | nil => simp [popKeepStep_def, hQ]
  | cons h' rest =>
    rw [popKeepStep_def, hQ]; dsimp only
    split_ifs <;> exact fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)

theorem V_seen_subset_popKeepStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} (k_keep : ℕ)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    st.V_seen ⊆ (popKeepStep k_keep σ st).V_seen := by
  cases hQ : st.Q_cur with
  | nil => simp [popKeepStep_def, hQ]
  | cons h' rest => rw [popKeepStep_def, hQ]; dsimp only; split_ifs <;> simp

theorem V_cur_subset_popKeepStep {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} (k_keep : ℕ)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    (popKeepStep k_keep σ st).V_cur ⊆
      st.V_cur ∪ ((popKeepStep k_keep σ st).V_seen \ st.V_seen) := by
  cases hQ : st.Q_cur with
  | nil => simp [popKeepStep_def, hQ]
  | cons h' rest =>
    rw [popKeepStep_def, hQ]; dsimp only
    split_ifs with hfresh
    · intro x hx
      simp only [Finset.mem_insert] at hx
      simp only [Finset.mem_union, Finset.mem_sdiff]
      rcases hx with rfl | hx
      · exact .inr ⟨Finset.mem_insert_self _ _, hfresh.2⟩
      · exact .inl hx
    · exact Finset.subset_union_left

theorem card_A_sdiff_popKeepStep_le {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (k_keep : ℕ) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    #((popKeepStep k_keep σ st).A \ st.A) ≤ 2 := by
  cases hQ : st.Q_cur with
  | nil => simp [popKeepStep_def, hQ]
  | cons h' rest =>
    rw [popKeepStep_def, hQ]; dsimp only
    have hle : insert h' (insert (σ h') st.A) \ st.A ⊆ {h', σ h'} := fun x hx ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
    split_ifs <;> exact (Finset.card_le_card hle).trans Finset.card_le_two

theorem card_V_seen_sdiff_popKeepStep_le {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (k_keep : ℕ) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    #((popKeepStep k_keep σ st).V_seen \ st.V_seen) ≤ 1 := by
  cases hQ : st.Q_cur with
  | nil => simp [popKeepStep_def, hQ]
  | cons h' rest =>
    rw [popKeepStep_def, hQ]; dsimp only; split_ifs
    · exact (Finset.card_le_card fun x hx ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        exact hx.1.resolve_right hx.2).trans_eq (Finset.card_singleton _)
    · simp

theorem popKeepStep_V_seen_torusDist {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (k_keep : ℕ)
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hallow : IsAllowedPartialMatching σ)
    {v₀ : CompartmentVertex d k m} {st : StubState deg} (hcinv : StubCompInv σ v₀ st)
    {x : CompartmentVertex d k m} (hx : x ∈ (popKeepStep k_keep σ st).V_seen \ st.V_seen) :
    ProbabilityTheory.torusLeeDist v₀.1 x.1 ≤ st.gen + 1 := by
  cases hQ : st.Q_cur with
  | nil => simp [popKeepStep_def, hQ] at hx
  | cons h' rest =>
    rw [popKeepStep_def, hQ] at hx; dsimp only at hx
    split_ifs at hx with hfresh
    · simp only [Finset.mem_sdiff, Finset.mem_insert] at hx
      rcases hx.1 with rfl | hx_old
      · exact (ProbabilityTheory.torusDist_triangle v₀.1 h'.1.1 (σ h').1.1).trans
          (Nat.add_le_add (hcinv.torusDist_cur h' (hQ ▸ List.mem_cons_self))
            (areAllowedCompartments_iff.mp ((isAllowedPartialMatching_iff.mp hallow).2 h'
              hfresh.1)))
      · exact (hx.2 hx_old).elim
    · simp at hx

/-- Pause `st` and restart a single-stub exploration at `h_root` (if `h_root` is unexposed
in `st.Q_abandoned`). -/
def initSubtreeRoot {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) (h_root : SimpleGraph.HalfEdge deg) : StubState deg :=
  let stp := pauseStubState st
  if h_root ∈ stp.Q_abandoned then
    ⟨stp.A, stp.f, stp.V_seen, {h_root.1}, [h_root], [], stp.Q_abandoned.erase h_root, 0⟩
  else stp

theorem initSubtreeRoot_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) (h_root : SimpleGraph.HalfEdge deg) :
    initSubtreeRoot st h_root =
      let stp := pauseStubState st
      if h_root ∈ stp.Q_abandoned then
        ⟨stp.A, stp.f, stp.V_seen, {h_root.1}, [h_root], [], stp.Q_abandoned.erase h_root, 0⟩
      else stp := by rfl

theorem initSubtreeRoot_of_mem {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {st : StubState deg} {h_root : SimpleGraph.HalfEdge deg}
    (hmem : h_root ∈ (pauseStubState st).Q_abandoned) :
    initSubtreeRoot st h_root = ⟨st.A, st.f, st.V_seen, {h_root.1}, [h_root], [],
      (pauseStubState st).Q_abandoned.erase h_root, 0⟩ := by
  rw [initSubtreeRoot_def]; dsimp only
  rw [ite_eq_left_iff.mpr fun h ↦ (h hmem).elim,
    pauseStubState_A, pauseStubState_f, pauseStubState_V_seen]

@[simp] theorem initSubtreeRoot_A {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) (h_root : SimpleGraph.HalfEdge deg) :
    (initSubtreeRoot st h_root).A = st.A := by
  rw [initSubtreeRoot_def]; dsimp only; split_ifs <;> simp

@[simp] theorem initSubtreeRoot_f {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) (h_root : SimpleGraph.HalfEdge deg) :
    (initSubtreeRoot st h_root).f = st.f := by
  rw [initSubtreeRoot_def]; dsimp only; split_ifs <;> simp

@[simp] theorem initSubtreeRoot_V_seen {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) (h_root : SimpleGraph.HalfEdge deg) :
    (initSubtreeRoot st h_root).V_seen = st.V_seen := by
  rw [initSubtreeRoot_def]; dsimp only; split_ifs <;> simp

@[simp] theorem initSubtreeRoot_Q_next {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) (h_root : SimpleGraph.HalfEdge deg) :
    (initSubtreeRoot st h_root).Q_next = [] := by
  rw [initSubtreeRoot_def]; dsimp only; split_ifs <;> simp [pauseStubState_def]

@[simp] theorem initSubtreeRoot_gen {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) (h_root : SimpleGraph.HalfEdge deg) :
    (initSubtreeRoot st h_root).gen = 0 := by
  rw [initSubtreeRoot_def]; dsimp only; split_ifs <;> simp [pauseStubState_def]

theorem mem_pauseStubState_Q_abandoned_of_notMem_A {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {st : StubState deg} (hinv : StubInv st) {h_root : SimpleGraph.HalfEdge deg}
    (hV : h_root.1 ∈ st.V_seen) (hA : h_root ∉ st.A) :
    h_root ∈ (pauseStubState st).Q_abandoned := by
  have hp := stubInv_pauseStubState hinv
  have hQc : (pauseStubState st).Q_cur = [] := by simp [pauseStubState_def]
  have hQn : (pauseStubState st).Q_next = [] := by simp [pauseStubState_def]
  have heq := (hp.halfEdges_eq h_root).mp (by rwa [pauseStubState_V_seen])
  simp only [pauseStubState_A, hQc, hQn, List.not_mem_nil, false_or] at heq
  rcases heq with h | h
  · exact absurd h hA
  · exact h

theorem StubInv.initSubtreeRoot {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {st : StubState deg} (hinv : StubInv st) (h_root : SimpleGraph.HalfEdge deg) :
    StubInv (initSubtreeRoot st h_root) := by
  have hp := stubInv_pauseStubState hinv
  have hQc : (pauseStubState st).Q_cur = [] := by simp [pauseStubState_def]
  have hQn : (pauseStubState st).Q_next = [] := by simp [pauseStubState_def]
  rw [initSubtreeRoot_def]; dsimp only; split_ifs with hmem
  · have hV : h_root.1 ∈ (pauseStubState st).V_seen :=
      (hp.halfEdges_eq h_root).mpr (.inr (.inr (.inr hmem)))
    refine
      { f_closed := hp.f_closed
        V_cur_sub := Finset.singleton_subset_iff.mpr hV
        Q_cur_nodup := List.nodup_singleton _
        Q_next_nodup := List.nodup_nil
        Q_ab_nodup := hp.Q_ab_nodup.erase _
        A_disj_Q_cur := fun x hx ↦ by
          rw [List.mem_singleton.mp hx]; exact hp.A_disj_Q_ab h_root hmem
        A_disj_Q_next := fun _ h ↦ by simp at h
        A_disj_Q_ab := fun x hx ↦ hp.A_disj_Q_ab x (List.mem_of_mem_erase hx)
        Q_cur_disj_next := fun _ _ h ↦ by simp at h
        Q_cur_disj_ab := fun x hx1 hx2 ↦ by
          rw [List.mem_singleton.mp hx1] at hx2; exact hp.Q_ab_nodup.not_mem_erase hx2
        Q_next_disj_ab := fun _ h ↦ by simp at h
        halfEdges_eq := fun x ↦ by
          rw [hp.halfEdges_eq x]
          simp only [hQc, hQn, List.mem_singleton, List.not_mem_nil, false_or]
          by_cases hx : x = h_root
          · rw [hx]; simp [hmem]
          · simp [hx, List.mem_erase_of_ne hx]
        Q_cur_in_V_cur := fun x hx ↦ by simp [List.mem_singleton.mp hx]
        Q_next_in_V_cur := fun _ h ↦ by simp at h }
  · exact hp

theorem stubCompInv_initSubtreeRoot {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} {st : StubState deg}
    (hagr : AgreesOn st.A st.f σ) {h_root : SimpleGraph.HalfEdge deg}
    (hmem : h_root ∈ (pauseStubState st).Q_abandoned) :
    StubCompInv σ h_root.1 (initSubtreeRoot st h_root) := by
  rw [initSubtreeRoot_of_mem hmem]
  exact
    { agrees := hagr
      v₀_mem := Finset.mem_singleton_self _
      V_cur_sub_comp := fun x hx ↦ (Finset.mem_singleton.mp hx) ▸ self_mem_componentFinset σ _
      torusDist_cur := fun x hx ↦ by
        rw [List.mem_singleton.mp hx, ProbabilityTheory.torusDist_self]
      torusDist_next := fun _ h ↦ by simp at h }

end PopKeepAndInit

end Papers.arxiv_2108_04112
