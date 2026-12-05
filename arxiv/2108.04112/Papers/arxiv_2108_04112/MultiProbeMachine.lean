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

public import Papers.arxiv_2108_04112.SubtreeProbeFiber

/-!
# Multi-Probe Subtree Machine and One-Probe Supermartingale Steps (`MultiProbeMachine`)

This module constructs the deterministic multi-probe exploration state machine (`multiProbeStep`,
`runMultiProbes`, `localSpreadExplore`) and its projected balanced-fiber supermartingale step
lemmas supporting repaired Proposition 4.6 (``) and
Section 4.2 of Ivan Kryven and Rik Versendaal, *Giant component in the configuration model under
geometric constraints* (`arXiv:2108.04112`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_04112.torusDiffToLattice`, `Papers.arxiv_2108_04112.targetVecTo`
- `Papers.arxiv_2108_04112.pickProbeRoot`, `Papers.arxiv_2108_04112.multiProbeStep`,
  `Papers.arxiv_2108_04112.runMultiProbes`, `Papers.arxiv_2108_04112.localSpreadExplore`
- `Papers.arxiv_2108_04112.ProbeStepInv`, `Papers.arxiv_2108_04112.MultiProbeInv`,
  `Papers.arxiv_2108_04112.runMultiProbes_spec`
- `Papers.arxiv_2108_04112.balSet_supermartingale_proj`
- `Papers.arxiv_2108_04112.multiProbeStep_half_pow_integral_le`,
  `Papers.arxiv_2108_04112.multiProbeStep_two_pow_exposed_integral_le`
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Finset NNReal

/-! ### 1. Minimal-`ℓ₁` Torus Displacement Lift (`torusDiffToLattice`) -/

section TorusDisplacement

/-- Minimal-Lee-norm integer displacement lifting `c_target - c₀` on `(Fin d → ZMod k)`. -/
def torusDiffToLattice {d k : ℕ} (c₀ c_target : CompartmentIdx d k) (j : Fin d) : ℤ :=
  if (c_target j - c₀ j).val ≤ (c₀ j - c_target j).val then
    ((c_target j - c₀ j).val : ℤ)
  else
    -((c₀ j - c_target j).val : ℤ)

theorem add_intToTorus_torusDiffToLattice {d k : ℕ} [NeZero k]
    (c₀ c_target : CompartmentIdx d k) :
    c₀ + ProbabilityTheory.intToTorus (L := k) (torusDiffToLattice c₀ c_target) = c_target := by
  ext j
  simp only [Pi.add_apply, ProbabilityTheory.intToTorus_def, torusDiffToLattice]
  split_ifs
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]
  · rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, ← sub_eq_add_neg, sub_sub_cancel]

theorem natAbs_torusDiffToLattice {d k : ℕ} (c₀ c_target : CompartmentIdx d k) (j : Fin d) :
    (torusDiffToLattice c₀ c_target j).natAbs =
      ProbabilityTheory.torusCoordDist k (c₀ j) (c_target j) := by
  rw [ProbabilityTheory.torusCoordDist_def, torusDiffToLattice]
  split_ifs with h
  · rw [Int.natAbs_natCast, min_eq_right h]
  · push Not at h
    rw [Int.natAbs_neg, Int.natAbs_natCast, min_eq_left h.le]

theorem sum_natAbs_torusDiffToLattice {d k : ℕ} (c₀ c_target : CompartmentIdx d k) :
    (∑ j : Fin d, (torusDiffToLattice c₀ c_target j).natAbs) =
      ProbabilityTheory.torusLeeDist c₀ c_target := by
  rw [ProbabilityTheory.torusLeeDist_def]
  exact Finset.sum_congr rfl fun j _ ↦ natAbs_torusDiffToLattice c₀ c_target j

/-- Target lattice displacement map `c₀ ↦ torusDiffToLattice c₀ c_target`. -/
def targetVecTo {d k : ℕ} (c_target c₀ : CompartmentIdx d k) : Fin d → ℤ :=
  torusDiffToLattice c₀ c_target

theorem targetVecTo_def {d k : ℕ} (c_target c₀ : CompartmentIdx d k) :
    targetVecTo c_target c₀ = torusDiffToLattice c₀ c_target := by rfl

end TorusDisplacement

/-! ### 2. Multi-Probe Machine and Deterministic Invariants -/

section MultiProbeMachine

private lemma finset_sdiff_triangle {α : Type*} [DecidableEq α] (X Y Z : Finset α) :
    #(Z \ X) ≤ #(Z \ Y) + #(Y \ X) :=
  (Finset.card_le_card fun a ha ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_union] at ha ⊢
    by_cases haY : a ∈ Y
    · exact .inr ⟨haY, ha.2⟩
    · exact .inl ⟨ha.1, haY⟩).trans (Finset.card_union_le _ _)

private lemma rolloverGen_V_seen_eq {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) : st.rolloverGen.V_seen = st.V_seen := by
  rw [StubState.rolloverGen_def]; split_ifs <;> rfl

private lemma rolloverGen_V_cur_eq {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (st : StubState deg) : st.rolloverGen.V_cur = st.V_cur := by
  rw [StubState.rolloverGen_def]; split_ifs <;> rfl

private lemma V_cur_subset_popKeepStep_self {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (k_keep : ℕ) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    st.V_cur ⊆ (popKeepStep k_keep σ st).V_cur := by
  cases hQ : st.Q_cur with
  | nil => simp [popKeepStep_def, hQ]
  | cons _ _ =>
    rw [popKeepStep_def, hQ]; dsimp only
    split_ifs
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.rfl

private lemma V_seen_sdiff_subset_V_cur_popKeepStep {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ}
    (k_keep : ℕ) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    (popKeepStep k_keep σ st).V_seen \ st.V_seen ⊆ (popKeepStep k_keep σ st).V_cur := by
  cases hQ : st.Q_cur with
  | nil => simp [popKeepStep_def, hQ]
  | cons _ _ =>
    rw [popKeepStep_def, hQ]; dsimp only
    split_ifs
    · intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_insert] at hx ⊢
      exact .inl (hx.1.resolve_right hx.2)
    · simp

private lemma runSubtreeProbe_V_seen_sdiff_sub_V_cur {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ}
    (T_2 : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ)
    (stepChoice : ℕ → SubtreeProbeState deg → Equiv.Perm (SimpleGraph.HalfEdge deg) →
      ℕ × (Fin d → ℤ))
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st_init : StubState deg)
    (h_root : SimpleGraph.HalfEdge deg) (n : ℕ) :
    let ps₀ := SubtreeProbeState.init (initSubtreeRoot st_init h_root) h_root
    let ps_n := runSubtreeProbe T_2 targetV stepChoice σ ps₀ n
    ps_n.st.V_seen \ st_init.V_seen ⊆ ps_n.st.V_cur := by
  induction n with
  | zero =>
    dsimp only
    rw [runSubtreeProbe_zero, SubtreeProbeState.init_st, initSubtreeRoot_V_seen, sdiff_self]
    exact Finset.empty_subset _
  | succ n ih =>
    dsimp only at ih ⊢
    rw [runSubtreeProbe_succ, probeStepWith_def, subtreeProbeStep_def]
    set ps_n := runSubtreeProbe T_2 targetV stepChoice σ
      (SubtreeProbeState.init (initSubtreeRoot st_init h_root) h_root) n
    by_cases hstop : (ps_n.hit || ps_n.bfs.done T_2) = true
    · rw [ite_eq_left hstop]
      exact ih
    · rw [ite_eq_right hstop]
      dsimp only
      intro x hx
      by_cases hx_old : x ∈ ps_n.st.V_seen
      · have hcur := ih (Finset.mem_sdiff.mpr ⟨hx_old, (Finset.mem_sdiff.mp hx).2⟩)
        exact V_cur_subset_popKeepStep_self _ σ ps_n.st.rolloverGen
          (by rwa [rolloverGen_V_cur_eq])
      · exact V_seen_sdiff_subset_V_cur_popKeepStep _ σ ps_n.st.rolloverGen
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, by rwa [rolloverGen_V_seen_eq]⟩)

/-- Deterministically select the first root stub from `roots` still in
`(pauseStubState st).Q_abandoned`. -/
def pickProbeRoot {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (roots : List (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    Option (SimpleGraph.HalfEdge deg) :=
  roots.find? fun h ↦ decide (h ∈ (pauseStubState st).Q_abandoned)

theorem pickProbeRoot_some_of_card_lt {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {roots : List (SimpleGraph.HalfEdge deg)} {st_seed st : StubState deg}
    (hnd : roots.Nodup)
    (hroots_V : ∀ h ∈ roots, h.1 ∈ st_seed.V_seen)
    (hroots_notA : ∀ h ∈ roots, h ∉ st_seed.A)
    (hinv : StubInv st) (hV_sub : st_seed.V_seen ⊆ st.V_seen)
    (hcard : #(st.A \ st_seed.A) < roots.length) :
    ∃ h_root, pickProbeRoot roots st = some h_root ∧
      h_root ∈ roots ∧ h_root ∈ (pauseStubState st).Q_abandoned := by
  cases hfind : pickProbeRoot roots st with
  | some h_root =>
    refine ⟨h_root, rfl, List.mem_of_find?_eq_some hfind, ?_⟩
    simpa using List.find?_some hfind
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind
    have hinv_p : StubInv (pauseStubState st) := stubInv_pauseStubState hinv
    have hsub : roots.toFinset ⊆ st.A \ st_seed.A := by
      intro h hh
      have hmem : h ∈ roots := List.mem_toFinset.mp hh
      have hnot_ab : h ∉ (pauseStubState st).Q_abandoned := by
        simpa using hnone h hmem
      have hV : h.1 ∈ (pauseStubState st).V_seen := by
        rw [pauseStubState_V_seen]; exact hV_sub (hroots_V h hmem)
      have h_cases := (hinv_p.halfEdges_eq h).mp hV
      have h_in_A : h ∈ st.A := by
        rw [pauseStubState_A] at h_cases
        rcases h_cases with hA | hQc | hQn | hAb
        · exact hA
        · simp [pauseStubState_def] at hQc
        · simp [pauseStubState_def] at hQn
        · exact absurd hAb hnot_ab
      exact Finset.mem_sdiff.mpr ⟨h_in_A, hroots_notA h hmem⟩
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd] at hle
    omega

private lemma pickProbeRoot_of_inv {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {st_seed st : StubState deg} (hinv_seed : StubInv st_seed) (hinv : StubInv st)
    (hV_sub : st_seed.V_seen ⊆ st.V_seen)
    (hlen : #(st.A \ st_seed.A) < st_seed.Q_cur.length) :
    ∃ h_root, pickProbeRoot st_seed.Q_cur st = some h_root ∧
      h_root ∈ st_seed.Q_cur ∧ h_root ∈ (pauseStubState st).Q_abandoned :=
  pickProbeRoot_some_of_card_lt hinv_seed.Q_cur_nodup
    (fun h hh ↦ hinv_seed.V_cur_sub (hinv_seed.Q_cur_in_V_cur h hh))
    (fun h hh ↦ hinv_seed.A_disj_Q_cur h hh) hinv hV_sub hlen

/-- Run one `L_cap`-step subtree probe from `pickProbeRoot roots ms.1` and harvest at most one
fresh witness half-edge in `c_target` when `hit = false` and `bfs.reached = true`. -/
noncomputable def multiProbeStep {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (T_2 L_cap : ℕ) (c_target : CompartmentIdx d k) (roots : List (SimpleGraph.HalfEdge deg))
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (ms : StubState deg × Finset (SimpleGraph.HalfEdge deg)) :
    StubState deg × Finset (SimpleGraph.HalfEdge deg) :=
  match pickProbeRoot roots ms.1 with
  | none => (pauseStubState ms.1, ms.2)
  | some h_root =>
    let ps₀ := SubtreeProbeState.init (initSubtreeRoot ms.1 h_root) h_root
    let ps_end := runSubtreeProbe T_2 (targetVecTo c_target)
      (fun _ ↦ greedyProbeChoice hk3 θ B_max ν_crit) σ ps₀ L_cap
    let W' :=
      if !ps_end.hit && ps_end.bfs.reached then
        match ps_end.st.Q_next.find? (fun h ↦ decide (h.1.1 = c_target)) with
        | some h_w => insert h_w ms.2
        | none => ms.2
      else ms.2
    (ps_end.st, W')

/-- Iterate `multiProbeStep` for `r` sequential probes. -/
noncomputable def runMultiProbes {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (T_2 L_cap : ℕ) (c_target : CompartmentIdx d k) (roots : List (SimpleGraph.HalfEdge deg))
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (ms₀ : StubState deg × Finset (SimpleGraph.HalfEdge deg)) :
    ℕ → StubState deg × Finset (SimpleGraph.HalfEdge deg)
  | 0 => ms₀
  | r + 1 =>
    multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target roots σ
      (runMultiProbes hk3 θ B_max ν_crit T_2 L_cap c_target roots σ ms₀ r)

@[simp]
theorem runMultiProbes_zero {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (T_2 L_cap : ℕ) (c_target : CompartmentIdx d k) (roots : List (SimpleGraph.HalfEdge deg))
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (ms₀ : StubState deg × Finset (SimpleGraph.HalfEdge deg)) :
    runMultiProbes hk3 θ B_max ν_crit T_2 L_cap c_target roots σ ms₀ 0 = ms₀ := by rfl

theorem runMultiProbes_succ {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (T_2 L_cap : ℕ) (c_target : CompartmentIdx d k) (roots : List (SimpleGraph.HalfEdge deg))
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (ms₀ : StubState deg × Finset (SimpleGraph.HalfEdge deg)) (r : ℕ) :
    runMultiProbes hk3 θ B_max ν_crit T_2 L_cap c_target roots σ ms₀ (r + 1) =
      multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target roots σ
        (runMultiProbes hk3 θ B_max ν_crit T_2 L_cap c_target roots σ ms₀ r) := by rfl

private lemma runMultiProbes_succ_left {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (T_2 L_cap : ℕ) (c_target : CompartmentIdx d k) (roots : List (SimpleGraph.HalfEdge deg))
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (ms₀ : StubState deg × Finset (SimpleGraph.HalfEdge deg)) (r : ℕ) :
    runMultiProbes hk3 θ B_max ν_crit T_2 L_cap c_target roots σ ms₀ (r + 1) =
      runMultiProbes hk3 θ B_max ν_crit T_2 L_cap c_target roots σ
        (multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target roots σ ms₀) r := by
  induction r generalizing ms₀ with
  | zero => simp [runMultiProbes_succ]
  | succ s ihs =>
    conv_rhs => rw [runMultiProbes_succ]
    rw [runMultiProbes_succ, ihs]

theorem runMultiProbes_eq_iterate {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (T_2 L_cap : ℕ) (c_target : CompartmentIdx d k) (roots : List (SimpleGraph.HalfEdge deg))
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (ms₀ : StubState deg × Finset (SimpleGraph.HalfEdge deg)) (r : ℕ) :
    runMultiProbes hk3 θ B_max ν_crit T_2 L_cap c_target roots σ ms₀ r =
      (multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target roots σ)^[r] ms₀ := by
  induction r generalizing ms₀ with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, ← ih, runMultiProbes_succ_left]

/-- Purely structural `σ`-independent state invariant after `r` probes from `st_seed`. -/
structure ProbeStepInv {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (L_cap : ℕ) (st_seed : StubState deg) (r : ℕ)
    (ms : StubState deg × Finset (SimpleGraph.HalfEdge deg)) : Prop where
  inv : StubInv ms.1
  A_sub : st_seed.A ⊆ ms.1.A
  V_sub : st_seed.V_seen ⊆ ms.1.V_seen
  card_A_le : #(ms.1.A \ st_seed.A) ≤ 2 * r * L_cap
  card_V_le : #(ms.1.V_seen \ st_seed.V_seen) ≤ r * L_cap
  card_W_le : #ms.2 ≤ r
  W_in_V : ∀ w ∈ ms.2, w.1 ∈ ms.1.V_seen \ st_seed.V_seen

theorem probeStepInv_zero {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (L_cap : ℕ) {st_seed : StubState deg} (hinv : StubInv st_seed) :
    ProbeStepInv L_cap st_seed 0 (pauseStubState st_seed, ∅) where
  inv := stubInv_pauseStubState hinv
  A_sub := by simp
  V_sub := by simp
  card_A_le := by simp
  card_V_le := by simp
  card_W_le := by simp
  W_in_V _ hw := by simp at hw

theorem probeStepInv_step {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (T_2 L_cap : ℕ) (c_target : CompartmentIdx d k)
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hbal : IsMacroBalancedMatching deg θ σ)
    {st_seed : StubState deg} (hinv_seed : StubInv st_seed)
    {r : ℕ} {ms : StubState deg × Finset (SimpleGraph.HalfEdge deg)}
    (hp : ProbeStepInv L_cap st_seed r ms) (hagr : AgreesOn ms.1.A ms.1.f σ)
    (hlen : 2 * r * L_cap < st_seed.Q_cur.length) :
    let ms' := multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target st_seed.Q_cur σ ms
    ProbeStepInv L_cap st_seed (r + 1) ms' ∧
      ms.1.A ⊆ ms'.1.A ∧ AgreesOn ms.1.A ms.1.f ms'.1.f ∧ AgreesOn ms'.1.A ms'.1.f σ ∧
      ms'.2 ∩ ms'.1.A = ms.2 ∩ ms'.1.A := by
  intro ms'
  have hallow : IsAllowedPartialMatching σ :=
    (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hbal).1).1
  have hroots_V : ∀ h ∈ st_seed.Q_cur, h.1 ∈ st_seed.V_seen :=
    fun h hh ↦ hinv_seed.V_cur_sub (hinv_seed.Q_cur_in_V_cur h hh)
  have hroots_notA : ∀ h ∈ st_seed.Q_cur, h ∉ st_seed.A :=
    fun h hh ↦ hinv_seed.A_disj_Q_cur h hh
  obtain ⟨h_root, hpick, _, hroot_ab⟩ := pickProbeRoot_some_of_card_lt
    hinv_seed.Q_cur_nodup hroots_V hroots_notA hp.inv hp.V_sub
    (lt_of_le_of_lt hp.card_A_le hlen)
  let ps₀ := SubtreeProbeState.init (initSubtreeRoot ms.1 h_root) h_root
  let ps_end := runSubtreeProbe T_2 (targetVecTo c_target)
    (fun _ ↦ greedyProbeChoice hk3 θ B_max ν_crit) σ ps₀ L_cap
  have hspec := runSubtreeProbe_spec T_2 B_max (targetVecTo c_target)
    (fun _ ↦ greedyProbeChoice hk3 θ B_max ν_crit)
    (fun _ ps τ ↦ greedyProbeChoice_le hk3 θ B_max ν_crit ps τ)
    hallow hp.inv hagr hroot_ab
    (fun _ ps _ _ ↦ greedyProbeChoice_hcoup hk3 θ B_max ν_crit ps σ) L_cap
  obtain ⟨hinv_end, -, hA_sub1, hV_sub1, hAc1, hVc1, hA_old1, hagr_end, -, hlock_fn⟩ := hspec
  change StubInv ps_end.st at hinv_end
  change ms.1.A ⊆ ps_end.st.A at hA_sub1
  change ms.1.V_seen ⊆ ps_end.st.V_seen at hV_sub1
  change #(ps_end.st.A \ ms.1.A) ≤ 2 * L_cap at hAc1
  change #(ps_end.st.V_seen \ ms.1.V_seen) ≤ L_cap at hVc1
  change AgreesOn ms.1.A ms.1.f ps_end.st.f at hA_old1
  change AgreesOn ps_end.st.A ps_end.st.f σ at hagr_end
  have hAc_tot : #(ps_end.st.A \ st_seed.A) ≤ 2 * (r + 1) * L_cap := by
    have h1 := finset_sdiff_triangle st_seed.A ms.1.A ps_end.st.A
    have h2 := hp.card_A_le
    rw [show 2 * (r + 1) * L_cap = 2 * r * L_cap + 2 * L_cap by ring]; omega
  have hVc_tot : #(ps_end.st.V_seen \ st_seed.V_seen) ≤ (r + 1) * L_cap := by
    have h1 := finset_sdiff_triangle st_seed.V_seen ms.1.V_seen ps_end.st.V_seen
    have h2 := hp.card_V_le
    rw [Nat.add_mul, one_mul]; omega
  have hW_old : ∀ w ∈ ms.2, w.1 ∈ ps_end.st.V_seen \ st_seed.V_seen := fun w hw ↦
    Finset.mem_sdiff.mpr ⟨hV_sub1 (Finset.mem_sdiff.mp (hp.W_in_V w hw)).1,
      (Finset.mem_sdiff.mp (hp.W_in_V w hw)).2⟩
  dsimp only [ms', multiProbeStep]
  rw [hpick]; dsimp only
  change ProbeStepInv L_cap st_seed (r + 1) (ps_end.st, _) ∧ _
  by_cases hsucc : (!ps_end.hit && ps_end.bfs.reached) = true
  · rw [ite_eq_left hsucc]
    have hnot_hit : ps_end.hit = false := by
      have := (Bool.and_eq_true _ _).mp hsucc; simpa using this.1
    cases hfind_w : ps_end.st.Q_next.find? (fun h ↦ decide (h.1.1 = c_target)) with
    | none =>
      exact ⟨{ inv := hinv_end, A_sub := hp.A_sub.trans hA_sub1, V_sub := hp.V_sub.trans hV_sub1,
               card_A_le := hAc_tot, card_V_le := hVc_tot,
               card_W_le := hp.card_W_le.trans (Nat.le_succ r), W_in_V := hW_old },
        hA_sub1, hA_old1, hagr_end, rfl⟩
    | some h_w =>
      have hw_mem : h_w ∈ ps_end.st.Q_next := List.mem_of_find?_eq_some hfind_w
      have hw_Vseen : h_w.1 ∈ ps_end.st.V_seen :=
        hinv_end.V_cur_sub (hinv_end.Q_next_in_V_cur h_w hw_mem)
      have hw_not_ms : h_w.1 ∉ ms.1.V_seen := by
        have h1 := (hlock_fn hnot_hit).next_notMem_V_seen h_w hw_mem
        rwa [initSubtreeRoot_V_seen] at h1
      have hw_not_seed : h_w.1 ∉ st_seed.V_seen := fun hm ↦ hw_not_ms (hp.V_sub hm)
      have hw_not_A : h_w ∉ ps_end.st.A := hinv_end.A_disj_Q_next h_w hw_mem
      refine ⟨{ inv := hinv_end, A_sub := hp.A_sub.trans hA_sub1, V_sub := hp.V_sub.trans hV_sub1,
                card_A_le := hAc_tot, card_V_le := hVc_tot,
                card_W_le := (Finset.card_insert_le _ _).trans
                  (Nat.add_le_add_right hp.card_W_le 1),
                W_in_V := fun w hw ↦ by
                  rcases Finset.mem_insert.mp hw with rfl | hw'
                  · exact Finset.mem_sdiff.mpr ⟨hw_Vseen, hw_not_seed⟩
                  · exact hW_old w hw' },
        hA_sub1, hA_old1, hagr_end,
        by ext x; simp only [Finset.mem_inter, Finset.mem_insert]
           exact ⟨fun ⟨hx1, hx2⟩ ↦ ⟨hx1.resolve_left fun e ↦ hw_not_A (e ▸ hx2), hx2⟩,
             fun ⟨hx1, hx2⟩ ↦ ⟨.inr hx1, hx2⟩⟩⟩
  · rw [ite_eq_right hsucc]
    exact ⟨{ inv := hinv_end, A_sub := hp.A_sub.trans hA_sub1, V_sub := hp.V_sub.trans hV_sub1,
             card_A_le := hAc_tot, card_V_le := hVc_tot,
             card_W_le := hp.card_W_le.trans (Nat.le_succ r), W_in_V := hW_old },
      hA_sub1, hA_old1, hagr_end, rfl⟩

/-- Full deterministic invariant maintained after `r` probes from `st_seed`. -/
structure MultiProbeInv {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (v₀ : CompartmentVertex d k m)
    (T_2 L_cap : ℕ) (c_target : CompartmentIdx d k)
    (st_seed : StubState deg) (r : ℕ)
    (ms : StubState deg × Finset (SimpleGraph.HalfEdge deg)) : Prop where
  inv : StubInv ms.1
  agrees : AgreesOn ms.1.A ms.1.f σ
  A_sub : st_seed.A ⊆ ms.1.A
  V_sub : st_seed.V_seen ⊆ ms.1.V_seen
  agrees_old : AgreesOn st_seed.A st_seed.f ms.1.f
  card_A_le : #(ms.1.A \ st_seed.A) ≤ 2 * r * L_cap
  card_V_le : #(ms.1.V_seen \ st_seed.V_seen) ≤ r * L_cap
  V_new_spec : ∀ x ∈ ms.1.V_seen \ st_seed.V_seen,
    x ∈ componentFinset σ v₀ ∧ ProbabilityTheory.torusLeeDist v₀.1 x.1 ≤ st_seed.gen + T_2 + 1
  card_W_le : #ms.2 ≤ r
  W_spec : ∀ w ∈ ms.2, w.1.1 = c_target ∧ w.1 ∈ ms.1.V_seen \ st_seed.V_seen ∧
    w.1 ∈ componentFinset σ v₀ ∧ 1 ≤ deg w.1
  W_inj : Set.InjOn Sigma.fst (ms.2 : Set (SimpleGraph.HalfEdge deg))

theorem multiProbeInv_zero {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} {v₀ : CompartmentVertex d k m}
    (T_2 L_cap : ℕ) (c_target : CompartmentIdx d k) {st_seed : StubState deg}
    (hinv : StubInv st_seed) (hagr : AgreesOn st_seed.A st_seed.f σ) :
    MultiProbeInv σ v₀ T_2 L_cap c_target st_seed 0 (pauseStubState st_seed, ∅) where
  inv := stubInv_pauseStubState hinv
  agrees := by simpa using hagr
  A_sub := by simp
  V_sub := by simp
  agrees_old := agreesOn_iff.mpr fun _ _ ↦ by simp
  card_A_le := by simp
  card_V_le := by simp
  V_new_spec x hx := by simp at hx
  card_W_le := by simp
  W_spec _ hw := by simp at hw
  W_inj _ hw := by simp at hw

private lemma reachable_trans_comp {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    {v₀ u x : CompartmentVertex d k m}
    (hu : u ∈ componentFinset σ v₀) (hx : x ∈ componentFinset σ u) :
    x ∈ componentFinset σ v₀ :=
  mem_componentFinset.mpr ((mem_componentFinset.mp hu).trans (mem_componentFinset.mp hx))

theorem multiProbeStep_spec {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (T_2 L_cap : ℕ) (c_target : CompartmentIdx d k)
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hbal : IsMacroBalancedMatching deg θ σ)
    {v₀ : CompartmentVertex d k m} {st_seed : StubState deg}
    (hinv_seed : StubInv st_seed) (hcinv_seed : StubCompInv σ v₀ st_seed)
    {r : ℕ} {ms : StubState deg × Finset (SimpleGraph.HalfEdge deg)}
    (hmp : MultiProbeInv σ v₀ T_2 L_cap c_target st_seed r ms)
    (hlen : 2 * r * L_cap < st_seed.Q_cur.length) :
    MultiProbeInv σ v₀ T_2 L_cap c_target st_seed (r + 1)
      (multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target st_seed.Q_cur σ ms) := by
  have hallow : IsAllowedPartialMatching σ :=
    (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hbal).1).1
  obtain ⟨h_root, hpick, hroot_mem, hroot_ab⟩ := pickProbeRoot_of_inv
    hinv_seed hmp.inv hmp.V_sub (lt_of_le_of_lt hmp.card_A_le hlen)
  have hroot_comp : h_root.1 ∈ componentFinset σ v₀ :=
    hcinv_seed.V_cur_sub_comp (hinv_seed.Q_cur_in_V_cur h_root hroot_mem)
  have hroot_dist : ProbabilityTheory.torusLeeDist v₀.1 h_root.1.1 ≤ st_seed.gen :=
    hcinv_seed.torusDist_cur h_root hroot_mem
  let ps₀ := SubtreeProbeState.init (initSubtreeRoot ms.1 h_root) h_root
  let ps_end := runSubtreeProbe T_2 (targetVecTo c_target)
    (fun _ ↦ greedyProbeChoice hk3 θ B_max ν_crit) σ ps₀ L_cap
  have hspec := runSubtreeProbe_spec T_2 B_max (targetVecTo c_target)
    (fun _ ↦ greedyProbeChoice hk3 θ B_max ν_crit)
    (fun _ ps τ ↦ greedyProbeChoice_le hk3 θ B_max ν_crit ps τ)
    hallow hmp.inv hmp.agrees hroot_ab
    (fun _ ps _ _ ↦ greedyProbeChoice_hcoup hk3 θ B_max ν_crit ps σ) L_cap
  obtain ⟨hinv_end, hcinv_end, hA_sub1, hV_sub1, hAc1, hVc1, hA_old1, hagr_end, hdist1, hlock_fn⟩ :=
    hspec
  change StubInv ps_end.st at hinv_end
  change StubCompInv σ h_root.1 ps_end.st at hcinv_end
  change ms.1.A ⊆ ps_end.st.A at hA_sub1
  change ms.1.V_seen ⊆ ps_end.st.V_seen at hV_sub1
  change #(ps_end.st.A \ ms.1.A) ≤ 2 * L_cap at hAc1
  change #(ps_end.st.V_seen \ ms.1.V_seen) ≤ L_cap at hVc1
  change AgreesOn ms.1.A ms.1.f ps_end.st.f at hA_old1
  change AgreesOn ps_end.st.A ps_end.st.f σ at hagr_end
  have hV_new : ∀ x ∈ ps_end.st.V_seen \ st_seed.V_seen,
      x ∈ componentFinset σ v₀ ∧
        ProbabilityTheory.torusLeeDist v₀.1 x.1 ≤ st_seed.gen + T_2 + 1 := by
    intro x hx
    by_cases hx_old : x ∈ ms.1.V_seen
    · exact hmp.V_new_spec x (Finset.mem_sdiff.mpr ⟨hx_old, (Finset.mem_sdiff.mp hx).2⟩)
    · have hx_step : x ∈ ps_end.st.V_seen \ ms.1.V_seen :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hx_old⟩
      have hdist_r : ProbabilityTheory.torusLeeDist h_root.1.1 x.1 ≤ T_2 + 1 := hdist1 x hx_step
      have hd_tot : ProbabilityTheory.torusLeeDist v₀.1 x.1 ≤ st_seed.gen + T_2 + 1 :=
        (ProbabilityTheory.torusDist_triangle v₀.1 h_root.1.1 x.1).trans (by omega)
      have hx_cur : x ∈ ps_end.st.V_cur :=
        runSubtreeProbe_V_seen_sdiff_sub_V_cur T_2 (targetVecTo c_target)
          (fun _ ↦ greedyProbeChoice hk3 θ B_max ν_crit) σ ms.1 h_root L_cap hx_step
      exact ⟨reachable_trans_comp hroot_comp (hcinv_end.V_cur_sub_comp hx_cur), hd_tot⟩
  have hAc_tot : #(ps_end.st.A \ st_seed.A) ≤ 2 * (r + 1) * L_cap := by
    have h1 := finset_sdiff_triangle st_seed.A ms.1.A ps_end.st.A
    have h2 := hmp.card_A_le
    rw [show 2 * (r + 1) * L_cap = 2 * r * L_cap + 2 * L_cap by ring]; omega
  have hVc_tot : #(ps_end.st.V_seen \ st_seed.V_seen) ≤ (r + 1) * L_cap := by
    have h1 := finset_sdiff_triangle st_seed.V_seen ms.1.V_seen ps_end.st.V_seen
    have h2 := hmp.card_V_le
    rw [Nat.add_mul, one_mul]; omega
  have haold_tot : AgreesOn st_seed.A st_seed.f ps_end.st.f := agreesOn_iff.mpr fun x hx ↦
    (agreesOn_iff.mp hA_old1 x (hmp.A_sub hx)).trans (agreesOn_iff.mp hmp.agrees_old x hx)
  have hW_old_spec : ∀ w ∈ ms.2, w.1.1 = c_target ∧ w.1 ∈ ps_end.st.V_seen \ st_seed.V_seen ∧
      w.1 ∈ componentFinset σ v₀ ∧ 1 ≤ deg w.1 := fun w hw ↦ by
    obtain ⟨hc, hv, hcomp, hd⟩ := hmp.W_spec w hw
    exact ⟨hc, Finset.mem_sdiff.mpr ⟨hV_sub1 (Finset.mem_sdiff.mp hv).1,
      (Finset.mem_sdiff.mp hv).2⟩, hcomp, hd⟩
  dsimp only [multiProbeStep]
  rw [hpick]; dsimp only
  change MultiProbeInv σ v₀ T_2 L_cap c_target st_seed (r + 1) (ps_end.st, _)
  by_cases hsucc : (!ps_end.hit && ps_end.bfs.reached) = true
  · rw [ite_eq_left hsucc]
    have hnot_hit : ps_end.hit = false := by
      have := (Bool.and_eq_true _ _).mp hsucc; simpa using this.1
    cases hfind_w : ps_end.st.Q_next.find? (fun h ↦ decide (h.1.1 = c_target)) with
    | none =>
      exact { inv := hinv_end, agrees := hagr_end, A_sub := hmp.A_sub.trans hA_sub1,
              V_sub := hmp.V_sub.trans hV_sub1, agrees_old := haold_tot,
              card_A_le := hAc_tot, card_V_le := hVc_tot, V_new_spec := hV_new,
              card_W_le := hmp.card_W_le.trans (Nat.le_succ r),
              W_spec := hW_old_spec, W_inj := hmp.W_inj }
    | some h_w =>
      have hw_mem : h_w ∈ ps_end.st.Q_next := List.mem_of_find?_eq_some hfind_w
      have hw_ct : h_w.1.1 = c_target := by simpa using List.find?_some hfind_w
      have hw_Vcur : h_w.1 ∈ ps_end.st.V_cur := hinv_end.Q_next_in_V_cur h_w hw_mem
      have hw_Vseen : h_w.1 ∈ ps_end.st.V_seen := hinv_end.V_cur_sub hw_Vcur
      have hw_not_ms : h_w.1 ∉ ms.1.V_seen := by
        have h1 := (hlock_fn hnot_hit).next_notMem_V_seen h_w hw_mem
        rwa [initSubtreeRoot_V_seen] at h1
      have hw_not_seed : h_w.1 ∉ st_seed.V_seen := fun hm ↦ hw_not_ms (hmp.V_sub hm)
      have hw_comp : h_w.1 ∈ componentFinset σ v₀ :=
        reachable_trans_comp hroot_comp (hcinv_end.V_cur_sub_comp hw_Vcur)
      have hw_deg : 1 ≤ deg h_w.1 := Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.mpr ⟨h_w.2⟩).ne'
      exact { inv := hinv_end, agrees := hagr_end, A_sub := hmp.A_sub.trans hA_sub1,
              V_sub := hmp.V_sub.trans hV_sub1, agrees_old := haold_tot,
              card_A_le := hAc_tot, card_V_le := hVc_tot, V_new_spec := hV_new,
              card_W_le := (Finset.card_insert_le _ _).trans
                (Nat.add_le_add_right hmp.card_W_le 1),
              W_spec := fun w hw ↦ by
                rcases Finset.mem_insert.mp hw with rfl | hw'
                · exact ⟨hw_ct, Finset.mem_sdiff.mpr ⟨hw_Vseen, hw_not_seed⟩, hw_comp, hw_deg⟩
                · exact hW_old_spec w hw',
              W_inj := fun w₁ hw₁ w₂ hw₂ heq ↦ by
                simp only [Finset.mem_coe, Finset.mem_insert] at hw₁ hw₂
                rcases hw₁ with rfl | hw₁' <;> rcases hw₂ with rfl | hw₂'
                · rfl
                · exact absurd (heq ▸ (Finset.mem_sdiff.mp (hmp.W_spec w₂ hw₂').2.1).1) hw_not_ms
                · exact absurd (heq.symm ▸ (Finset.mem_sdiff.mp (hmp.W_spec w₁ hw₁').2.1).1)
                    hw_not_ms
                · exact hmp.W_inj hw₁' hw₂' heq }
  · rw [ite_eq_right hsucc]
    exact { inv := hinv_end, agrees := hagr_end, A_sub := hmp.A_sub.trans hA_sub1,
            V_sub := hmp.V_sub.trans hV_sub1, agrees_old := haold_tot,
            card_A_le := hAc_tot, card_V_le := hVc_tot, V_new_spec := hV_new,
            card_W_le := hmp.card_W_le.trans (Nat.le_succ r),
            W_spec := hW_old_spec, W_inj := hmp.W_inj }

theorem runMultiProbes_spec {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (T_2 L_cap : ℕ) (hL : 1 ≤ L_cap) (c_target : CompartmentIdx d k)
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hbal : IsMacroBalancedMatching deg θ σ)
    {v₀ : CompartmentVertex d k m} {st_seed : StubState deg}
    (hinv_seed : StubInv st_seed) (hcinv_seed : StubCompInv σ v₀ st_seed)
    (r : ℕ) (hlen : 2 * r * L_cap ≤ st_seed.Q_cur.length) :
    MultiProbeInv σ v₀ T_2 L_cap c_target st_seed r
      (runMultiProbes hk3 θ B_max ν_crit T_2 L_cap c_target st_seed.Q_cur σ
        (pauseStubState st_seed, ∅) r) := by
  induction r with
  | zero => exact multiProbeInv_zero T_2 L_cap c_target hinv_seed hcinv_seed.agrees
  | succ r ih =>
    have hlt : 2 * r * L_cap < st_seed.Q_cur.length := by
      have : 2 * r * L_cap + 2 * L_cap = 2 * (r + 1) * L_cap := by ring
      omega
    rw [runMultiProbes_succ]
    exact multiProbeStep_spec hk3 θ B_max ν_crit T_2 L_cap c_target hbal hinv_seed hcinv_seed
      (ih hlt.le) hlt

theorem multiProbeStep_congr_of_agreesOn {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (T_2 L_cap : ℕ) (c_target : CompartmentIdx d k) (roots : List (SimpleGraph.HalfEdge deg))
    {σ σ' : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (ms : StubState deg × Finset (SimpleGraph.HalfEdge deg))
    (hagr : AgreesOn (multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target roots σ ms).1.A
      (multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target roots σ ms).1.f σ)
    (hagr' : AgreesOn (multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target roots σ ms).1.A
      (multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target roots σ ms).1.f σ') :
    multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target roots σ' ms =
      multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target roots σ ms := by
  dsimp only [multiProbeStep] at hagr hagr' ⊢
  cases hpick : pickProbeRoot roots ms.1 with
  | none => rfl
  | some h_root =>
    rw [hpick] at hagr hagr'
    dsimp only at hagr hagr' ⊢
    have hps_eq := runSubtreeProbe_congr_of_agreesOn T_2 (targetVecTo c_target)
      (fun _ ↦ greedyProbeChoice hk3 θ B_max ν_crit)
      (fun _ ps τ₁ τ₂ _ _ ↦ greedyProbeChoice_congr hk3 θ B_max ν_crit ps τ₁ τ₂)
      L_cap hagr hagr'
    rw [hps_eq]

theorem multiProbeStep_inv_agrees {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (T_2 L_cap : ℕ) (c_target : CompartmentIdx d k) (roots : List (SimpleGraph.HalfEdge deg))
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hbal : IsMacroBalancedMatching deg θ σ)
    {ms : StubState deg × Finset (SimpleGraph.HalfEdge deg)}
    (hinv : StubInv ms.1) (hagr : AgreesOn ms.1.A ms.1.f σ) :
    let ms' := multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target roots σ ms
    StubInv ms'.1 ∧ ms.1.A ⊆ ms'.1.A ∧
      AgreesOn ms.1.A ms.1.f ms'.1.f ∧ AgreesOn ms'.1.A ms'.1.f σ := by
  have hallow : IsAllowedPartialMatching σ :=
    (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hbal).1).1
  dsimp only [multiProbeStep]
  cases hpick : pickProbeRoot roots ms.1 with
  | none =>
    exact ⟨stubInv_pauseStubState hinv, by simp, agreesOn_iff.mpr fun _ _ ↦ by simp,
      by simpa using hagr⟩
  | some h_root =>
    dsimp only
    have hroot_ab : h_root ∈ (pauseStubState ms.1).Q_abandoned := by
      simpa using List.find?_some hpick
    have hspec := runSubtreeProbe_spec T_2 B_max (targetVecTo c_target)
      (fun _ ↦ greedyProbeChoice hk3 θ B_max ν_crit)
      (fun _ ps τ ↦ greedyProbeChoice_le hk3 θ B_max ν_crit ps τ)
      hallow hinv hagr hroot_ab
      (fun _ ps _ _ ↦ greedyProbeChoice_hcoup hk3 θ B_max ν_crit ps σ) L_cap
    exact ⟨hspec.1, hspec.2.2.1, hspec.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.1⟩

theorem runMultiProbes_inv_agrees {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (T_2 L_cap : ℕ) (c_target : CompartmentIdx d k) (roots : List (SimpleGraph.HalfEdge deg))
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hbal : IsMacroBalancedMatching deg θ σ)
    {ms₀ : StubState deg × Finset (SimpleGraph.HalfEdge deg)}
    (hinv₀ : StubInv ms₀.1) (hagr₀ : AgreesOn ms₀.1.A ms₀.1.f σ) (r : ℕ) :
    let ms' := runMultiProbes hk3 θ B_max ν_crit T_2 L_cap c_target roots σ ms₀ r
    StubInv ms'.1 ∧ ms₀.1.A ⊆ ms'.1.A ∧
      AgreesOn ms₀.1.A ms₀.1.f ms'.1.f ∧ AgreesOn ms'.1.A ms'.1.f σ := by
  induction r with
  | zero =>
    rw [runMultiProbes_zero]
    exact ⟨hinv₀, Finset.Subset.rfl, agreesOn_iff.mpr fun _ _ ↦ rfl, hagr₀⟩
  | succ r ih =>
    rw [runMultiProbes_succ]
    obtain ⟨hinv_r, hAs_r, hAo_r, hAg_r⟩ := ih
    obtain ⟨hinv_s, hAs_s, hAo_s, hAg_s⟩ :=
      multiProbeStep_inv_agrees hk3 θ B_max ν_crit T_2 L_cap c_target roots hbal hinv_r hAg_r
    exact ⟨hinv_s, hAs_r.trans hAs_s, agreesOn_iff.mpr fun x hx ↦
      (agreesOn_iff.mp hAo_s x (hAs_r hx)).trans (agreesOn_iff.mp hAo_r x hx), hAg_s⟩

theorem runMultiProbes_congr_of_agreesOn {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (T_2 L_cap : ℕ) (c_target : CompartmentIdx d k) (roots : List (SimpleGraph.HalfEdge deg))
    {σ σ' : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hbal : IsMacroBalancedMatching deg θ σ)
    {ms₀ : StubState deg × Finset (SimpleGraph.HalfEdge deg)}
    (hinv₀ : StubInv ms₀.1) (hagr₀ : AgreesOn ms₀.1.A ms₀.1.f σ) (r : ℕ)
    (hagr' : AgreesOn (runMultiProbes hk3 θ B_max ν_crit T_2 L_cap c_target roots σ ms₀ r).1.A
      (runMultiProbes hk3 θ B_max ν_crit T_2 L_cap c_target roots σ ms₀ r).1.f σ') :
    runMultiProbes hk3 θ B_max ν_crit T_2 L_cap c_target roots σ' ms₀ r =
      runMultiProbes hk3 θ B_max ν_crit T_2 L_cap c_target roots σ ms₀ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [runMultiProbes_succ] at hagr' ⊢
    rw [runMultiProbes_succ]
    obtain ⟨hinv_r, _, _, hAg_r⟩ :=
      runMultiProbes_inv_agrees hk3 θ B_max ν_crit T_2 L_cap c_target roots hbal hinv₀ hagr₀ r
    obtain ⟨_, hAs_s, hAo_s, hAg_s⟩ :=
      multiProbeStep_inv_agrees hk3 θ B_max ν_crit T_2 L_cap c_target roots hbal hinv_r hAg_r
    have hagr_r' : AgreesOn (runMultiProbes hk3 θ B_max ν_crit T_2 L_cap c_target roots σ ms₀ r).1.A
        (runMultiProbes hk3 θ B_max ν_crit T_2 L_cap c_target roots σ ms₀ r).1.f σ' :=
      agreesOn_iff.mpr fun x hx ↦
        (agreesOn_iff.mp hagr' x (hAs_s hx)).trans (agreesOn_iff.mp hAo_s x hx)
    rw [ih hagr_r']
    exact multiProbeStep_congr_of_agreesOn hk3 θ B_max ν_crit T_2 L_cap c_target roots _
      hAg_s hagr'

/-- Full two-stage local-to-target spreading exploration from `st₀` in compartment `i` toward
`c_target`: runs `localSeedExplore` to find `(st_seed, some v₀)` and then `K_probe` probes,
returning `(st_final, some v₀, W_final \ st_final.A)`. -/
noncomputable def localSpreadExplore {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (T₁ R_att K_seed G_grow T_2 L_cap K_probe : ℕ)
    (i c_target : CompartmentIdx d k) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (st₀ : StubState deg) :
    StubState deg × Option (CompartmentVertex d k m) × Finset (SimpleGraph.HalfEdge deg) :=
  let seed := localSeedExplore T₁ R_att K_seed G_grow i σ st₀
  match seed.2 with
  | none => (seed.1, none, ∅)
  | some v₀ =>
    let mp := runMultiProbes hk3 θ B_max ν_crit T_2 L_cap c_target seed.1.Q_cur σ
      (pauseStubState seed.1, ∅) K_probe
    (mp.1, some v₀, mp.2 \ mp.1.A)

theorem localSpreadExplore_def {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (θ : ℝ) (B_max : ℕ) (ν_crit : Measure ℕ)
    (T₁ R_att K_seed G_grow T_2 L_cap K_probe : ℕ)
    (i c_target : CompartmentIdx d k) (σ : Equiv.Perm (SimpleGraph.HalfEdge deg))
    (st₀ : StubState deg) :
    localSpreadExplore hk3 θ B_max ν_crit T₁ R_att K_seed G_grow T_2 L_cap K_probe i c_target σ
        st₀ =
      let seed := localSeedExplore T₁ R_att K_seed G_grow i σ st₀
      match seed.2 with
      | none => (seed.1, none, ∅)
      | some v₀ =>
        let mp := runMultiProbes hk3 θ B_max ν_crit T_2 L_cap c_target seed.1.Q_cur σ
          (pauseStubState seed.1, ∅) K_probe
        (mp.1, some v₀, mp.2 \ mp.1.A) := by rfl

end MultiProbeMachine

/-! ### 3. Projected Balanced-Fiber Supermartingale and Multi-Probe Step Bounds -/

section MultiProbeSupermartingales

/-- Projected finite-horizon balanced-fiber supermartingale over an arbitrary state carrier `β`
equipped with `proj : β → StubState deg`. -/
theorem balSet_supermartingale_proj {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {β : Type*} (proj : β → StubState deg)
    {θ c_step : ℝ} (hc_nn : 0 ≤ c_step) (N : ℕ)
    (step : Equiv.Perm (SimpleGraph.HalfEdge deg) → β → β)
    (W : ℕ → β → ℝ) (P_inv : ℕ → β → Prop)
    (hP_step : ∀ j < N, ∀ σ b, P_inv j b → IsMacroBalancedMatching deg θ σ →
      AgreesOn (proj b).A (proj b).f σ → P_inv (j + 1) (step σ b))
    (hA_step : ∀ j < N, ∀ σ b, P_inv j b → IsMacroBalancedMatching deg θ σ →
      AgreesOn (proj b).A (proj b).f σ →
      (proj b).A ⊆ (proj (step σ b)).A ∧
      AgreesOn (proj b).A (proj b).f (proj (step σ b)).f ∧
      AgreesOn (proj (step σ b)).A (proj (step σ b)).f σ ∧
      (∀ σ', IsMacroBalancedMatching deg θ σ' →
        AgreesOn (proj (step σ b)).A (proj (step σ b)).f σ' → step σ' b = step σ b))
    (hstep_int : ∀ j < N, ∀ b : β, P_inv j b →
      ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn (proj b).A (proj b).f σ}).Nonempty →
      ∫ σ in {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn (proj b).A (proj b).f σ},
        W (j + 1) (step σ b) ∂(compartmentModelMeasure deg) ≤
        c_step * W j b * (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn (proj b).A (proj b).f σ}) :
    ∀ (r t₀ : ℕ), t₀ + r ≤ N → ∀ b : β, P_inv t₀ b →
      ∫ σ in {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn (proj b).A (proj b).f σ},
        W (t₀ + r) ((fun x ↦ step σ x)^[r] b) ∂(compartmentModelMeasure deg) ≤
        c_step ^ r * W t₀ b * (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn (proj b).A (proj b).f σ} := by
  let μ := compartmentModelMeasure deg
  intro r; induction r with
  | zero =>
    intro t₀ _ b _
    simp only [Nat.add_zero, Function.iterate_zero, id_eq, pow_zero, one_mul, setIntegral_const,
      smul_eq_mul, Measure.real]
    exact le_of_eq (mul_comm _ _)
  | succ r ih =>
    intro t₀ hle b hPb
    have ht₀ : t₀ < N := by omega
    let E := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn (proj b).A (proj b).f σ}
    by_cases hE_ne : E.Nonempty
    · obtain ⟨I, hI, hdisj, hunion⟩ :=
        balSet_fiber_partition (θ := θ) (A₀ := (proj b).A) (f₀ := (proj b).f)
          (fun σ ↦ proj (step σ b))
          (fun σ h1 h2 ↦ (hA_step t₀ ht₀ σ b hPb h1 h2).1)
          (fun σ h1 h2 ↦ (hA_step t₀ ht₀ σ b hPb h1 h2).2.1)
          (fun σ h1 h2 ↦ (hA_step t₀ ht₀ σ b hPb h1 h2).2.2.1)
          (fun σ h1 h2 σ' h1' h2' ↦
            congrArg proj ((hA_step t₀ ht₀ σ b hPb h1 h2).2.2.2 σ' h1' h2'))
      let E₁ (st₁ : StubState deg) :=
        {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st₁.A st₁.f σ}
      calc ∫ σ in E, W (t₀ + (r + 1)) ((fun x ↦ step σ x)^[r + 1] b) ∂μ
          = ∑ st₁ ∈ I, ∫ σ in E₁ st₁, W (t₀ + (r + 1)) ((fun x ↦ step σ x)^[r + 1] b) ∂μ := by
            rw [show E = ⋃ st₁ ∈ I, E₁ st₁ from hunion]
            exact MeasureTheory.integral_biUnion_finset I (fun _ _ ↦ .of_discrete) hdisj
              fun _ _ ↦ Integrable.of_finite.integrableOn
        _ ≤ ∑ st₁ ∈ I, c_step ^ r * ∫ σ in E₁ st₁, W (t₀ + 1) (step σ b) ∂μ := by
            refine Finset.sum_le_sum fun st₁ hst₁ ↦ ?_
            obtain ⟨⟨σ₀, hb₀, ha₀, hF₀⟩, -, -, -, -⟩ := hI st₁ hst₁
            have hdet₀ : ∀ σ ∈ E₁ st₁, step σ b = step σ₀ b := fun σ hσ ↦
              (hA_step t₀ ht₀ σ₀ b hPb hb₀ ha₀).2.2.2 σ hσ.1 (hF₀.symm ▸ hσ.2)
            have hL_eq : ∫ σ in E₁ st₁, W (t₀ + (r + 1)) ((fun x ↦ step σ x)^[r + 1] b) ∂μ =
                ∫ σ in E₁ st₁, W ((t₀ + 1) + r)
                  ((fun x ↦ step σ x)^[r] (step σ₀ b)) ∂μ :=
              setIntegral_congr_fun .of_discrete fun σ hσ ↦ by
                rw [Function.iterate_succ_apply, hdet₀ σ hσ,
                  show t₀ + (r + 1) = (t₀ + 1) + r by omega]
            have hR_eq : c_step ^ r * ∫ σ in E₁ st₁, W (t₀ + 1) (step σ b) ∂μ =
                c_step ^ r * W (t₀ + 1) (step σ₀ b) * μ.real (E₁ st₁) := by
              rw [setIntegral_congr_fun .of_discrete fun σ hσ ↦
                  congrArg (W (t₀ + 1)) (hdet₀ σ hσ),
                setIntegral_const, smul_eq_mul, Measure.real]; ring
            rw [hL_eq, hR_eq, show E₁ st₁ = {σ | IsMacroBalancedMatching deg θ σ ∧
              AgreesOn (proj (step σ₀ b)).A (proj (step σ₀ b)).f σ} by rw [hF₀]]
            exact ih (t₀ + 1) (by omega) (step σ₀ b) (hP_step t₀ ht₀ σ₀ b hPb hb₀ ha₀)
        _ = c_step ^ r * ∫ σ in E, W (t₀ + 1) (step σ b) ∂μ := by
            rw [← Finset.mul_sum, show E = ⋃ st₁ ∈ I, E₁ st₁ from hunion,
              MeasureTheory.integral_biUnion_finset I (fun _ _ ↦ .of_discrete) hdisj
                fun _ _ ↦ Integrable.of_finite.integrableOn]
        _ ≤ c_step ^ (r + 1) * W t₀ b * μ.real E :=
            (mul_le_mul_of_nonneg_left (hstep_int t₀ ht₀ b hPb hE_ne)
              (pow_nonneg hc_nn r)).trans_eq (by rw [pow_succ']; ring)
    · have hE_empty : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hE_ne
      change ∫ σ in E, W (t₀ + (r + 1)) ((fun x ↦ step σ x)^[r + 1] b) ∂μ ≤
        c_step ^ (r + 1) * W t₀ b * μ.real E
      simp [hE_empty]

/-- One-probe supermartingale step for `(1/2) ^ (#ms.2)`. -/
theorem multiProbeStep_half_pow_integral_le {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} {θ μ_D δ_exp ε_A : ℝ} (hμD : 0 < μ_D)
    {B_max : ℕ} (hB2 : 2 ≤ B_max) {ν_sub : Measure ℕ} [IsProbabilityMeasure ν_sub]
    (hνB : ν_sub (Set.Ioi B_max) = 0) (hsup : 1 < offspringMean ν_sub)
    (hm_pos : (0 : ℝ) < (m : ℝ))
    (hm_peel : ∀ r < B_max, 0 < ν_sub.real (Set.Ioi r) →
      16 * (B_max : ℝ) / (μ_D * (m : ℝ)) ≤
        (1 - 1 / offspringMean ν_sub) * (ν_sub.real (Set.Ioi r) / (2 * (d : ℝ) + 1)))
    (hdeg_sub : ∀ c S, S ⊆ compartmentFinset d k m c → (#S : ℝ) ≤ δ_exp * (m : ℝ) →
      ∑ x ∈ S, (deg x : ℝ) ≤ ε_A * (m : ℝ))
    (htail_all : ∀ (A : Finset (SimpleGraph.HalfEdge deg))
      (f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg)
      (V_seen : Finset (CompartmentVertex d k m)) (h' : SimpleGraph.HalfEdge deg),
      (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (·.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ)) →
      (∀ c, (#(V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) → h' ∉ A →
      ∀ (r : ℕ) (j : CompartmentIdx d k), j ∈ ProbabilityTheory.torusBall h'.1.1 1 →
        (ν_sub.real (Set.Ioi r) / (2 * (d : ℝ) + 1)) * (compartmentModelMeasure deg).real
            {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} ≤
          (compartmentModelMeasure deg).real
            ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} ∩
              {σ | σ h' ≠ h' ∧ (σ h').1 ∉ V_seen ∧ (σ h').1.1 = j ∧
                r < stepOffspring deg σ A V_seen B_max h'}))
    (hsub_all : ∀ (A : Finset (SimpleGraph.HalfEdge deg))
      (f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg)
      (V_seen : Finset (CompartmentVertex d k m)) (h' : SimpleGraph.HalfEdge deg),
      (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (·.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ)) →
      (∀ c, (#(V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) → h' ∉ A →
      ∀ S : Finset (SimpleGraph.HalfEdge deg),
        (compartmentModelMeasure deg).real
            ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} ∩ {σ | σ h' ∈ S}) ≤
          (8 * ((#S : ℝ) + 1) / (μ_D * (m : ℝ))) * (compartmentModelMeasure deg).real
            {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ})
    (T_2 L_cap : ℕ) (hT2 : 1 ≤ T_2) (hL : 1 ≤ L_cap) (c_target : CompartmentIdx d k)
    {st_seed : StubState deg} (hinv_seed : StubInv st_seed)
    {r : ℕ} {ms : StubState deg × Finset (SimpleGraph.HalfEdge deg)}
    (hp : ProbeStepInv L_cap st_seed r ms)
    (hlen : 2 * r * L_cap < st_seed.Q_cur.length)
    (hV_ms : ∀ c, (#(ms.1.V_seen.filter (·.1 = c)) : ℝ) + (L_cap : ℝ) ≤ δ_exp * (m : ℝ))
    {c_reach : ℝ} (hc_nn : 0 ≤ c_reach)
    (hreach_lb : ∀ h_root ∈ st_seed.Q_cur, ∀ c₀ ∈ ProbabilityTheory.torusBall h_root.1.1 1,
      c_reach ≤ bfsReachProb d B_max (criticalThinnedLaw ν_sub) T_2
        (targetVecTo c_target c₀) L_cap (BFSSeqState.init d))
    (herr_le : (L_cap : ℝ) *
        ((16 * (2 * (d : ℝ) + 1) * (B_max : ℝ) + 8 * ((L_cap * B_max + 2 : ℕ) : ℝ)) /
          (μ_D * (m : ℝ))) ≤ c_reach / 2) :
    let μ := compartmentModelMeasure deg
    let ν_crit := criticalThinnedLaw ν_sub
    let E := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn ms.1.A ms.1.f σ}
    ∫ σ in E, ((1 / 2 : ℝ) ^ #(multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target
        st_seed.Q_cur σ ms).2) ∂μ ≤
      (1 - c_reach / 4) * ((1 / 2 : ℝ) ^ #ms.2) * μ.real E := by
  intro μ ν_crit E
  obtain ⟨h_root, hpick, hroot_mem, hroot_ab⟩ := pickProbeRoot_of_inv
    hinv_seed hp.inv hp.V_sub (lt_of_le_of_lt hp.card_A_le hlen)
  let ps₀ := SubtreeProbeState.init (initSubtreeRoot ms.1 h_root) h_root
  let choice := greedyProbeChoice (deg := deg) hk3 θ B_max ν_crit
  let Good : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
    {σ | (runSubtreeProbe T_2 (targetVecTo c_target) (fun _ ↦ choice) σ ps₀ L_cap).hit = false ∧
      (runSubtreeProbe T_2 (targetVecTo c_target) (fun _ ↦ choice) σ ps₀ L_cap).bfs.reached =
        true}
  have hgood_lb : (c_reach / 2) * μ.real E ≤ μ.real (E ∩ Good) :=
    singleProbe_reached_fiber_ge hk3 hμD hB2 hνB hsup hm_pos hm_peel hdeg_sub htail_all hsub_all
      T_2 L_cap hT2 hL (targetVecTo c_target) ms.1 hp.inv h_root hroot_ab hV_ms hc_nn
      (hreach_lb h_root hroot_mem) herr_le
  have hval_good : ∀ σ ∈ E ∩ Good,
      ((1 / 2 : ℝ) ^ #(multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target
          st_seed.Q_cur σ ms).2) =
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ #ms.2) := by
    intro σ ⟨⟨hbal, hagr⟩, hnot_hit, hreach⟩
    obtain ⟨h_w, hw_mem, _, _, _, _, hw_comp⟩ :=
      reached_witness_of_runSubtreeProbe hk3 ν_crit T_2 L_cap hL (targetVecTo c_target) hbal
        hp.inv hagr hroot_ab hnot_hit hreach
    have hw_ct : h_w.1.1 = c_target :=
      hw_comp.trans (add_intToTorus_torusDiffToLattice _ c_target)
    let ps_end := runSubtreeProbe T_2 (targetVecTo c_target) (fun _ ↦ choice) σ ps₀ L_cap
    have hsome_w : ∃ h_w', ps_end.st.Q_next.find? (fun h ↦ decide (h.1.1 = c_target)) =
        some h_w' := by
      cases hf : ps_end.st.Q_next.find? (fun h ↦ decide (h.1.1 = c_target)) with
      | some w => exact ⟨w, rfl⟩
      | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hf h_w hw_mem
        simp [hw_ct] at hnone
    obtain ⟨h_w', hfind_w⟩ := hsome_w
    have hw'_mem : h_w' ∈ ps_end.st.Q_next := List.mem_of_find?_eq_some hfind_w
    have hallow : IsAllowedPartialMatching σ :=
      (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hbal).1).1
    have hspec := runSubtreeProbe_spec T_2 B_max (targetVecTo c_target) (fun _ ↦ choice)
      (fun _ ps τ ↦ greedyProbeChoice_le hk3 θ B_max ν_crit ps τ) hallow hp.inv hagr hroot_ab
      (fun _ ps _ _ ↦ greedyProbeChoice_hcoup hk3 θ B_max ν_crit ps σ) L_cap
    have hw'_not_ms : h_w'.1 ∉ ms.1.V_seen := by
      have h1 := (hspec.2.2.2.2.2.2.2.2.2 hnot_hit).next_notMem_V_seen h_w' hw'_mem
      rwa [initSubtreeRoot_V_seen] at h1
    have hw'_not_W : h_w' ∉ ms.2 := fun hm ↦
      hw'_not_ms (Finset.mem_sdiff.mp (hp.W_in_V h_w' hm)).1
    have hbool : (!ps_end.hit && ps_end.bfs.reached) = true := by
      change (! (runSubtreeProbe T_2 (targetVecTo c_target) (fun _ ↦ choice) σ ps₀ L_cap).hit &&
        (runSubtreeProbe T_2 (targetVecTo c_target) (fun _ ↦ choice) σ ps₀ L_cap).bfs.reached) =
          true
      simp [hnot_hit, hreach]
    have hW_eq : (multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target st_seed.Q_cur σ ms).2 =
        insert h_w' ms.2 := by
      dsimp only [multiProbeStep]
      rw [hpick]; dsimp only
      change (if !ps_end.hit && ps_end.bfs.reached then
          match ps_end.st.Q_next.find? (fun h ↦ decide (h.1.1 = c_target)) with
          | some h_w => insert h_w ms.2
          | none => ms.2
        else ms.2) = insert h_w' ms.2
      rw [ite_eq_left hbool, hfind_w]
    rw [hW_eq, Finset.card_insert_of_notMem hw'_not_W, pow_succ']
  have hval_bad : ∀ σ ∈ E \ Good,
      ((1 / 2 : ℝ) ^ #(multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target
          st_seed.Q_cur σ ms).2) ≤
        (1 / 2 : ℝ) ^ #ms.2 := by
    intro σ _
    have hsub_W : ms.2 ⊆
        (multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target st_seed.Q_cur σ ms).2 := by
      dsimp only [multiProbeStep]
      rw [hpick]; dsimp only
      split_ifs
      · cases (runSubtreeProbe T_2 (targetVecTo c_target) (fun _ ↦ choice) σ ps₀
            L_cap).st.Q_next.find? (fun h ↦ decide (h.1.1 = c_target)) with
        | none => exact Finset.Subset.rfl
        | some _ => exact Finset.subset_insert _ _
      · exact Finset.Subset.rfl
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Finset.card_le_card hsub_W)
  have hunion_E : E = (E ∩ Good) ∪ (E \ Good) := (Set.inter_union_sdiff E Good).symm
  have hdisj_E : Disjoint (E ∩ Good) (E \ Good) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hmeas_sum : μ.real (E ∩ Good) + μ.real (E \ Good) = μ.real E := by
    rw [← measureReal_union hdisj_E .of_discrete (measure_ne_top _ _) (measure_ne_top _ _),
      ← hunion_E]
  calc ∫ σ in E, ((1 / 2 : ℝ) ^ #(multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target
          st_seed.Q_cur σ ms).2) ∂μ
      = (∫ σ in E ∩ Good, ((1 / 2 : ℝ) ^ #(multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target
            st_seed.Q_cur σ ms).2) ∂μ) +
          ∫ σ in E \ Good, ((1 / 2 : ℝ) ^ #(multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target
            st_seed.Q_cur σ ms).2) ∂μ := by
        conv_lhs => rw [hunion_E]
        exact setIntegral_union hdisj_E .of_discrete Integrable.of_finite.integrableOn
          Integrable.of_finite.integrableOn
    _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ #ms.2) * μ.real (E ∩ Good) +
          ((1 / 2 : ℝ) ^ #ms.2) * μ.real (E \ Good) := by
        refine add_le_add ?_ ?_
        · rw [setIntegral_congr_fun .of_discrete hval_good, setIntegral_const, smul_eq_mul,
            Measure.real, mul_comm]
        · refine (setIntegral_mono_on Integrable.of_finite.integrableOn
            Integrable.of_finite.integrableOn .of_discrete hval_bad).trans_eq ?_
          rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
    _ = ((1 / 2 : ℝ) ^ #ms.2) * (μ.real E - (1 / 2 : ℝ) * μ.real (E ∩ Good)) := by
        have : μ.real (E \ Good) = μ.real E - μ.real (E ∩ Good) := by linarith only [hmeas_sum]
        rw [this]; ring
    _ ≤ (1 - c_reach / 4) * ((1 / 2 : ℝ) ^ #ms.2) * μ.real E := by
        have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ #ms.2 := by positivity
        nlinarith only [hgood_lb, hpow_nn]

private lemma runSubtreeProbe_succ_left {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (T_2 : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ)
    (choice : SubtreeProbeState deg → Equiv.Perm (SimpleGraph.HalfEdge deg) → ℕ × (Fin d → ℤ))
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (ps₀ : SubtreeProbeState deg) (n : ℕ) :
    runSubtreeProbe T_2 targetV (fun _ ↦ choice) σ ps₀ (n + 1) =
      runSubtreeProbe T_2 targetV (fun _ ↦ choice) σ
        (probeStepWith T_2 targetV choice σ ps₀) n := by
  induction n generalizing ps₀ with
  | zero => simp [runSubtreeProbe_succ, runSubtreeProbe_zero]
  | succ s ihs =>
    conv_rhs => rw [runSubtreeProbe_succ]
    rw [runSubtreeProbe_succ, ihs]

private lemma runSubtreeProbe_eq_iterate {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (T_2 : ℕ) (targetV : CompartmentIdx d k → Fin d → ℤ)
    (choice : SubtreeProbeState deg → Equiv.Perm (SimpleGraph.HalfEdge deg) → ℕ × (Fin d → ℤ))
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (ps₀ : SubtreeProbeState deg) (n : ℕ) :
    runSubtreeProbe T_2 targetV (fun _ ↦ choice) σ ps₀ n =
      (probeStepWith T_2 targetV choice σ)^[n] ps₀ := by
  induction n generalizing ps₀ with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ← ih, runSubtreeProbe_succ_left]

/-- One-probe supermartingale step for `2 ^ #(ms.2 ∩ ms.1.A)`. -/
theorem multiProbeStep_two_pow_exposed_integral_le {d k m : ℕ} [NeZero k] (hk3 : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} {θ μ_D δ_exp ε_A : ℝ} (hμD : 0 < μ_D)
    (B_max : ℕ) (ν_crit : Measure ℕ) (hm_pos : (0 : ℝ) < (m : ℝ))
    (hdeg_sub : ∀ c S, S ⊆ compartmentFinset d k m c → (#S : ℝ) ≤ δ_exp * (m : ℝ) →
      ∑ x ∈ S, (deg x : ℝ) ≤ ε_A * (m : ℝ))
    (hsub_all : ∀ (A : Finset (SimpleGraph.HalfEdge deg))
      (f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg)
      (V_seen : Finset (CompartmentVertex d k m)) (h' : SimpleGraph.HalfEdge deg),
      (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (·.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ)) →
      (∀ c, (#(V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) → h' ∉ A →
      ∀ S : Finset (SimpleGraph.HalfEdge deg),
        (compartmentModelMeasure deg).real
            ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} ∩ {σ | σ h' ∈ S}) ≤
          (8 * ((#S : ℝ) + 1) / (μ_D * (m : ℝ))) * (compartmentModelMeasure deg).real
            {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ})
    (T_2 L_cap K_probe : ℕ) (c_target : CompartmentIdx d k)
    {st_seed : StubState deg} (hinv_seed : StubInv st_seed)
    {r : ℕ} {ms : StubState deg × Finset (SimpleGraph.HalfEdge deg)}
    (hp : ProbeStepInv L_cap st_seed r ms) (hr_le : r ≤ K_probe)
    (hlen : 2 * r * L_cap < st_seed.Q_cur.length)
    (hV_ms : ∀ c, (#(ms.1.V_seen.filter (·.1 = c)) : ℝ) + (L_cap : ℝ) ≤ δ_exp * (m : ℝ)) :
    let μ := compartmentModelMeasure deg
    let E := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn ms.1.A ms.1.f σ}
    let p_coll : ℝ := 8 * ((K_probe : ℝ) + 1) / (μ_D * (m : ℝ))
    ∫ σ in E, ((2 : ℝ) ^ #((multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target
        st_seed.Q_cur σ ms).2 ∩
      (multiProbeStep hk3 θ B_max ν_crit T_2 L_cap c_target st_seed.Q_cur σ ms).1.A)) ∂μ ≤
      (1 + p_coll) ^ L_cap * ((2 : ℝ) ^ #(ms.2 ∩ ms.1.A)) * μ.real E := by
  intro μ E p_coll
  have hpcoll_nn : 0 ≤ p_coll := by dsimp only [p_coll]; positivity
  obtain ⟨h_root, hpick, hroot_mem, hroot_ab⟩ := pickProbeRoot_of_inv
    hinv_seed hp.inv hp.V_sub (lt_of_le_of_lt hp.card_A_le hlen)
  let choice := greedyProbeChoice (deg := deg) hk3 θ B_max ν_crit
  let step_ps := probeStepWith T_2 (targetVecTo c_target) choice
  let W_set := ms.2
  have hW_card : #W_set ≤ K_probe := hp.card_W_le.trans hr_le
  let P_sub (ℓ : ℕ) (ps : SubtreeProbeState deg) : Prop :=
    StubInv ps.st ∧ ms.1.V_seen ⊆ ps.st.V_seen ∧
      Disjoint ps.st.V_cur (W_set.image Sigma.fst) ∧
      (∀ c, (#(ps.st.V_seen.filter (·.1 = c)) : ℝ) + ((L_cap - ℓ : ℕ) : ℝ) ≤ δ_exp * (m : ℝ))
  have hP_sub_step : ∀ ℓ < L_cap, ∀ σ (ps : SubtreeProbeState deg),
      P_sub ℓ ps → IsMacroBalancedMatching deg θ σ → AgreesOn ps.st.A ps.st.f σ →
      P_sub (ℓ + 1) (step_ps σ ps) := by
    intro ℓ _ σ ps ⟨hinv_p, hV_sub_p, hdisj_p, hV_cap_p⟩ hbal hagr
    have hσ := (isAllowedPartialMatching_iff.mp
      ((isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hbal).1).1)).1
    dsimp only [step_ps]
    rw [probeStepWith_def, subtreeProbeStep_def]
    by_cases hstop : (ps.hit || ps.bfs.done T_2) = true
    · rw [ite_eq_left hstop]
      refine ⟨hinv_p, hV_sub_p, hdisj_p, fun c ↦ (le_trans ?_ (hV_cap_p c))⟩
      have : ((L_cap - (ℓ + 1) : ℕ) : ℝ) ≤ ((L_cap - ℓ : ℕ) : ℝ) := by exact_mod_cast (by omega)
      linarith only [this]
    · rw [ite_eq_right hstop]
      dsimp only
      have ha_r : AgreesOn ps.st.rolloverGen.A ps.st.rolloverGen.f σ := by
        simpa [StubState.rolloverGen_A, StubState.rolloverGen_f] using hagr
      refine ⟨hinv_p.rolloverGen.popKeepStep _ hσ ha_r,
        hV_sub_p.trans ((V_seen_subset_popKeepStep _ σ ps.st.rolloverGen).trans'
          (by rw [rolloverGen_V_seen_eq])), ?_, fun c ↦ ?_⟩
      · cases hQ : ps.st.rolloverGen.Q_cur with
        | nil =>
          rw [popKeepStep_def, hQ]; dsimp only
          rwa [rolloverGen_V_cur_eq]
        | cons h' _ =>
          rw [popKeepStep_def, hQ]; dsimp only
          split_ifs with hfresh
          · rw [rolloverGen_V_cur_eq, Finset.disjoint_insert_left]
            refine ⟨fun hm ↦ ?_, hdisj_p⟩
            rcases Finset.mem_image.mp hm with ⟨w, hw, hw_eq⟩
            have hw_V : w.1 ∈ ps.st.rolloverGen.V_seen := by
              rw [rolloverGen_V_seen_eq]
              exact hV_sub_p (Finset.mem_sdiff.mp (hp.W_in_V w hw)).1
            exact hfresh.2 (hw_eq ▸ hw_V)
          · rwa [rolloverGen_V_cur_eq]
      · have h1 : #((popKeepStep (choice ps σ).1 σ ps.st.rolloverGen).V_seen.filter (·.1 = c)) ≤
            #(ps.st.V_seen.filter (·.1 = c)) + 1 := by
          have hsub : (popKeepStep (choice ps σ).1 σ ps.st.rolloverGen).V_seen.filter (·.1 = c) ⊆
              ps.st.V_seen.filter (·.1 = c) ∪
                ((popKeepStep (choice ps σ).1 σ ps.st.rolloverGen).V_seen \
                  ps.st.rolloverGen.V_seen) := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
            by_cases hxm : x ∈ ps.st.V_seen
            · exact .inl ⟨hxm, hx.2⟩
            · exact .inr ⟨hx.1, by rwa [rolloverGen_V_seen_eq]⟩
          have hc1 := Finset.card_le_card hsub
          have hc2 := Finset.card_union_le (ps.st.V_seen.filter (·.1 = c))
            ((popKeepStep (choice ps σ).1 σ ps.st.rolloverGen).V_seen \ ps.st.rolloverGen.V_seen)
          have hc3 := card_V_seen_sdiff_popKeepStep_le (choice ps σ).1 σ ps.st.rolloverGen
          omega
        have h1' : (#((popKeepStep (choice ps σ).1 σ ps.st.rolloverGen).V_seen.filter (·.1 = c)) :
            ℝ) ≤ (#(ps.st.V_seen.filter (·.1 = c)) : ℝ) + 1 := by exact_mod_cast h1
        have h2 := hV_cap_p c
        have hsub_eq : 1 + ((L_cap - (ℓ + 1) : ℕ) : ℝ) = ((L_cap - ℓ : ℕ) : ℝ) := by
          have : 1 + (L_cap - (ℓ + 1)) = L_cap - ℓ := by omega
          exact_mod_cast this
        linarith only [h1', h2, hsub_eq]
  have hA_sub_step : ∀ ℓ < L_cap, ∀ σ (ps : SubtreeProbeState deg),
      P_sub ℓ ps → IsMacroBalancedMatching deg θ σ → AgreesOn ps.st.A ps.st.f σ →
      ps.st.A ⊆ (step_ps σ ps).st.A ∧ AgreesOn ps.st.A ps.st.f (step_ps σ ps).st.f ∧
      AgreesOn (step_ps σ ps).st.A (step_ps σ ps).st.f σ ∧
      (∀ σ', IsMacroBalancedMatching deg θ σ' →
        AgreesOn (step_ps σ ps).st.A (step_ps σ ps).st.f σ' →
        step_ps σ' ps = step_ps σ ps) := by
    intro _ _ σ ps ⟨hinv_p, _, _, _⟩ hbal hagr
    have hσ := (isAllowedPartialMatching_iff.mp
      ((isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hbal).1).1)).1
    have ha_r : AgreesOn ps.st.rolloverGen.A ps.st.rolloverGen.f σ := by
      simpa [StubState.rolloverGen_A, StubState.rolloverGen_f] using hagr
    have hinv_r : StubInv ps.st.rolloverGen := hinv_p.rolloverGen
    have h3 : ps.st.A ⊆ (step_ps σ ps).st.A ∧ AgreesOn ps.st.A ps.st.f (step_ps σ ps).st.f ∧
        AgreesOn (step_ps σ ps).st.A (step_ps σ ps).st.f σ := by
      dsimp only [step_ps]
      rw [probeStepWith_def, subtreeProbeStep_def]
      by_cases hstop : (ps.hit || ps.bfs.done T_2) = true
      · rw [ite_eq_left hstop]
        exact ⟨Finset.Subset.rfl, agreesOn_iff.mpr fun _ _ ↦ rfl, hagr⟩
      · rw [ite_eq_right hstop]
        dsimp only
        refine ⟨(A_subset_popKeepStep _ σ _).trans' (by simp), ?_,
          agreesOn_popKeepStep_of_agreesOn _ hσ ha_r⟩
        simpa [StubState.rolloverGen_A, StubState.rolloverGen_f] using
          agreesOn_old_popKeepStep (choice ps σ).1 hσ hinv_r ha_r
    refine ⟨h3.1, h3.2.1, h3.2.2, fun σ' _ ha' ↦ ?_⟩
    exact probeStepWith_congr_of_eqOn T_2 (targetVecTo c_target) choice
      (fun _ _ ↦ greedyProbeChoice_congr hk3 θ B_max ν_crit ps σ σ')
      fun x hx ↦ (agreesOn_iff.mp ha' x hx).trans (agreesOn_iff.mp h3.2.2 x hx).symm
  have hstep_int_ps : ∀ ℓ < L_cap, ∀ ps : SubtreeProbeState deg, P_sub ℓ ps →
      ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn ps.st.A ps.st.f σ}).Nonempty →
      ∫ σ in {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn ps.st.A ps.st.f σ},
        ((2 : ℝ) ^ #(W_set ∩ (step_ps σ ps).st.A)) ∂μ ≤
        (1 + p_coll) * ((2 : ℝ) ^ #(W_set ∩ ps.st.A)) *
          μ.real {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn ps.st.A ps.st.f σ} := by
    intro ℓ _ ps ⟨hinv_p, _, hdisj_p, hV_cap_p⟩ _
    let E_p := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn ps.st.A ps.st.f σ}
    by_cases hstop : (ps.hit || ps.bfs.done T_2) = true
    · have hconst : ∀ σ, (step_ps σ ps).st.A = ps.st.A := fun σ ↦ by
        simp [step_ps, probeStepWith_def, subtreeProbeStep_def, hstop]
      simp_rw [hconst]
      rw [setIntegral_const, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) (by linarith only [hpcoll_nn])) measureReal_nonneg
    · cases hQ : ps.st.rolloverGen.Q_cur with
      | nil =>
        have hconst : ∀ σ, (step_ps σ ps).st.A = ps.st.A := fun σ ↦ by
          dsimp only [step_ps]
          rw [probeStepWith_def, subtreeProbeStep_def, ite_eq_right hstop]
          dsimp only; rw [popKeepStep_def, hQ, StubState.rolloverGen_A]
        simp_rw [hconst]
        rw [setIntegral_const, smul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (by positivity) (by linarith only [hpcoll_nn]))
          measureReal_nonneg
      | cons h' _ =>
        have hh'_not_W : h' ∉ W_set := fun hm ↦ by
          have hh'_Vcur : h'.1 ∈ ps.st.V_cur := by
            rw [← rolloverGen_V_cur_eq]
            exact hinv_p.rolloverGen.Q_cur_in_V_cur h' (hQ ▸ List.mem_cons_self)
          exact Finset.disjoint_left.mp hdisj_p hh'_Vcur (Finset.mem_image_of_mem Sigma.fst hm)
        have hh'_not_A : h' ∉ ps.st.A := by
          simpa [StubState.rolloverGen_A] using
            hinv_p.rolloverGen.A_disj_Q_cur h' (hQ ▸ List.mem_cons_self)
        have hV_cur : ∀ c, (#(ps.st.V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ) := fun c ↦ by
          have h1 := hV_cap_p c
          have hnn : (0 : ℝ) ≤ ((L_cap - ℓ : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith only [h1, hnn]
        have hA_cap := card_A_filter_le_of_V_seen_cap hdeg_sub hinv_p hV_cur
        let Hit := {σ : Equiv.Perm (SimpleGraph.HalfEdge deg) | σ h' ∈ W_set}
        have hhit_bd : μ.real (E_p ∩ Hit) ≤ p_coll * μ.real E_p := by
          have h1 := hsub_all ps.st.A ps.st.f ps.st.V_seen h' hinv_p.f_closed hA_cap hV_cur
            hh'_not_A W_set
          refine h1.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
          dsimp only [p_coll]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hcast : (#W_set : ℝ) ≤ (K_probe : ℝ) := by exact_mod_cast hW_card
          linarith only [hcast]
        have hA_eq : ∀ σ, (step_ps σ ps).st.A = insert h' (insert (σ h') ps.st.A) := fun σ ↦ by
          dsimp only [step_ps]
          rw [probeStepWith_def, subtreeProbeStep_def, ite_eq_right hstop]
          dsimp only; rw [popKeepStep_def, hQ]; dsimp only
          split_ifs <;> simp [StubState.rolloverGen_A]
        have hval_hit : ∀ σ ∈ E_p ∩ Hit,
            ((2 : ℝ) ^ #(W_set ∩ (step_ps σ ps).st.A)) ≤
              2 * ((2 : ℝ) ^ #(W_set ∩ ps.st.A)) := by
          intro σ ⟨_, _⟩
          rw [hA_eq σ]
          have hsub_W : W_set ∩ insert h' (insert (σ h') ps.st.A) ⊆
              insert (σ h') (W_set ∩ ps.st.A) := fun x hx ↦ by
            simp only [Finset.mem_inter, Finset.mem_insert] at hx ⊢
            rcases hx.2 with rfl | rfl | hxA
            · exact absurd hx.1 hh'_not_W
            · exact .inl rfl
            · exact .inr ⟨hx.1, hxA⟩
          have hcard_le : #(W_set ∩ insert h' (insert (σ h') ps.st.A)) ≤
              #(W_set ∩ ps.st.A) + 1 :=
            (Finset.card_le_card hsub_W).trans (Finset.card_insert_le _ _)
          calc ((2 : ℝ) ^ #(W_set ∩ insert h' (insert (σ h') ps.st.A)))
              ≤ (2 : ℝ) ^ (#(W_set ∩ ps.st.A) + 1) :=
                pow_le_pow_right₀ (by norm_num) hcard_le
            _ = 2 * ((2 : ℝ) ^ #(W_set ∩ ps.st.A)) := by rw [pow_succ']
        have hval_miss : ∀ σ ∈ E_p \ Hit,
            ((2 : ℝ) ^ #(W_set ∩ (step_ps σ ps).st.A)) ≤ (2 : ℝ) ^ #(W_set ∩ ps.st.A) := by
          intro σ ⟨_, hσnW⟩
          rw [hA_eq σ]
          have hsub_W : W_set ∩ insert h' (insert (σ h') ps.st.A) ⊆ W_set ∩ ps.st.A :=
            fun x hx ↦ by
              simp only [Finset.mem_inter, Finset.mem_insert] at hx ⊢
              rcases hx.2 with rfl | rfl | hxA
              · exact absurd hx.1 hh'_not_W
              · exact absurd hx.1 hσnW
              · exact ⟨hx.1, hxA⟩
          exact pow_le_pow_right₀ (by norm_num) (Finset.card_le_card hsub_W)
        have hunion_E : E_p = (E_p ∩ Hit) ∪ (E_p \ Hit) := (Set.inter_union_sdiff E_p Hit).symm
        have hdisj_E : Disjoint (E_p ∩ Hit) (E_p \ Hit) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
        have hmeas_sum : μ.real (E_p ∩ Hit) + μ.real (E_p \ Hit) = μ.real E_p := by
          rw [← measureReal_union hdisj_E .of_discrete (measure_ne_top _ _) (measure_ne_top _ _),
            ← hunion_E]
        calc ∫ σ in E_p, ((2 : ℝ) ^ #(W_set ∩ (step_ps σ ps).st.A)) ∂μ
            = (∫ σ in E_p ∩ Hit, ((2 : ℝ) ^ #(W_set ∩ (step_ps σ ps).st.A)) ∂μ) +
                ∫ σ in E_p \ Hit, ((2 : ℝ) ^ #(W_set ∩ (step_ps σ ps).st.A)) ∂μ := by
              conv_lhs => rw [hunion_E]
              exact setIntegral_union hdisj_E .of_discrete Integrable.of_finite.integrableOn
                Integrable.of_finite.integrableOn
          _ ≤ 2 * ((2 : ℝ) ^ #(W_set ∩ ps.st.A)) * μ.real (E_p ∩ Hit) +
                ((2 : ℝ) ^ #(W_set ∩ ps.st.A)) * μ.real (E_p \ Hit) := by
              refine add_le_add ?_ ?_
              · refine (setIntegral_mono_on Integrable.of_finite.integrableOn
                  Integrable.of_finite.integrableOn .of_discrete hval_hit).trans_eq ?_
                rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
              · refine (setIntegral_mono_on Integrable.of_finite.integrableOn
                  Integrable.of_finite.integrableOn .of_discrete hval_miss).trans_eq ?_
                rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
          _ = ((2 : ℝ) ^ #(W_set ∩ ps.st.A)) * (μ.real E_p + μ.real (E_p ∩ Hit)) := by
              have : μ.real (E_p \ Hit) = μ.real E_p - μ.real (E_p ∩ Hit) := by
                linarith only [hmeas_sum]
              rw [this]; ring
          _ ≤ (1 + p_coll) * ((2 : ℝ) ^ #(W_set ∩ ps.st.A)) * μ.real E_p := by
              have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ #(W_set ∩ ps.st.A) := by positivity
              nlinarith only [hhit_bd, hpow_nn]
  let ps₀ := SubtreeProbeState.init (initSubtreeRoot ms.1 h_root) h_root
  have hP0 : P_sub 0 ps₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [ps₀]; rw [SubtreeProbeState.init_st]; exact hp.inv.initSubtreeRoot h_root
    · dsimp only [ps₀]; rw [SubtreeProbeState.init_st, initSubtreeRoot_V_seen]
    · dsimp only [ps₀]
      rw [SubtreeProbeState.init_st, initSubtreeRoot_def]
      dsimp only
      rw [ite_eq_left hroot_ab]
      dsimp only
      rw [Finset.disjoint_singleton_left]
      intro hm_img
      rcases Finset.mem_image.mp hm_img with ⟨w, hw, hw_eq⟩
      exact (Finset.mem_sdiff.mp (hp.W_in_V w hw)).2
        (hw_eq ▸ hinv_seed.V_cur_sub (hinv_seed.Q_cur_in_V_cur h_root hroot_mem))
    · intro c
      dsimp only [ps₀]
      rw [SubtreeProbeState.init_st, initSubtreeRoot_V_seen, Nat.sub_zero]
      exact hV_ms c
  have hsm := balSet_supermartingale_proj SubtreeProbeState.st (by linarith only [hpcoll_nn])
    L_cap step_ps (fun _ ps ↦ (2 : ℝ) ^ #(W_set ∩ ps.st.A)) P_sub hP_sub_step hA_sub_step
    hstep_int_ps L_cap 0 (by omega) ps₀ hP0
  have hps0_E : {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn ps₀.st.A ps₀.st.f σ} = E := by
    simp [ps₀, E]
  have hps0_A : ps₀.st.A = ms.1.A := by simp [ps₀]
  rw [hps0_E, hps0_A] at hsm
  refine (le_of_eq ?_).trans hsm
  refine setIntegral_congr_fun .of_discrete fun σ ⟨hbal, hagr⟩ ↦ ?_
  have hw_eq := (probeStepInv_step hk3 θ B_max ν_crit T_2 L_cap c_target hbal hinv_seed hp hagr
    hlen).2.2.2.2
  rw [hw_eq]
  dsimp only [multiProbeStep]
  rw [hpick]; dsimp only
  rw [← runSubtreeProbe_eq_iterate]

end MultiProbeSupermartingales

end Papers.arxiv_2108_04112
