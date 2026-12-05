module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiwei Guo, Orcun Karaca, Sepide Azhdari,
   Maryam Kamgarpour, Giancarlo Ferrari-Trecate, "Actuator Placement for Structural
   Controllability beyond Strong Connectivity and towards Robustness", arXiv:2104.01850,
   https://arxiv.org/abs/2104.01850. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01850.Greedy

/-!
# Long-Horizon Forward Greedy Algorithm (`LHFG`) and Proposition 2

This module formalizes Section III-B of Guo, Karaca, Azhdari, Kamgarpour, and Ferrari-Trecate
(`arXiv:2104.01850`) under standard Lean axioms, building on `ForwardGreedy` in `Greedy`:

1. **Long-Horizon Forward Greedy Algorithm (`LHFG`, Algorithm 3)**:
   single lookahead greedy step `lhfgStep` evaluating each candidate `v ∈ fgCandidates D K S` via
   `f (forwardGreedy D f K (insert v S) d_h)`, iterated `K - S₀.card` times in `longHorizonGreedy`,
   together with `lhfgStep_spec`, `subset_lhfgStep`, `subset_longHorizonGreedy`, and
   `longHorizonGreedy_dilationFeasible`.
2. **Proposition 2 (`proposition2_lhfg_le_fg`)**:
   for an arbitrary network and any $S^0 \in \tilde{\mathcal{C}}_K$, setting horizon
   $d_{\mathrm{h}} = K - |S^0|$ yields $S_{\mathsf{lf}} = \mathrm{LHFG}(S^0, d_{\mathrm{h}}) \in
   \mathcal{C}_K$, $S_{\mathsf{f}} = \mathrm{FG}(S^0, d_{\mathrm{h}}) \in \mathcal{C}_K$, and
   $f(S_{\mathsf{lf}}) \le f(S_{\mathsf{f}})$.
3. **Literal Algorithm 3 $\mathcal{R}^t$ formalization (`root.tex` line 367)**:
   `lhfgLiteralCandidates`, `lhfgLiteralStep`, and `longHorizonGreedyLiteral`, together with
   `mem_lhfgLiteralCandidates_of_extensible`, `lhfgLiteralStep_eq_self_of_argMin_mem`, and
   `longHorizonGreedyLiteral_eq_self_of_step`.

## Main declarations

* `lhfgStep`, `lhfgStep_def`, `lhfgStep_of_card_ge`, `lhfgStep_spec`, `subset_lhfgStep`.
* `longHorizonGreedy`, `longHorizonGreedy_def`, `subset_longHorizonGreedy`,
  `longHorizonGreedy_dilationFeasible`.
* `proposition2_lhfg_le_fg`.
* `lhfgLiteralCandidates`, `lhfgLiteralCandidates_def`, `mem_lhfgLiteralCandidates`,
  `mem_lhfgLiteralCandidates_of_extensible`, `subset_lhfgLiteralCandidates_of_extensible`,
  `lhfgLiteralStep`, `lhfgLiteralStep_def`, `lhfgLiteralStep_of_card_ge`,
  `longHorizonGreedyLiteral`, `longHorizonGreedyLiteral_def`,
  `lhfgLiteralStep_eq_self_of_argMin_mem`, `longHorizonGreedyLiteral_eq_self_of_step`.

## Source correspondence

* `root.tex`, Section III-B
  (``):
  * Algorithm 3 (``): `lhfgStep`, `longHorizonGreedy`, and the literal
    $\mathcal{R}^t$ definitions `lhfgLiteralCandidates`, `lhfgLiteralStep`,
    `longHorizonGreedyLiteral`.
  * Proposition 2 (`root.tex` lines 378–387): `proposition2_lhfg_le_fg`.

## Formalization notes

* In Algorithm 3 (``, `root.tex` line 367), the candidate set
  $\mathcal{R}^t = \{v \mid \mathrm{IsMember}(S_{\mathsf{lf}}^{t-1} \cup v, \tilde{\mathcal{C}}_K)
  = 1\}$ omits the condition $v \notin S_{\mathsf{lf}}^{t-1}$. Whenever
  $S_{\mathsf{lf}}^{t-1} \in \tilde{\mathcal{C}}_K$, every existing vertex
  $v \in S_{\mathsf{lf}}^{t-1}$ satisfies $S_{\mathsf{lf}}^{t-1} \cup \{v\} = S_{\mathsf{lf}}^{t-1}
  \in \tilde{\mathcal{C}}_K$ and therefore belongs to $\mathcal{R}^t$
  (`mem_lhfgLiteralCandidates_of_extensible`). Consequently, if the minimizer $v_{\mathsf{lf}}^t \in
  \mathcal{R}^t$ of $f(\mathrm{FG}(S_{\mathsf{lf}}^{t-1} \cup v, d_{\mathrm{h}}))$ happens to
  belong to $S_{\mathsf{lf}}^{t-1}$, then $S_{\mathsf{lf}}^t = S_{\mathsf{lf}}^{t-1} \cup
  \{v_{\mathsf{lf}}^t\} = S_{\mathsf{lf}}^{t-1}$ stalls (`lhfgLiteralStep_eq_self_of_argMin_mem`,
  `longHorizonGreedyLiteral_eq_self_of_step`), rather than reaching cardinality $K$.
  `longHorizonGreedy` uses the intended candidate pool `fgCandidates D K S` ($v \notin S$), under
  which Proposition 2 holds as stated, while `longHorizonGreedyLiteral` retains the literal
  $\mathcal{R}^t$ specification from line 367.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2104_01850

/-! ### Long-Horizon Forward Greedy (`LHFG`, Algorithm 3) and Proposition 2 -/

section LongHorizonGreedy
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Single augmentation step of Algorithm 3 (`LHFG`): if `S.card < K`, selects `v*` in
`fgCandidates D K S` minimizing the lookahead objective `f (forwardGreedy D f K (insert v S) d_h)`
and inserts `v*` into `S`. -/
noncomputable def lhfgStep (D : Digraph V) (f : Finset V → ℝ) (K d_h : ℕ)
    (S : Finset V) : Finset V :=
  if S.card < K then
    match argMinFinset (fun v ↦ f (forwardGreedy D f K (insert v S) d_h))
        (fgCandidates D K S) with
    | some vstar => insert vstar S
    | none => S
  else S

/-- Definitional unfolding of `lhfgStep`. -/
lemma lhfgStep_def (D : Digraph V) (f : Finset V → ℝ) (K d_h : ℕ) (S : Finset V) :
    lhfgStep D f K d_h S =
      if S.card < K then
        match argMinFinset (fun v ↦ f (forwardGreedy D f K (insert v S) d_h))
            (fgCandidates D K S) with
        | some vstar => insert vstar S
        | none => S
      else S := by
  unfold lhfgStep; rfl

/-- Once `S.card ≥ K`, `lhfgStep` is a no-op. -/
@[simp]
theorem lhfgStep_of_card_ge (D : Digraph V) (f : Finset V → ℝ) {K : ℕ} (d_h : ℕ)
    {S : Finset V} (hge : K ≤ S.card) : lhfgStep D f K d_h S = S := by
  rw [lhfgStep_def, ite_eq_right_iff.mpr (fun hlt ↦ (not_lt.mpr hge hlt).elim)]

/-- One step of `lhfgStep` preserves `S ⊆ lhfgStep D f K d_h S`. -/
theorem subset_lhfgStep (D : Digraph V) (f : Finset V → ℝ) (K d_h : ℕ) (S : Finset V) :
    S ⊆ lhfgStep D f K d_h S := by
  rw [lhfgStep_def]
  split_ifs
  · cases argMinFinset (fun v ↦ f (forwardGreedy D f K (insert v S) d_h)) (fgCandidates D K S) with
    | none => exact Finset.Subset.refl S
    | some vstar => exact Finset.subset_insert vstar S
  · exact Finset.Subset.refl S

/-- **Algorithm 3 (`LHFG(S⁰, d_h)`)**: Long-Horizon Forward Greedy algorithm executing
`K - S₀.card` steps of `lhfgStep` with lookahead horizon `d_h`. -/
noncomputable def longHorizonGreedy (D : Digraph V) (f : Finset V → ℝ) (K : ℕ)
    (S₀ : Finset V) (d_h : ℕ) : Finset V :=
  Nat.iterate (lhfgStep D f K d_h) (K - S₀.card) S₀

/-- Definitional unfolding of `longHorizonGreedy`. -/
lemma longHorizonGreedy_def (D : Digraph V) (f : Finset V → ℝ) (K : ℕ)
    (S₀ : Finset V) (d_h : ℕ) :
    longHorizonGreedy D f K S₀ d_h = Nat.iterate (lhfgStep D f K d_h) (K - S₀.card) S₀ := by
  unfold longHorizonGreedy; rfl

/-- `S₀ ⊆ longHorizonGreedy D f K S₀ d_h` for any lookahead horizon `d_h`. -/
theorem subset_longHorizonGreedy (D : Digraph V) (f : Finset V → ℝ) (K : ℕ)
    (S₀ : Finset V) (d_h : ℕ) : S₀ ⊆ longHorizonGreedy D f K S₀ d_h := by
  rw [longHorizonGreedy_def]
  induction K - S₀.card with
  | zero => rw [Function.iterate_zero, id_eq]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_lhfgStep D f K d_h _)

/-- If $S \in \tilde{\mathcal{C}}_K$ and $|S| < K$, then `lhfgStep D f K d_h S` inserts a single
new element `vstar ∈ fgCandidates D K S` minimizing `f (forwardGreedy D f K (insert v S) d_h)`,
increasing cardinality by `1` and preserving $\tilde{\mathcal{C}}_K$. -/
theorem lhfgStep_spec {D : Digraph V} (f : Finset V → ℝ) {K : ℕ} (d_h : ℕ) {S : Finset V}
    (hS : ExtensibleDilationFeasible D K S) (hlt : S.card < K) :
    ∃ vstar ∈ fgCandidates D K S,
      lhfgStep D f K d_h S = insert vstar S ∧
      (lhfgStep D f K d_h S).card = S.card + 1 ∧
      ExtensibleDilationFeasible D K (lhfgStep D f K d_h S) ∧
      ∀ v ∈ fgCandidates D K S,
        f (forwardGreedy D f K (insert vstar S) d_h) ≤
          f (forwardGreedy D f K (insert v S) d_h) := by
  obtain ⟨v, hv_sdiff, hv_ext⟩ := exists_insert_extensibleDilationFeasible hS hlt
  obtain ⟨_, hv_not_S⟩ := Finset.mem_sdiff.mp hv_sdiff
  have hcand_ne : (fgCandidates D K S).Nonempty :=
    ⟨v, mem_fgCandidates.mpr ⟨hv_not_S, hv_ext⟩⟩
  obtain ⟨vstar, hvstar_cand, harg, hmin⟩ :=
    argMinFinset_spec (g := fun u ↦ f (forwardGreedy D f K (insert u S) d_h)) hcand_ne
  have hvstar_props := mem_fgCandidates.mp hvstar_cand
  have hstep : lhfgStep D f K d_h S = insert vstar S := by
    rw [lhfgStep_def, ite_eq_left_iff.mpr (fun hnot ↦ (hnot hlt).elim), harg]
  refine ⟨vstar, hvstar_cand, hstep, ?_, ?_, hmin⟩
  · rw [hstep, Finset.card_insert_of_notMem hvstar_props.1]
  · rw [hstep]
    exact hvstar_props.2

/-- For any lookahead horizon `d_h`, if $S^0 \in \tilde{\mathcal{C}}_K$, then
`longHorizonGreedy D f K S₀ d_h` belongs to $\mathcal{C}_K$. -/
theorem longHorizonGreedy_dilationFeasible {D : Digraph V} (f : Finset V → ℝ) {K : ℕ}
    {S₀ : Finset V} (hS₀ : ExtensibleDilationFeasible D K S₀) (d_h : ℕ) :
    DilationFeasible D K (longHorizonGreedy D f K S₀ d_h) := by
  have hS₀_le : S₀.card ≤ K :=
    ((extensibleDilationFeasible_iff_maxMatchingCard_ge D K S₀).mp hS₀).2.1
  have hiter : ∀ t : ℕ, t ≤ K - S₀.card →
      let St := Nat.iterate (lhfgStep D f K d_h) t S₀
      ExtensibleDilationFeasible D K St ∧ St.card = S₀.card + t := by
    intro t ht
    induction t with
    | zero =>
      dsimp only
      rw [Function.iterate_zero, id_eq, Nat.add_zero]
      exact ⟨hS₀, rfl⟩
    | succ t ih =>
      obtain ⟨hSt_ext, hSt_card⟩ := ih (by omega)
      have hlt : (Nat.iterate (lhfgStep D f K d_h) t S₀).card < K := by omega
      obtain ⟨_, _, _, hcard_step, hext_step, -⟩ := lhfgStep_spec f d_h hSt_ext hlt
      rw [Function.iterate_succ_apply']
      exact ⟨hext_step, by omega⟩
  obtain ⟨hext, hcard⟩ := hiter (K - S₀.card) le_rfl
  rw [dilationFeasible_iff_extensible_of_card_eq (by rw [longHorizonGreedy_def]; omega),
    longHorizonGreedy_def]
  exact hext

private theorem f_forwardGreedy_lhfgStep_le {D : Digraph V} (f : Finset V → ℝ) {K d_h : ℕ}
    {S : Finset V} (hS : ExtensibleDilationFeasible D K S) (hlt : S.card < K)
    (hle : K - S.card ≤ d_h) :
    f (forwardGreedy D f K (lhfgStep D f K d_h S) d_h) ≤ f (forwardGreedy D f K S d_h) := by
  obtain ⟨vstar, -, hstep_lhfg, -, -, hmin⟩ := lhfgStep_spec f d_h hS hlt
  obtain ⟨vtilde, hvtilde_cand, hstep_fg, hcard_fg, hext_fg⟩ := fgStep_spec f hS hlt
  have hge1 : K - (insert vtilde S).card ≤ d_h := by
    rw [← hstep_fg, hcard_fg]
    omega
  have hfg_next :
      forwardGreedy D f K (insert vtilde S) d_h = forwardGreedy D f K S d_h := by
    calc forwardGreedy D f K (insert vtilde S) d_h
        = forwardGreedy D f K (insert vtilde S) (K - (insert vtilde S).card) :=
          forwardGreedy_eq_of_ge f (hstep_fg ▸ hext_fg) hge1
      _ = forwardGreedy D f K (fgStep D f K S) (K - S.card - 1) := by
          rw [← hstep_fg, hcard_fg, show K - (S.card + 1) = K - S.card - 1 by omega]
      _ = forwardGreedy D f K S ((K - S.card - 1) + 1) :=
          (forwardGreedy_succ D f K S (K - S.card - 1)).symm
      _ = forwardGreedy D f K S (K - S.card) := by
          rw [show K - S.card - 1 + 1 = K - S.card by omega]
      _ = forwardGreedy D f K S d_h :=
          (forwardGreedy_eq_of_ge f hS hle).symm
  rw [hstep_lhfg, ← hfg_next]
  exact hmin vtilde hvtilde_cand

/-- **Proposition 2** (`arXiv:2104.01850`, Section III-B): For an arbitrary network, if
$S^0 \in \tilde{\mathcal{C}}_K$, then with lookahead horizon $d_{\mathrm{h}} = K - |S^0|$,
both $S_{\mathsf{lf}} = \mathrm{LHFG}(S^0, K - |S^0|)$ and $S_{\mathsf{f}} =
\mathrm{FG}(S^0, K - |S^0|)$ belong to $\mathcal{C}_K$, and $f(S_{\mathsf{lf}}) \le
f(S_{\mathsf{f}})$. -/
theorem proposition2_lhfg_le_fg (D : Digraph V) (f : Finset V → ℝ) {K : ℕ} {S₀ : Finset V}
    (hS₀ : ExtensibleDilationFeasible D K S₀) :
    let Slf := longHorizonGreedy D f K S₀ (K - S₀.card)
    let Sf := forwardGreedy D f K S₀ (K - S₀.card)
    DilationFeasible D K Slf ∧ DilationFeasible D K Sf ∧ f Slf ≤ f Sf := by
  have hS₀_le : S₀.card ≤ K :=
    ((extensibleDilationFeasible_iff_maxMatchingCard_ge D K S₀).mp hS₀).2.1
  have hiter : ∀ t : ℕ, t ≤ K - S₀.card →
      let St := Nat.iterate (lhfgStep D f K (K - S₀.card)) t S₀
      ExtensibleDilationFeasible D K St ∧
      St.card = S₀.card + t ∧
      f (forwardGreedy D f K St (K - S₀.card)) ≤ f (forwardGreedy D f K S₀ (K - S₀.card)) := by
    intro t ht
    induction t with
    | zero =>
      dsimp only
      rw [Function.iterate_zero, id_eq, Nat.add_zero]
      exact ⟨hS₀, rfl, le_rfl⟩
    | succ t ih =>
      obtain ⟨hSt_ext, hSt_card, hSt_le⟩ := ih (by omega)
      have hlt : (Nat.iterate (lhfgStep D f K (K - S₀.card)) t S₀).card < K := by omega
      have hle : K - (Nat.iterate (lhfgStep D f K (K - S₀.card)) t S₀).card ≤ K - S₀.card := by
        omega
      obtain ⟨-, -, -, hcard_step, hext_step, -⟩ := lhfgStep_spec f (K - S₀.card) hSt_ext hlt
      have hf_step := f_forwardGreedy_lhfgStep_le f hSt_ext hlt hle
      rw [Function.iterate_succ_apply']
      exact ⟨hext_step, by omega, hf_step.trans hSt_le⟩
  obtain ⟨hSlf_ext, hSlf_card, hSlf_le⟩ := hiter (K - S₀.card) le_rfl
  rw [← longHorizonGreedy_def] at hSlf_ext hSlf_card hSlf_le
  have hSlf_cardK : (longHorizonGreedy D f K S₀ (K - S₀.card)).card = K := by omega
  have hSlf_df : DilationFeasible D K (longHorizonGreedy D f K S₀ (K - S₀.card)) :=
    (dilationFeasible_iff_extensible_of_card_eq hSlf_cardK).mpr hSlf_ext
  obtain ⟨hSf_ext, hSf_card⟩ :=
    forwardGreedy_extensible_and_card (K := K) (d := K - S₀.card) f hS₀ (by omega)
  have hSf_cardK : (forwardGreedy D f K S₀ (K - S₀.card)).card = K := by omega
  have hSf_df : DilationFeasible D K (forwardGreedy D f K S₀ (K - S₀.card)) :=
    (dilationFeasible_iff_extensible_of_card_eq hSf_cardK).mpr hSf_ext
  have hfg_self :
      forwardGreedy D f K (longHorizonGreedy D f K S₀ (K - S₀.card)) (K - S₀.card) =
        longHorizonGreedy D f K S₀ (K - S₀.card) := by
    rw [forwardGreedy_eq_of_ge f hSlf_ext (by rw [hSlf_cardK, Nat.sub_self]; exact Nat.zero_le _),
      hSlf_cardK, Nat.sub_self, forwardGreedy_zero]
  rw [hfg_self] at hSlf_le
  exact ⟨hSlf_df, hSf_df, hSlf_le⟩

end LongHorizonGreedy

/-! ### Literal Algorithm 3 candidate set $\mathcal{R}^t$ (`root.tex` line 367) -/

section LiteralCandidates
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Literal candidate set $\mathcal{R}^t = \{v \in V \mid S \cup \{v\} \in
\tilde{\mathcal{C}}_K\}$ from Algorithm 3 (``, `root.tex` line 367),
without the exclusion condition $v \notin S$. -/
noncomputable def lhfgLiteralCandidates (D : Digraph V) (K : ℕ) (S : Finset V) : Finset V :=
  @Finset.filter V (fun v ↦ ExtensibleDilationFeasible D K (insert v S))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `lhfgLiteralCandidates`. -/
lemma lhfgLiteralCandidates_def (D : Digraph V) (K : ℕ) (S : Finset V) :
    lhfgLiteralCandidates D K S =
      @Finset.filter V (fun v ↦ ExtensibleDilationFeasible D K (insert v S))
        (Classical.decPred _) Finset.univ := by
  unfold lhfgLiteralCandidates; rfl

/-- Membership characterization for `lhfgLiteralCandidates D K S`. -/
@[simp, grind =]
theorem mem_lhfgLiteralCandidates {D : Digraph V} {K : ℕ} {S : Finset V} {v : V} :
    v ∈ lhfgLiteralCandidates D K S ↔ ExtensibleDilationFeasible D K (insert v S) := by
  rw [lhfgLiteralCandidates_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Whenever `S` is extensibly dilation-feasible, every existing vertex `v ∈ S` lies in the
literal candidate set `lhfgLiteralCandidates D K S` (`root.tex` line 367). -/
theorem mem_lhfgLiteralCandidates_of_extensible {D : Digraph V} {K : ℕ} {S : Finset V} :
    ∀ v ∈ S, ExtensibleDilationFeasible D K S → v ∈ lhfgLiteralCandidates D K S := by
  intro v hv hS
  rw [mem_lhfgLiteralCandidates, Finset.insert_eq_of_mem hv]
  exact hS

/-- Whenever `S ∈ \tilde{\mathcal{C}}_K`, the entire current set `S` is contained in
`lhfgLiteralCandidates D K S`. -/
theorem subset_lhfgLiteralCandidates_of_extensible {D : Digraph V} {K : ℕ} {S : Finset V}
    (hS : ExtensibleDilationFeasible D K S) :
    S ⊆ lhfgLiteralCandidates D K S :=
  fun v hv ↦ mem_lhfgLiteralCandidates_of_extensible v hv hS

end LiteralCandidates

section LiteralAlgorithm3
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Single augmentation step using the literal candidate set `lhfgLiteralCandidates D K S`
from Algorithm 3 (`root.tex` line 367). -/
noncomputable def lhfgLiteralStep (D : Digraph V) (f : Finset V → ℝ) (K d_h : ℕ)
    (S : Finset V) : Finset V :=
  if S.card < K then
    match argMinFinset (fun v ↦ f (forwardGreedy D f K (insert v S) d_h))
        (lhfgLiteralCandidates D K S) with
    | some vstar => insert vstar S
    | none => S
  else S

/-- Definitional unfolding of `lhfgLiteralStep`. -/
lemma lhfgLiteralStep_def (D : Digraph V) (f : Finset V → ℝ) (K d_h : ℕ) (S : Finset V) :
    lhfgLiteralStep D f K d_h S =
      if S.card < K then
        match argMinFinset (fun v ↦ f (forwardGreedy D f K (insert v S) d_h))
            (lhfgLiteralCandidates D K S) with
        | some vstar => insert vstar S
        | none => S
      else S := by
  unfold lhfgLiteralStep; rfl

/-- Once `S.card ≥ K`, `lhfgLiteralStep` is a no-op. -/
@[simp]
theorem lhfgLiteralStep_of_card_ge (D : Digraph V) (f : Finset V → ℝ) {K : ℕ} (d_h : ℕ)
    {S : Finset V} (hge : K ≤ S.card) : lhfgLiteralStep D f K d_h S = S := by
  rw [lhfgLiteralStep_def, ite_eq_right_iff.mpr (fun hlt ↦ (not_lt.mpr hge hlt).elim)]

/-- Literal Algorithm 3 (`LHFG`) executing `K - S₀.card` iterations of `lhfgLiteralStep` with
candidate set $\mathcal{R}^t$ (`root.tex` line 367). -/
noncomputable def longHorizonGreedyLiteral (D : Digraph V) (f : Finset V → ℝ) (K : ℕ)
    (S₀ : Finset V) (d_h : ℕ) : Finset V :=
  Nat.iterate (lhfgLiteralStep D f K d_h) (K - S₀.card) S₀

/-- Definitional unfolding of `longHorizonGreedyLiteral`. -/
lemma longHorizonGreedyLiteral_def (D : Digraph V) (f : Finset V → ℝ) (K : ℕ)
    (S₀ : Finset V) (d_h : ℕ) :
    longHorizonGreedyLiteral D f K S₀ d_h =
      Nat.iterate (lhfgLiteralStep D f K d_h) (K - S₀.card) S₀ := by
  unfold longHorizonGreedyLiteral; rfl

/-- If `S.card < K` and the minimizer selected from `lhfgLiteralCandidates D K S` already belongs
to `S`, then `lhfgLiteralStep` leaves `S` unchanged. -/
theorem lhfgLiteralStep_eq_self_of_argMin_mem {D : Digraph V} {f : Finset V → ℝ}
    {K d_h : ℕ} {S : Finset V} {vstar : V} (hlt : S.card < K)
    (harg : argMinFinset (fun v ↦ f (forwardGreedy D f K (insert v S) d_h))
        (lhfgLiteralCandidates D K S) = some vstar)
    (hv : vstar ∈ S) :
    lhfgLiteralStep D f K d_h S = S := by
  rw [lhfgLiteralStep_def, ite_eq_left_iff.mpr (fun hnot ↦ (hnot hlt).elim), harg]
  exact Finset.insert_eq_of_mem hv

/-- If one step of `lhfgLiteralStep` leaves `S₀` fixed, then `longHorizonGreedyLiteral` returns
`S₀` unchanged. -/
theorem longHorizonGreedyLiteral_eq_self_of_step {D : Digraph V} {f : Finset V → ℝ}
    {K d_h : ℕ} {S₀ : Finset V} (hstep : lhfgLiteralStep D f K d_h S₀ = S₀) :
    longHorizonGreedyLiteral D f K S₀ d_h = S₀ := by
  rw [longHorizonGreedyLiteral_def]
  exact Function.iterate_fixed hstep (K - S₀.card)

end LiteralAlgorithm3

end Papers.arxiv_2104_01850
