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

public import Papers.arxiv_2104_01850.SourceSCC
public import Papers.arxiv_2104_01850.StructuralControllability

/-!
# Greedy Actuator Placement beyond Strong Connectivity

This module formalizes Sections II-C and III-A of Guo, Karaca, Azhdari, Kamgarpour, and
Ferrari-Trecate (`arXiv:2104.01850`) under standard Lean axioms, building on `SourceSCC` and
`StructuralControllability`:

1. **Strongly-connected reduction of Problem `P1`**:
   `isFeasibleP1_iff_extensible_of_isStronglyConnected` and
   `isOptimalP1_iff_extensible_of_isStronglyConnected` (under strong connectivity and $K > 0$,
   Problem `P1` reduces to minimizing $f(S)$ over $|S| = K$ and $S \in \tilde{\mathcal{C}}_K$).
2. **Forward Greedy Algorithm (`FG`, Algorithm 1) and Fact 1**:
   deterministic candidate selection `argMinFinset` / `argMaxFinset`, candidate set `fgCandidates`,
   step `fgStep`, `forwardGreedy` (with repaired initialization $U^0 = S^0$), stabilization
   `forwardGreedy_eq_of_ge`, the full `(S, U, t)` `while`-loop `fgLoopStep` and
   `forwardGreedyLoop` (`forwardGreedyLoop_eq_forwardGreedy`), `forwardGreedyWrongInit`
   (recording the literal $U^0 = V \setminus S^0$ initialization from Algorithm 1),
   `forwardGreedy_extensible_and_card`, and `fact1_stronglyConnected_fg` (for strongly connected $G$
   and $S^0 \in \tilde{\mathcal{C}}_K$, $\mathrm{FG}(S^0, K - |S^0|) \in \mathcal{C}_K$ and
   achieves structural controllability when $K > 0$).
3. **Initial Set Construction (`IniS`, Algorithm 2) and Proposition 1**:
   minimum actuator count `minActuatorCount` ($k$), `initialSetConstruction` selecting one
   minimum-cost extensible vertex from each source SCC
   $\mathcal{T}^1, \dots, \mathcal{T}^{n_{\mathcal{T}}}$, and `proposition1_arbitrary_graphs`
   (when $n > K \ge k + n_{\mathcal{T}}$, (i) $S^0 \in \tilde{\mathcal{C}}_K$ and
   (ii) $S_{\mathsf{f}} = \mathrm{FG}(S^0, K - |S^0|)$ belongs to $\mathcal{C}_K$ and renders
   $(A, B(S_{\mathsf{f}}))$ structurally controllable).

## Main declarations

* `isFeasibleP1_iff_extensible_of_isStronglyConnected`,
  `isOptimalP1_iff_extensible_of_isStronglyConnected`.
* `argMinFinset`, `argMaxFinset`, `fgCandidates`, `mem_fgCandidates`, `fgStep`, `forwardGreedy`,
  `forwardGreedy_zero`, `forwardGreedy_succ`, `forwardGreedy_succ'`,
  `forwardGreedy_extensible_and_card`, `forwardGreedy_eq_of_ge`, `fgLoopStep`,
  `forwardGreedyLoop`, `forwardGreedyLoop_eq_forwardGreedy`, `forwardGreedyWrongInit`,
  `forwardGreedyWrongInit_eq_self`, `fact1_stronglyConnected_fg`.
* `minActuatorCount`, `minActuatorCount_le`, `exists_dilationFeasible_minActuatorCount`,
  `initialSetConstruction`, `proposition1_arbitrary_graphs`.

## Source correspondence

* `root.tex`:
  * Section II-C (``), Algorithm 1 (``) and Fact 1:
    `isFeasibleP1_iff_extensible_of_isStronglyConnected`,
    `isOptimalP1_iff_extensible_of_isStronglyConnected`, `forwardGreedy`, `forwardGreedyLoop`,
    `forwardGreedy_eq_of_ge`, `fact1_stronglyConnected_fg`.
  * Section III-A, Algorithm 2 (``) and Proposition 1
    (``): `minActuatorCount`, `initialSetConstruction`,
    `proposition1_arbitrary_graphs`.

## Formalization notes

* Algorithm 1 (``) initializes $U^0 = V \setminus S^0$ while drawing
  candidates from $V \setminus U^{t-1}$ and adding processed elements to $U^{t-1}$. With
  $U^0 = V \setminus S^0$, $V \setminus U^0 = S^0$ contains no external nodes, so
  $\mathrm{FG}(\emptyset, K) = \emptyset \notin \mathcal{C}_K$ (falsifying Fact 1) and
  $\mathrm{FG}(S^0, K - |S^0|) = S^0 \notin \mathcal{C}_K$ whenever $|S^0| < K$ (falsifying
  Proposition 1(ii)). `forwardGreedy` (and `forwardGreedyLoop D f K S₀ S₀ d`) uses the intended
  $U^0 = S^0$ (so $V \setminus U^0 = V \setminus S^0$), while `forwardGreedyWrongInit` preserves
  the literal $U^0 = V \setminus S^0$ initialization for counterexample verification.
-/

public section

open Finset Function

namespace Papers.arxiv_2104_01850

/-! ### Strongly-connected reduction of Problem `P1` -/

section StronglyConnectedP1
variable {V : Type*}

/-- Under strong connectivity of `stateDigraph A` and `0 < K`, Problem `P1` feasibility reduces
to `S.card = K` and `ExtensibleDilationFeasible (stateDigraph A) K S` (`arXiv:2104.01850`,
Section II-C). -/
theorem isFeasibleP1_iff_extensible_of_isStronglyConnected [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) {K : ℕ} (hK : 0 < K)
    (hsc : @Quiver.IsStronglyConnected V ⟨(stateDigraph A).AdjHom⟩)
    (S : Finset V) :
    IsFeasibleP1 A K S ↔ S.card = K ∧ ExtensibleDilationFeasible (stateDigraph A) K S := by
  rw [isFeasibleP1_iff]
  constructor
  · rintro ⟨hcard, _, hdf⟩
    exact ⟨hcard, (dilationFeasible_iff_extensible_of_card_eq hcard).mp
      ((dilationFeasible_def (stateDigraph A) K S).mpr ⟨hcard, hdf⟩)⟩
  · rintro ⟨hcard, hext⟩
    have hdf : DilationFeasible (stateDigraph A) K S :=
      (dilationFeasible_iff_extensible_of_card_eq hcard).mpr hext
    have hne : S.Nonempty := Finset.card_pos.mp (hcard.symm ▸ hK)
    exact ⟨hcard, isAccessible_of_isStronglyConnected hsc hne,
      ((dilationFeasible_def (stateDigraph A) K S).mp hdf).2⟩

/-- Under strong connectivity of `stateDigraph A` and `0 < K`, Problem `P1` reduces to minimizing
`f(S)` subject to `|S| = K` and $S \in \tilde{\mathcal{C}}_K$ (`arXiv:2104.01850`, Section II-C). -/
theorem isOptimalP1_iff_extensible_of_isStronglyConnected [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (f : Finset V → ℝ) {K : ℕ} (hK : 0 < K)
    (hsc : @Quiver.IsStronglyConnected V ⟨(stateDigraph A).AdjHom⟩)
    (S : Finset V) :
    IsOptimalP1 A f K S ↔
      (S.card = K ∧ ExtensibleDilationFeasible (stateDigraph A) K S) ∧
      ∀ S', S'.card = K ∧ ExtensibleDilationFeasible (stateDigraph A) K S' → f S ≤ f S' := by
  rw [isOptimalP1_def]
  simp only [isFeasibleP1_iff_extensible_of_isStronglyConnected A hK hsc]

end StronglyConnectedP1

/-! ### Deterministic selection, Forward Greedy (`FG`), and Fact 1 -/

section ForwardGreedy
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Deterministic minimizer of an objective `g : V → ℝ` over a finset `A : Finset V`, breaking
ties via the `LinearOrder` on `V`. -/
noncomputable def argMinFinset (g : V → ℝ) (A : Finset V) : Option V :=
  if h : A.Nonempty then
    let m : ℝ := A.inf' h g
    let mins : Finset V := @Finset.filter V (fun v ↦ g v = m) (Classical.decPred _) A
    have hmins : mins.Nonempty := by
      obtain ⟨v, hvA, hgv⟩ := Finset.exists_mem_eq_inf' h g
      exact ⟨v, Finset.mem_filter.mpr ⟨hvA, hgv.symm⟩⟩
    some (mins.min' hmins)
  else none

omit [Fintype V] in
/-- Definitional unfolding of `argMinFinset`. -/
lemma argMinFinset_def (g : V → ℝ) (A : Finset V) :
    argMinFinset g A =
      if h : A.Nonempty then
        let m : ℝ := A.inf' h g
        let mins : Finset V := @Finset.filter V (fun v ↦ g v = m) (Classical.decPred _) A
        have hmins : mins.Nonempty := by
          obtain ⟨v, hvA, hgv⟩ := Finset.exists_mem_eq_inf' h g
          exact ⟨v, Finset.mem_filter.mpr ⟨hvA, hgv.symm⟩⟩
        some (mins.min' hmins)
      else none := by
  unfold argMinFinset; rfl

omit [Fintype V] in
/-- If `A` is nonempty, `argMinFinset g A = some v*` for some `v* ∈ A` attaining the minimum
value of `g` on `A`. -/
theorem argMinFinset_spec {g : V → ℝ} {A : Finset V} (h : A.Nonempty) :
    ∃ vstar ∈ A, argMinFinset g A = some vstar ∧ ∀ v ∈ A, g vstar ≤ g v := by
  let m : ℝ := A.inf' h g
  let mins : Finset V := @Finset.filter V (fun v ↦ g v = m) (Classical.decPred _) A
  have hmins : mins.Nonempty := by
    obtain ⟨v, hvA, hgv⟩ := Finset.exists_mem_eq_inf' h g
    exact ⟨v, Finset.mem_filter.mpr ⟨hvA, hgv.symm⟩⟩
  let vstar := mins.min' hmins
  have hvstar_mem : vstar ∈ mins := Finset.min'_mem mins hmins
  obtain ⟨hvstar_A, hvstar_g⟩ := Finset.mem_filter.mp hvstar_mem
  refine ⟨vstar, hvstar_A, ?_, fun v hvA ↦ ?_⟩
  · rw [argMinFinset_def]
    split_ifs
    rfl
  · rw [hvstar_g]
    exact Finset.inf'_le g hvA

omit [Fintype V] in
/-- When `A = ∅`, `argMinFinset g A = none`. -/
@[simp]
theorem argMinFinset_empty (g : V → ℝ) : argMinFinset g ∅ = none := by
  simp [argMinFinset_def]

omit [Fintype V] in
/-- On a singleton `{x}`, `argMinFinset g {x} = some x`. -/
@[simp]
theorem argMinFinset_singleton (g : V → ℝ) (x : V) :
    argMinFinset g {x} = some x := by
  obtain ⟨vstar, hvstar, harg, -⟩ := argMinFinset_spec (g := g) (Finset.singleton_nonempty x)
  rw [Finset.mem_singleton.mp hvstar] at harg
  exact harg

/-- Deterministic maximizer of an objective `g : V → ℝ` over a finset `A : Finset V`, breaking
ties via the `LinearOrder` on `V`. -/
noncomputable def argMaxFinset (g : V → ℝ) (A : Finset V) : Option V :=
  argMinFinset (fun v ↦ -g v) A

omit [Fintype V] in
/-- Definitional unfolding of `argMaxFinset`. -/
lemma argMaxFinset_def (g : V → ℝ) (A : Finset V) :
    argMaxFinset g A = argMinFinset (fun v ↦ -g v) A := by
  unfold argMaxFinset; rfl

omit [Fintype V] in
/-- Maximizing marginal gain `f S - f (insert i S)` over `A` coincides with minimizing
`f (insert i S)` over `A`. -/
theorem argMaxFinset_marginal_eq_argMinFinset (f : Finset V → ℝ) (S A : Finset V) :
    argMaxFinset (fun i ↦ f S - f (insert i S)) A = argMinFinset (fun i ↦ f (insert i S)) A := by
  classical
  rw [argMaxFinset_def, argMinFinset_def, argMinFinset_def]
  split_ifs with h
  · let g₁ : V → ℝ := fun v ↦ -(f S - f (insert v S))
    let g₂ : V → ℝ := fun v ↦ f (insert v S)
    have hg_sub : ∀ v, g₁ v = g₂ v - f S := fun v ↦ by simp [g₁, g₂]
    let m₁ := A.inf' h g₁
    let m₂ := A.inf' h g₂
    have hm_eq : m₁ = m₂ - f S := by
      obtain ⟨v₁, hv₁A, hv₁⟩ := Finset.exists_mem_eq_inf' h g₁
      obtain ⟨v₂, hv₂A, hv₂⟩ := Finset.exists_mem_eq_inf' h g₂
      change m₁ = g₁ v₁ at hv₁
      change m₂ = g₂ v₂ at hv₂
      have hle1 : m₁ ≤ g₁ v₂ := Finset.inf'_le g₁ hv₂A
      have hle2 : m₂ ≤ g₂ v₁ := Finset.inf'_le g₂ hv₁A
      have hsub1 := hg_sub v₁
      have hsub2 := hg_sub v₂
      linarith
    have hmins_eq :
        @Finset.filter V (fun v ↦ g₁ v = m₁) (Classical.decPred _) A =
          @Finset.filter V (fun v ↦ g₂ v = m₂) (Classical.decPred _) A := by
      ext v
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      rw [hg_sub v, hm_eq]
      exact sub_left_inj
    dsimp only
    refine congrArg some ?_
    have hmins₁ : (@Finset.filter V (fun v ↦ g₁ v = m₁) (Classical.decPred _) A).Nonempty := by
      obtain ⟨v, hvA, hgv⟩ := Finset.exists_mem_eq_inf' h g₁
      exact ⟨v, Finset.mem_filter.mpr ⟨hvA, hgv.symm⟩⟩
    have hmins₂ : (@Finset.filter V (fun v ↦ g₂ v = m₂) (Classical.decPred _) A).Nonempty := by
      obtain ⟨v, hvA, hgv⟩ := Finset.exists_mem_eq_inf' h g₂
      exact ⟨v, Finset.mem_filter.mpr ⟨hvA, hgv.symm⟩⟩
    refine le_antisymm ?_ ?_
    · have hmem :
          (@Finset.filter V (fun v ↦ g₂ v = m₂) (Classical.decPred _) A).min' hmins₂ ∈
            @Finset.filter V (fun v ↦ g₁ v = m₁) (Classical.decPred _) A := by
        rw [hmins_eq]
        exact Finset.min'_mem _ hmins₂
      exact Finset.min'_le _ _ hmem
    · have hmem :
          (@Finset.filter V (fun v ↦ g₁ v = m₁) (Classical.decPred _) A).min' hmins₁ ∈
            @Finset.filter V (fun v ↦ g₂ v = m₂) (Classical.decPred _) A := by
        rw [← hmins_eq]
        exact Finset.min'_mem _ hmins₁
      exact Finset.min'_le _ _ hmem
  · rfl

omit [Fintype V] in
private theorem argMinFinset_eq_of_subset {g : V → ℝ} {A B : Finset V} {vstar : V}
    (hsub : B ⊆ A) (harg : argMinFinset g A = some vstar) (hvB : vstar ∈ B) :
    argMinFinset g B = some vstar := by
  have hB : B.Nonempty := ⟨vstar, hvB⟩
  have hA : A.Nonempty := ⟨vstar, hsub hvB⟩
  obtain ⟨w, -, hw_eq, hw_min⟩ := argMinFinset_spec (g := g) hA
  rw [harg, Option.some.injEq] at hw_eq
  subst hw_eq
  let mA := A.inf' hA g
  let mB := B.inf' hB g
  have hm_eq : mB = mA := by
    obtain ⟨u, huB, hu⟩ := Finset.exists_mem_eq_inf' hB g
    obtain ⟨w₀, hw₀A, hw₀⟩ := Finset.exists_mem_eq_inf' hA g
    change mB = g u at hu
    change mA = g w₀ at hw₀
    have hle1 : mA ≤ g u := Finset.inf'_le g (hsub huB)
    have hle2 : mB ≤ g vstar := Finset.inf'_le g hvB
    have hle3 : g vstar ≤ g u := hw_min u (hsub huB)
    have hle4 : g vstar ≤ g w₀ := hw_min w₀ hw₀A
    linarith
  let minsA := @Finset.filter V (fun v ↦ g v = mA) (Classical.decPred _) A
  let minsB := @Finset.filter V (fun v ↦ g v = mB) (Classical.decPred _) B
  have hmins_sub : minsB ⊆ minsA := by
    intro v hv
    obtain ⟨hvB', hgv⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hsub hvB', hgv.trans hm_eq⟩
  have hv_minsA : vstar ∈ minsA := by
    refine Finset.mem_filter.mpr ⟨hsub hvB, le_antisymm ?_ (Finset.inf'_le g (hsub hvB))⟩
    obtain ⟨u, huA, hu⟩ := Finset.exists_mem_eq_inf' hA g
    change mA = g u at hu
    rw [hu]
    exact hw_min u huA
  have hv_minsB : vstar ∈ minsB := by
    obtain ⟨hvA', hgv⟩ := Finset.mem_filter.mp hv_minsA
    exact Finset.mem_filter.mpr ⟨hvB, hgv.trans hm_eq.symm⟩
  have hminsA_ne : minsA.Nonempty := ⟨vstar, hv_minsA⟩
  have hminsB_ne : minsB.Nonempty := ⟨vstar, hv_minsB⟩
  have hminA_eq : minsA.min' hminsA_ne = vstar := by
    have harg' : some (minsA.min' hminsA_ne) = some vstar := by
      simpa [argMinFinset_def, hA, mA, minsA] using harg
    exact Option.some.inj harg'
  have hminB_eq : minsB.min' hminsB_ne = vstar :=
    le_antisymm (Finset.min'_le minsB vstar hv_minsB)
      (hminA_eq ▸ Finset.min'_le minsA _ (hmins_sub (Finset.min'_mem minsB hminsB_ne)))
  rw [argMinFinset_def]
  split_ifs
  exact congrArg some hminB_eq

/-- Candidate extension set $\{v \in V \setminus S \mid S \cup \{v\} \in \tilde{\mathcal{C}}_K\}$
at current actuator set `S`. -/
noncomputable def fgCandidates (D : Digraph V) (K : ℕ) (S : Finset V) : Finset V :=
  @Finset.filter V (fun v ↦ v ∉ S ∧ ExtensibleDilationFeasible D K (insert v S))
    (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `fgCandidates`. -/
lemma fgCandidates_def (D : Digraph V) (K : ℕ) (S : Finset V) :
    fgCandidates D K S =
      @Finset.filter V (fun v ↦ v ∉ S ∧ ExtensibleDilationFeasible D K (insert v S))
        (Classical.decPred _) Finset.univ := by
  unfold fgCandidates; rfl

/-- Membership characterization for `fgCandidates D K S`. -/
@[simp, grind =]
theorem mem_fgCandidates {D : Digraph V} {K : ℕ} {S : Finset V} {v : V} :
    v ∈ fgCandidates D K S ↔ v ∉ S ∧ ExtensibleDilationFeasible D K (insert v S) := by
  rw [fgCandidates_def]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Single greedy augmentation step of Algorithm 1 (`FG`): if `S.card < K`, selects `v*` in
`fgCandidates D K S` maximizing marginal gain `f S - f (insert v S)` (equivalently minimizing
`f (insert v S)`) and inserts `v*` into `S`. -/
noncomputable def fgStep (D : Digraph V) (f : Finset V → ℝ) (K : ℕ) (S : Finset V) : Finset V :=
  if S.card < K then
    match argMinFinset (fun v ↦ f (insert v S)) (fgCandidates D K S) with
    | some vstar => insert vstar S
    | none => S
  else S

/-- Definitional unfolding of `fgStep`. -/
lemma fgStep_def (D : Digraph V) (f : Finset V → ℝ) (K : ℕ) (S : Finset V) :
    fgStep D f K S =
      if S.card < K then
        match argMinFinset (fun v ↦ f (insert v S)) (fgCandidates D K S) with
        | some vstar => insert vstar S
        | none => S
      else S := by
  unfold fgStep; rfl

/-- Once `S.card ≥ K`, `fgStep` is a no-op. -/
@[simp]
theorem fgStep_of_card_ge (D : Digraph V) (f : Finset V → ℝ) {K : ℕ} {S : Finset V}
    (hge : K ≤ S.card) : fgStep D f K S = S := by
  rw [fgStep_def, ite_eq_right_iff.mpr (fun hlt ↦ (not_lt.mpr hge hlt).elim)]

/-- **Algorithm 1 (`FG(S⁰, d)`)**: Forward Greedy algorithm starting from `S₀` with depth bound `d`
(using repaired initialization $U^0 = S^0$, so candidate extensions come from $V \setminus S^0$). -/
noncomputable def forwardGreedy (D : Digraph V) (f : Finset V → ℝ) (K : ℕ)
    (S₀ : Finset V) (d : ℕ) : Finset V :=
  Nat.iterate (fgStep D f K) d S₀

/-- Definitional unfolding of `forwardGreedy`. -/
lemma forwardGreedy_def (D : Digraph V) (f : Finset V → ℝ) (K : ℕ)
    (S₀ : Finset V) (d : ℕ) :
    forwardGreedy D f K S₀ d = Nat.iterate (fgStep D f K) d S₀ := by
  unfold forwardGreedy; rfl

/-- Zero iterations of `forwardGreedy` return the initial set `S₀`. -/
@[simp]
theorem forwardGreedy_zero (D : Digraph V) (f : Finset V → ℝ) (K : ℕ) (S₀ : Finset V) :
    forwardGreedy D f K S₀ 0 = S₀ := by
  rw [forwardGreedy_def, Function.iterate_zero, id_eq]

/-- Unfolding one step of `forwardGreedy` from the start. -/
theorem forwardGreedy_succ (D : Digraph V) (f : Finset V → ℝ) (K : ℕ)
    (S₀ : Finset V) (d : ℕ) :
    forwardGreedy D f K S₀ (d + 1) = forwardGreedy D f K (fgStep D f K S₀) d := by
  rw [forwardGreedy_def, Function.iterate_succ_apply, forwardGreedy_def]

/-- Unfolding one step of `forwardGreedy` at the end. -/
theorem forwardGreedy_succ' (D : Digraph V) (f : Finset V → ℝ) (K : ℕ)
    (S₀ : Finset V) (d : ℕ) :
    forwardGreedy D f K S₀ (d + 1) = fgStep D f K (forwardGreedy D f K S₀ d) := by
  rw [forwardGreedy_def, Function.iterate_succ_apply', forwardGreedy_def]

/-- Single iteration of the full `(S, U, t)` `while`-loop of Algorithm 1 (``). -/
noncomputable def fgLoopStep (D : Digraph V) (f : Finset V → ℝ) (K d : ℕ)
    (st : Finset V × Finset V × ℕ) : Finset V × Finset V × ℕ :=
  if st.2.1 ≠ Finset.univ ∧ st.1.card < K ∧ st.2.2 ≤ d then
    match argMaxFinset (fun i ↦ f st.1 - f (insert i st.1)) (Finset.univ \ st.2.1) with
    | some vstar =>
      @ite _ (ExtensibleDilationFeasible D K (insert vstar st.1)) (Classical.propDecidable _)
        (insert vstar st.1, insert vstar st.2.1, st.2.2 + 1)
        (st.1, insert vstar st.2.1, st.2.2)
    | none => st
  else st

/-- Definitional unfolding of `fgLoopStep`. -/
lemma fgLoopStep_def (D : Digraph V) (f : Finset V → ℝ) (K d : ℕ)
    (st : Finset V × Finset V × ℕ) :
    fgLoopStep D f K d st =
      if st.2.1 ≠ Finset.univ ∧ st.1.card < K ∧ st.2.2 ≤ d then
        match argMaxFinset (fun i ↦ f st.1 - f (insert i st.1)) (Finset.univ \ st.2.1) with
        | some vstar =>
          @ite _ (ExtensibleDilationFeasible D K (insert vstar st.1)) (Classical.propDecidable _)
            (insert vstar st.1, insert vstar st.2.1, st.2.2 + 1)
            (st.1, insert vstar st.2.1, st.2.2)
        | none => st
      else st := by
  unfold fgLoopStep; rfl

/-- Full `(S, U, t)` `while`-loop of Algorithm 1 (``) starting from `(S₀, U₀, 1)`
and executed for `|V| + 1` iterations. -/
noncomputable def forwardGreedyLoop (D : Digraph V) (f : Finset V → ℝ) (K : ℕ)
    (S₀ U₀ : Finset V) (d : ℕ) : Finset V :=
  (Nat.iterate (fgLoopStep D f K d) (Fintype.card V + 1) (S₀, U₀, 1)).1

/-- Definitional unfolding of `forwardGreedyLoop`. -/
lemma forwardGreedyLoop_def (D : Digraph V) (f : Finset V → ℝ) (K : ℕ)
    (S₀ U₀ : Finset V) (d : ℕ) :
    forwardGreedyLoop D f K S₀ U₀ d =
      (Nat.iterate (fgLoopStep D f K d) (Fintype.card V + 1) (S₀, U₀, 1)).1 := by
  unfold forwardGreedyLoop; rfl

/-- Literal pseudocode initialization $U^0 = V \setminus S^0$ of Algorithm 1 (`alg:ALG_fg`), where
`V \ U⁰ = S₀` contains no new vertices outside `S₀`. -/
noncomputable def forwardGreedyWrongInit (D : Digraph V) (f : Finset V → ℝ) (K : ℕ)
    (S₀ : Finset V) (d : ℕ) : Finset V :=
  forwardGreedyLoop D f K S₀ (Finset.univ \ S₀) d

/-- Definitional unfolding of `forwardGreedyWrongInit`. -/
lemma forwardGreedyWrongInit_def (D : Digraph V) (f : Finset V → ℝ) (K : ℕ)
    (S₀ : Finset V) (d : ℕ) :
    forwardGreedyWrongInit D f K S₀ d = forwardGreedyLoop D f K S₀ (Finset.univ \ S₀) d := by
  unfold forwardGreedyWrongInit; rfl

/-- With the literal pseudocode initialization $U^0 = V \setminus S^0$, `forwardGreedyWrongInit`
never adds any element to `S₀`. -/
theorem forwardGreedyWrongInit_eq_self (D : Digraph V) (f : Finset V → ℝ) (K : ℕ)
    (S₀ : Finset V) (d : ℕ) : forwardGreedyWrongInit D f K S₀ d = S₀ := by
  classical
  have hstep : ∀ st : Finset V × Finset V × ℕ,
      Finset.univ \ S₀ ⊆ st.2.1 ∧ st.1 = S₀ →
      Finset.univ \ S₀ ⊆ (fgLoopStep D f K d st).2.1 ∧ (fgLoopStep D f K d st).1 = S₀ := by
    rintro ⟨S, U, t⟩ ⟨hU, rfl⟩
    rw [fgLoopStep_def]
    split_ifs with hguard
    · have hrem : (Finset.univ \ U).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro huniv
        exact hguard.1 (Finset.eq_univ_of_forall fun x ↦ huniv (Finset.mem_univ x))
      obtain ⟨vstar, hvstar_mem, harg, _⟩ :=
        argMinFinset_spec (g := fun i ↦ -(f S - f (insert i S))) hrem
      have hvstar_S : vstar ∈ S := by
        have hnotU : vstar ∉ U := (Finset.mem_sdiff.mp hvstar_mem).2
        by_contra hnotS
        exact hnotU (hU (Finset.mem_sdiff.mpr ⟨Finset.mem_univ vstar, hnotS⟩))
      have hins : insert vstar S = S := Finset.insert_eq_of_mem hvstar_S
      have harg' : argMaxFinset (fun i ↦ f S - f (insert i S)) (Finset.univ \ U) = some vstar := by
        rw [argMaxFinset_def]
        exact harg
      rw [harg']
      dsimp only
      split_ifs
      · exact ⟨hU.trans (Finset.subset_insert vstar U), hins⟩
      · exact ⟨hU.trans (Finset.subset_insert vstar U), rfl⟩
    · exact ⟨hU, rfl⟩
  have hiter : ∀ n : ℕ,
      Finset.univ \ S₀ ⊆ (Nat.iterate (fgLoopStep D f K d) n (S₀, Finset.univ \ S₀, 1)).2.1 ∧
      (Nat.iterate (fgLoopStep D f K d) n (S₀, Finset.univ \ S₀, 1)).1 = S₀ := by
    intro n
    induction n with
    | zero => exact ⟨Finset.Subset.refl _, rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  rw [forwardGreedyWrongInit_def, forwardGreedyLoop_def]
  exact (hiter (Fintype.card V + 1)).2

/-- Under the repaired initialization $U^0 = S^0$, the full `(S, U, t)` `while`-loop
`forwardGreedyLoop` produces the exact same actuator set as `forwardGreedy`. -/
theorem forwardGreedyLoop_eq_forwardGreedy {D : Digraph V} (f : Finset V → ℝ) {K : ℕ}
    {S₀ : Finset V} (hS₀ : ExtensibleDilationFeasible D K S₀) (d : ℕ) :
    forwardGreedyLoop D f K S₀ S₀ d = forwardGreedy D f K S₀ d := by
  classical
  have hfg_ge : ∀ (S : Finset V) (m : ℕ), K ≤ S.card → forwardGreedy D f K S m = S := by
    intro S m hge
    induction m with
    | zero => exact forwardGreedy_zero D f K S
    | succ m ih =>
      rw [forwardGreedy_succ', ih, fgStep_of_card_ge D f hge]
  let Inv : Finset V × Finset V × ℕ → Prop := fun st ↦
    st.1 ⊆ st.2.1 ∧
    (∀ u ∈ st.2.1 \ st.1, ¬ ExtensibleDilationFeasible D K (insert u st.1)) ∧
    ExtensibleDilationFeasible D K st.1 ∧
    1 ≤ st.2.2
  have hcard_ge_of_univ : ∀ st : Finset V × Finset V × ℕ,
      Inv st → st.2.1 = Finset.univ → K ≤ st.1.card := by
    intro st hinv huniv
    by_contra hlt
    push Not at hlt
    obtain ⟨v, hv_sdiff, hv_ext⟩ := exists_insert_extensibleDilationFeasible hinv.2.2.1 hlt
    have hv_not_S : v ∉ st.1 := (Finset.mem_sdiff.mp hv_sdiff).2
    have hv_mem : v ∈ st.2.1 \ st.1 := by
      rw [huniv]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_not_S⟩
    exact hinv.2.1 v hv_mem hv_ext
  have hmain : ∀ (n : ℕ) (st : Finset V × Finset V × ℕ),
      Inv st → (Finset.univ \ st.2.1).card ≤ n →
      (Nat.iterate (fgLoopStep D f K d) n st).1 = forwardGreedy D f K st.1 (d + 1 - st.2.2) := by
    intro n
    induction n with
    | zero =>
      intro st hinv hcard0
      have hemp : Finset.univ \ st.2.1 = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0)
      have huniv : st.2.1 = Finset.univ :=
        Finset.eq_univ_of_forall fun x ↦ by
          by_contra hx
          have : x ∈ Finset.univ \ st.2.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
          rw [hemp] at this
          exact Finset.notMem_empty x this
      exact (hfg_ge st.1 (d + 1 - st.2.2) (hcard_ge_of_univ st hinv huniv)).symm
    | succ n ih =>
      intro st hinv hcard_le
      rw [Function.iterate_succ_apply]
      by_cases hguard : st.2.1 ≠ Finset.univ ∧ st.1.card < K ∧ st.2.2 ≤ d
      · obtain ⟨hU_ne, hcard_lt, ht_le⟩ := hguard
        have hrem : (Finset.univ \ st.2.1).Nonempty := by
          rw [Finset.sdiff_nonempty]
          intro huniv
          exact hU_ne (Finset.eq_univ_of_forall fun x ↦ huniv (Finset.mem_univ x))
        obtain ⟨vstar, hvstar_mem, harg_max, _⟩ :=
          argMinFinset_spec (g := fun i ↦ -(f st.1 - f (insert i st.1))) hrem
        have harg_min : argMinFinset (fun i ↦ f (insert i st.1)) (Finset.univ \ st.2.1) =
            some vstar := by
          rw [← argMaxFinset_marginal_eq_argMinFinset, argMaxFinset_def]
          exact harg_max
        have hvstar_not_U : vstar ∉ st.2.1 := (Finset.mem_sdiff.mp hvstar_mem).2
        have hrem_erase :
            Finset.univ \ insert vstar st.2.1 = (Finset.univ \ st.2.1).erase vstar := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase]
          tauto
        have hrem_pos : 1 ≤ (Finset.univ \ st.2.1).card := Finset.card_pos.mpr hrem
        have hcard_next : (Finset.univ \ insert vstar st.2.1).card ≤ n := by
          rw [hrem_erase, Finset.card_erase_of_mem hvstar_mem]
          omega
        have hstep_eq : fgLoopStep D f K d st =
            if ExtensibleDilationFeasible D K (insert vstar st.1) then
              (insert vstar st.1, insert vstar st.2.1, st.2.2 + 1)
            else
              (st.1, insert vstar st.2.1, st.2.2) := by
          have harg_max' :
              argMaxFinset (fun i ↦ f st.1 - f (insert i st.1)) (Finset.univ \ st.2.1) =
                some vstar := by
            rw [argMaxFinset_def]
            exact harg_max
          rw [fgLoopStep_def,
            ite_eq_left_iff.mpr (fun hnot ↦ (hnot ⟨hU_ne, hcard_lt, ht_le⟩).elim),
            harg_max']
        rw [hstep_eq]
        split_ifs with hext
        · have hinv' : Inv (insert vstar st.1, insert vstar st.2.1, st.2.2 + 1) := by
            dsimp only [Inv]
            refine ⟨Finset.insert_subset_insert vstar hinv.1, ?_, hext, by omega⟩
            intro u hu
            simp only [Finset.mem_sdiff, Finset.mem_insert, not_or] at hu
            rcases hu with ⟨rfl | huU, hne_v, huS⟩
            · exact (hne_v rfl).elim
            · intro hbad
              exact hinv.2.1 u (Finset.mem_sdiff.mpr ⟨huU, huS⟩)
                (extensibleDilationFeasible_subset
                  (Finset.insert_subset_insert u (Finset.subset_insert vstar st.1)) hbad)
          rw [ih _ hinv' hcard_next]
          dsimp only
          have hcand_sub : fgCandidates D K st.1 ⊆ Finset.univ \ st.2.1 := by
            intro v hv
            rw [mem_fgCandidates] at hv
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvU ↦ ?_⟩
            exact hinv.2.1 v (Finset.mem_sdiff.mpr ⟨hvU, hv.1⟩) hv.2
          have hvstar_cand : vstar ∈ fgCandidates D K st.1 :=
            mem_fgCandidates.mpr ⟨fun hvS ↦ hvstar_not_U (hinv.1 hvS), hext⟩
          have hfg_step : fgStep D f K st.1 = insert vstar st.1 := by
            have harg_cand := argMinFinset_eq_of_subset hcand_sub harg_min hvstar_cand
            rw [fgStep_def, ite_eq_left_iff.mpr (fun hnot ↦ (hnot hcard_lt).elim), harg_cand]
          have hsub_eq : d + 1 - st.2.2 = (d + 1 - (st.2.2 + 1)) + 1 := by
            have := hinv.2.2.2
            omega
          symm
          rw [hsub_eq, forwardGreedy_succ, hfg_step]
        · have hinv' : Inv (st.1, insert vstar st.2.1, st.2.2) := by
            refine ⟨hinv.1.trans (Finset.subset_insert vstar st.2.1), ?_, hinv.2.2.1, hinv.2.2.2⟩
            intro u hu
            simp only [Finset.mem_sdiff, Finset.mem_insert] at hu
            rcases hu with ⟨rfl | huU, huS⟩
            · exact hext
            · exact hinv.2.1 u (Finset.mem_sdiff.mpr ⟨huU, huS⟩)
          exact ih _ hinv' hcard_next
      · have hfix : fgLoopStep D f K d st = st := by
          rw [fgLoopStep_def, ite_eq_right_iff.mpr (fun h ↦ (hguard h).elim)]
        rw [hfix]
        have hiter_fix : ∀ m : ℕ, Nat.iterate (fgLoopStep D f K d) m st = st := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply', ihm, hfix]
        rw [hiter_fix n]
        by_cases huniv : st.2.1 = Finset.univ
        · exact (hfg_ge st.1 (d + 1 - st.2.2) (hcard_ge_of_univ st hinv huniv)).symm
        · by_cases hlt : st.1.card < K
          · have hgt : ¬ (st.2.2 ≤ d) := fun hle ↦ hguard ⟨huniv, hlt, hle⟩
            have hzero : d + 1 - st.2.2 = 0 := by omega
            rw [hzero, forwardGreedy_zero]
          · exact (hfg_ge st.1 (d + 1 - st.2.2) (not_lt.mp hlt)).symm
  have hinv0 : Inv (S₀, S₀, 1) :=
    ⟨Finset.Subset.refl S₀, by simp, hS₀, le_rfl⟩
  have hcard0 : (Finset.univ \ S₀).card ≤ Fintype.card V + 1 :=
    (Finset.card_le_univ _).trans (Nat.le_succ _)
  have hres := hmain (Fintype.card V + 1) (S₀, S₀, 1) hinv0 hcard0
  rw [forwardGreedyLoop_def]
  simpa using hres

/-- One step of `fgStep` preserves `S ⊆ fgStep D f K S`. -/
theorem subset_fgStep (D : Digraph V) (f : Finset V → ℝ) (K : ℕ) (S : Finset V) :
    S ⊆ fgStep D f K S := by
  rw [fgStep_def]
  split_ifs
  · cases argMinFinset (fun v ↦ f (insert v S)) (fgCandidates D K S) with
    | none => exact Finset.Subset.refl S
    | some vstar => exact Finset.subset_insert vstar S
  · exact Finset.Subset.refl S

/-- `S₀ ⊆ forwardGreedy D f K S₀ d` for any depth `d`. -/
theorem subset_forwardGreedy (D : Digraph V) (f : Finset V → ℝ) (K : ℕ)
    (S₀ : Finset V) (d : ℕ) : S₀ ⊆ forwardGreedy D f K S₀ d := by
  induction d with
  | zero => rw [forwardGreedy_zero]
  | succ d ih =>
    rw [forwardGreedy_succ']
    exact ih.trans (subset_fgStep D f K _)

/-- If `S ∈ \tilde{\mathcal{C}}_K` and `S.card < K`, then `fgStep D f K S` inserts a single
new element `vstar ∈ fgCandidates D K S`, increasing cardinality by `1` and preserving
`\tilde{\mathcal{C}}_K`. -/
theorem fgStep_spec {D : Digraph V} (f : Finset V → ℝ) {K : ℕ} {S : Finset V}
    (hS : ExtensibleDilationFeasible D K S) (hlt : S.card < K) :
    ∃ vstar ∈ fgCandidates D K S,
      fgStep D f K S = insert vstar S ∧
      (fgStep D f K S).card = S.card + 1 ∧
      ExtensibleDilationFeasible D K (fgStep D f K S) := by
  obtain ⟨v, hv_sdiff, hv_ext⟩ := exists_insert_extensibleDilationFeasible hS hlt
  obtain ⟨_, hv_not_S⟩ := Finset.mem_sdiff.mp hv_sdiff
  have hcand_ne : (fgCandidates D K S).Nonempty :=
    ⟨v, mem_fgCandidates.mpr ⟨hv_not_S, hv_ext⟩⟩
  obtain ⟨vstar, hvstar_cand, harg, _⟩ :=
    argMinFinset_spec (g := fun u ↦ f (insert u S)) hcand_ne
  have hvstar_props := mem_fgCandidates.mp hvstar_cand
  have hstep : fgStep D f K S = insert vstar S := by
    rw [fgStep_def, ite_eq_left_iff.mpr (fun hnot ↦ (hnot hlt).elim), harg]
  refine ⟨vstar, hvstar_cand, hstep, ?_, ?_⟩
  · rw [hstep, Finset.card_insert_of_notMem hvstar_props.1]
  · rw [hstep]
    exact hvstar_props.2

/-- Running `forwardGreedy` for `d` steps from $S^0 \in \tilde{\mathcal{C}}_K$ with
$|S^0| + d \le K$ preserves $\tilde{\mathcal{C}}_K$ and achieves cardinality $|S^0| + d$. -/
theorem forwardGreedy_extensible_and_card {D : Digraph V} (f : Finset V → ℝ) {K d : ℕ}
    {S₀ : Finset V} (hS₀ : ExtensibleDilationFeasible D K S₀) (hle : S₀.card + d ≤ K) :
    ExtensibleDilationFeasible D K (forwardGreedy D f K S₀ d) ∧
      (forwardGreedy D f K S₀ d).card = S₀.card + d := by
  induction d with
  | zero =>
    simpa [forwardGreedy_zero] using hS₀
  | succ d ih =>
    obtain ⟨hSd, hcard_d⟩ := ih (by omega)
    have hlt : (forwardGreedy D f K S₀ d).card < K := by omega
    obtain ⟨_, _, _, hcard_succ, hS_succ⟩ := fgStep_spec f hSd hlt
    rw [forwardGreedy_succ']
    exact ⟨hS_succ, by omega⟩

/-- When `S ∈ \tilde{\mathcal{C}}_K` and `K - S.card ≤ d`, `forwardGreedy D f K S d` equals
`forwardGreedy D f K S (K - S.card)`. -/
theorem forwardGreedy_eq_of_ge {D : Digraph V} (f : Finset V → ℝ) {K d : ℕ} {S : Finset V}
    (hS : ExtensibleDilationFeasible D K S) (hge : K - S.card ≤ d) :
    forwardGreedy D f K S d = forwardGreedy D f K S (K - S.card) := by
  have hSle : S.card ≤ K :=
    ((extensibleDilationFeasible_iff_maxMatchingCard_ge D K S).mp hS).2.1
  obtain ⟨-, hcardK⟩ :=
    forwardGreedy_extensible_and_card (K := K) (d := K - S.card) f hS (by omega)
  have hcard_eq : (forwardGreedy D f K S (K - S.card)).card = K := by omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc, forwardGreedy_succ', ih (by omega)]
    exact fgStep_of_card_ge D f (by omega)

/-- **Fact 1 (`\cite{guo2020actuator}`)**: If $G$ is strongly connected, $S^0 \in
\tilde{\mathcal{C}}_K$, and $d = K - |S^0|$, then $S_{\mathsf{f}} = \mathrm{FG}(S^0, d)$ belongs
to $\mathcal{C}_K$; moreover, when $K > 0$, $(A, B(S_{\mathsf{f}}))$ is structurally
controllable. -/
theorem fact1_stronglyConnected_fg {A : Matrix V V ℝ} (f : Finset V → ℝ) {K : ℕ}
    {S₀ : Finset V}
    (hsc : @Quiver.IsStronglyConnected V ⟨(stateDigraph A).AdjHom⟩)
    (hS₀ : ExtensibleDilationFeasible (stateDigraph A) K S₀) :
    let Sf := forwardGreedy (stateDigraph A) f K S₀ (K - S₀.card)
    DilationFeasible (stateDigraph A) K Sf ∧
      (0 < K → IsStructurallyControllable A (actuatorMatrix Sf)) := by
  have hS₀_le : S₀.card ≤ K :=
    ((extensibleDilationFeasible_iff_maxMatchingCard_ge _ _ _).mp hS₀).2.1
  obtain ⟨hext, hcard⟩ :=
    forwardGreedy_extensible_and_card (K := K) (d := K - S₀.card) f hS₀ (by omega)
  have hcardK : (forwardGreedy (stateDigraph A) f K S₀ (K - S₀.card)).card = K := by omega
  have hdf : DilationFeasible (stateDigraph A) K
      (forwardGreedy (stateDigraph A) f K S₀ (K - S₀.card)) :=
    (dilationFeasible_iff_extensible_of_card_eq hcardK).mpr hext
  refine ⟨hdf, fun hKpos ↦ ?_⟩
  rw [isStructurallyControllable_actuatorMatrix_iff]
  have hne : (forwardGreedy (stateDigraph A) f K S₀ (K - S₀.card)).Nonempty :=
    Finset.card_pos.mp (by omega)
  exact ⟨isAccessible_of_isStronglyConnected hsc hne,
    ((dilationFeasible_def (stateDigraph A) K _).mp hdf).2⟩

end ForwardGreedy

/-! ### Initial Set Construction (`IniS`, Algorithm 2) and Proposition 1 -/

section InitialSetConstruction
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Minimum number $k$ of actuators required for dilation-freeness ($\mathcal{C}_k \neq \emptyset$).
Well-defined because $\mathcal{C}_{|V|} = \{V\} \neq \emptyset$. -/
noncomputable def minActuatorCount (D : Digraph V) : ℕ :=
  sInf {k : ℕ | ∃ W : Finset V, DilationFeasible D k W}

omit [LinearOrder V] in
/-- Definitional unfolding of `minActuatorCount`. -/
lemma minActuatorCount_def (D : Digraph V) :
    minActuatorCount D = sInf {k : ℕ | ∃ W : Finset V, DilationFeasible D k W} := by
  unfold minActuatorCount; rfl

omit [LinearOrder V] in
/-- Any dilation-feasible set `W` of size `k` bounds `minActuatorCount D` from above by `k`. -/
theorem minActuatorCount_le {D : Digraph V} {k : ℕ} {W : Finset V}
    (h : DilationFeasible D k W) : minActuatorCount D ≤ k := by
  rw [minActuatorCount_def]
  exact Nat.sInf_le ⟨W, h⟩

omit [LinearOrder V] in
/-- `minActuatorCount D` is realized by some `W` with
`DilationFeasible D (minActuatorCount D) W`. -/
theorem exists_dilationFeasible_minActuatorCount (D : Digraph V) :
    ∃ W : Finset V, DilationFeasible D (minActuatorCount D) W := by
  have hne : {k : ℕ | ∃ W : Finset V, DilationFeasible D k W}.Nonempty :=
    ⟨Fintype.card V, Finset.univ,
      (dilationFeasible_def D (Fintype.card V) Finset.univ).mpr
        ⟨Finset.card_univ, isDilationFree_univ D⟩⟩
  rw [minActuatorCount_def]
  exact Nat.sInf_mem hne

/-- **Algorithm 2 (`IniS(G)`)**: iterates through all source SCCs $\mathcal{T}^1, \dots,
\mathcal{T}^{n_{\mathcal{T}}}$, sequentially adding to $S^{0,t-1}$ the node
$v \in \mathcal{T}^t$ with $S^{0,t-1} \cup \{v\} \in \tilde{\mathcal{C}}_K$ that minimizes
$f(S^{0,t-1} \cup \{v\})$. -/
noncomputable def initialSetConstruction (D : Digraph V) (f : Finset V → ℝ) (K : ℕ) :
    Finset V :=
  (sourceSCCs D).toList.foldl (fun S C ↦
    let cand := @Finset.filter V (fun v ↦ ExtensibleDilationFeasible D K (insert v S))
      (Classical.decPred _) C.finset
    match argMinFinset (fun v ↦ f (insert v S)) cand with
    | some vstar => insert vstar S
    | none => S) ∅

/-- Definitional unfolding of `initialSetConstruction`. -/
lemma initialSetConstruction_def (D : Digraph V) (f : Finset V → ℝ) (K : ℕ) :
    initialSetConstruction D f K =
      (sourceSCCs D).toList.foldl (fun S C ↦
        let cand := @Finset.filter V (fun v ↦ ExtensibleDilationFeasible D K (insert v S))
          (Classical.decPred _) C.finset
        match argMinFinset (fun v ↦ f (insert v S)) cand with
        | some vstar => insert vstar S
        | none => S) ∅ := by
  unfold initialSetConstruction; rfl

/-- **Proposition 1 (``)**: Let $k$ be the smallest integer such
that $\mathcal{C}_k \neq \emptyset$. If $n_{\mathcal{T}}$ satisfies $n > K \ge k + n_{\mathcal{T}}$,
then:
1. $S^0 = \mathrm{IniS}(G)$ belongs to $\tilde{\mathcal{C}}_K$ (and intersects every source SCC),
2. $S_{\mathsf{f}} = \mathrm{FG}(S^0, K - |S^0|)$ belongs to $\mathcal{C}_K$ and renders
   $(A, B(S_{\mathsf{f}}))$ structurally controllable. -/
theorem proposition1_arbitrary_graphs {A : Matrix V V ℝ} (f : Finset V → ℝ) {K : ℕ}
    (hKn : K < Fintype.card V)
    (hKge : minActuatorCount (stateDigraph A) + sourceSCCCount (stateDigraph A) ≤ K) :
    let D := stateDigraph A
    let S₀ := initialSetConstruction D f K
    let Sf := forwardGreedy D f K S₀ (K - S₀.card)
    ExtensibleDilationFeasible D K S₀ ∧
      DilationFeasible D K Sf ∧
      IsStructurallyControllable A (actuatorMatrix Sf) := by
  classical
  let D := stateDigraph A
  obtain ⟨W, hW⟩ := exists_dilationFeasible_minActuatorCount D
  rw [dilationFeasible_def] at hW
  obtain ⟨hWk, hWdf⟩ := hW
  let step : Finset V → D.SCC → Finset V := fun S C ↦
    let cand := @Finset.filter V (fun v ↦ ExtensibleDilationFeasible D K (insert v S))
      (Classical.decPred _) C.finset
    match argMinFinset (fun v ↦ f (insert v S)) cand with
    | some vstar => insert vstar S
    | none => S
  have hfold_inv : ∀ (L : List D.SCC), L.Nodup → L.length ≤ sourceSCCCount D →
      ExtensibleDilationFeasible D K (L.foldl step ∅) ∧
      (L.foldl step ∅).card ≤ L.length ∧
      ∀ C ∈ L, ((L.foldl step ∅) ∩ C.finset).Nonempty := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _ _
      refine ⟨?_, by simp, fun _ h ↦ by simp at h⟩
      have hW_le : W.card ≤ K := by
        dsimp only [D] at hWk
        omega
      obtain ⟨U, hWU, hUcard⟩ := Finset.exists_superset_card_eq hW_le hKn.le
      exact (extensibleDilationFeasible_def D K ∅).mpr
        ⟨U, (dilationFeasible_def D K U).mpr ⟨hUcard, hWdf.mono hWU⟩, Finset.empty_subset U⟩
    | append_singleton L C ih =>
      intro hnodup hlen
      rw [List.nodup_append] at hnodup
      rw [List.length_append, List.length_singleton] at hlen
      obtain ⟨hL_ext, hL_card, hL_hit⟩ := ih hnodup.1 (by omega)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      let S_prev := L.foldl step ∅
      have hall_cand : ∀ v ∈ C.finset, ExtensibleDilationFeasible D K (insert v S_prev) := by
        intro v _
        let unionSet := insert v S_prev ∪ W
        have hunion_card : unionSet.card ≤ K := by
          have h1 : unionSet.card ≤ (insert v S_prev).card + W.card := Finset.card_union_le _ _
          have h2 : (insert v S_prev).card ≤ S_prev.card + 1 := Finset.card_insert_le v S_prev
          dsimp only [S_prev, D] at h1 h2 hWk hlen
          omega
        obtain ⟨U, hsubU, hUcard⟩ := Finset.exists_superset_card_eq hunion_card hKn.le
        exact (extensibleDilationFeasible_def D K _).mpr
          ⟨U, (dilationFeasible_def D K U).mpr
            ⟨hUcard, hWdf.mono (Finset.subset_union_right.trans hsubU)⟩,
           Finset.subset_union_left.trans hsubU⟩
      obtain ⟨v₀, hv₀⟩ := C.finset_nonempty
      let cand := @Finset.filter V (fun v ↦ ExtensibleDilationFeasible D K (insert v S_prev))
        (Classical.decPred _) C.finset
      have hcand_ne : cand.Nonempty :=
        ⟨v₀, Finset.mem_filter.mpr ⟨hv₀, hall_cand v₀ hv₀⟩⟩
      obtain ⟨vstar, hvstar_cand, harg, _⟩ :=
        argMinFinset_spec (g := fun v ↦ f (insert v S_prev)) hcand_ne
      obtain ⟨hvstar_C, hvstar_ext⟩ := Finset.mem_filter.mp hvstar_cand
      have hstep_eq : step S_prev C = insert vstar S_prev := by
        simp [step, cand, harg]
      rw [hstep_eq]
      refine ⟨hvstar_ext, ?_, ?_⟩
      · have h2 := Finset.card_insert_le vstar S_prev
        rw [List.length_append, List.length_singleton]
        dsimp only [S_prev] at h2 ⊢
        omega
      · intro C' hC'
        rcases List.mem_append.mp hC' with hC'L | hC'C
        · obtain ⟨w, hw⟩ := hL_hit C' hC'L
          obtain ⟨hwS, hwC'⟩ := Finset.mem_inter.mp hw
          exact ⟨w, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hwS, hwC'⟩⟩
        · rw [List.mem_singleton] at hC'C
          subst hC'C
          exact ⟨vstar, Finset.mem_inter.mpr ⟨Finset.mem_insert_self vstar S_prev, hvstar_C⟩⟩
  obtain ⟨hS₀_ext, -, hS₀_hit⟩ :=
    hfold_inv (sourceSCCs D).toList (Finset.nodup_toList _)
      (by rw [sourceSCCCount_def, Finset.length_toList])
  have hS₀_acc : IsAccessible D (initialSetConstruction D f K) := by
    rw [isAccessible_iff_forall_sourceSCC]
    intro C hsrc
    exact hS₀_hit C (Finset.mem_toList.mpr (mem_sourceSCCs.mpr hsrc))
  have hS₀_le : (initialSetConstruction D f K).card ≤ K :=
    ((extensibleDilationFeasible_iff_maxMatchingCard_ge D K _).mp hS₀_ext).2.1
  have hini_eq : initialSetConstruction D f K = List.foldl step ∅ (sourceSCCs D).toList := by
    rw [initialSetConstruction_def]
    rfl
  rw [hini_eq] at hS₀_le
  let Sf := forwardGreedy D f K (initialSetConstruction D f K)
    (K - (initialSetConstruction D f K).card)
  obtain ⟨hSf_ext, hSf_card⟩ := forwardGreedy_extensible_and_card (K := K)
    (d := K - (initialSetConstruction D f K).card) f hS₀_ext (by rw [hini_eq]; omega)
  have hSf_cardK : Sf.card = K := by
    dsimp only [Sf] at hSf_card ⊢
    rw [hini_eq] at hSf_card ⊢
    omega
  have hSf_df : DilationFeasible D K Sf :=
    (dilationFeasible_iff_extensible_of_card_eq hSf_cardK).mpr hSf_ext
  refine ⟨hS₀_ext, hSf_df, ?_⟩
  rw [isStructurallyControllable_actuatorMatrix_iff]
  exact ⟨hS₀_acc.mono (subset_forwardGreedy D f K _ _),
    ((dilationFeasible_def D K Sf).mp hSf_df).2⟩

end InitialSetConstruction

end Papers.arxiv_2104_01850
