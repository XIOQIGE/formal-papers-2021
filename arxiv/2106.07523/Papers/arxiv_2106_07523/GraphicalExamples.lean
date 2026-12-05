module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin J. Evans, "Dependency in DAG models
   with Hidden Variables", arXiv:2106.07523v1, https://arxiv.org/abs/2106.07523. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07523.MainTheorem

/-!
# Foundational and Appendix Graphical Examples in Hidden-Variable DAG Models

Formalizes the five foundational and appendix graphical examples and figures of
`arXiv:2106.07523v1` under standard Lean axioms:

1. **Instrumental-variable hidden-variable DAG and truth table**: `ivHiddenDAG`, `ivObsADMG`,
   `ivObsEmb`, `ivHiddenDAG_latentProjection_spec`, `ivTruthTableVec`, and
   `ivModel_xor_and_realization` (``, ``, ``, and
   Appendix C.3).
2. **Four-observed-vertex XOR gadget**: `gadgetHiddenDAG`, `gadgetADMG`, `gadgetObsEmb`,
   `gadgetHiddenDAG_latentProjection_spec`, `gadgetXorVec`, and `gadgetADMG_properties`
   (`` and Appendix C.3).
3. **Latent projection over `{a, b, c, d}`**: `figLpSource`, `figLpTarget`, `figLpObsEmb`, and
   `figLpSource_latentProjection_spec` (``).
4. **Maximal arid projection example**: `figAridProjSource`, `figAridProjTarget`, and
   `figAridProj_properties` (``).
5. **Verma fixing and nested Markov constraint example**: `vermaSourceADMG`, `vermaAugmentedADMG`,
   and `figVerma_properties` (``).

## Main declarations

- `Papers.arxiv_2106_07523.ivHiddenDAG`
- `Papers.arxiv_2106_07523.ivObsADMG`
- `Papers.arxiv_2106_07523.ivHiddenDAG_latentProjection_spec`
- `Papers.arxiv_2106_07523.ivTruthTableVec`
- `Papers.arxiv_2106_07523.ivModel_xor_and_realization`
- `Papers.arxiv_2106_07523.gadgetHiddenDAG`
- `Papers.arxiv_2106_07523.gadgetADMG`
- `Papers.arxiv_2106_07523.gadgetHiddenDAG_latentProjection_spec`
- `Papers.arxiv_2106_07523.gadgetXorVec`
- `Papers.arxiv_2106_07523.gadgetADMG_properties`
- `Papers.arxiv_2106_07523.figLpSource`
- `Papers.arxiv_2106_07523.figLpTarget`
- `Papers.arxiv_2106_07523.figLpSource_latentProjection_spec`
- `Papers.arxiv_2106_07523.figAridProjSource`
- `Papers.arxiv_2106_07523.figAridProjTarget`
- `Papers.arxiv_2106_07523.figAridProj_properties`
- `Papers.arxiv_2106_07523.vermaSourceADMG`
- `Papers.arxiv_2106_07523.vermaAugmentedADMG`
- `Papers.arxiv_2106_07523.figVerma_properties`

## Source correspondence

- ``, ``, `` (lines 138–217 and 2573–2577),
  `` (lines 647–723 and 2578–2581), `` (lines 2266–2326),
  `` (lines 2330–2389), and `` (lines 2498–2566) of
  `arXiv:2106.07523v1`.

## Formalization Notes

- In `` (line 2333), the prose writes `\langle d \rangle_{\mathcal{G}} = {b, d}`
  whereas `c ↔ b ↔ d` and `c → d` place `c` inside the reachable/district-ancestral closure
  `figAridProjSource.vertexClosure 3 = {1, 2, 3}` (`{b, c, d}`); the parent set
  `\mathrm{pa}_{\mathcal{G}}(\langle d \rangle_{\mathcal{G}}) = {a, b, c}` and the maximal arid
  projection `figAridProjTarget` are unchanged.
- In ``(b) (line 2552), the TikZ diagram draws a directed arc `a → b` after fixing
  `{a, c}`, whereas fixing `a` deletes the incident bidirected edge `a ↔ b` without adding `a → b`
  (per lines 2415–2417); the Verma nested Markov constraint on `(a, d)` holds unchanged.
-/

public section

namespace Papers.arxiv_2106_07523

open Finset Function MeasureTheory ProbabilityTheory ProbabilityTheory.MixedGraph Relation Set
open scoped ENNReal ProbabilityTheory

/-! ### Internal helpers for finite DAG acyclicity, isolated vertices, and binary bijections -/

private lemma induce_dir_adj_iff {V : Type*} {G : MixedGraph V} {C : Set V} {a b : C} :
    (G.induce C).dir.Adj a b ↔ G.dir.Adj a.1 b.1 := by
  rw [dir_induce, Digraph.induce_adj]

private lemma induce_bidir_adj_iff {V : Type*} {G : MixedGraph V} {C : Set V} {a b : C} :
    (G.induce C).bidir.Adj a b ↔ G.bidir.Adj a.1 b.1 := by
  rw [bidir_induce]; rfl

private lemma eq_of_reachable_isolated {V : Type*} {B : SimpleGraph V} {u₀ v : V}
    (hiso : ∀ w, ¬ B.Adj u₀ w) (h : B.Reachable u₀ v) : u₀ = v := by
  rcases h with ⟨p⟩
  cases p with
  | nil => rfl
  | @cons _ w _ hadj _ => exact False.elim (hiso w hadj)

private lemma isAcyclic_of_rank {n : ℕ} {D : Digraph (Fin n)} (rk : Fin n → ℕ)
    (hlt : ∀ ⦃u v : Fin n⦄, D.Adj u v → rk u < rk v) : D.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  have htr : ∀ {u v : Fin n}, TransGen D.Adj u v → rk u < rk v := fun h ↦ by
    induction h with
    | single hadj => exact hlt hadj
    | tail _ hadj ih => exact ih.trans (hlt hadj)
  exact fun v hvv ↦ Nat.lt_irrefl (rk v) (htr hvv)

private lemma map_pi_fairCoinBit_equiv {n : ℕ} (ψ : (Fin n → Bool) ≃ (Fin n → Bool)) :
    (Measure.pi fun _ : Fin n ↦ fairCoinBit).map ψ = Measure.pi fun _ : Fin n ↦ fairCoinBit := by
  classical
  have hm : Measurable ψ := Measurable.of_discrete
  ext A _
  have hdecomp : ∀ ν : Measure (Fin n → Bool),
      ν A = ∑ y ∈ Finset.univ.filter (· ∈ A), ν {y} := fun ν ↦ by
    conv_lhs =>
      rw [show A = ⋃ y ∈ Finset.univ.filter (· ∈ A), ({y} : Set (Fin n → Bool)) by ext; simp]
    exact measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun y _ ↦ measurableSet_singleton y)
  rw [hdecomp ((Measure.pi fun _ : Fin n ↦ fairCoinBit).map ψ),
    hdecomp (Measure.pi fun _ : Fin n ↦ fairCoinBit)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.map_apply hm (measurableSet_singleton y),
    show ψ ⁻¹' ({y} : Set (Fin n → Bool)) = {ψ.symm y} by ext; simp [ψ.eq_symm_apply],
    ← Measure.infinitePi_eq_pi,
    Measure.infinitePi_singleton_of_fintype, Measure.infinitePi_singleton_of_fintype]
  simp [fairCoinBit_singleton]

/-! ### 1. Instrumental-variable hidden-variable DAG and XOR truth table (``) -/

/-- Four-vertex instrumental-variable DAG on `Fin 4` (`0 = a`, `1 = b`, `2 = c`, `3 = h`), with
observed chain `0 → 1 → 2` and hidden confounder `3 → 1`, `3 → 2`.

Source correspondence: `` and ``(a) (lines 138–217) of
`arXiv:2106.07523v1`. -/
def ivHiddenDAG : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 1) ∨ (u = 3 ∧ v = 2)

/-- Three-vertex instrumental-variable bow ADMG on `Fin 3` (`0 = a`, `1 = b`, `2 = c`), with
directed chain `0 → 1 → 2` and bidirected edge `1 ↔ 2`.

Source correspondence: ``(b) (lines 193–216) of `arXiv:2106.07523v1`. -/
def ivObsADMG : MixedGraph (Fin 3) where
  dir := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
  bidir :=
    { Adj := fun u v ↦ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
      symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ .inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) (by decide))
        (fun ⟨h1, h2⟩ ↦ absurd (h1.symm.trans h2) (by decide))⟩ }

/-- Embedding of the three observed vertices `Fin 3` (`a, b, c`) into `{3}ᶜ` in `Fin 4`. -/
def ivObsEmb (i : Fin 3) : ({(3 : Fin 4)}ᶜ : Set (Fin 4)) :=
  ⟨i.castSucc, by fin_cases i <;> decide⟩

private lemma ivHiddenDAG_latentDirRel_iff {x y : Fin 4} :
    ReflTransGen ((MixedGraph.ofDigraph ivHiddenDAG).latentDirRel ({3} : Set (Fin 4))) x y ↔
      x = y ∨ (x = 3 ∧ (y = 1 ∨ y = 2)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | refl => exact .inl rfl
    | @tail z w _ hzw ih =>
      rcases latentDirRel_iff.mp hzw with ⟨rfl : z = 3, hstep⟩
      rw [dir_ofDigraph] at hstep
      have h12 : w = 1 ∨ w = 2 := by
        fin_cases w <;> simp [ivHiddenDAG] at hstep ⊢
      rcases ih with rfl | ⟨_, h1 | h2⟩
      · exact .inr ⟨rfl, h12⟩
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
  · rintro (rfl | ⟨rfl, rfl | rfl⟩)
    · exact .refl
    · exact ReflTransGen.single
        (latentDirRel_iff.mpr ⟨rfl, by rw [dir_ofDigraph]; exact .inr (.inr (.inl ⟨rfl, rfl⟩))⟩)
    · exact ReflTransGen.single
        (latentDirRel_iff.mpr ⟨rfl, by rw [dir_ofDigraph]; exact .inr (.inr (.inr ⟨rfl, rfl⟩))⟩)

/-- Acyclicity of `ivHiddenDAG` and `ivObsADMG`, and exact match between the latent projection of
`ivHiddenDAG` over `{3}` and `ivObsADMG`.

Source correspondence: ``(a)–(b) (lines 171–216) of `arXiv:2106.07523v1`. -/
theorem ivHiddenDAG_latentProjection_spec :
    (MixedGraph.ofDigraph ivHiddenDAG).IsADMG ∧
      ivObsADMG.IsADMG ∧
      (∀ u v : Fin 3,
        ((MixedGraph.ofDigraph ivHiddenDAG).latentProjection ({3} : Set (Fin 4))).dir.Adj
          (ivObsEmb u) (ivObsEmb v) ↔ ivObsADMG.dir.Adj u v) ∧
      (∀ u v : Fin 3,
        ((MixedGraph.ofDigraph ivHiddenDAG).latentProjection ({3} : Set (Fin 4))).bidir.Adj
          (ivObsEmb u) (ivObsEmb v) ↔ ivObsADMG.bidir.Adj u v) := by
  have hadmg4 : (MixedGraph.ofDigraph ivHiddenDAG).IsADMG := by
    rw [isADMG_iff, dir_ofDigraph]
    refine isAcyclic_of_rank (fun i ↦ match i with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1)
      fun u v h ↦ ?_
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hadmg3 : ivObsADMG.IsADMG := by
    rw [isADMG_iff]
    refine isAcyclic_of_rank (fun i ↦ i.1) fun u v h ↦ ?_
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine ⟨hadmg4, hadmg3, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · simp only [latentProjection_dir_adj, dir_ofDigraph, ivHiddenDAG_latentDirRel_iff]
    fin_cases u <;> fin_cases v <;> simp [ivObsEmb, ivHiddenDAG, ivObsADMG]
  · simp only [latentProjection_bidir_adj, bidir_ofDigraph, SimpleGraph.bot_adj, false_and,
      exists_false, or_false, Set.mem_singleton_iff, exists_eq_left, ivHiddenDAG_latentDirRel_iff]
    fin_cases u <;> fin_cases v <;> simp [ivObsEmb, ivObsADMG]

/-- Deterministic XOR structural assignments `(X_a, X_b, X_c) = (x_a, x_a ⊕ h, (x_a ⊕ h) ⊕ h)` of
the binary instrumental-variable truth table.

Source correspondence: `` and `` (lines 145–169) of
`arXiv:2106.07523v1`. -/
def ivTruthTableVec (x_a h : Bool) : Fin 3 → Bool
  | 0 => x_a
  | 1 => xor x_a h
  | 2 => xor (xor x_a h) h

/-- Joint distribution on `Fin 3 → Bool` induced by `ivTruthTableVec` under independent fair-coin
inputs `(X_a, H)`. -/
noncomputable def ivTruthTableMeasure : Measure (Fin 3 → Bool) :=
  (Measure.pi fun _ : Fin 2 ↦ fairCoinBit).map (fun z : Fin 2 → Bool ↦ ivTruthTableVec (z 0) (z 1))

/-- Full verification of the binary instrumental-variable XOR construction and dense-connectivity
realization on `ivObsADMG`: `X_c = X_a` identically, `(X_a, X_b)` and `(X_b, X_c)` are marginally
independent under `ivTruthTableMeasure`, `0` and `2` are non-adjacent yet densely connected via
`vertexClosure 2 = {1, 2}`, `0 → 2` lies in `aridProjection`, and `RealizesEqualIndep` holds on
both `Bool` and Cantor space `ℕ → Bool`.

Source correspondence: ``, ``, ``, and Appendix C.3
(lines 138–217 and 2573–2577) of `arXiv:2106.07523v1`. -/
theorem ivModel_xor_and_realization :
    (∀ x_a h : Bool, ivTruthTableVec x_a h 2 = ivTruthTableVec x_a h 0) ∧
      ivTruthTableMeasure {x | x 0 = x 2} = 1 ∧
      IndepFun (· 0) (· 1) ivTruthTableMeasure ∧
      IndepFun (· 1) (· 2) ivTruthTableMeasure ∧
      ¬ ivObsADMG.Adj 0 2 ∧
      ivObsADMG.vertexClosure 2 = ({1, 2} : Set (Fin 3)) ∧
      (0 : Fin 3) ∈ ivObsADMG.parentSet (ivObsADMG.vertexClosure 2) ∧
      ivObsADMG.DenselyConnected 0 2 ∧
      ivObsADMG.aridProjection.dir.Adj 0 2 ∧
      RealizesEqualIndep ivObsADMG Bool fairCoinBit 0 2 ∧
      RealizesEqualIndep ivObsADMG (ℕ → Bool) fairCoinMeasure 0 2 := by
  have hdet : ∀ x_a h : Bool, ivTruthTableVec x_a h 2 = ivTruthTableVec x_a h 0 := by
    intro x_a h; cases x_a <;> cases h <;> rfl
  have hadmg := ivHiddenDAG_latentProjection_spec.2.1
  let ψ : (Fin 2 → Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun z i ↦ match i with | 0 => z 0 | 1 => xor (z 0) (z 1)
      invFun := fun z i ↦ match i with | 0 => z 0 | 1 => xor (z 0) (z 1)
      left_inv := fun z ↦ by
        ext i; fin_cases i
        · rfl
        · change xor (z 0) (xor (z 0) (z 1)) = z 1
          cases z 0 <;> cases z 1 <;> rfl
      right_inv := fun z ↦ by
        ext i; fin_cases i
        · rfl
        · change xor (z 0) (xor (z 0) (z 1)) = z 1
          cases z 0 <;> cases z 1 <;> rfl }
  let μ₂ := Measure.pi fun _ : Fin 2 ↦ fairCoinBit
  have hf : Measurable (fun z : Fin 2 → Bool ↦ ivTruthTableVec (z 0) (z 1)) :=
    Measurable.of_discrete
  have hdiag : ivTruthTableMeasure {x | x 0 = x 2} = 1 := by
    dsimp only [ivTruthTableMeasure]
    rw [Measure.map_apply hf MeasurableSet.of_discrete,
      show (fun z : Fin 2 → Bool ↦ ivTruthTableVec (z 0) (z 1)) ⁻¹' {x | x 0 = x 2} = Set.univ by
        ext z; simp [(hdet (z 0) (z 1)).symm]]
    exact measure_univ
  have hind_ψ : iIndepFun (fun (i : Fin 2) (z : Fin 2 → Bool) ↦ ψ z i) μ₂ := by
    have hid : iIndepFun (fun (i : Fin 2) (w : Fin 2 → Bool) ↦ w i) (μ₂.map ψ) := by
      rw [map_pi_fairCoinBit_equiv ψ]
      exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    exact (iIndepFun_map_iff (Measurable.of_discrete : Measurable ψ)
      fun _ ↦ Measurable.of_discrete).mp hid
  have h01 : IndepFun (· 0) (· 1) ivTruthTableMeasure := by
    dsimp only [ivTruthTableMeasure]
    rw [indepFun_map_iff hf Measurable.of_discrete Measurable.of_discrete]
    exact hind_ψ.indepFun (by decide : (0 : Fin 2) ≠ 1)
  have h12 : IndepFun (· 1) (· 2) ivTruthTableMeasure := by
    dsimp only [ivTruthTableMeasure]
    rw [indepFun_map_iff hf Measurable.of_discrete Measurable.of_discrete]
    refine (hind_ψ.indepFun (by decide : (1 : Fin 2) ≠ 0)).congr
      (Filter.EventuallyEq.of_eq rfl) (Filter.EventuallyEq.of_eq ?_)
    funext z; exact (hdet (z 0) (z 1)).symm
  have hnadj : ¬ ivObsADMG.Adj 0 2 := by
    simp [MixedGraph.adj_iff, ivObsADMG]
  have hvc2 : ivObsADMG.vertexClosure 2 = ({1, 2} : Set (Fin 3)) := by
    let C : Set (Fin 3) := {1, 2}
    have h12_bi : (ivObsADMG.induce C).bidir.Adj ⟨1, .inl rfl⟩ ⟨2, .inr rfl⟩ :=
      induce_bidir_adj_iff.mpr (.inl ⟨rfl, rfl⟩)
    have h12_dir : (ivObsADMG.induce C).dir.Adj ⟨1, .inl rfl⟩ ⟨2, .inr rfl⟩ :=
      induce_dir_adj_iff.mpr (.inr ⟨rfl, rfl⟩)
    have hclosed : ivObsADMG.IsDistAncClosed {2} C :=
      isDistAncClosed_iff.mpr ⟨by simp [C],
        fun x hx ↦ ⟨2, rfl, .inr rfl, by
          rcases hx with rfl | (rfl : x = 2)
          exacts [h12_bi.reachable, .refl _]⟩,
        fun x hx ↦ ⟨2, rfl, .inr rfl, by
          rcases hx with rfl | (rfl : x = 2)
          exacts [.single h12_dir, .refl]⟩⟩
    have hsub := subset_closure_of_isDistAncClosed hclosed
    rw [← ivObsADMG.vertexClosure_def 2] at hsub
    have hn0 : (0 : Fin 3) ∉ ivObsADMG.vertexClosure 2 := fun h0 ↦ by
      have heq := eq_of_reachable_isolated (fun w hw ↦ by fin_cases w <;> simp [ivObsADMG] at hw)
        (mem_district_iff.mp (ivObsADMG.vertexClosure_subset_district 2 h0)).symm
      exact absurd heq (by decide)
    ext x; fin_cases x
    · simp [hn0]
    · exact iff_of_true (hsub (.inl rfl)) (by simp)
    · exact iff_of_true (ivObsADMG.self_mem_vertexClosure 2) (by simp)
  have hpa0 : (0 : Fin 3) ∈ ivObsADMG.parentSet (ivObsADMG.vertexClosure 2) := by
    rw [hvc2, mem_parentSet_iff]
    exact ⟨1, .inl rfl, .inl ⟨rfl, rfl⟩⟩
  have hdc : ivObsADMG.DenselyConnected 0 2 :=
    ivObsADMG.denselyConnected_iff.mpr ⟨by decide, .inl hpa0⟩
  have harid02 : ivObsADMG.aridProjection.dir.Adj 0 2 :=
    (ivObsADMG.aridProjection_dir_adj 0 2).mpr hpa0
  exact ⟨hdet, hdiag, h01, h12, hnadj, hvc2, hpa0, hdc, harid02,
    realizesEqualIndep_bool_of_denselyConnected hadmg hdc,
    realizesEqualIndep_cantor_of_denselyConnected hadmg hdc⟩

/-! ### 2. Four-observed-vertex XOR gadget (``) -/

/-- Seven-vertex hidden-variable DAG on `Fin 7` (`0 = a`, `1 = b`, `2 = c`, `3 = d`, `4 = h₁`,
`5 = h₂`, `6 = h₃`), with observed arcs `0 → 3`, `1 → 2` and latent forks `4 → 0, 1`, `5 → 0, 2`,
and `6 → 1, 3`.

Source correspondence: ``(a) (lines 672–698) of `arXiv:2106.07523v1`. -/
def gadgetHiddenDAG : Digraph (Fin 7) where
  Adj u v := (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨
    (u = 4 ∧ v = 0) ∨ (u = 4 ∧ v = 1) ∨
    (u = 5 ∧ v = 0) ∨ (u = 5 ∧ v = 2) ∨
    (u = 6 ∧ v = 1) ∨ (u = 6 ∧ v = 3)

/-- Four-vertex gadget ADMG on `Fin 4` (`0 = a`, `1 = b`, `2 = c`, `3 = d`), with directed arcs
`0 → 3`, `1 → 2` and bidirected edges `0 ↔ 1`, `0 ↔ 2`, `1 ↔ 3`.

Source correspondence: ``(b) (lines 699–722) of `arXiv:2106.07523v1`. -/
def gadgetADMG : MixedGraph (Fin 4) where
  dir := ⟨fun u v ↦ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2)⟩
  bidir :=
    { Adj := fun u v ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
        (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          <;> simp⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact absurd (h1.symm.trans h2) (by decide)⟩ }

/-- Embedding of the four observed vertices `Fin 4` (`a, b, c, d`) into `{4, 5, 6}ᶜ` in `Fin 7`. -/
def gadgetObsEmb (i : Fin 4) : ({(4 : Fin 7), 5, 6}ᶜ : Set (Fin 7)) :=
  ⟨Fin.castLE (by decide) i, by fin_cases i <;> decide⟩

private lemma gadgetHiddenDAG_latentDirRel_iff {x y : Fin 7} :
    ReflTransGen
      ((MixedGraph.ofDigraph gadgetHiddenDAG).latentDirRel ({4, 5, 6} : Set (Fin 7))) x y ↔
      x = y ∨ (x = 4 ∧ (y = 0 ∨ y = 1)) ∨ (x = 5 ∧ (y = 0 ∨ y = 2)) ∨
        (x = 6 ∧ (y = 1 ∨ y = 3)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | refl => exact .inl rfl
    | @tail z w _ hzw ih =>
      rcases latentDirRel_iff.mp hzw with ⟨hzL, hstep⟩
      rw [dir_ofDigraph] at hstep
      have hzw' : (z = 4 ∧ (w = 0 ∨ w = 1)) ∨ (z = 5 ∧ (w = 0 ∨ w = 2)) ∨
          (z = 6 ∧ (w = 1 ∨ w = 3)) := by
        fin_cases z <;> fin_cases w <;> simp [gadgetHiddenDAG] at hzL hstep ⊢
      rcases ih with rfl | ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩
      · exact .inr hzw'
      all_goals simp at hzL
  · rintro (rfl | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩)
    · exact .refl
    all_goals
      exact ReflTransGen.single
        (latentDirRel_iff.mpr ⟨by simp, by rw [dir_ofDigraph]; simp [gadgetHiddenDAG]⟩)

/-- Acyclicity of `gadgetHiddenDAG` and `gadgetADMG`, together with exact agreement between the
latent projection of `gadgetHiddenDAG` over `{4, 5, 6}` and `gadgetADMG`.

Source correspondence: ``(a)–(b) (lines 672–722) of `arXiv:2106.07523v1`. -/
theorem gadgetHiddenDAG_latentProjection_spec :
    (MixedGraph.ofDigraph gadgetHiddenDAG).IsADMG ∧
      gadgetADMG.IsADMG ∧
      (∀ u v : Fin 4,
        ((MixedGraph.ofDigraph gadgetHiddenDAG).latentProjection
          ({4, 5, 6} : Set (Fin 7))).dir.Adj (gadgetObsEmb u) (gadgetObsEmb v) ↔
          gadgetADMG.dir.Adj u v) ∧
      (∀ u v : Fin 4,
        ((MixedGraph.ofDigraph gadgetHiddenDAG).latentProjection
          ({4, 5, 6} : Set (Fin 7))).bidir.Adj (gadgetObsEmb u) (gadgetObsEmb v) ↔
          gadgetADMG.bidir.Adj u v) := by
  have hadmg7 : (MixedGraph.ofDigraph gadgetHiddenDAG).IsADMG := by
    rw [isADMG_iff, dir_ofDigraph]
    refine isAcyclic_of_rank
      (fun i ↦ match i with | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 0 | 5 => 0 | 6 => 0)
      fun u v h ↦ ?_
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hadmg4 : gadgetADMG.IsADMG := by
    rw [isADMG_iff]
    refine isAcyclic_of_rank (fun i ↦ match i with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1)
      fun u v h ↦ ?_
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine ⟨hadmg7, hadmg4, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · simp only [latentProjection_dir_adj, dir_ofDigraph, gadgetHiddenDAG_latentDirRel_iff]
    fin_cases u <;> fin_cases v <;> simp [gadgetObsEmb, gadgetHiddenDAG, gadgetADMG]
  · simp only [latentProjection_bidir_adj, bidir_ofDigraph, SimpleGraph.bot_adj, false_and,
      exists_false, or_false, gadgetHiddenDAG_latentDirRel_iff]
    fin_cases u <;> fin_cases v <;> simp [gadgetObsEmb, gadgetADMG]

/-- Observed XOR gate assignment `(X_a, X_b, X_c, X_d)` of the gadget DAG driven by latent bits
`h = (H₁, H₂, H₃) : Fin 3 → Bool`: `X_a = H₁ ⊕ H₂`, `X_b = H₁ ⊕ H₃`, `X_c = X_b ⊕ H₂`, and
`X_d = X_a ⊕ H₃`.

Source correspondence: `` XOR equations (lines 647–658) of `arXiv:2106.07523v1`.
-/
def gadgetXorVec (h : Fin 3 → Bool) : Fin 4 → Bool
  | 0 => xor (h 0) (h 1)
  | 1 => xor (h 0) (h 2)
  | 2 => xor (xor (h 0) (h 2)) (h 1)
  | 3 => xor (xor (h 0) (h 1)) (h 2)

/-- Comprehensive verification of the XOR gadget (``): `X_c = X_d = H₁ ⊕ H₂ ⊕ H₃`
identically, both `(X_a, X_b, X_c)` and `(X_a, X_b, X_d)` are mutually independent fair coins under
independent fair-coin `(H₁, H₂, H₃)`, `c` (`2`) and `d` (`3`) are non-adjacent in `gadgetADMG` yet
have bidirected-connected closure `Set.univ`, `2 ↔ 3` appears in `gadgetADMG.aridProjection`, and
`RealizesEqualIndep gadgetADMG Bool fairCoinBit 2 3` holds.

Source correspondence: `` and Appendix C.3 (lines 647–723 and 2578–2581) of
`arXiv:2106.07523v1`. -/
theorem gadgetADMG_properties :
    (∀ h : Fin 3 → Bool,
      gadgetXorVec h 2 = gadgetXorVec h 3 ∧ gadgetXorVec h 2 = xor (xor (h 0) (h 1)) (h 2)) ∧
      iIndepFun (fun (i : Fin 3) (h : Fin 3 → Bool) ↦
        (match i with | 0 => gadgetXorVec h 0 | 1 => gadgetXorVec h 1 | 2 => gadgetXorVec h 2))
        (Measure.pi fun _ : Fin 3 ↦ fairCoinBit) ∧
      iIndepFun (fun (i : Fin 3) (h : Fin 3 → Bool) ↦
        (match i with | 0 => gadgetXorVec h 0 | 1 => gadgetXorVec h 1 | 2 => gadgetXorVec h 3))
        (Measure.pi fun _ : Fin 3 ↦ fairCoinBit) ∧
      ¬ gadgetADMG.Adj 2 3 ∧
      gadgetADMG.closure ({2, 3} : Set (Fin 4)) = Set.univ ∧
      gadgetADMG.IsBidirectedConnected (gadgetADMG.closure ({2, 3} : Set (Fin 4))) ∧
      gadgetADMG.DenselyConnected 2 3 ∧
      gadgetADMG.aridProjection.bidir.Adj 2 3 ∧
      RealizesEqualIndep gadgetADMG Bool fairCoinBit 2 3 := by
  have hdet : ∀ h : Fin 3 → Bool,
      gadgetXorVec h 2 = gadgetXorVec h 3 ∧ gadgetXorVec h 2 = xor (xor (h 0) (h 1)) (h 2) := by
    intro h; dsimp only [gadgetXorVec]
    generalize h 0 = b0; generalize h 1 = b1; generalize h 2 = b2
    cases b0 <;> cases b1 <;> cases b2 <;> decide
  let ψ : (Fin 3 → Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun h i ↦
        match i with | 0 => gadgetXorVec h 0 | 1 => gadgetXorVec h 1 | 2 => gadgetXorVec h 2
      invFun := fun y i ↦
        match i with
        | 0 => xor (xor (y 0) (y 1)) (y 2)
        | 1 => xor (y 1) (y 2)
        | 2 => xor (y 0) (y 2)
      left_inv := fun h ↦ by
        ext i; fin_cases i
        · change xor (xor (xor (h 0) (h 1)) (xor (h 0) (h 2))) (xor (xor (h 0) (h 2)) (h 1)) = h 0
          generalize h 0 = b0; generalize h 1 = b1; generalize h 2 = b2
          cases b0 <;> cases b1 <;> cases b2 <;> rfl
        · change xor (xor (h 0) (h 2)) (xor (xor (h 0) (h 2)) (h 1)) = h 1
          generalize h 0 = b0; generalize h 1 = b1; generalize h 2 = b2
          cases b0 <;> cases b1 <;> cases b2 <;> rfl
        · change xor (xor (h 0) (h 1)) (xor (xor (h 0) (h 2)) (h 1)) = h 2
          generalize h 0 = b0; generalize h 1 = b1; generalize h 2 = b2
          cases b0 <;> cases b1 <;> cases b2 <;> rfl
      right_inv := fun y ↦ by
        ext i; fin_cases i
        · change xor (xor (xor (y 0) (y 1)) (y 2)) (xor (y 1) (y 2)) = y 0
          generalize y 0 = b0; generalize y 1 = b1; generalize y 2 = b2
          cases b0 <;> cases b1 <;> cases b2 <;> rfl
        · change xor (xor (xor (y 0) (y 1)) (y 2)) (xor (y 0) (y 2)) = y 1
          generalize y 0 = b0; generalize y 1 = b1; generalize y 2 = b2
          cases b0 <;> cases b1 <;> cases b2 <;> rfl
        · change xor (xor (xor (xor (y 0) (y 1)) (y 2)) (xor (y 0) (y 2))) (xor (y 1) (y 2)) = y 2
          generalize y 0 = b0; generalize y 1 = b1; generalize y 2 = b2
          cases b0 <;> cases b1 <;> cases b2 <;> rfl }
  let μ₃ := Measure.pi fun _ : Fin 3 ↦ fairCoinBit
  have hind_abc : iIndepFun (fun (i : Fin 3) (h : Fin 3 → Bool) ↦ ψ h i) μ₃ := by
    have hid : iIndepFun (fun (i : Fin 3) (y : Fin 3 → Bool) ↦ y i) (μ₃.map ψ) := by
      rw [map_pi_fairCoinBit_equiv ψ]
      exact iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    exact (iIndepFun_map_iff (Measurable.of_discrete : Measurable ψ)
      fun _ ↦ Measurable.of_discrete).mp hid
  have hind_abd : iIndepFun (fun (i : Fin 3) (h : Fin 3 → Bool) ↦
      (match i with | 0 => gadgetXorVec h 0 | 1 => gadgetXorVec h 1 | 2 => gadgetXorVec h 3)) μ₃ :=
    hind_abc.congr fun i ↦ Filter.EventuallyEq.of_eq <| funext fun h ↦ by
      fin_cases i <;> [rfl; rfl; exact (hdet h).1]
  have hnadj : ¬ gadgetADMG.Adj 2 3 := by
    simp [MixedGraph.adj_iff, gadgetADMG]
  have hreach_univ : ∀ u v : Fin 4,
      (gadgetADMG.bidir.induce (Set.univ : Set (Fin 4))).Reachable ⟨u, trivial⟩ ⟨v, trivial⟩ := by
    have h01 : (gadgetADMG.bidir.induce (Set.univ : Set (Fin 4))).Adj ⟨0, trivial⟩ ⟨1, trivial⟩ :=
      .inl ⟨rfl, rfl⟩
    have h02 : (gadgetADMG.bidir.induce (Set.univ : Set (Fin 4))).Adj ⟨0, trivial⟩ ⟨2, trivial⟩ :=
      .inr (.inr (.inl ⟨rfl, rfl⟩))
    have h13 : (gadgetADMG.bidir.induce (Set.univ : Set (Fin 4))).Adj ⟨1, trivial⟩ ⟨3, trivial⟩ :=
      .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    have hr0 : ∀ x : Fin 4,
        (gadgetADMG.bidir.induce (Set.univ : Set (Fin 4))).Reachable ⟨0, trivial⟩ ⟨x, trivial⟩ :=
      fun x ↦ by
        fin_cases x
        exacts [.refl _, h01.reachable, h02.reachable, h01.reachable.trans h13.reachable]
    exact fun u v ↦ (hr0 u).symm.trans (hr0 v)
  have hconn_univ : gadgetADMG.IsBidirectedConnected (Set.univ : Set (Fin 4)) :=
    isBidirectedConnected_iff.mpr ⟨⟨0, trivial⟩, fun u _ v _ ↦ hreach_univ u v⟩
  have hclosed_univ : gadgetADMG.IsDistAncClosed ({2, 3} : Set (Fin 4)) Set.univ :=
    isDistAncClosed_iff.mpr ⟨Set.subset_univ _,
      fun x _ ↦ ⟨2, .inl rfl, trivial, by rw [bidir_induce]; exact hreach_univ x 2⟩,
      fun x _ ↦ by
        fin_cases x
        · exact ⟨3, .inr rfl, trivial, .single (induce_dir_adj_iff.mpr (.inl ⟨rfl, rfl⟩))⟩
        · exact ⟨2, .inl rfl, trivial, .single (induce_dir_adj_iff.mpr (.inr ⟨rfl, rfl⟩))⟩
        · exact ⟨2, .inl rfl, trivial, .refl⟩
        · exact ⟨3, .inr rfl, trivial, .refl⟩⟩
  have hcl : gadgetADMG.closure ({2, 3} : Set (Fin 4)) = Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) (subset_closure_of_isDistAncClosed hclosed_univ)
  have hconn_cl : gadgetADMG.IsBidirectedConnected (gadgetADMG.closure ({2, 3} : Set (Fin 4))) :=
    hcl.symm ▸ hconn_univ
  have hdc : gadgetADMG.DenselyConnected 2 3 :=
    gadgetADMG.denselyConnected_iff.mpr ⟨by decide, .inr (.inr hconn_cl)⟩
  have harid23 : gadgetADMG.aridProjection.bidir.Adj 2 3 := by
    refine (gadgetADMG.aridProjection_bidir_adj 2 3).mpr ⟨by decide, hconn_cl, ?_, ?_⟩
    · intro h2; rcases mem_parentSet_iff.mp h2 with ⟨w, _, hw⟩
      fin_cases w <;> simp [gadgetADMG] at hw
    · intro h3; rcases mem_parentSet_iff.mp h3 with ⟨w, _, hw⟩
      fin_cases w <;> simp [gadgetADMG] at hw
  exact ⟨hdet, hind_abc, hind_abd, hnadj, hcl, hconn_cl, hdc, harid23,
    realizesEqualIndep_bool_of_denselyConnected gadgetHiddenDAG_latentProjection_spec.2.1 hdc⟩

/-! ### 3. Latent projection example (``, Appendix B.1) -/

/-- Five-vertex ADMG on `Fin 5` (`0 = h`, `1 = a`, `2 = b`, `3 = c`, `4 = d`) with latent vertex
`0`, directed arcs `1 → 0`, `0 → 3`, `0 → 4`, `2 → 4`, and bidirected edges `3 ↔ 0`, `0 ↔ 4`,
`2 ↔ 0`.

Source correspondence: ``(a) (lines 2266–2296) of `arXiv:2106.07523v1`. -/
def figLpSource : MixedGraph (Fin 5) where
  dir := ⟨fun u v ↦ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨ (u = 2 ∧ v = 4)⟩
  bidir :=
    { Adj := fun u v ↦
        (u = 3 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨
        (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 0) ∨
        (u = 2 ∧ v = 0) ∨ (u = 0 ∧ v = 2)
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          <;> simp⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact absurd (h1.symm.trans h2) (by decide)⟩ }

/-- Four-vertex target ADMG on `Fin 4` (`0 = a`, `1 = b`, `2 = c`, `3 = d`) with directed arcs
`0 → 2`, `0 → 3`, `1 → 3` and bidirected edges `2 ↔ 3`, `1 ↔ 2`, `1 ↔ 3`.

Source correspondence: ``(b) (lines 2297–2326) of `arXiv:2106.07523v1`. -/
def figLpTarget : MixedGraph (Fin 4) where
  dir := ⟨fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3)⟩
  bidir :=
    { Adj := fun u v ↦
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          <;> simp⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact absurd (h1.symm.trans h2) (by decide)⟩ }

/-- Embedding of the four observed vertices `Fin 4` (`a, b, c, d`) into `{0}ᶜ` in `Fin 5`. -/
def figLpObsEmb (i : Fin 4) : ({(0 : Fin 5)}ᶜ : Set (Fin 5)) :=
  ⟨i.succ, Fin.succ_ne_zero i⟩

private lemma figLpSource_latentDirRel_iff {x y : Fin 5} :
    ReflTransGen (figLpSource.latentDirRel ({0} : Set (Fin 5))) x y ↔
      x = y ∨ (x = 0 ∧ (y = 3 ∨ y = 4)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | refl => exact .inl rfl
    | @tail z w _ hzw ih =>
      rcases latentDirRel_iff.mp hzw with ⟨rfl : z = 0, hstep⟩
      have h34 : w = 3 ∨ w = 4 := by
        fin_cases w <;> simp [figLpSource] at hstep ⊢
      rcases ih with rfl | ⟨_, h3 | h4⟩
      · exact .inr ⟨rfl, h34⟩
      · exact absurd h3 (by decide)
      · exact absurd h4 (by decide)
  · rintro (rfl | ⟨rfl, rfl | rfl⟩)
    · exact .refl
    · exact ReflTransGen.single (latentDirRel_iff.mpr ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩)
    · exact ReflTransGen.single (latentDirRel_iff.mpr ⟨rfl, .inr (.inr (.inl ⟨rfl, rfl⟩))⟩)

/-- Acyclicity of `figLpSource` and exact match between `figLpSource.latentProjection {0}` and
`figLpTarget`.

Source correspondence: ``(a)–(b) (lines 2266–2326) of `arXiv:2106.07523v1`. -/
theorem figLpSource_latentProjection_spec :
    figLpSource.IsADMG ∧
      (∀ u v : Fin 4,
        (figLpSource.latentProjection ({0} : Set (Fin 5))).dir.Adj
          (figLpObsEmb u) (figLpObsEmb v) ↔ figLpTarget.dir.Adj u v) ∧
      (∀ u v : Fin 4,
        (figLpSource.latentProjection ({0} : Set (Fin 5))).bidir.Adj
          (figLpObsEmb u) (figLpObsEmb v) ↔ figLpTarget.bidir.Adj u v) := by
  have hadmg : figLpSource.IsADMG := by
    rw [isADMG_iff]
    refine isAcyclic_of_rank (fun i ↦ match i with | 0 => 1 | 1 => 0 | 2 => 0 | 3 => 2 | 4 => 2)
      fun u v h ↦ ?_
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine ⟨hadmg, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · simp only [latentProjection_dir_adj, figLpSource_latentDirRel_iff]
    fin_cases u <;> fin_cases v <;> simp [figLpObsEmb, figLpSource, figLpTarget]
  · simp only [latentProjection_bidir_adj, Set.mem_singleton_iff, exists_eq_left,
      figLpSource_latentDirRel_iff]
    fin_cases u <;> fin_cases v <;> simp [figLpObsEmb, figLpSource, figLpTarget]

/-! ### 4. Maximal arid projection example (``, Appendix B.2) -/

/-- Five-vertex source ADMG on `Fin 5` (`0 = a`, `1 = b`, `2 = c`, `3 = d`, `4 = e`) with directed
arcs `0 → 1`, `1 → 3`, `1 → 4`, `2 → 3` and bidirected edges `1 ↔ 2`, `2 ↔ 4`, `1 ↔ 3`.

Source correspondence: ``(a) (lines 2330–2361) of `arXiv:2106.07523v1`. -/
def figAridProjSource : MixedGraph (Fin 5) where
  dir := ⟨fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 3)⟩
  bidir :=
    { Adj := fun u v ↦
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
        (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          <;> simp⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact absurd (h1.symm.trans h2) (by decide)⟩ }

/-- Target maximal arid graph on `Fin 5` (`0 = a`, `1 = b`, `2 = c`, `3 = d`, `4 = e`) with
directed arcs `0 → 1`, `0 → 3`, `1 → 3`, `1 → 4`, `2 → 3` and bidirected edges `1 ↔ 2`, `2 ↔ 4`,
`3 ↔ 4`.

Source correspondence: ``(b) (lines 2362–2389) of `arXiv:2106.07523v1`. -/
def figAridProjTarget : MixedGraph (Fin 5) where
  dir := ⟨fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 3)⟩
  bidir :=
    { Adj := fun u v ↦
        (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
        (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          <;> simp⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact absurd (h1.symm.trans h2) (by decide)⟩ }

private lemma figAridProj_closures :
    let G := figAridProjSource
    G.vertexClosure 0 = {0} ∧ G.vertexClosure 1 = {1} ∧ G.vertexClosure 2 = {2} ∧
      G.vertexClosure 3 = ({1, 2, 3} : Set (Fin 5)) ∧ G.vertexClosure 4 = {4} := by
  intro G
  have hiso0 : ∀ w : Fin 5, ¬ G.bidir.Adj 0 w := fun w hw ↦ by
    fin_cases w <;> simp [G, figAridProjSource] at hw
  have hfix0 : G.IsFixable 0 := by
    rw [isFixable_iff_forall]; intro u hbi _
    exact (eq_of_reachable_isolated hiso0 hbi).symm
  have hfix3 : G.IsFixable 3 := by
    refine isFixable_of_children_eq_empty ?_
    ext w; simp only [mem_children_iff, Set.mem_empty_iff_false, iff_false]
    fin_cases w <;> simp [G, figAridProjSource]
  have hvc0 : G.vertexClosure 0 = {0} := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_)
      (Set.singleton_subset_iff.mpr (G.self_mem_vertexClosure 0))
    exact Set.mem_singleton_iff.mpr
      (eq_of_reachable_isolated hiso0
        (mem_district_iff.mp (G.vertexClosure_subset_district 0 hx))).symm
  have hvc1 : G.vertexClosure 1 = {1} := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_)
      (Set.singleton_subset_iff.mpr (G.self_mem_vertexClosure 1))
    have hanc := G.vertexClosure_subset_ancestors 1 hx
    rw [mem_ancestors_iff] at hanc
    obtain ⟨t, ht, hxt⟩ := hanc
    have ht1 : t = 1 := Set.mem_singleton_iff.mp ht; subst ht1
    rcases ReflTransGen.cases_tail hxt with rfl | ⟨z, hxz, hz1⟩
    · rfl
    · have hz0 : z = 0 := by fin_cases z <;> simp [G, figAridProjSource] at hz1 ⊢
      subst hz0
      rcases ReflTransGen.cases_tail hxz with rfl | ⟨w, _, hw0⟩
      · exfalso
        have hbi : G.bidir.Reachable 0 1 :=
          (mem_district_iff.mp (G.vertexClosure_subset_district 1 hx)).symm
        exact absurd (eq_of_reachable_isolated hiso0 hbi) (by decide)
      · exfalso; fin_cases w <;> simp [G, figAridProjSource] at hw0
  have hvc2 : G.vertexClosure 2 = {2} := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_)
      (Set.singleton_subset_iff.mpr (G.self_mem_vertexClosure 2))
    have hanc := G.vertexClosure_subset_ancestors 2 hx
    rw [mem_ancestors_iff] at hanc
    obtain ⟨t, ht, hxt⟩ := hanc
    have ht2 : t = 2 := Set.mem_singleton_iff.mp ht; subst ht2
    rcases ReflTransGen.cases_tail hxt with rfl | ⟨z, _, hz2⟩
    · rfl
    · fin_cases z <;> simp [G, figAridProjSource] at hz2
  have hvc3 : G.vertexClosure 3 = ({1, 2, 3} : Set (Fin 5)) := by
    let C₃ : Set (Fin 5) := {1, 2, 3}
    have h13_bi : (G.induce C₃).bidir.Adj ⟨1, by simp [C₃]⟩ ⟨3, by simp [C₃]⟩ :=
      induce_bidir_adj_iff.mpr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
    have h21_bi : (G.induce C₃).bidir.Adj ⟨2, by simp [C₃]⟩ ⟨1, by simp [C₃]⟩ :=
      induce_bidir_adj_iff.mpr (.inr (.inl ⟨rfl, rfl⟩))
    have h13_dir : (G.induce C₃).dir.Adj ⟨1, by simp [C₃]⟩ ⟨3, by simp [C₃]⟩ :=
      induce_dir_adj_iff.mpr (.inr (.inl ⟨rfl, rfl⟩))
    have h23_dir : (G.induce C₃).dir.Adj ⟨2, by simp [C₃]⟩ ⟨3, by simp [C₃]⟩ :=
      induce_dir_adj_iff.mpr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
    have hC₃_closed : G.IsDistAncClosed {3} C₃ :=
      isDistAncClosed_iff.mpr ⟨by simp [C₃],
        fun x hx ↦ ⟨3, rfl, by simp [C₃], by
          rcases hx with rfl | rfl | (rfl : x = 3)
          exacts [h13_bi.reachable, h21_bi.reachable.trans h13_bi.reachable, .refl _]⟩,
        fun x hx ↦ ⟨3, rfl, by simp [C₃], by
          rcases hx with rfl | rfl | (rfl : x = 3)
          exacts [.single h13_dir, .single h23_dir, .refl]⟩⟩
    have hsubC₃ := subset_closure_of_isDistAncClosed hC₃_closed
    rw [← G.vertexClosure_def 3] at hsubC₃
    have hr1234 : G.IsReachableSet ({1, 2, 3, 4} : Set (Fin 5)) :=
      isReachableSet_iff.mpr ⟨[0], isFixingSeq_cons.mpr ⟨hfix0,
        isFixingSeqFrom_nil.mpr (by ext y; fin_cases y <;> simp)⟩⟩
    have hfix4_in : G.IsFixableIn ({1, 2, 3, 4} : Set (Fin 5)) 4 := by
      refine isFixableIn_of_forall_not_adj (by simp) ?_
      intro w _; fin_cases w <;> simp [G, figAridProjSource]
    have hr123 : G.IsReachableSet C₃ := by
      have h := hr1234.sdiff_singleton hfix4_in
      rwa [show ({1, 2, 3, 4} : Set (Fin 5)) \ {4} = C₃ by ext y; fin_cases y <;> simp [C₃]] at h
    exact Set.Subset.antisymm (vertexClosure_subset_of_isReachableSet hr123 (by simp [C₃])) hsubC₃
  have hfix2_in : G.IsFixableIn ({0, 1, 2, 4} : Set (Fin 5)) 2 := by
    refine isFixableIn_of_forall_not_adj (by simp) ?_
    intro w hw; fin_cases w <;> simp [G, figAridProjSource] at hw ⊢
  have hreach014 : G.IsReachableSet ({0, 1, 4} : Set (Fin 5)) := by
    have h1 : G.IsReachableSet ({0, 1, 2, 4} : Set (Fin 5)) :=
      isReachableSet_iff.mpr ⟨[3], isFixingSeq_cons.mpr ⟨hfix3,
        isFixingSeqFrom_nil.mpr (by ext y; fin_cases y <;> simp)⟩⟩
    have h2 := h1.sdiff_singleton hfix2_in
    rwa [show ({0, 1, 2, 4} : Set (Fin 5)) \ {2} = {0, 1, 4} by
      ext y; fin_cases y <;> simp] at h2
  have hfix0_in : G.IsFixableIn ({0, 1, 4} : Set (Fin 5)) 0 := by
    rw [isFixableIn_iff_forall_of_mem (by simp)]
    intro u hu hbi _
    exact (congrArg Subtype.val (eq_of_reachable_isolated
      (fun w hw ↦ hiso0 w.1 (induce_bidir_adj_iff.mp hw)) hbi)).symm
  have hreach14 : G.IsReachableSet ({1, 4} : Set (Fin 5)) := by
    have h3 := hreach014.sdiff_singleton hfix0_in
    rwa [show ({0, 1, 4} : Set (Fin 5)) \ {0} = {1, 4} by ext y; fin_cases y <;> simp] at h3
  have hfix1_in : G.IsFixableIn ({1, 4} : Set (Fin 5)) 1 := by
    rw [isFixableIn_iff_forall_of_mem (by simp)]
    intro u hu hbi _
    refine (congrArg Subtype.val (eq_of_reachable_isolated (fun w hw ↦ ?_) hbi)).symm
    have hw_in := w.2
    have hadj := induce_bidir_adj_iff.mp hw
    rcases w with ⟨wv, hwv⟩
    fin_cases wv <;> simp [G, figAridProjSource] at hw_in hadj
  have hreach4 : G.IsReachableSet ({4} : Set (Fin 5)) := by
    have h4 := hreach14.sdiff_singleton hfix1_in
    rwa [show ({1, 4} : Set (Fin 5)) \ {1} = {4} by ext y; fin_cases y <;> simp] at h4
  have hvc4 : G.vertexClosure 4 = {4} :=
    Set.Subset.antisymm (vertexClosure_subset_of_isReachableSet hreach4 rfl)
      (Set.singleton_subset_iff.mpr (G.self_mem_vertexClosure 4))
  exact ⟨hvc0, hvc1, hvc2, hvc3, hvc4⟩

/-- Complete verification of `` on `figAridProjSource`:
`vertexClosure 3 = {1, 2, 3}`, `parentSet (vertexClosure 3) = {0, 1, 2}`,
`closure {3, 4} = {1, 2, 3, 4}` (bidirected-connected), and exact graph equality
`figAridProjSource.aridProjection = figAridProjTarget`.

Source correspondence: `` (lines 2330–2389) of `arXiv:2106.07523v1`. -/
theorem figAridProj_properties :
    let G := figAridProjSource
    G.IsADMG ∧
      ¬ G.IsArid ∧
      ¬ G.IsMaximal ∧
      G.vertexClosure 3 = ({1, 2, 3} : Set (Fin 5)) ∧
      G.parentSet (G.vertexClosure 3) = ({0, 1, 2} : Set (Fin 5)) ∧
      G.closure ({3, 4} : Set (Fin 5)) = ({1, 2, 3, 4} : Set (Fin 5)) ∧
      G.IsBidirectedConnected ({1, 2, 3, 4} : Set (Fin 5)) ∧
      G.aridProjection = figAridProjTarget := by
  intro G
  have hadmg : G.IsADMG := by
    rw [isADMG_iff]
    refine isAcyclic_of_rank (fun i ↦ i.1) fun u v h ↦ ?_
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hiso0 : ∀ w : Fin 5, ¬ G.bidir.Adj 0 w := fun w hw ↦ by
    fin_cases w <;> simp [G, figAridProjSource] at hw
  obtain ⟨hvc0, hvc1, hvc2, hvc3, hvc4⟩ := figAridProj_closures
  have hnarid : ¬ G.IsArid := fun ha ↦ by
    have h := ha.vertexClosure_eq 3
    rw [hvc3] at h
    have hm : (1 : Fin 5) ∈ ({1, 2, 3} : Set (Fin 5)) := by simp
    rw [h] at hm; exact absurd hm (by decide)
  have hpa3 : G.parentSet (G.vertexClosure 3) = ({0, 1, 2} : Set (Fin 5)) := by
    rw [hvc3]; ext x; simp only [mem_parentSet_iff]
    fin_cases x <;> simp [G, figAridProjSource]
  let S₄ : Set (Fin 5) := {1, 2, 3, 4}
  have hreach4_pair : ∀ u (hu : u ∈ S₄) v (hv : v ∈ S₄),
      (G.bidir.induce S₄).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    have h12 : (G.bidir.induce S₄).Adj ⟨1, by simp [S₄]⟩ ⟨2, by simp [S₄]⟩ := .inl ⟨rfl, rfl⟩
    have h13 : (G.bidir.induce S₄).Adj ⟨1, by simp [S₄]⟩ ⟨3, by simp [S₄]⟩ :=
      .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    have h24 : (G.bidir.induce S₄).Adj ⟨2, by simp [S₄]⟩ ⟨4, by simp [S₄]⟩ :=
      .inr (.inr (.inl ⟨rfl, rfl⟩))
    have hr1 : ∀ x (hx : x ∈ S₄), (G.bidir.induce S₄).Reachable ⟨1, by simp [S₄]⟩ ⟨x, hx⟩ :=
      fun x hx ↦ by
        fin_cases x
        · simp [S₄] at hx
        · exact .refl _
        · exact h12.reachable
        · exact h13.reachable
        · exact h12.reachable.trans h24.reachable
    exact fun u hu v hv ↦ (hr1 u hu).symm.trans (hr1 v hv)
  have hconn4 : G.IsBidirectedConnected S₄ :=
    isBidirectedConnected_iff.mpr ⟨⟨1, by simp [S₄]⟩, hreach4_pair⟩
  have hclosed4 : G.IsDistAncClosed ({3, 4} : Set (Fin 5)) S₄ :=
    isDistAncClosed_iff.mpr ⟨by intro x hx; rcases hx with rfl | rfl <;> simp [S₄],
      fun x hx ↦ ⟨3, .inl rfl, by simp [S₄], by
        rw [bidir_induce]; exact hreach4_pair x hx 3 (by simp [S₄])⟩,
      fun x hx ↦ by
        fin_cases x
        · simp [S₄] at hx
        · exact ⟨3, .inl rfl, by simp [S₄],
            .single (induce_dir_adj_iff.mpr (.inr (.inl ⟨rfl, rfl⟩)))⟩
        · exact ⟨3, .inl rfl, by simp [S₄],
            .single (induce_dir_adj_iff.mpr (.inr (.inr (.inr ⟨rfl, rfl⟩))))⟩
        · exact ⟨3, .inl rfl, by simp [S₄], .refl⟩
        · exact ⟨4, .inr rfl, by simp [S₄], .refl⟩⟩
  have hsub4 := subset_closure_of_isDistAncClosed hclosed4
  have hcl34 : G.closure ({3, 4} : Set (Fin 5)) = S₄ := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) hsub4
    fin_cases x
    · exfalso
      obtain ⟨_, hd, _⟩ := isDistAncClosed_iff.mp (G.isDistAncClosed_closure {3, 4})
      obtain ⟨b, hb, hb_cl, hbi⟩ := hd hx
      have heq := congrArg Subtype.val (eq_of_reachable_isolated
        (fun w hw ↦ hiso0 w.1 (induce_bidir_adj_iff.mp hw)) hbi)
      dsimp only at heq
      rcases hb with h | h <;> exact absurd (heq.trans h) (by decide)
    all_goals simp [S₄]
  have hnmax : ¬ G.IsMaximal := fun hm ↦ by
    have hdc03 : G.DenselyConnected 0 3 :=
      G.denselyConnected_iff.mpr ⟨by decide, .inl (by rw [hpa3]; simp)⟩
    have hadj03 := isMaximal_iff.mp hm hdc03
    simp [MixedGraph.adj_iff, G, figAridProjSource] at hadj03
  have heq_arid : G.aridProjection = figAridProjTarget := by
    have hle_G : G.dir ≤ G.aridProjection.dir := G.le_dir_aridProjection
    have hnot_0d : ∀ v : Fin 5, v ≠ 0 →
        ¬ G.IsBidirectedConnected (G.closure ({0, v} : Set (Fin 5))) := by
      intro v hv hconn
      have hbi := (isBidirectedConnected_iff.mp hconn).2
        (G.subset_closure {0, v} (.inl rfl)) (G.subset_closure {0, v} (.inr rfl))
      have heq := congrArg Subtype.val
        (eq_of_reachable_isolated (fun w hw ↦ hiso0 w.1 hw) hbi)
      exact hv heq.symm
    have hn13_bi : ¬ G.aridProjection.bidir.Adj 1 3 := fun h ↦
      G.not_hasBow_aridProjection 1 3 (hasBow_iff.mpr ⟨.inl (hle_G (.inr (.inl ⟨rfl, rfl⟩))), h⟩)
    have hnot_14_bi : ¬ G.aridProjection.bidir.Adj 1 4 := fun h ↦
      G.not_hasBow_aridProjection 1 4
        (hasBow_iff.mpr ⟨.inl (hle_G (.inr (.inr (.inl ⟨rfl, rfl⟩)))), h⟩)
    have hnot_23_bi : ¬ G.aridProjection.bidir.Adj 2 3 := fun h ↦
      G.not_hasBow_aridProjection 2 3
        (hasBow_iff.mpr ⟨.inl (hle_G (.inr (.inr (.inr ⟨rfl, rfl⟩)))), h⟩)
    have h34_bi : G.aridProjection.bidir.Adj 3 4 := by
      refine (G.aridProjection_bidir_adj 3 4).mpr ⟨by decide, hcl34 ▸ hconn4, ?_, ?_⟩
      · rw [hvc4, mem_parentSet_iff]; rintro ⟨w, rfl : w = 4, h⟩; simp [G, figAridProjSource] at h
      · rw [hpa3]; simp
    ext u v
    · rw [aridProjection_dir_adj]
      fin_cases v <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [hvc0, mem_parentSet_iff]; fin_cases u <;> simp [figAridProjTarget, G, figAridProjSource]
      · rw [hvc1, mem_parentSet_iff]; fin_cases u <;> simp [figAridProjTarget, G, figAridProjSource]
      · rw [hvc2, mem_parentSet_iff]; fin_cases u <;> simp [figAridProjTarget, G, figAridProjSource]
      · rw [hpa3]; fin_cases u <;> simp [figAridProjTarget]
      · rw [hvc4, mem_parentSet_iff]; fin_cases u <;> simp [figAridProjTarget, G, figAridProjSource]
    · have h12_bi : G.aridProjection.bidir.Adj 1 2 := by
        have hadj12 : G.Adj 1 2 :=
          MixedGraph.adj_iff.mpr ⟨by decide, .inr (.inr (by simp [G, figAridProjSource]))⟩
        have hadj : G.aridProjection.Adj 1 2 :=
          G.aridProjection_adj_iff_denselyConnected.mpr hadj12.denselyConnected
        rcases MixedGraph.adj_iff.mp hadj with ⟨_, hd12 | hd21 | hbi⟩
        · rw [aridProjection_dir_adj, hvc2, mem_parentSet_iff] at hd12
          rcases hd12 with ⟨w, rfl : w = 2, h⟩; simp [G, figAridProjSource] at h
        · rw [aridProjection_dir_adj, hvc1, mem_parentSet_iff] at hd21
          rcases hd21 with ⟨w, rfl : w = 1, h⟩; simp [G, figAridProjSource] at h
        · exact hbi
      have h24_bi : G.aridProjection.bidir.Adj 2 4 := by
        have hadj24 : G.Adj 2 4 :=
          MixedGraph.adj_iff.mpr ⟨by decide, .inr (.inr (by simp [G, figAridProjSource]))⟩
        have hadj : G.aridProjection.Adj 2 4 :=
          G.aridProjection_adj_iff_denselyConnected.mpr hadj24.denselyConnected
        rcases MixedGraph.adj_iff.mp hadj with ⟨_, hd24 | hd42 | hbi⟩
        · rw [aridProjection_dir_adj, hvc4, mem_parentSet_iff] at hd24
          rcases hd24 with ⟨w, rfl : w = 4, h⟩; simp [G, figAridProjSource] at h
        · rw [aridProjection_dir_adj, hvc2, mem_parentSet_iff] at hd42
          rcases hd42 with ⟨w, rfl : w = 2, h⟩; simp [G, figAridProjSource] at h
        · exact hbi
      fin_cases u <;> fin_cases v
      · simp [figAridProjTarget]
      · simp [figAridProjTarget, aridProjection_bidir_adj, hnot_0d 1 (by decide)]
      · simp [figAridProjTarget, aridProjection_bidir_adj, hnot_0d 2 (by decide)]
      · simp [figAridProjTarget, aridProjection_bidir_adj, hnot_0d 3 (by decide)]
      · simp [figAridProjTarget, aridProjection_bidir_adj, hnot_0d 4 (by decide)]
      · rw [SimpleGraph.adj_comm]
        simp [figAridProjTarget, aridProjection_bidir_adj, hnot_0d 1 (by decide)]
      · simp [figAridProjTarget]
      · exact iff_of_true h12_bi (by simp [figAridProjTarget])
      · exact iff_of_false hn13_bi (by simp [figAridProjTarget])
      · exact iff_of_false hnot_14_bi (by simp [figAridProjTarget])
      · rw [SimpleGraph.adj_comm]
        simp [figAridProjTarget, aridProjection_bidir_adj, hnot_0d 2 (by decide)]
      · exact iff_of_true h12_bi.symm (by simp [figAridProjTarget])
      · simp [figAridProjTarget]
      · exact iff_of_false hnot_23_bi (by simp [figAridProjTarget])
      · exact iff_of_true h24_bi (by simp [figAridProjTarget])
      · rw [SimpleGraph.adj_comm]
        simp [figAridProjTarget, aridProjection_bidir_adj, hnot_0d 3 (by decide)]
      · exact iff_of_false (mt SimpleGraph.Adj.symm hn13_bi) (by simp [figAridProjTarget])
      · exact iff_of_false (mt SimpleGraph.Adj.symm hnot_23_bi) (by simp [figAridProjTarget])
      · simp [figAridProjTarget]
      · exact iff_of_true h34_bi (by simp [figAridProjTarget])
      · rw [SimpleGraph.adj_comm]
        simp [figAridProjTarget, aridProjection_bidir_adj, hnot_0d 4 (by decide)]
      · exact iff_of_false (mt SimpleGraph.Adj.symm hnot_14_bi) (by simp [figAridProjTarget])
      · exact iff_of_true h24_bi.symm (by simp [figAridProjTarget])
      · exact iff_of_true h34_bi.symm (by simp [figAridProjTarget])
      · simp [figAridProjTarget]
  exact ⟨hadmg, hnarid, hnmax, hvc3, hpa3, hcl34, hconn4, heq_arid⟩

/-! ### 5. Verma fixing and nested Markov constraint example (``, Appendix C.2) -/

/-- Four-vertex Verma ADMG on `Fin 4` (`0 = a`, `1 = b`, `2 = c`, `3 = d`), with directed chain
`1 → 2 → 3` and bidirected edges `0 ↔ 1`, `1 ↔ 3`.

Source correspondence: ``(a) (lines 2498–2546) of `arXiv:2106.07523v1`. -/
def vermaSourceADMG : MixedGraph (Fin 4) where
  dir := ⟨fun u v ↦ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3)⟩
  bidir :=
    { Adj := fun u v ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
      loopless := ⟨fun _ h ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact absurd (h1.symm.trans h2) (by decide)⟩ }

/-- Augmentation of `vermaSourceADMG` by adding the direct arc `0 → 3` (`a → d`).

Source correspondence: `` discussion (lines 2517–2521) of `arXiv:2106.07523v1`. -/
def vermaAugmentedADMG : MixedGraph (Fin 4) :=
  vermaSourceADMG ⊔ MixedGraph.ofDigraph ⟨fun u v ↦ u = 0 ∧ v = 3⟩

/-- Complete verification of ``: `{0, 2, 3}` (`{a, c, d}`) are fixable while `1`
(`b`) is not; fixing `{0, 2}` leaves strictly `2 → 3` (`c → d`) and `1 ↔ 3` (`b ↔ d`); `(0, 3)`
(`a, d`) is non-densely-connected and satisfies `HasNestedConstraint` while failing
`RealizesEqualIndep`; and adding `0 → 3` destroys `HasNestedConstraint` and enables
`RealizesEqualIndep`.

Source correspondence: `` (lines 2498–2566) of `arXiv:2106.07523v1`. -/
theorem figVerma_properties :
    let G := vermaSourceADMG
    G.IsADMG ∧
      G.IsFixable 0 ∧
      ¬ G.IsFixable 1 ∧
      G.IsFixable 2 ∧
      G.IsFixable 3 ∧
      (∀ u v : Fin 4, (G.fixSet ({0, 2} : Set (Fin 4))).dir.Adj u v ↔ u = 2 ∧ v = 3) ∧
      (∀ u v : Fin 4,
        (G.fixSet ({0, 2} : Set (Fin 4))).bidir.Adj u v ↔ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)) ∧
      ¬ G.DenselyConnected 0 3 ∧
      G.HasNestedConstraint 0 3 ∧
      ¬ RealizesEqualIndep G Bool fairCoinBit 0 3 ∧
      vermaAugmentedADMG.IsADMG ∧
      ¬ vermaAugmentedADMG.HasNestedConstraint 0 3 ∧
      RealizesEqualIndep vermaAugmentedADMG Bool fairCoinBit 0 3 := by
  intro G
  have hadmg : G.IsADMG := by
    rw [isADMG_iff]
    refine isAcyclic_of_rank (fun i ↦ i.1) fun u v h ↦ ?_
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hfix0 : G.IsFixable 0 := by
    refine isFixable_of_children_eq_empty ?_
    ext w; simp only [mem_children_iff, Set.mem_empty_iff_false, iff_false]
    fin_cases w <;> simp [G, vermaSourceADMG]
  have hnofix1 : ¬ G.IsFixable 1 := by
    rw [isFixable_iff_forall]; intro h
    have hbi : G.bidir.Reachable 1 3 := SimpleGraph.Adj.reachable (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    have hdir : ReflTransGen G.dir.Adj 1 3 :=
      (ReflTransGen.single (.inl ⟨rfl, rfl⟩)).tail (.inr ⟨rfl, rfl⟩)
    exact absurd (h 3 hbi hdir) (by decide)
  have hfix2 : G.IsFixable 2 := by
    rw [isFixable_iff_forall]; intro u hbi _
    exact (eq_of_reachable_isolated (fun w hw ↦ by fin_cases w <;> simp [G, vermaSourceADMG] at hw)
      hbi).symm
  have hfix3 : G.IsFixable 3 := by
    refine isFixable_of_children_eq_empty ?_
    ext w; simp only [mem_children_iff, Set.mem_empty_iff_false, iff_false]
    fin_cases w <;> simp [G, vermaSourceADMG]
  have hfix_dir : ∀ u v : Fin 4,
      (G.fixSet ({0, 2} : Set (Fin 4))).dir.Adj u v ↔ u = 2 ∧ v = 3 := by
    intro u v
    rw [dir_fixSet, Digraph.deleteInEdges_adj]
    fin_cases u <;> fin_cases v <;> simp [G, vermaSourceADMG]
  have hfix_bi : ∀ u v : Fin 4,
      (G.fixSet ({0, 2} : Set (Fin 4))).bidir.Adj u v ↔ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) := by
    intro u v
    rw [bidir_fixSet_adj]
    fin_cases u <;> fin_cases v <;> simp [G, vermaSourceADMG]
  have hreach013 : G.IsReachableSet ({0, 1, 3} : Set (Fin 4)) :=
    isReachableSet_iff.mpr ⟨[2], isFixingSeq_cons.mpr ⟨hfix2,
      isFixingSeqFrom_nil.mpr (by ext x; fin_cases x <;> simp)⟩⟩
  have hfix0_in013 : G.IsFixableIn ({0, 1, 3} : Set (Fin 4)) 0 := by
    refine isFixableIn_of_forall_not_adj (by simp) ?_
    intro w _; fin_cases w <;> simp [G, vermaSourceADMG]
  have hreach13 : G.IsReachableSet ({1, 3} : Set (Fin 4)) := by
    have h := hreach013.sdiff_singleton hfix0_in013
    rwa [show ({0, 1, 3} : Set (Fin 4)) \ {0} = {1, 3} by ext x; fin_cases x <;> simp] at h
  have hfix1_in13 : G.IsFixableIn ({1, 3} : Set (Fin 4)) 1 := by
    refine isFixableIn_of_forall_not_adj (by simp) ?_
    intro w hw; fin_cases w <;> simp [G, vermaSourceADMG] at hw ⊢
  have hreach3 : G.IsReachableSet ({3} : Set (Fin 4)) := by
    have h := hreach13.sdiff_singleton hfix1_in13
    rwa [show ({1, 3} : Set (Fin 4)) \ {1} = {3} by ext x; fin_cases x <;> simp] at h
  have hvc3 : G.vertexClosure 3 = {3} :=
    Set.Subset.antisymm (vertexClosure_subset_of_isReachableSet hreach3 rfl)
      (Set.singleton_subset_iff.mpr (G.self_mem_vertexClosure 3))
  have hvc0 : G.vertexClosure 0 = {0} := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_)
      (Set.singleton_subset_iff.mpr (G.self_mem_vertexClosure 0))
    have hanc := G.vertexClosure_subset_ancestors 0 hx
    rw [mem_ancestors_iff] at hanc
    obtain ⟨t, ht, hxt⟩ := hanc
    have ht0 : t = 0 := Set.mem_singleton_iff.mp ht; subst ht0
    rcases ReflTransGen.cases_tail hxt with rfl | ⟨z, _, hz0⟩
    · rfl
    · fin_cases z <;> simp [G, vermaSourceADMG] at hz0
  have hnot_conn03 : ¬ G.IsBidirectedConnected (G.closure ({0, 3} : Set (Fin 4))) := by
    intro hconn
    have hfix1_013 : G.IsFixableIn ({0, 1, 3} : Set (Fin 4)) 1 := by
      refine isFixableIn_of_forall_not_adj (by simp) ?_
      intro w hw; fin_cases w <;> simp [G, vermaSourceADMG] at hw ⊢
    have hreach03 : G.IsReachableSet ({0, 3} : Set (Fin 4)) := by
      have h := hreach013.sdiff_singleton hfix1_013
      rwa [show ({0, 1, 3} : Set (Fin 4)) \ {1} = {0, 3} by ext x; fin_cases x <;> simp] at h
    have hcl03 : G.closure ({0, 3} : Set (Fin 4)) = {0, 3} :=
      Set.Subset.antisymm (closure_subset_of_isReachableSet hreach03 (Set.Subset.refl _) hconn)
        (G.subset_closure {0, 3})
    rw [hcl03] at hconn
    have hbi := (isBidirectedConnected_iff.mp hconn).2 (.inl rfl) (.inr rfl)
    have heq := congrArg Subtype.val (eq_of_reachable_isolated (fun w hw ↦ by
      rcases w with ⟨wv, hwv⟩
      fin_cases wv <;> simp [G, vermaSourceADMG] at hwv hw) hbi)
    exact absurd heq (by decide)
  have hnd03 : ¬ G.DenselyConnected 0 3 := by
    rw [denselyConnected_iff, hvc3, hvc0]
    rintro ⟨_, hpa03 | hpa30 | hconn⟩
    · rcases mem_parentSet_iff.mp hpa03 with ⟨w, rfl : w = 3, h⟩
      simp [G, vermaSourceADMG] at h
    · rcases mem_parentSet_iff.mp hpa30 with ⟨w, rfl : w = 0, h⟩
      simp [G, vermaSourceADMG] at h
    · exact hnot_conn03 hconn
  have hnest03 : G.HasNestedConstraint 0 3 :=
    hadmg.hasNestedConstraint_of_not_denselyConnected (by decide) hnd03
  have hnreal03 : ¬ RealizesEqualIndep G Bool fairCoinBit 0 3 := fun hr ↦
    hnd03 ((realizesEqualIndep_bool_iff_denselyConnected hadmg (by decide)).mp hr)
  have hadmg_aug : vermaAugmentedADMG.IsADMG := by
    rw [isADMG_iff, vermaAugmentedADMG, dir_sup, dir_ofDigraph]
    refine isAcyclic_of_rank (fun i ↦ i.1) fun u v h ↦ ?_
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;> decide
  have hadj_aug : vermaAugmentedADMG.Adj 0 3 := by
    rw [MixedGraph.adj_iff, vermaAugmentedADMG, dir_sup, dir_ofDigraph]
    exact ⟨by decide, .inl (.inr ⟨rfl, rfl⟩)⟩
  have hnnest_aug : ¬ vermaAugmentedADMG.HasNestedConstraint 0 3 :=
    hadmg_aug.not_hasNestedConstraint_of_adj hadj_aug
  have hreal_aug : RealizesEqualIndep vermaAugmentedADMG Bool fairCoinBit 0 3 :=
    realizesEqualIndep_bool_of_denselyConnected hadmg_aug hadj_aug.denselyConnected
  exact ⟨hadmg, hfix0, hnofix1, hfix2, hfix3, hfix_dir, hfix_bi, hnd03, hnest03, hnreal03,
    hadmg_aug, hnnest_aug, hreal_aug⟩

end Papers.arxiv_2106_07523
