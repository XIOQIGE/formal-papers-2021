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

public import Papers.arxiv_2104_01850.BipartiteMatching
public import Papers.arxiv_2104_01850.Perturbation

import Papers.arxiv_2104_01850.Cactus

/-!
# Lin's Structural Controllability Theorem (Sufficiency and Equivalence)

This module proves the sufficiency and full equivalence of Lin's graphical characterization of
structural controllability (`arXiv:2104.01850`, Section II-B, citing Lin 1974, Theorem 1): for any
state matrix $A \in \mathbb{R}^{V \times V}$ and actuator set $S \subseteq V$, the system
$(A, B(S))$ is structurally controllable if and only if the state digraph $G = (V, E)$ satisfies
both accessibility from $S$ and dilation-freeness:

$$\mathrm{IsStructurallyControllable}(A, B(S)) \iff
  \mathrm{IsAccessible}(G, S) \wedge \mathrm{IsDilationFree}(G, S).$$

## Main declarations

* `isStructurallyControllable_of_isAccessible_isDilationFree`: sufficiency via stem-bud cactus
  decomposition (`cactusMatrix_isControllable`) and positive perturbation onto the full sparsity
  pattern of $(A, B(S))$.
* `isStructurallyControllable_actuatorMatrix_iff`: full equivalence theorem.
* `isFeasibleP1_iff`: graphical characterization of Problem `P1` feasibility.
* `exists_controllable_sameStructure_actuatorMatrix`: existence of a controllable realization
  `(Ahat, B(S))` with fixed actuator matrix `B(S)` and matching sparsity pattern for `A`.
* `exists_arbitrarily_small_edge_perturbation_of_isStructurallyControllable`: existence of an
  arbitrarily small edge-weight perturbation `Ahat` within `δ > 0` preserving the sparsity pattern
  of `A` and fixed actuator matrix `B(S)`.

## Source correspondence

* `root.tex`, Section II-B
  (``): characterization of structural controllability of
  $(A, B(S))$ by accessibility and dilation-freeness.

## Formalization Notes

None.
-/

public section

open Finset Function Matrix Relation

namespace Papers.arxiv_2104_01850

section Sufficiency
variable {V : Type*}

private theorem exists_controllable_samePattern_of_isAccessible_isDilationFree
    [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} {S : Finset V}
    (hacc : IsAccessible (stateDigraph A) S) (hdf : IsDilationFree (stateDigraph A) S) :
    ∃ Ahat : Matrix V V ℝ,
      (∀ i j, A i j = 0 ↔ Ahat i j = 0) ∧
      Matrix.IsControllable Ahat (actuatorMatrix S) := by
  classical
  let D := stateDigraph A
  obtain ⟨f, hinj, hadj⟩ := exists_matching_fn_of_isDilationFree hdf
  let pred : V → Option V := fun u ↦
    if u ∈ S then none else match f u with | .inl w => some w | .inr _ => none
  have hpred_none : ∀ u : V, pred u = none ↔ u ∈ S := by
    intro u
    dsimp only [pred]
    split_ifs with huS
    · exact ⟨fun _ ↦ huS, fun _ ↦ rfl⟩
    · constructor
      · intro h
        have hadju := hadj u
        generalize hfu : f u = z at h hadju
        rcases z with w | k
        · cases h
        · rw [← leftAct_def] at hadju
          obtain ⟨hkS, rfl⟩ := (auxBipartiteGraph_adj_leftAct_rightState D S k u).mp hadju
          exact (huS hkS).elim
      · intro huS'; exact (huS huS').elim
  have hpred_some : ∀ {u w : V}, pred u = some w → u ∉ S ∧ D.Adj w u := by
    intro u w hp
    dsimp only [pred] at hp
    split_ifs at hp with huS
    have hadju := hadj u
    generalize hfu : f u = z at hp hadju
    rcases z with w' | k
    · cases hp
      rw [← leftState_def] at hadju
      exact ⟨huS, (auxBipartiteGraph_adj_leftState_rightState D S w u).mp hadju⟩
    · cases hp
  have hpred_inj : ∀ {u₁ u₂ w : V}, pred u₁ = some w → pred u₂ = some w → u₁ = u₂ := by
    intro u₁ u₂ w hp₁ hp₂
    dsimp only [pred] at hp₁ hp₂
    split_ifs at hp₁ with hu₁; split_ifs at hp₂ with hu₂
    have hfu₁ := f u₁
    have hfu₂ := f u₂
    rcases h1 : f u₁ with w₁ | k₁ <;> rw [h1] at hp₁
    · rcases h2 : f u₂ with w₂ | k₂ <;> rw [h2] at hp₂
      · cases hp₁; cases hp₂
        exact hinj (h1.trans h2.symm)
      · cases hp₂
    · cases hp₁
  let Bud := {u : V // ¬ InStem pred u}
  have hbud_pred : ∀ u : Bud, ∃ w : Bud, pred u.1 = some w.1 := by
    intro u
    have hne : pred u.1 ≠ none := InStem.pred_ne_none_of_not u.2
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne
    exact ⟨⟨w, InStem.not_of_pred_eq_some u.2 hw⟩, hw⟩
  choose σFun hσFun using hbud_pred
  have hσ_inj : Injective σFun := fun u₁ u₂ h ↦
    Subtype.ext (hpred_inj (hσFun u₁) ((congrArg Subtype.val h) ▸ hσFun u₂))
  let σ : Equiv.Perm Bud :=
    Equiv.ofBijective σFun ((Fintype.bijective_iff_injective_and_card σFun).mpr ⟨hσ_inj, rfl⟩)
  have hσ_spec : ∀ u : Bud, pred u.1 = some (σ u).1 := fun u ↦ hσFun u
  have hbudCycle_not_stem : ∀ {b : Bud} {u : V}, u ∈ cactusBudCycle σ b → ¬ InStem pred u := by
    intro b u hu
    rw [cactusBudCycle_def] at hu
    rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
    exact ((σ ^ k) b).2
  have hbudCycle_disj : ∀ {b₁ b₂ : Bud},
      Disjoint (cactusBudCycle σ b₁) (cactusBudCycle σ b₂) ∨
        cactusBudCycle σ b₁ = cactusBudCycle σ b₂ := by
    intro b₁ b₂
    by_cases hdisj : Disjoint (cactusBudCycle σ b₁) (cactusBudCycle σ b₂)
    · exact Or.inl hdisj
    · right
      rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨u, hu₁, hu₂⟩ := hdisj
      rw [cactusBudCycle_def] at hu₁ hu₂
      rcases Finset.mem_image.mp hu₁ with ⟨k₁, _, hk₁⟩
      rcases Finset.mem_image.mp hu₂ with ⟨k₂, _, hk₂⟩
      have heq_b : (σ ^ k₁) b₁ = (σ ^ k₂) b₂ := Subtype.ext (hk₁.trans hk₂.symm)
      let p₁ := cactusBudPeriod σ b₁
      let p₂ := cactusBudPeriod σ b₂
      have hp₁ : 0 < p₁ := cactusBudPeriod_pos σ b₁
      have hp₂ : 0 < p₂ := cactusBudPeriod_pos σ b₂
      have hb₁ : b₁ = (σ ^ (k₁ * (p₁ - 1) + k₂)) b₂ := by
        rcases Nat.exists_eq_succ_of_ne_zero hp₁.ne' with ⟨m, hm⟩
        have hmul : k₁ * (p₁ - 1) + k₁ = p₁ * k₁ := by
          rw [hm]; simp; ring
        have h1 : (σ ^ (k₁ * (p₁ - 1))) ((σ ^ k₁) b₁) = b₁ := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, hmul, pow_mul,
            cactusBudPeriod_pow_mul_eq σ b₁ k₁]
        rw [← h1, heq_b, ← Equiv.Perm.mul_apply, ← pow_add]
      have hb₂ : b₂ = (σ ^ (k₂ * (p₂ - 1) + k₁)) b₁ := by
        rcases Nat.exists_eq_succ_of_ne_zero hp₂.ne' with ⟨m, hm⟩
        have hmul : k₂ * (p₂ - 1) + k₂ = p₂ * k₂ := by
          rw [hm]; simp; ring
        have h2 : (σ ^ (k₂ * (p₂ - 1))) ((σ ^ k₂) b₂) = b₂ := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, hmul, pow_mul,
            cactusBudPeriod_pow_mul_eq σ b₂ k₂]
        rw [← h2, ← heq_b, ← Equiv.Perm.mul_apply, ← pow_add]
      ext z
      constructor
      · intro hz
        rw [cactusBudCycle_def] at hz
        rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
        rw [hb₁, ← Equiv.Perm.mul_apply, ← pow_add]
        exact cactusBudCycle_pow_mem σ b₂ _
      · intro hz
        rw [cactusBudCycle_def] at hz
        rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
        rw [hb₂, ← Equiv.Perm.mul_apply, ← pow_add]
        exact cactusBudCycle_pow_mem σ b₁ _
  have hex_step : ∀ L : List (Bud × V), cactusReached σ L ≠ Finset.univ →
      ∃ p : Bud × V,
        Disjoint (cactusBudCycle σ p.1) (cactusReached σ L) ∧
        p.2 ∈ cactusReached σ L ∧
        D.Adj p.2 p.1.1 := by
    intro L hne
    obtain ⟨z, hz⟩ : ∃ z, z ∉ cactusReached σ L := by
      by_contra hall
      push Not at hall
      exact hne (Finset.eq_univ_of_forall hall)
    obtain ⟨s, hsS, hsz⟩ := hacc z
    have hs_reach : s ∈ cactusReached σ L :=
      (mem_cactusReached σ L s).mpr (Or.inl (InStem.root ((hpred_none s).mpr hsS)))
    have hex_arc : ∃ x u, x ∈ cactusReached σ L ∧ u ∉ cactusReached σ L ∧ D.Adj x u := by
      induction hsz with
      | refl => exact (hz hs_reach).elim
      | @tail y u _ hyu ih =>
        by_cases hy : y ∈ cactusReached σ L
        · exact ⟨y, u, hy, hz, hyu⟩
        · exact ih hy
    obtain ⟨x, u, hx, hu, hxu⟩ := hex_arc
    have hu_not_stem : ¬ InStem pred u := fun hst ↦
      hu ((mem_cactusReached σ L u).mpr (Or.inl hst))
    let b : Bud := ⟨u, hu_not_stem⟩
    have hdisj : Disjoint (cactusBudCycle σ b) (cactusReached σ L) := by
      rw [cactusReached_def, Finset.disjoint_union_right]
      refine ⟨Finset.disjoint_left.mpr fun w hw hst ↦
        hbudCycle_not_stem hw (Finset.mem_filter.mp hst).2, ?_⟩
      rw [Finset.disjoint_biUnion_right]
      intro p hp
      rcases hbudCycle_disj (b₁ := b) (b₂ := p.1) with h1 | h2
      · exact h1
      · exfalso
        apply hu
        rw [cactusReached_def]
        apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
        rw [← h2]
        exact cactusBudCycle_self_mem σ b
    exact ⟨(b, x), hdisj, hx, hxu⟩
  have hex_cover : ∀ k : ℕ, ∃ L : List (Bud × V),
      L.Nodup ∧
      (∀ i : Fin L.length,
        Disjoint (cactusBudCycle σ (L[i.1]).1) (cactusReached σ (L.take i.1)) ∧
        (L[i.1]).2 ∈ cactusReached σ (L.take i.1) ∧
        D.Adj (L[i.1]).2 (L[i.1]).1.1) ∧
      (Fintype.card V ≤ (cactusReached σ L).card + k) := by
    intro k
    induction k with
    | zero =>
      have hrec : ∀ m : ℕ, ∃ L : List (Bud × V),
          L.Nodup ∧
          (∀ i : Fin L.length,
            Disjoint (cactusBudCycle σ (L[i.1]).1) (cactusReached σ (L.take i.1)) ∧
            (L[i.1]).2 ∈ cactusReached σ (L.take i.1) ∧
            D.Adj (L[i.1]).2 (L[i.1]).1.1) ∧
          (cactusReached σ L = Finset.univ ∨ m ≤ (cactusReached σ L).card) := by
        intro m
        induction m with
        | zero =>
          exact ⟨[], List.nodup_nil, fun i ↦ i.elim0, Or.inr (Nat.zero_le _)⟩
        | succ m ih =>
          obtain ⟨L, hnodup, hinv, hdone⟩ := ih
          by_cases huniv : cactusReached σ L = Finset.univ
          · exact ⟨L, hnodup, hinv, Or.inl huniv⟩
          · obtain ⟨p, hdisj, hp2, hadj_p⟩ := hex_step L huniv
            have hp_not_mem : p ∉ L := by
              intro hpL
              have hb1 : p.1.1 ∈ cactusReached σ L :=
                (mem_cactusReached σ L p.1.1).mpr (Or.inr ⟨p, hpL, cactusBudCycle_self_mem σ p.1⟩)
              exact Finset.disjoint_left.mp hdisj (cactusBudCycle_self_mem σ p.1) hb1
            refine ⟨L ++ [p], List.nodup_append.mpr ⟨hnodup, List.nodup_singleton p,
              fun x hx y hy hxy ↦ hp_not_mem (List.mem_singleton.mp hy ▸ hxy ▸ hx)⟩, ?_, ?_⟩
            · intro i
              have hi_lt : i.1 < L.length + 1 := by simpa using i.2
              by_cases hilt : i.1 < L.length
              · have hget : (L ++ [p])[i.1] = L[i.1] := List.getElem_append_left hilt
                have htake : (L ++ [p]).take i.1 = L.take i.1 :=
                  List.take_append_of_le_length hilt.le
                have hinv_i := hinv ⟨i.1, hilt⟩
                rw [hget, htake]
                exact hinv_i
              · have hieq : i.1 = L.length := by omega
                have hget : (L ++ [p])[i.1] = p := by simp [hieq]
                have htake : (L ++ [p]).take i.1 = L := by simp [hieq]
                rw [hget, htake]
                exact ⟨hdisj, hp2, hadj_p⟩
            · right
              have hreach_ext :
                  cactusReached σ (L ++ [p]) = cactusReached σ L ∪ cactusBudCycle σ p.1 := by
                ext w
                simp only [cactusReached_def, List.toFinset_append, List.toFinset_cons,
                  List.toFinset_nil, insert_empty_eq, Finset.union_biUnion,
                  Finset.singleton_biUnion, Finset.mem_union]
                tauto
              rw [hreach_ext, Finset.card_union_of_disjoint hdisj.symm]
              have hpos : 0 < (cactusBudCycle σ p.1).card :=
                Finset.card_pos.mpr ⟨p.1.1, cactusBudCycle_self_mem σ p.1⟩
              rcases hdone with h1 | h2
              · exact (huniv h1).elim
              · omega
      obtain ⟨L, hnodup, hinv, hdone⟩ := hrec (Fintype.card V)
      refine ⟨L, hnodup, hinv, ?_⟩
      rcases hdone with huniv | hcard
      · rw [huniv, Finset.card_univ]
        omega
      · exact hcard
    | succ k ih =>
      obtain ⟨L, hnodup, hinv, hcard⟩ := ih
      exact ⟨L, hnodup, hinv, by omega⟩
  obtain ⟨L, -, hinv, hcard_ge⟩ := hex_cover 0
  have hreached_univ : cactusReached σ L = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by simpa using hcard_ge))
  let A₀ : Matrix V V ℝ := cactusMatrix pred σ L
  let B₀ : Matrix V V ℝ := actuatorMatrix S
  have hcw_pos : ∀ t : ℕ, 0 < cactusCycleWeight (Fintype.card V) t := by
    intro t
    rw [cactusCycleWeight_def]
    positivity
  have hA₀_nonneg : ∀ u v, 0 ≤ A₀ u v := by
    intro u v
    dsimp only [A₀]; rw [cactusMatrix_apply]
    refine add_nonneg ?_ (Finset.sum_nonneg fun t _ ↦ ?_)
    · split_ifs
      · exact zero_le_one
      · exact Finset.sum_nonneg fun t _ ↦ by
          split_ifs
          · exact (hcw_pos t.1).le
          · exact le_rfl
      · exact le_rfl
    · split_ifs
      · exact zero_le_one
      · exact le_rfl
  have hA₀_sub : ∀ u v, A₀ u v ≠ 0 → A u v ≠ 0 := by
    intro u v hne
    dsimp only [A₀] at hne; rw [cactusMatrix_apply] at hne
    by_cases h1 : (if pred u = some v then
        @ite _ (InStem pred u) (Classical.propDecidable _) (1 : ℝ)
          (∑ t : Fin L.length,
            if u ∈ cactusBudCycle σ (L[t.1]).1 then
              cactusCycleWeight (Fintype.card V) t.1
            else 0)
      else 0) ≠ 0
    · split_ifs at h1 with hp hst
      · exact (hpred_some hp).2
      · exact (hpred_some hp).2
      · exact (h1 rfl).elim
    · push Not at h1
      rw [h1, zero_add] at hne
      obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      split_ifs at ht with hbridge
      · rw [hbridge.1, hbridge.2]
        exact (hinv t).2.2
      · exact (ht rfl).elim
  have hctrl₀ : Matrix.IsControllable A₀ B₀ :=
    cactusMatrix_isControllable hpred_none hpred_inj hσ_spec
      (fun i ↦ ⟨(hinv i).1, (hinv i).2.1⟩) hreached_univ
  obtain ⟨ε, hε_pos, hctrl_ε⟩ :=
    exists_pos_perturbation_isControllable (A₁ := Matrix.of fun u v ↦
      if A u v ≠ 0 ∧ A₀ u v = 0 then (1 : ℝ) else 0) hctrl₀
  refine ⟨A₀ + ε • (Matrix.of fun u v ↦ if A u v ≠ 0 ∧ A₀ u v = 0 then (1 : ℝ) else 0),
    fun u v ↦ ?_, hctrl_ε⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul]
  constructor
  · intro hA0
    have hA₀_0 : A₀ u v = 0 := by
      by_contra hne
      exact (hA₀_sub u v hne) hA0
    simp [hA0, hA₀_0]
  · intro hsum
    have h1 : A₀ u v = 0 := by
      have hge1 : 0 ≤ A₀ u v := hA₀_nonneg u v
      have hge2 : 0 ≤ ε * (if A u v ≠ 0 ∧ A₀ u v = 0 then (1 : ℝ) else 0) := by positivity
      linarith
    have h2 : ε * (if A u v ≠ 0 ∧ A₀ u v = 0 then (1 : ℝ) else 0) = 0 := by linarith
    rw [mul_eq_zero] at h2
    rcases h2 with hε0 | hif
    · linarith
    · split_ifs at hif with hcond
      · exact (one_ne_zero hif).elim
      · by_contra hAne
        exact hcond ⟨hAne, h1⟩

/-- Sufficiency of accessibility and dilation-freeness for structural controllability (Lin 1974,
Theorem 1). -/
theorem isStructurallyControllable_of_isAccessible_isDilationFree [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {S : Finset V}
    (hacc : IsAccessible (stateDigraph A) S) (hdf : IsDilationFree (stateDigraph A) S) :
    IsStructurallyControllable A (actuatorMatrix S) := by
  obtain ⟨Ahat, hpat, hctrl⟩ :=
    exists_controllable_samePattern_of_isAccessible_isDilationFree hacc hdf
  rw [isStructurallyControllable_def]
  exact ⟨Ahat, actuatorMatrix S,
    sameStructure_iff.mpr ⟨fun u v ↦ hpat u v, fun _ _ ↦ Iff.rfl⟩, hctrl⟩

/-- **Lin's Structural Controllability Theorem** (Lin 1974, Theorem 1; `arXiv:2104.01850`,
Section II-B): `(A, B(S))` is structurally controllable if and only if `stateDigraph A` satisfies
both accessibility from `S` and dilation-freeness. -/
theorem isStructurallyControllable_actuatorMatrix_iff [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {S : Finset V} :
    IsStructurallyControllable A (actuatorMatrix S) ↔
      IsAccessible (stateDigraph A) S ∧ IsDilationFree (stateDigraph A) S :=
  ⟨fun h ↦ ⟨isAccessible_of_isStructurallyControllable h,
      isDilationFree_of_isStructurallyControllable h⟩,
   fun ⟨hacc, hdf⟩ ↦ isStructurallyControllable_of_isAccessible_isDilationFree hacc hdf⟩

/-- Graphical characterization of feasibility for Problem `P1` (`arXiv:2104.01850`, Section II-B):
an actuator set `S` is `P1`-feasible for `(A, K)` if and only if `S.card = K` and `stateDigraph A`
is accessible from `S` and dilation-free. -/
theorem isFeasibleP1_iff [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (K : ℕ) (S : Finset V) :
    IsFeasibleP1 A K S ↔
      S.card = K ∧ IsAccessible (stateDigraph A) S ∧ IsDilationFree (stateDigraph A) S := by
  rw [isFeasibleP1_def, isStructurallyControllable_actuatorMatrix_iff]

/-- Any structurally controllable pair `(A, B(S))` admits a controllable realization
`(Ahat, B(S))` preserving the fixed actuator matrix `B(S)` and the zero/nonzero sparsity pattern
of `A`. -/
theorem exists_controllable_sameStructure_actuatorMatrix [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {S : Finset V}
    (h : IsStructurallyControllable A (actuatorMatrix S)) :
    ∃ Ahat : Matrix V V ℝ,
      (∀ i j, A i j = 0 ↔ Ahat i j = 0) ∧
      Matrix.IsControllable Ahat (actuatorMatrix S) :=
  exists_controllable_samePattern_of_isAccessible_isDilationFree
    (isAccessible_of_isStructurallyControllable h)
    (isDilationFree_of_isStructurallyControllable h)

/-- Any structurally controllable pair `(A, B(S))` admits an arbitrarily small edge-weight
perturbation `Ahat` within `δ > 0` preserving both the zero/nonzero sparsity pattern of `A` and
the fixed actuator matrix `B(S)` (`root.tex` line 157). -/
theorem exists_arbitrarily_small_edge_perturbation_of_isStructurallyControllable
    [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} {S : Finset V}
    (h : IsStructurallyControllable A (actuatorMatrix S)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Ahat : Matrix V V ℝ,
      (∀ i j, A i j = 0 ↔ Ahat i j = 0) ∧
      Matrix.IsControllable Ahat (actuatorMatrix S) ∧
      ∀ i j, |Ahat i j - A i j| < δ := by
  obtain ⟨A₁, hsameA, hctrl₁⟩ := exists_controllable_sameStructure_actuatorMatrix h
  let bδ : V × V → ℝ := fun p ↦ δ / (|A₁ p.1 p.2 - A p.1 p.2| + 1)
  let b0 : V × V → ℝ := fun p ↦
    if A p.1 p.2 = 0 then 1 else |A p.1 p.2| / (|A₁ p.1 p.2 - A p.1 p.2| + 1)
  let S_bounds : Finset ℝ :=
    insert 1 (Finset.univ.image bδ ∪ Finset.univ.image b0)
  have hS_ne : S_bounds.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hS_pos : ∀ y ∈ S_bounds, 0 < y := by
    intro y hy
    simp only [S_bounds, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hy
    rcases hy with rfl | (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · exact zero_lt_one
    · exact div_pos hδ (by positivity)
    · dsimp only [b0]
      split_ifs with h0
      · exact zero_lt_one
      · exact div_pos (abs_pos.mpr h0) (by positivity)
  let η : ℝ := S_bounds.min' hS_ne
  have hη_pos : 0 < η := (Finset.lt_min'_iff S_bounds hS_ne).mpr hS_pos
  have hctrl_line :
      Matrix.IsControllable (A + (1 : ℝ) • (A₁ - A))
        (actuatorMatrix S + (1 : ℝ) • (0 : Matrix V V ℝ)) := by
    simpa using hctrl₁
  obtain ⟨t, ht_pos, ht_lt, hctrl_t⟩ :=
    exists_small_line_perturbation_isControllable hctrl_line hη_pos
  have hctrl_t' : Matrix.IsControllable (A + t • (A₁ - A)) (actuatorMatrix S) := by
    simpa using hctrl_t
  let Ahat : Matrix V V ℝ := A + t • (A₁ - A)
  have hA_diff : ∀ i j, |Ahat i j - A i j| = t * |A₁ i j - A i j| := by
    intro i j
    have heq : Ahat i j - A i j = t * (A₁ i j - A i j) := by
      simp [Ahat]
    rw [heq, abs_mul, abs_of_pos ht_pos]
  refine ⟨Ahat, fun i j ↦ ?_, hctrl_t', fun i j ↦ ?_⟩
  · constructor
    · intro hA0
      have hA₁0 : A₁ i j = 0 := (hsameA i j).mp hA0
      simp [Ahat, hA0, hA₁0]
    · intro hAhat0
      by_contra hAne
      have hle : η ≤ b0 (i, j) := Finset.min'_le S_bounds _
        (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))))
      have hlt_div : t < |A i j| / (|A₁ i j - A i j| + 1) := by
        have hb : b0 (i, j) = |A i j| / (|A₁ i j - A i j| + 1) := by simp [b0, hAne]
        exact lt_of_lt_of_le ht_lt (hb ▸ hle)
      have hmul_lt : t * (|A₁ i j - A i j| + 1) < |A i j| :=
        (lt_div_iff₀ (by positivity)).mp hlt_div
      have habs_lt : |Ahat i j - A i j| < |A i j| := by
        rw [hA_diff i j]
        nlinarith
      rw [hAhat0, zero_sub, abs_neg] at habs_lt
      exact lt_irrefl _ habs_lt
  · have hle : η ≤ bδ (i, j) := Finset.min'_le S_bounds _
      (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))))
    have hlt_div : t < δ / (|A₁ i j - A i j| + 1) := lt_of_lt_of_le ht_lt hle
    have hmul_lt : t * (|A₁ i j - A i j| + 1) < δ :=
      (lt_div_iff₀ (by positivity)).mp hlt_div
    rw [hA_diff i j]
    nlinarith

end Sufficiency

end Papers.arxiv_2104_01850
