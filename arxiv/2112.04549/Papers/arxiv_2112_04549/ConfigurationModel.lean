module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "A Simple
   Algorithm for Graph Reconstruction", arXiv:2112.04549, https://arxiv.org/abs/2112.04549, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04549.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Configuration Model: Fiber Counting, Connectivity, and Sparse Subgraphs

Establishes the configuration-model foundation used in Sections 3 and 5 of Mathieu and Zhou
(`arXiv:2112.04549`) strictly under standard Lean axioms:

1. **Exact fixed-arc counting**: `card_config` and `card_perfectMatching_fixing_arcs`
   (count of perfect matchings fixing `r` pairwise-disjoint arcs equals `(2 * (m - r) - 1)‼`).
2. **Exact fiber counting & rejection sampling**: `card_simpleConfig_fiber` (every `Δ`-regular
   simple graph has exactly `(Δ!)^n` simple configurations) and
   `expect_connectedRegular_le_div_prob_config`.
3. **Asymptotic connectivity (`Δ ≥ 3`)**: via `(2a - 1)‼ (2b - 1)‼ C(a + b, a) ≤ (2a + 2b - 1)‼`
   and Vandermonde's identity, `prob_config_disconnected_le` proves
   `P[¬ C.toSimpleGraph.Connected] ≤ 10 / n`.
4. **Sparse small subgraphs (Frieze–Karoński Lemma 11.12, `main.tex:789`)**:
   `prob_config_exists_dense_subgraph_le` proves that for fixed `k ≥ 1` and `Δ ≥ 3`,
   `P[∃ S, |S| = k ∧ e(S) ≥ k + 1] = O(1 / n)`.
-/

public section

open Finset Filter
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2112_04549

/-! ### Double-factorial and exact fixed-arc counting -/

section FixedArcCounting

/-- Cardinality of `Config n Δ` when `Δ * n` is even: `(Δ * n - 1)‼`. -/
theorem card_config {n Δ : ℕ} (heven : Even (Δ * n)) :
    Fintype.card (Config n Δ) = (Δ * n - 1)‼ := by
  obtain ⟨m, hm⟩ := heven
  have hcard : Fintype.card (Fin n × Fin Δ) = 2 * m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
    omega
  have h := TauCeti.card_perfectMatching (Fin n × Fin Δ) hcard
  have heq : 2 * m = Δ * n := by omega
  change Fintype.card (TauCeti.PerfectMatching (Fin n × Fin Δ)) = (Δ * n - 1)‼
  rw [h, heq]

theorem nonempty_config {n Δ : ℕ} (heven : Even (Δ * n)) : Nonempty (Config n Δ) := by
  rw [← Fintype.card_pos_iff, card_config heven]
  exact Nat.doubleFactorial_pos _

/-- Exact count of perfect matchings of `α` matching `r` given pairwise-disjoint pairs
`(a i, b i)` (`a i ≠ b i`, all `2 * r` points distinct). -/
theorem card_perfectMatching_fixing_arcs {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ {r m : ℕ}, Fintype.card α = 2 * m → r ≤ m →
      ∀ (a b : Fin r → α),
      (∀ i : Fin r, a i ≠ b i) →
      (∀ i j : Fin r, i ≠ j → a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ a j ∧ b i ≠ b j) →
      (Finset.univ.filter fun M : TauCeti.PerfectMatching α ↦
        ∀ i : Fin r, M.val (a i) = b i).card = (2 * (m - r) - 1)‼
  | 0, m, hcard, _, _, _, _, _ => by
    simp [TauCeti.card_perfectMatching α hcard]
  | r + 1, m, hcard, hr, a, b, hne, hdisj => by
    let α' := {x : α // x ≠ a 0 ∧ x ≠ b 0}
    let a' : Fin r → α' := fun i ↦
      ⟨a i.succ, (hdisj i.succ 0 (Fin.succ_ne_zero i)).1,
        (hdisj i.succ 0 (Fin.succ_ne_zero i)).2.1⟩
    let b' : Fin r → α' := fun i ↦
      ⟨b i.succ, (hdisj i.succ 0 (Fin.succ_ne_zero i)).2.2.1,
        (hdisj i.succ 0 (Fin.succ_ne_zero i)).2.2.2⟩
    have hcard' : Fintype.card α' = 2 * (m - 1) := by
      have hsub : Fintype.card α' = Fintype.card α - 2 := by
        have hpair : ({a 0, b 0} : Finset α).card = 2 := Finset.card_pair (hne 0)
        have heq : Fintype.card α' = (Finset.univ \ ({a 0, b 0} : Finset α)).card := by
          rw [Fintype.card_subtype]
          congr 1
          ext x
          simp
        rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hpair]
      omega
    have hne' : ∀ i : Fin r, a' i ≠ b' i := fun i h ↦
      hne i.succ (congrArg Subtype.val h)
    have hdisj' : ∀ i j : Fin r, i ≠ j →
        a' i ≠ a' j ∧ a' i ≠ b' j ∧ b' i ≠ a' j ∧ b' i ≠ b' j := by
      intro i j hij
      have h := hdisj i.succ j.succ (Fin.succ_injective _ |>.ne hij)
      exact ⟨fun e ↦ h.1 (congrArg Subtype.val e), fun e ↦ h.2.1 (congrArg Subtype.val e),
        fun e ↦ h.2.2.1 (congrArg Subtype.val e), fun e ↦ h.2.2.2 (congrArg Subtype.val e)⟩
    have hih := card_perfectMatching_fixing_arcs (α := α') hcard' (by omega : r ≤ m - 1)
      a' b' hne' hdisj'
    let e := TauCeti.PerfectMatching.fiberEquiv (hne 0)
    have hbij :
        (Finset.univ.filter fun M : TauCeti.PerfectMatching α ↦
          ∀ i : Fin (r + 1), M.val (a i) = b i).card =
        (Finset.univ.filter fun N : TauCeti.PerfectMatching α' ↦
          ∀ i : Fin r, N.val (a' i) = b' i).card := by
      refine Finset.card_bij
        (fun M hM ↦ e ⟨M, (Finset.mem_filter.mp hM).2 0⟩)
        (fun M hM ↦ ?_)
        (fun M₁ hM₁ M₂ hM₂ hEq ↦ ?_)
        (fun N hN ↦ ?_)
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
        apply Subtype.ext
        have hMi : M.val (a i.succ) = b i.succ := (Finset.mem_filter.mp hM).2 i.succ
        rw [TauCeti.PerfectMatching.fiberEquiv_apply, TauCeti.PerfectMatching.restrict_apply_coe]
        exact hMi
      · exact congrArg Subtype.val (e.injective hEq)
      · refine ⟨(e.symm N).1, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, Fin.cases ?_ fun i ↦ ?_⟩
          · exact (e.symm N).2
          · have hNi : (N.val (a' i) : α) = b i.succ :=
              congrArg Subtype.val ((Finset.mem_filter.mp hN).2 i)
            have hcond : a i.succ ≠ a 0 ∧ a i.succ ≠ b 0 :=
              ⟨(hdisj i.succ 0 (Fin.succ_ne_zero i)).1,
               (hdisj i.succ 0 (Fin.succ_ne_zero i)).2.1⟩
            have hext := TauCeti.PerfectMatching.extend_apply_of_mem (hne 0) N hcond
            rw [TauCeti.PerfectMatching.fiberEquiv_symm_apply]
            exact hext.trans hNi
        · exact e.apply_symm_apply N
    rw [hbij, hih]
    congr 2
    omega

/-- Double-factorial ratio for removing `r` arcs:
`((2 * m - 1)‼) = (∏ i : Fin r, (2 * m - 2 * i - 1)) * (2 * (m - r) - 1)‼`. -/
theorem doubleFactorial_eq_prod_mul (m : ℕ) :
    ∀ {r : ℕ}, r ≤ m →
      (2 * m - 1)‼ = (∏ i : Fin r, (2 * m - 2 * i.1 - 1)) * (2 * (m - r) - 1)‼
  | 0, _ => by simp
  | r + 1, hr => by
    have hih := doubleFactorial_eq_prod_mul m (Nat.le_of_succ_le hr)
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_assoc]
    have hstep : (2 * m - 2 * r - 1) * (2 * (m - (r + 1)) - 1)‼ = (2 * (m - r) - 1)‼ := by
      have h1 : 2 * (m - r) - 1 = 2 * (m - (r + 1)) + 1 := by omega
      have h2 : 2 * m - 2 * r - 1 = 2 * (m - (r + 1)) + 1 := by omega
      rw [h1, h2]
      exact (Nat.doubleFactorial_add_one (2 * (m - (r + 1)))).symm
    rw [hstep, hih]

end FixedArcCounting

/-! ### Exact fiber counting and rejection sampling -/

section FiberCounting

/-- Every simple configuration induces a `Δ`-regular simple graph. -/
theorem config_toSimpleGraph_regular_of_isSimple {n Δ : ℕ} {C : Config n Δ}
    (hs : C.IsSimple) (v : Fin n) :
    (C.toSimpleGraph.neighborSet v).ncard = Δ := by
  classical
  obtain ⟨hnl, hnp⟩ := (Config.isSimple_iff C).mp hs
  let f : Fin Δ → Fin n := fun i ↦ (C.val (v, i)).1
  have hinj : Function.Injective f := fun i j h ↦ hnp v i j h
  have hrange : Set.range f = C.toSimpleGraph.neighborSet v := by
    ext w
    simp only [Set.mem_range, f, SimpleGraph.mem_neighborSet, Config.toSimpleGraph_adj_iff]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨(hnl (v, i)).symm, i, rfl⟩
    · rintro ⟨_, i, rfl⟩
      exact ⟨i, rfl⟩
  rw [← hrange, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hinj, Nat.card_fin]

private noncomputable def fiberToFun {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin n, (G.neighborSet v).ncard = Δ)
    (C : { C : Config n Δ // C.IsSimple ∧ C.toSimpleGraph = G }) (u : Fin n) :
    Fin Δ ≃ G.neighborFinset u := by
  have hsimp := (Config.isSimple_iff C.1).mp C.2.1
  let f : Fin Δ → G.neighborFinset u := fun i ↦
    ⟨(C.1.val (u, i)).1, by
      have hadj : C.1.toSimpleGraph.Adj u (C.1.val (u, i)).1 :=
        (Config.toSimpleGraph_adj_iff C.1).mpr ⟨(hsimp.1 (u, i)).symm, i, rfl⟩
      rw [G.mem_neighborFinset]
      exact (congrFun (congrFun (congrArg SimpleGraph.Adj C.2.2) u) _).mp hadj⟩
  have hinj : Function.Injective f := fun i j h ↦
    hsimp.2 u i j (congrArg Subtype.val h)
  have hcard : Fintype.card (Fin Δ) = Fintype.card (G.neighborFinset u) := by
    rw [Fintype.card_fin, Fintype.card_coe, ← Set.ncard_coe_finset,
      SimpleGraph.coe_neighborFinset, hreg u]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

private theorem fiberToFun_val {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ v : Fin n, (G.neighborSet v).ncard = Δ)
    (C : { C : Config n Δ // C.IsSimple ∧ C.toSimpleGraph = G }) (u : Fin n) (i : Fin Δ) :
    (fiberToFun G hreg C u i).1 = (C.1.val (u, i)).1 := rfl

private noncomputable def fiberInvMap {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : ∀ u : Fin n, Fin Δ ≃ G.neighborFinset u) (p : Fin n × Fin Δ) : Fin n × Fin Δ :=
  let v : G.neighborFinset p.1 := σ p.1 p.2
  have hadj : G.Adj p.1 v.1 := (G.mem_neighborFinset p.1 v.1).mp v.2
  (v.1, (σ v.1).symm ⟨p.1, (G.mem_neighborFinset v.1 p.1).mpr hadj.symm⟩)

private theorem fiberInvMap_involutive {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : ∀ u : Fin n, Fin Δ ≃ G.neighborFinset u) :
    Function.Involutive (fiberInvMap G σ) := by
  intro ⟨u, i⟩
  have hsymm_eq : ∀ {u₁ u₂ : Fin n} (_hu : u₁ = u₂)
      (x : G.neighborFinset u₁) (y : G.neighborFinset u₂),
      x.1 = y.1 → (σ u₁).symm x = (σ u₂).symm y := by
    rintro u₁ _ rfl x y hxy
    exact congrArg (σ u₁).symm (Subtype.ext hxy)
  dsimp only [fiberInvMap]
  set v := σ u i
  have hadj : G.Adj u v.1 := (G.mem_neighborFinset u v.1).mp v.2
  have h1 : σ v.1 ((σ v.1).symm ⟨u, (G.mem_neighborFinset v.1 u).mpr hadj.symm⟩) =
      ⟨u, (G.mem_neighborFinset v.1 u).mpr hadj.symm⟩ := (σ v.1).apply_symm_apply _
  apply Prod.ext
  · exact congrArg Subtype.val h1
  · exact (hsymm_eq (congrArg Subtype.val h1) _ (σ u i) rfl).trans ((σ u).symm_apply_apply i)

private theorem fiberInvMap_ne {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : ∀ u : Fin n, Fin Δ ≃ G.neighborFinset u) (p : Fin n × Fin Δ) :
    fiberInvMap G σ p ≠ p := by
  rcases p with ⟨u, i⟩
  intro heq
  have h1 : (σ u i).1 = u := congrArg Prod.fst heq
  have hadj : G.Adj u (σ u i).1 := (G.mem_neighborFinset u _).mp (σ u i).2
  rw [h1] at hadj
  exact G.loopless.irrefl u hadj

private noncomputable def fiberInvFun {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : ∀ u : Fin n, Fin Δ ≃ G.neighborFinset u) :
    { C : Config n Δ // C.IsSimple ∧ C.toSimpleGraph = G } :=
  let C : Config n Δ :=
    TauCeti.PerfectMatching.ofInvolutive (fiberInvMap_involutive G σ) (fiberInvMap_ne G σ)
  ⟨C, (Config.isSimple_iff C).mpr ⟨
    fun ⟨u, i⟩ ↦ by
      simp only [C, TauCeti.PerfectMatching.ofInvolutive_apply, fiberInvMap]
      have hadj : G.Adj u (σ u i).1 := (G.mem_neighborFinset u _).mp (σ u i).2
      exact hadj.ne',
    fun u i j hij ↦ by
      simp only [C, TauCeti.PerfectMatching.ofInvolutive_apply, fiberInvMap] at hij
      exact (σ u).injective (Subtype.ext hij)⟩,
    by
      ext u v
      rw [Config.toSimpleGraph_adj_iff]
      simp only [C, TauCeti.PerfectMatching.ofInvolutive_apply, fiberInvMap]
      constructor
      · rintro ⟨_, i, rfl⟩
        exact (G.mem_neighborFinset u _).mp (σ u i).2
      · intro hadj
        refine ⟨hadj.ne, (σ u).symm ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩, ?_⟩
        exact congrArg Subtype.val ((σ u).apply_symm_apply _)⟩

private theorem fiberInvFun_val {n Δ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : ∀ u : Fin n, Fin Δ ≃ G.neighborFinset u) (u : Fin n) (i : Fin Δ) :
    ((fiberInvFun G σ).1.val (u, i)).1 = (σ u i).1 ∧
    ((fiberInvFun G σ).1.val (u, i)).2 =
      (σ (σ u i).1).symm ⟨u, (G.mem_neighborFinset _ u).mpr
        ((G.mem_neighborFinset u _).mp (σ u i).2).symm⟩ := by
  have h := TauCeti.PerfectMatching.ofInvolutive_apply
    (fiberInvMap_involutive G σ) (fiberInvMap_ne G σ) (u, i)
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- Exact fiber equivalence: simple configurations realizing a given `Δ`-regular graph `G`
biject with tuples of local port bijections `∀ u : Fin n, Fin Δ ≃ G.neighborFinset u`. -/
noncomputable def simpleConfigFiberEquiv {n Δ : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hreg : ∀ v : Fin n, (G.neighborSet v).ncard = Δ) :
    { C : Config n Δ // C.IsSimple ∧ C.toSimpleGraph = G } ≃
      (∀ u : Fin n, Fin Δ ≃ G.neighborFinset u) where
  toFun := fiberToFun G hreg
  invFun := fiberInvFun G
  left_inv C := by
    apply Subtype.ext
    apply TauCeti.PerfectMatching.ext
    intro ⟨u, i⟩
    have hval := fiberInvFun_val G (fiberToFun G hreg C) u i
    apply Prod.ext
    · rw [hval.1, fiberToFun_val]
    · rw [hval.2]
      set v := (fiberToFun G hreg C u i).1
      have hv : v = (C.1.val (u, i)).1 := fiberToFun_val G hreg C u i
      apply (fiberToFun G hreg C v).injective
      apply Subtype.ext
      rw [(fiberToFun G hreg C v).apply_symm_apply]
      have hpair : (v, (C.1.val (u, i)).2) = C.1.val (u, i) := Prod.ext hv rfl
      calc u = (C.1.val (v, (C.1.val (u, i)).2)).1 := by rw [hpair, C.1.apply_apply]
        _ = (fiberToFun G hreg C v (C.1.val (u, i)).2).1 := (fiberToFun_val G hreg C v _).symm
  right_inv σ := by
    funext u
    ext i
    rw [fiberToFun_val, (fiberInvFun_val G σ u i).1]

/-- Every `Δ`-regular simple graph on `Fin n` corresponds to exactly `(Δ!)^n` simple
configurations (`main.tex:340`). -/
theorem card_simpleConfig_fiber {n Δ : ℕ} (G : SimpleGraph (Fin n))
    (hreg : ∀ v : Fin n, (G.neighborSet v).ncard = Δ) :
    ({C : Config n Δ | C.IsSimple ∧ C.toSimpleGraph = G} : Set (Config n Δ)).ncard =
      (Δ !) ^ n := by
  classical
  have h0 : ({C : Config n Δ | C.IsSimple ∧ C.toSimpleGraph = G} : Set (Config n Δ)).ncard =
      (Finset.univ.filter fun C : Config n Δ ↦ C.IsSimple ∧ C.toSimpleGraph = G).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext C; simp
  rw [h0]
  have h1 : (Finset.univ.filter fun C : Config n Δ ↦ C.IsSimple ∧ C.toSimpleGraph = G).card =
      Fintype.card { C : Config n Δ // C.IsSimple ∧ C.toSimpleGraph = G } :=
    (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr (simpleConfigFiberEquiv G hreg), Fintype.card_pi]
  have hfac : ∀ u : Fin n, Fintype.card (Fin Δ ≃ G.neighborFinset u) = Δ ! := by
    intro u
    have hcard : Fintype.card (G.neighborFinset u) = Δ := by
      rw [Fintype.card_coe, ← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset, hreg u]
    let e : G.neighborFinset u ≃ Fin Δ := Fintype.equivFinOfCardEq hcard
    have hcongr : (Fin Δ ≃ G.neighborFinset u) ≃ Equiv.Perm (Fin Δ) :=
      Equiv.equivCongr (Equiv.refl (Fin Δ)) e
    rw [Fintype.card_congr hcongr, Fintype.card_perm, Fintype.card_fin]
  calc ∏ u : Fin n, Fintype.card (Fin Δ ≃ G.neighborFinset u)
      = ∏ _u : Fin n, Δ ! := Finset.prod_congr rfl fun u _ ↦ hfac u
    _ = (Δ !) ^ n := by simp

/-- Number of simple connected configurations equals `(Δ!)^n * |ConnectedRegularGraph n Δ|`. -/
theorem card_simple_connected_configs {n Δ : ℕ} :
    ({C : Config n Δ | C.IsSimple ∧ C.toSimpleGraph.Connected} : Set (Config n Δ)).ncard =
      (Δ !) ^ n * Fintype.card (ConnectedRegularGraph n Δ) := by
  classical
  have h0 : ({C : Config n Δ | C.IsSimple ∧ C.toSimpleGraph.Connected} : Set (Config n Δ)).ncard =
      (Finset.univ.filter fun C : Config n Δ ↦ C.IsSimple ∧ C.toSimpleGraph.Connected).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext C; simp
  rw [h0]
  let S : Finset (Config n Δ) :=
    Finset.univ.filter fun C ↦ C.IsSimple ∧ C.toSimpleGraph.Connected
  let proj : Config n Δ → SimpleGraph (Fin n) := Config.toSimpleGraph
  let T : Finset (SimpleGraph (Fin n)) :=
    (Finset.univ : Finset (ConnectedRegularGraph n Δ)).image ConnectedRegularGraph.graph
  have hmaps : ∀ C ∈ S, proj C ∈ T := by
    intro C hC
    obtain ⟨hs, hc⟩ := (Finset.mem_filter.mp hC).2
    refine Finset.mem_image.mpr ⟨⟨C.toSimpleGraph, hc,
      config_toSimpleGraph_regular_of_isSimple hs⟩, Finset.mem_univ _, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ G ∈ T, (S.filter fun C ↦ proj C = G).card = (Δ !) ^ n := by
    intro G hG
    obtain ⟨Gr, _, rfl⟩ := Finset.mem_image.mp hG
    have heq : (S.filter fun C ↦ proj C = Gr.graph) =
        Finset.univ.filter fun C : Config n Δ ↦ C.IsSimple ∧ C.toSimpleGraph = Gr.graph := by
      ext C
      simp only [S, proj, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨hs, _⟩, h⟩ ↦ ⟨hs, h⟩, fun ⟨hs, h⟩ ↦ ⟨⟨hs, h.symm ▸ Gr.connected⟩, h⟩⟩
    rw [heq]
    have hnc := card_simpleConfig_fiber Gr.graph Gr.regular
    rw [← Set.ncard_coe_finset, ← hnc]
    congr 1; ext C; simp
  rw [Finset.sum_const_nat hfib, mul_comm]
  congr 1
  exact Finset.card_image_of_injective _ fun G₁ G₂ h ↦ ConnectedRegularGraph.ext h

/-- Positive simple-connected configuration count implies `Nonempty (ConnectedRegularGraph n Δ)`. -/
theorem nonempty_connectedRegular_of_pos {n Δ : ℕ}
    (hpos : 0 < ({C : Config n Δ | C.IsSimple ∧ C.toSimpleGraph.Connected} :
      Set (Config n Δ)).ncard) :
    Nonempty (ConnectedRegularGraph n Δ) := by
  classical
  rw [← Fintype.card_pos_iff]
  have h := card_simple_connected_configs (n := n) (Δ := Δ)
  have hfac : 0 < (Δ !) ^ n := pow_pos (Nat.factorial_pos Δ) n
  nlinarith

/-- **Rejection-sampling expectation transfer (`main.tex:652`)**: for any nonnegative function `f`
on simple graphs,
`E_G[f(G)] ≤ E_C[f(C.toSimpleGraph)] / P_C[C.IsSimple ∧ C.toSimpleGraph.Connected]`. -/
theorem expect_connectedRegular_le_div_prob_config {n Δ : ℕ}
    (f : SimpleGraph (Fin n) → ℝ) (hf : ∀ G, 0 ≤ f G)
    [Nonempty (Config n Δ)] [Nonempty (ConnectedRegularGraph n Δ)] :
    (∑ G : ConnectedRegularGraph n Δ,
      (Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ) G).toReal *
        f G.graph) ≤
      (∑ C : Config n Δ,
        (Cslib.Probability.PMF.uniformOfFintype (Config n Δ) C).toReal * f C.toSimpleGraph) /
        ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
          {C | C.IsSimple ∧ C.toSimpleGraph.Connected}).toReal := by
  classical
  set S : Finset (Config n Δ) :=
    Finset.univ.filter fun C ↦ C.IsSimple ∧ C.toSimpleGraph.Connected
  have hcard_reg_pos : 0 < Fintype.card (ConnectedRegularGraph n Δ) := Fintype.card_pos
  have hS_eq_nat : S.card = (Δ !) ^ n * Fintype.card (ConnectedRegularGraph n Δ) := by
    have hnc := card_simple_connected_configs (n := n) (Δ := Δ)
    rw [← Set.ncard_coe_finset, ← hnc]
    congr 1; ext C; simp [S]
  have hprob :
      ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
        {C | C.IsSimple ∧ C.toSimpleGraph.Connected}).toReal =
        (S.card : ℝ) / (Fintype.card (Config n Δ) : ℝ) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    rfl
  rw [hprob]
  have hC_pos : (0 : ℝ) < (Fintype.card (Config n Δ) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hG_pos : (0 : ℝ) < (Fintype.card (ConnectedRegularGraph n Δ) : ℝ) :=
    Nat.cast_pos.mpr hcard_reg_pos
  have hsum_S : ∑ C ∈ S, f C.toSimpleGraph =
      ((Δ !) ^ n : ℝ) * ∑ G : ConnectedRegularGraph n Δ, f G.graph := by
    let T : Finset (SimpleGraph (Fin n)) :=
      (Finset.univ : Finset (ConnectedRegularGraph n Δ)).image ConnectedRegularGraph.graph
    have hmaps : ∀ C ∈ S, C.toSimpleGraph ∈ T := by
      intro C hC
      obtain ⟨hs, hc⟩ := (Finset.mem_filter.mp hC).2
      exact Finset.mem_image.mpr ⟨⟨C.toSimpleGraph, hc,
        config_toSimpleGraph_regular_of_isSimple hs⟩, Finset.mem_univ _, rfl⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hterm : ∀ G ∈ T, ∑ C ∈ S.filter (fun C ↦ C.toSimpleGraph = G), f C.toSimpleGraph =
        ((Δ !) ^ n : ℝ) * f G := by
      intro G hG
      obtain ⟨Gr, _, rfl⟩ := Finset.mem_image.mp hG
      have hconst : ∑ C ∈ S.filter (fun C ↦ C.toSimpleGraph = Gr.graph), f C.toSimpleGraph =
          ((S.filter (fun C ↦ C.toSimpleGraph = Gr.graph)).card : ℝ) * f Gr.graph := by
        calc ∑ C ∈ S.filter (fun C ↦ C.toSimpleGraph = Gr.graph), f C.toSimpleGraph
            = ∑ _C ∈ S.filter (fun C ↦ C.toSimpleGraph = Gr.graph), f Gr.graph :=
              Finset.sum_congr rfl fun C hC ↦ congrArg f (Finset.mem_filter.mp hC).2
          _ = ((S.filter (fun C ↦ C.toSimpleGraph = Gr.graph)).card : ℝ) * f Gr.graph := by
              rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      congr 1
      have heq : (S.filter fun C ↦ C.toSimpleGraph = Gr.graph) =
          Finset.univ.filter fun C : Config n Δ ↦ C.IsSimple ∧ C.toSimpleGraph = Gr.graph := by
        ext C
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨hs, _⟩, h⟩ ↦ ⟨hs, h⟩, fun ⟨hs, h⟩ ↦ ⟨⟨hs, h.symm ▸ Gr.connected⟩, h⟩⟩
      rw [heq]
      have hnc := card_simpleConfig_fiber Gr.graph Gr.regular
      have hcard_eq : (Finset.univ.filter fun C : Config n Δ ↦
          C.IsSimple ∧ C.toSimpleGraph = Gr.graph).card = (Δ !) ^ n := by
        rw [← Set.ncard_coe_finset, ← hnc]; congr 1; ext C; simp
      exact_mod_cast hcard_eq
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_image fun G₁ _ G₂ _ h ↦ ConnectedRegularGraph.ext h
  have hsum_le : ∑ C ∈ S, f C.toSimpleGraph ≤ ∑ C : Config n Δ, f C.toSimpleGraph :=
    Finset.sum_le_univ_sum_of_nonneg fun C ↦ hf C.toSimpleGraph
  have hS_eq : (S.card : ℝ) = ((Δ !) ^ n : ℝ) * (Fintype.card (ConnectedRegularGraph n Δ) : ℝ) := by
    exact_mod_cast hS_eq_nat
  have hfac_pos : (0 : ℝ) < ((Δ !) ^ n : ℝ) := by positivity
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← Finset.mul_sum]
  rw [hS_eq]
  have h1 : (Fintype.card (ConnectedRegularGraph n Δ) : ℝ)⁻¹ *
      ∑ G : ConnectedRegularGraph n Δ, f G.graph =
      (∑ C ∈ S, f C.toSimpleGraph) /
        (((Δ !) ^ n : ℝ) * (Fintype.card (ConnectedRegularGraph n Δ) : ℝ)) := by
    rw [hsum_S]
    field_simp
  have h2 :
      ((Fintype.card (Config n Δ) : ℝ)⁻¹ * ∑ C : Config n Δ, f C.toSimpleGraph) /
        (((Δ !) ^ n : ℝ) * (Fintype.card (ConnectedRegularGraph n Δ) : ℝ) /
          (Fintype.card (Config n Δ) : ℝ)) =
      (∑ C : Config n Δ, f C.toSimpleGraph) /
        (((Δ !) ^ n : ℝ) * (Fintype.card (ConnectedRegularGraph n Δ) : ℝ)) := by
    field_simp
  rw [h1, h2]
  exact div_le_div_of_nonneg_right hsum_le (by positivity)

/-- Rejection-sampling event-probability transfer from configurations to connected `Δ`-regular
graphs. -/
theorem prob_connectedRegular_le_div_prob_config {n Δ : ℕ}
    (P : SimpleGraph (Fin n) → Prop)
    [Nonempty (Config n Δ)] [Nonempty (ConnectedRegularGraph n Δ)] :
    ((Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ)).toOuterMeasure
      {G | P G.graph}).toReal ≤
      ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
        {C | P C.toSimpleGraph}).toReal /
        ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
          {C | C.IsSimple ∧ C.toSimpleGraph.Connected}).toReal := by
  classical
  have h := expect_connectedRegular_le_div_prob_config (n := n) (Δ := Δ)
    (fun G ↦ if P G then (1 : ℝ) else 0) (fun G ↦ by split_ifs <;> norm_num)
  have hL :
      ((Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ)).toOuterMeasure
        {G | P G.graph}).toReal =
      ∑ G : ConnectedRegularGraph n Δ,
        (Cslib.Probability.PMF.uniformOfFintype (ConnectedRegularGraph n Δ) G).toReal *
          (if P G.graph then (1 : ℝ) else 0) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, div_eq_inv_mul]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← Finset.mul_sum, Finset.sum_boole, Set.mem_ofPred_eq]
  have hR :
      ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
        {C | P C.toSimpleGraph}).toReal =
      ∑ C : Config n Δ,
        (Cslib.Probability.PMF.uniformOfFintype (Config n Δ) C).toReal *
          (if P C.toSimpleGraph then (1 : ℝ) else 0) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, div_eq_inv_mul]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ← Finset.mul_sum, Finset.sum_boole, Set.mem_ofPred_eq]
  rwa [hL, hR]

end FiberCounting

/-! ### Asymptotic connectivity of random `Δ`-regular configurations (`Δ ≥ 3`) -/

section Connectivity

/-- Elementary exact double-factorial inequality:
`(2a - 1)‼ * (2b - 1)‼ * C(a + b, a) ≤ (2(a + b) - 1)‼`. -/
private theorem doubleFactorial_mul_choose_le (b : ℕ) :
    ∀ a : ℕ, (2 * a - 1)‼ * (2 * b - 1)‼ * (a + b).choose a ≤ (2 * (a + b) - 1)‼
  | 0 => by simp
  | a + 1 => by
    have ih := doubleFactorial_mul_choose_le b a
    have hstep_a : (2 * (a + 1) - 1)‼ = (2 * a + 1) * (2 * a - 1)‼ := by
      have : 2 * (a + 1) - 1 = 2 * a + 1 := by omega
      rw [this, Nat.doubleFactorial_add_one]
    have hstep_ab : (2 * (a + 1 + b) - 1)‼ = (2 * (a + b) + 1) * (2 * (a + b) - 1)‼ := by
      have : 2 * (a + 1 + b) - 1 = 2 * (a + b) + 1 := by omega
      rw [this, Nat.doubleFactorial_add_one]
    rw [hstep_a, hstep_ab]
    have hchoose : (a + 1) * (a + 1 + b).choose (a + 1) = (a + b + 1) * (a + b).choose a := by
      have h := Nat.add_one_mul_choose_eq (a + b) a
      have heq : a + 1 + b = a + b + 1 := by omega
      rw [heq]
      linarith
    have hineq : (2 * a + 1) * (a + b + 1) ≤ (2 * (a + b) + 1) * (a + 1) := by nlinarith
    have hmul : (a + 1) * ((2 * a + 1) * (2 * a - 1)‼ * (2 * b - 1)‼ *
        (a + 1 + b).choose (a + 1)) ≤
        (a + 1) * ((2 * (a + b) + 1) * (2 * (a + b) - 1)‼) := by
      calc (a + 1) * ((2 * a + 1) * (2 * a - 1)‼ * (2 * b - 1)‼ * (a + 1 + b).choose (a + 1))
          = (2 * a + 1) * (2 * a - 1)‼ * (2 * b - 1)‼ *
              ((a + 1) * (a + 1 + b).choose (a + 1)) := by ring
        _ = (2 * a + 1) * (2 * a - 1)‼ * (2 * b - 1)‼ * ((a + b + 1) * (a + b).choose a) := by
            rw [hchoose]
        _ = ((2 * a + 1) * (a + b + 1)) * ((2 * a - 1)‼ * (2 * b - 1)‼ * (a + b).choose a) := by
            ring
        _ ≤ ((2 * (a + b) + 1) * (a + 1)) * (2 * (a + b) - 1)‼ :=
            Nat.mul_le_mul hineq ih
        _ = (a + 1) * ((2 * (a + b) + 1) * (2 * (a + b) - 1)‼) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos a)

/-- Vandermonde lower bound: `C(n₁, k₁) * C(n₂, k₂) ≤ C(n₁ + n₂, k₁ + k₂)`. -/
private theorem choose_mul_choose_le_choose_add (n₁ n₂ k₁ k₂ : ℕ) :
    n₁.choose k₁ * n₂.choose k₂ ≤ (n₁ + n₂).choose (k₁ + k₂) := by
  rw [Nat.add_choose_eq]
  have hmem : (k₁, k₂) ∈ Finset.antidiagonal (k₁ + k₂) :=
    Finset.mem_antidiagonal.mpr rfl
  exact Finset.single_le_sum (f := fun p : ℕ × ℕ ↦ n₁.choose p.1 * n₂.choose p.2)
    (fun _ _ ↦ Nat.zero_le _) hmem

/-- Monotonicity of binomial coefficients on the lower half: for `2 ≤ s` and `2 * s ≤ r`,
`C(r, 2) ≤ C(r, s)`. -/
private theorem choose_two_le_choose {r s : ℕ} (hs : 2 ≤ s) (hle : 2 * s ≤ r) :
    r.choose 2 ≤ r.choose s := by
  induction s with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hs with h2 | hgt
    · have : k + 1 = 2 := by omega
      rw [this]
    · have hk2 : 2 ≤ k := by omega
      have hstep : r.choose k ≤ r.choose (k + 1) := by
        have h := Nat.choose_succ_right_eq r k
        have hle' : k + 1 ≤ r - k := by omega
        have hmul : (k + 1) * r.choose k ≤ (r - k) * r.choose k :=
          Nat.mul_le_mul_right _ hle'
        rw [mul_comm (r - k), ← h] at hmul
        exact Nat.le_of_mul_le_mul_left (by linarith) (Nat.succ_pos k)
      exact (ih hk2 (by omega)).trans hstep

/-- Number of configurations that match a subset `S : Finset (Fin n)` internally and its
complement `Sᶜ` internally. -/
private theorem card_config_respecting_cut {n Δ : ℕ} (S : Finset (Fin n))
    (heven_S : Even (Δ * S.card)) (heven_all : Even (Δ * n)) :
    (Finset.univ.filter fun C : Config n Δ ↦
      ∀ u ∈ S, ∀ i : Fin Δ, (C.val (u, i)).1 ∈ S).card =
      (Δ * S.card - 1)‼ * (Δ * (n - S.card) - 1)‼ := by
  classical
  let A := {p : Fin n × Fin Δ // p.1 ∈ S}
  let B := {p : Fin n × Fin Δ // p.1 ∉ S}
  have hcardA : Fintype.card A = Δ * S.card := by
    have h1 : Fintype.card A = (S ×ˢ (Finset.univ : Finset (Fin Δ))).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext ⟨u, i⟩
      simp
    rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hcardB : Fintype.card B = Δ * (n - S.card) := by
    have h1 : Fintype.card B = (Sᶜ ×ˢ (Finset.univ : Finset (Fin Δ))).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext ⟨u, i⟩
      simp
    rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_compl,
      Fintype.card_fin, mul_comm]
  obtain ⟨a, ha⟩ := heven_S
  have heven_B : Even (Δ * (n - S.card)) := by
    obtain ⟨m, hm⟩ := heven_all
    have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
    refine ⟨m - a, ?_⟩
    rw [Nat.mul_sub]
    omega
  obtain ⟨b, hb⟩ := heven_B
  have hA : Fintype.card (TauCeti.PerfectMatching A) = (Δ * S.card - 1)‼ := by
    have h := TauCeti.card_perfectMatching A (m := a) (by omega)
    have : 2 * a = Δ * S.card := by omega
    simpa [this] using h
  have hB : Fintype.card (TauCeti.PerfectMatching B) = (Δ * (n - S.card) - 1)‼ := by
    have h := TauCeti.card_perfectMatching B (m := b) (by omega)
    have : 2 * b = Δ * (n - S.card) := by omega
    simpa [this] using h
  rw [← hA, ← hB, ← Fintype.card_prod]
  let glue (MA : TauCeti.PerfectMatching A) (MB : TauCeti.PerfectMatching B) : Config n Δ :=
    TauCeti.PerfectMatching.ofInvolutive
      (f := fun p ↦ if hp : p.1 ∈ S then (MA.val ⟨p, hp⟩).1 else (MB.val ⟨p, hp⟩).1)
      (fun p ↦ by
        by_cases hp : p.1 ∈ S
        · simp only [dite_eq_left hp]
          have hmem : (MA.val ⟨p, hp⟩).1.1 ∈ S := (MA.val ⟨p, hp⟩).2
          rw [dite_eq_left hmem]
          exact congrArg Subtype.val (MA.apply_apply ⟨p, hp⟩)
        · simp only [dite_eq_right hp]
          have hmem : (MB.val ⟨p, hp⟩).1.1 ∉ S := (MB.val ⟨p, hp⟩).2
          rw [dite_eq_right hmem]
          exact congrArg Subtype.val (MB.apply_apply ⟨p, hp⟩))
      (fun p h ↦ by
        by_cases hp : p.1 ∈ S
        · rw [dite_eq_left hp] at h
          exact MA.apply_ne ⟨p, hp⟩ (Subtype.ext h)
        · rw [dite_eq_right hp] at h
          exact MB.apply_ne ⟨p, hp⟩ (Subtype.ext h))
  have hglue_val : ∀ MA MB p, (glue MA MB).val p =
      if hp : p.1 ∈ S then (MA.val ⟨p, hp⟩).1 else (MB.val ⟨p, hp⟩).1 := fun MA MB p ↦
    TauCeti.PerfectMatching.ofInvolutive_apply _ _ p
  let splitA (C : Config n Δ) (hC : C ∈ Finset.univ.filter fun C : Config n Δ ↦
      ∀ u ∈ S, ∀ i : Fin Δ, (C.val (u, i)).1 ∈ S) : TauCeti.PerfectMatching A :=
    TauCeti.PerfectMatching.ofInvolutive
      (f := fun p ↦ ⟨C.val p.1, (Finset.mem_filter.mp hC).2 p.1.1 p.2 p.1.2⟩)
      (fun p ↦ Subtype.ext (C.apply_apply p.1))
      (fun p h ↦ C.apply_ne p.1 (congrArg Subtype.val h))
  let splitB (C : Config n Δ) (hC : C ∈ Finset.univ.filter fun C : Config n Δ ↦
      ∀ u ∈ S, ∀ i : Fin Δ, (C.val (u, i)).1 ∈ S) : TauCeti.PerfectMatching B :=
    TauCeti.PerfectMatching.ofInvolutive
      (f := fun p ↦ ⟨C.val p.1, fun hmem ↦ by
        have hback := (Finset.mem_filter.mp hC).2 (C.val p.1).1 hmem (C.val p.1).2
        have hpair : ((C.val p.1).1, (C.val p.1).2) = C.val p.1 := rfl
        rw [hpair, C.apply_apply] at hback
        exact p.2 hback⟩)
      (fun p ↦ Subtype.ext (C.apply_apply p.1))
      (fun p h ↦ C.apply_ne p.1 (congrArg Subtype.val h))
  have hsplitA_val : ∀ C hC (p : A), ((splitA C hC).val p).1 = C.val p.1 := fun C hC p ↦
    congrArg Subtype.val (TauCeti.PerfectMatching.ofInvolutive_apply _ _ p)
  have hsplitB_val : ∀ C hC (p : B), ((splitB C hC).val p).1 = C.val p.1 := fun C hC p ↦
    congrArg Subtype.val (TauCeti.PerfectMatching.ofInvolutive_apply _ _ p)
  have hglue_mem : ∀ MA MB, glue MA MB ∈ Finset.univ.filter fun C : Config n Δ ↦
      ∀ u ∈ S, ∀ i : Fin Δ, (C.val (u, i)).1 ∈ S := fun MA MB ↦ by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun u hu i ↦ ?_⟩
    rw [hglue_val, dite_eq_left hu]
    exact (MA.val ⟨(u, i), hu⟩).2
  let equiv : TauCeti.PerfectMatching A × TauCeti.PerfectMatching B ≃
      { C : Config n Δ // C ∈ Finset.univ.filter fun C : Config n Δ ↦
        ∀ u ∈ S, ∀ i : Fin Δ, (C.val (u, i)).1 ∈ S } :=
    { toFun := fun ⟨MA, MB⟩ ↦ ⟨glue MA MB, hglue_mem MA MB⟩
      invFun := fun ⟨C, hC⟩ ↦ (splitA C hC, splitB C hC)
      left_inv := fun ⟨MA, MB⟩ ↦ by
        apply Prod.ext
        · apply TauCeti.PerfectMatching.ext
          intro ⟨p, hp⟩
          apply Subtype.ext
          dsimp only
          rw [hsplitA_val (glue MA MB) (hglue_mem MA MB), hglue_val, dite_eq_left hp]
        · apply TauCeti.PerfectMatching.ext
          intro ⟨p, hp⟩
          apply Subtype.ext
          dsimp only
          rw [hsplitB_val (glue MA MB) (hglue_mem MA MB), hglue_val, dite_eq_right hp]
      right_inv := fun ⟨C, hC⟩ ↦ by
        apply Subtype.ext
        apply TauCeti.PerfectMatching.ext
        intro p
        dsimp only
        rw [hglue_val]
        by_cases hp : p.1 ∈ S
        · rw [dite_eq_left hp, hsplitA_val C hC]
        · rw [dite_eq_right hp, hsplitB_val C hC] }
  exact ((Fintype.card_congr equiv).trans (Fintype.card_coe _)).symm

/-- If `C.toSimpleGraph` is disconnected (`n ≥ 2`), there exists a vertex subset `S` with
`1 ≤ S.card ≤ n / 2` that has no edges leaving `S` (and `Even (Δ * S.card)`). -/
private theorem exists_closed_cut_of_not_connected {n Δ : ℕ} (hn : 2 ≤ n) {C : Config n Δ}
    (hnc : ¬ C.toSimpleGraph.Connected) :
    ∃ S : Finset (Fin n), 1 ≤ S.card ∧ S.card ≤ n / 2 ∧ Even (Δ * S.card) ∧
      ∀ u ∈ S, ∀ i : Fin Δ, (C.val (u, i)).1 ∈ S := by
  classical
  let v₀ : Fin n := ⟨0, by omega⟩
  let A : Finset (Fin n) := Finset.univ.filter fun u ↦ C.toSimpleGraph.Reachable v₀ u
  have hv₀ : v₀ ∈ A := by simp [A]
  have hA_ne_univ : A ≠ Finset.univ := by
    intro huniv
    apply hnc
    have hpre : C.toSimpleGraph.Preconnected := fun x y ↦ by
      have hx : C.toSimpleGraph.Reachable v₀ x := by
        have : x ∈ A := huniv ▸ Finset.mem_univ x
        exact (Finset.mem_filter.mp this).2
      have hy : C.toSimpleGraph.Reachable v₀ y := by
        have : y ∈ A := huniv ▸ Finset.mem_univ y
        exact (Finset.mem_filter.mp this).2
      exact hx.symm.trans hy
    have : Nonempty (Fin n) := ⟨v₀⟩
    exact ⟨hpre⟩
  have hA_closed : ∀ u ∈ A, ∀ i : Fin Δ, (C.val (u, i)).1 ∈ A := by
    intro u hu i
    have hru : C.toSimpleGraph.Reachable v₀ u := (Finset.mem_filter.mp hu).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases heq : (C.val (u, i)).1 = u
    · rwa [heq]
    · have hadj : C.toSimpleGraph.Adj u (C.val (u, i)).1 :=
        (Config.toSimpleGraph_adj_iff C).mpr ⟨Ne.symm heq, i, rfl⟩
      exact hru.trans hadj.reachable
  have hAc_closed : ∀ u ∈ Aᶜ, ∀ i : Fin Δ, (C.val (u, i)).1 ∈ Aᶜ := by
    intro u hu i
    rw [Finset.mem_compl]
    intro hmem
    have hback := hA_closed (C.val (u, i)).1 hmem (C.val (u, i)).2
    have hpair : ((C.val (u, i)).1, (C.val (u, i)).2) = C.val (u, i) := rfl
    rw [hpair, C.apply_apply] at hback
    exact (Finset.mem_compl.mp hu) hback
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
  have hAc_pos : 1 ≤ Aᶜ.card := by
    have hlt : A.card < n := by
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hA_ne_univ)
      simpa using this
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  have heven_of_closed : ∀ S : Finset (Fin n),
      (∀ u ∈ S, ∀ i : Fin Δ, (C.val (u, i)).1 ∈ S) → Even (Δ * S.card) := by
    intro S hS
    let T := {p : Fin n × Fin Δ // p.1 ∈ S}
    let M : TauCeti.PerfectMatching T := TauCeti.PerfectMatching.ofInvolutive
      (f := fun p ↦ ⟨C.val p.1, hS p.1.1 p.2 p.1.2⟩)
      (fun p ↦ Subtype.ext (C.apply_apply p.1))
      (fun p h ↦ C.apply_ne p.1 (congrArg Subtype.val h))
    have hev := TauCeti.even_card_of_nonempty_perfectMatching (α := T) ⟨M⟩
    have hcardT : Fintype.card T = Δ * S.card := by
      have h1 : Fintype.card T = (S ×ˢ (Finset.univ : Finset (Fin Δ))).card := by
        rw [Fintype.card_subtype]
        congr 1
        ext ⟨u, i⟩
        simp
      rw [h1, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    rwa [hcardT] at hev
  by_cases hle : A.card ≤ n / 2
  · exact ⟨A, hA_pos, hle, heven_of_closed A hA_closed, hA_closed⟩
  · refine ⟨Aᶜ, hAc_pos, ?_, heven_of_closed Aᶜ hAc_closed, hAc_closed⟩
    rw [Finset.card_compl, Fintype.card_fin]
    omega

/-- **Asymptotic connectivity of random `Δ`-regular configurations (`Δ ≥ 3`)**:
for every `Δ ≥ 3`, `n ≥ 4`, and `Even (Δ * n)`, the probability that `C.toSimpleGraph` is
disconnected is at most `10 / n`. -/
theorem prob_config_disconnected_le {n Δ : ℕ}
    (hΔ : 3 ≤ Δ) (hn : 4 ≤ n) (heven : Even (Δ * n)) [Nonempty (Config n Δ)] :
    ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
      {C | ¬ C.toSimpleGraph.Connected}).toReal ≤ 10 / (n : ℝ) := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  obtain ⟨m, hm⟩ := heven
  have hm_eq : 2 * m = Δ * n := by omega
  have htot : Fintype.card (Config n Δ) = (2 * m - 1)‼ := by
    rw [card_config ⟨m, hm⟩, hm_eq]
  have htot_pos : (0 : ℝ) < ((2 * m - 1)‼ : ℝ) := Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  set r : ℕ := m - n
  have hr_ge : n ≤ 2 * r := by
    have : 3 * n ≤ Δ * n := Nat.mul_le_mul_right n hΔ
    omega
  have hr2 : 2 ≤ r := by omega
  let cuts : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S : Finset (Fin n) ↦
      1 ≤ S.card ∧ S.card ≤ n / 2 ∧ Even (Δ * S.card)
  have hsub :
      (Finset.univ.filter fun C : Config n Δ ↦ C ∈ {C | ¬ C.toSimpleGraph.Connected}) ⊆
        cuts.biUnion fun S ↦
          Finset.univ.filter fun C : Config n Δ ↦ ∀ u ∈ S, ∀ i : Fin Δ, (C.val (u, i)).1 ∈ S := by
    intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hC
    obtain ⟨S, h1, h2, hev, hcl⟩ := exists_closed_cut_of_not_connected (by omega) hC
    exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, hev⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl⟩⟩
  have hbound_cuts :
      ((Finset.univ.filter fun C : Config n Δ ↦
        C ∈ {C | ¬ C.toSimpleGraph.Connected}).card : ℝ) / (Fintype.card (Config n Δ) : ℝ) ≤
      ∑ k ∈ (Finset.Icc 1 (n / 2)).filter (fun k ↦ Even (Δ * k)),
        ((n.choose k : ℝ) * ((Δ * k - 1)‼ * (Δ * (n - k) - 1)‼ : ℝ)) / ((2 * m - 1)‼ : ℝ) := by
    rw [htot, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ htot_pos.le
    have hcard_le :
        (Finset.univ.filter fun C : Config n Δ ↦ C ∈ {C | ¬ C.toSimpleGraph.Connected}).card ≤
          ∑ S ∈ cuts, (Δ * S.card - 1)‼ * (Δ * (n - S.card) - 1)‼ := by
      calc _ ≤ (cuts.biUnion fun S ↦ Finset.univ.filter fun C : Config n Δ ↦
              ∀ u ∈ S, ∀ i : Fin Δ, (C.val (u, i)).1 ∈ S).card := Finset.card_le_card hsub
        _ ≤ ∑ S ∈ cuts, (Finset.univ.filter fun C : Config n Δ ↦
              ∀ u ∈ S, ∀ i : Fin Δ, (C.val (u, i)).1 ∈ S).card := Finset.card_biUnion_le
        _ = ∑ S ∈ cuts, (Δ * S.card - 1)‼ * (Δ * (n - S.card) - 1)‼ := by
            refine Finset.sum_congr rfl fun S hS ↦ ?_
            exact card_config_respecting_cut S (Finset.mem_filter.mp hS).2.2.2 ⟨m, hm⟩
    have hgroup :
        ∑ S ∈ cuts, (Δ * S.card - 1)‼ * (Δ * (n - S.card) - 1)‼ =
          ∑ k ∈ (Finset.Icc 1 (n / 2)).filter (fun k ↦ Even (Δ * k)),
            n.choose k * ((Δ * k - 1)‼ * (Δ * (n - k) - 1)‼) := by
      have hmaps : ∀ S ∈ cuts, S.card ∈ (Finset.Icc 1 (n / 2)).filter (fun k ↦ Even (Δ * k)) := by
        intro S hS
        obtain ⟨h1, h2, hev⟩ := (Finset.mem_filter.mp hS).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hev⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have heq_f : cuts.filter (fun S ↦ S.card = k) =
          Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
        ext S
        simp only [cuts, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_univ]
        obtain ⟨hk_icc, hkev⟩ := Finset.mem_filter.mp hk
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk_icc
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨h ▸ h1, h ▸ h2, h ▸ hkev⟩, h⟩⟩
      calc ∑ S ∈ cuts.filter (fun S ↦ S.card = k), (Δ * S.card - 1)‼ * (Δ * (n - S.card) - 1)‼
          = ∑ _S ∈ cuts.filter (fun S ↦ S.card = k), (Δ * k - 1)‼ * (Δ * (n - k) - 1)‼ :=
            Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
        _ = (cuts.filter (fun S ↦ S.card = k)).card * ((Δ * k - 1)‼ * (Δ * (n - k) - 1)‼) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = n.choose k * ((Δ * k - 1)‼ * (Δ * (n - k) - 1)‼) := by
            rw [heq_f, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hcard_le.trans_eq hgroup
  refine hbound_cuts.trans ?_
  have hterm_le : ∀ k ∈ (Finset.Icc 1 (n / 2)).filter (fun k ↦ Even (Δ * k)),
      ((n.choose k : ℝ) * ((Δ * k - 1)‼ * (Δ * (n - k) - 1)‼ : ℝ)) / ((2 * m - 1)‼ : ℝ) ≤
        1 / ((r.choose (Δ * k / 2 - k) : ℕ) : ℝ) := by
    intro k hk
    obtain ⟨hk_icc, ⟨a, ha⟩⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk_icc
    have ha_eq : Δ * k = 2 * a := by omega
    have ha_div : Δ * k / 2 = a := by omega
    set b : ℕ := m - a
    have hab : a + b = m := by
      have : 2 * a ≤ 2 * m := by
        rw [← ha_eq, hm_eq]
        exact Nat.mul_le_mul_left Δ (by omega)
      omega
    have hb_eq : Δ * (n - k) = 2 * b := by
      rw [Nat.mul_sub]
      omega
    have hs_le_r : a - k ≤ r := by
      have h1 : 2 * (a - k) = (Δ - 2) * k := by rw [Nat.sub_mul]; omega
      have h2 : 2 * r = (Δ - 2) * n := by rw [Nat.sub_mul]; omega
      have h3 : (Δ - 2) * k ≤ (Δ - 2) * n := Nat.mul_le_mul_left (Δ - 2) (by omega)
      omega
    have hchoose_pos : 0 < r.choose (a - k) := Nat.choose_pos hs_le_r
    have hvand : n.choose k * r.choose (a - k) ≤ m.choose a := by
      have h1 : n + r = m := by omega
      have h2 : k + (a - k) = a := by
        have : 2 * k ≤ 2 * a := by
          have : 3 * k ≤ Δ * k := Nat.mul_le_mul_right k hΔ
          omega
        omega
      simpa [h1, h2] using choose_mul_choose_le_choose_add n r k (a - k)
    have hdf := doubleFactorial_mul_choose_le b a
    rw [hab] at hdf
    have hnat : n.choose k * ((Δ * k - 1)‼ * (Δ * (n - k) - 1)‼) * r.choose (a - k) ≤
        (2 * m - 1)‼ := by
      rw [ha_eq, hb_eq]
      calc n.choose k * ((2 * a - 1)‼ * (2 * b - 1)‼) * r.choose (a - k)
          = (2 * a - 1)‼ * (2 * b - 1)‼ * (n.choose k * r.choose (a - k)) := by ring
        _ ≤ (2 * a - 1)‼ * (2 * b - 1)‼ * m.choose a := Nat.mul_le_mul_left _ hvand
        _ ≤ (2 * m - 1)‼ := hdf
    rw [ha_div, div_le_div_iff₀ htot_pos (Nat.cast_pos.mpr hchoose_pos), one_mul]
    exact_mod_cast hnat
  calc ∑ k ∈ (Finset.Icc 1 (n / 2)).filter (fun k ↦ Even (Δ * k)),
        ((n.choose k : ℝ) * ((Δ * k - 1)‼ * (Δ * (n - k) - 1)‼ : ℝ)) / ((2 * m - 1)‼ : ℝ)
      ≤ ∑ k ∈ (Finset.Icc 1 (n / 2)).filter (fun k ↦ Even (Δ * k)),
          1 / ((r.choose (Δ * k / 2 - k) : ℕ) : ℝ) := Finset.sum_le_sum hterm_le
    _ ≤ 10 / (n : ℝ) := by
      set K := (Finset.Icc 1 (n / 2)).filter (fun k ↦ Even (Δ * k))
      let K₁ := K.filter fun k ↦ Δ * k / 2 - k = 1
      let K₂ := K.filter fun k ↦ 2 ≤ Δ * k / 2 - k
      have hK_sub : K ⊆ K₁ ∪ K₂ := by
        intro k hk
        obtain ⟨hk_icc, ⟨a, ha⟩⟩ := Finset.mem_filter.mp hk
        obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk_icc
        have hs1 : 1 ≤ Δ * k / 2 - k := by
          by_cases hk_one : k = 1
          · subst hk_one
            rw [mul_one] at ha ⊢
            omega
          · have : 3 * k ≤ Δ * k := Nat.mul_le_mul_right k hΔ
            omega
        rcases eq_or_lt_of_le hs1 with h1 | hgt
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk, h1.symm⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, by omega⟩)
      have hsum_split :
          ∑ k ∈ K, 1 / ((r.choose (Δ * k / 2 - k) : ℕ) : ℝ) ≤
            (∑ k ∈ K₁, 1 / ((r.choose (Δ * k / 2 - k) : ℕ) : ℝ)) +
              (∑ k ∈ K₂, 1 / ((r.choose (Δ * k / 2 - k) : ℕ) : ℝ)) := by
        have hdisj : Disjoint K₁ K₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
        calc ∑ k ∈ K, 1 / ((r.choose (Δ * k / 2 - k) : ℕ) : ℝ)
            ≤ ∑ k ∈ K₁ ∪ K₂, 1 / ((r.choose (Δ * k / 2 - k) : ℕ) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hK_sub fun _ _ _ ↦ by positivity
          _ = _ := Finset.sum_union hdisj
      have hK₁_card : K₁.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro k₁ hk₁ k₂ hk₂
        have he1 := (Finset.mem_filter.mp hk₁).2
        have he2 := (Finset.mem_filter.mp hk₂).2
        obtain ⟨a₁, ha₁⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hk₁).1).2
        obtain ⟨a₂, ha₂⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hk₂).1).2
        have h1 : (Δ - 2) * k₁ = 2 := by
          have : Δ * k₁ / 2 = a₁ := by omega
          rw [Nat.sub_mul]; omega
        have h2 : (Δ - 2) * k₂ = 2 := by
          have : Δ * k₂ / 2 = a₂ := by omega
          rw [Nat.sub_mul]; omega
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < Δ - 2) (h1.trans h2.symm)
      have hS₁ : ∑ k ∈ K₁, 1 / ((r.choose (Δ * k / 2 - k) : ℕ) : ℝ) ≤ 2 / (n : ℝ) := by
        calc ∑ k ∈ K₁, 1 / ((r.choose (Δ * k / 2 - k) : ℕ) : ℝ)
            ≤ ∑ _k ∈ K₁, 2 / (n : ℝ) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [(Finset.mem_filter.mp hk).2, Nat.choose_one_right]
              rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by positivity)]
              have : (n : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hr_ge
              linarith
          _ = (K₁.card : ℝ) * (2 / (n : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 1 * (2 / (n : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hK₁_card) (by positivity)
          _ = 2 / (n : ℝ) := one_mul _
      have hK₂_card : K₂.card ≤ n / 2 := by
        calc K₂.card ≤ K.card := Finset.card_filter_le _ _
          _ ≤ (Finset.Icc 1 (n / 2)).card := Finset.card_filter_le _ _
          _ = n / 2 := by simp
      have hS₂ : ∑ k ∈ K₂, 1 / ((r.choose (Δ * k / 2 - k) : ℕ) : ℝ) ≤ 8 / (n : ℝ) := by
        have hch2_pos : 0 < r.choose 2 := Nat.choose_pos hr2
        have hch2_val : 2 * r.choose 2 = r * (r - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd]
        calc ∑ k ∈ K₂, 1 / ((r.choose (Δ * k / 2 - k) : ℕ) : ℝ)
            ≤ ∑ _k ∈ K₂, 1 / ((r.choose 2 : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hge2 := (Finset.mem_filter.mp hk).2
              have hkK := (Finset.mem_filter.mp hk).1
              obtain ⟨hk_icc, ⟨a, ha⟩⟩ := Finset.mem_filter.mp hkK
              obtain ⟨_, hk_half⟩ := Finset.mem_Icc.mp hk_icc
              have h2s : 2 * (Δ * k / 2 - k) ≤ r := by
                have h1 : Δ * k / 2 = a := by omega
                have h2 : 2 * (a - k) = (Δ - 2) * k := by rw [Nat.sub_mul]; omega
                have h3 : 2 * r = (Δ - 2) * n := by rw [Nat.sub_mul]; omega
                have h4 : 2 * k ≤ n := by omega
                have h5 : (Δ - 2) * (2 * k) ≤ (Δ - 2) * n := Nat.mul_le_mul_left (Δ - 2) h4
                have h6 : (Δ - 2) * (2 * k) = 2 * ((Δ - 2) * k) := by ring
                omega
              have hle_ch := choose_two_le_choose hge2 h2s
              exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hch2_pos) (by exact_mod_cast hle_ch)
          _ = (K₂.card : ℝ) * (1 / ((r.choose 2 : ℕ) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((n / 2 : ℕ) : ℝ) * (1 / ((r.choose 2 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hK₂_card) (by positivity)
          _ ≤ 8 / (n : ℝ) := by
              rw [mul_one_div, div_le_div_iff₀ (Nat.cast_pos.mpr hch2_pos) (by positivity)]
              have hn2 : (2 * (n / 2) : ℕ) ≤ n := Nat.mul_div_le n 2
              have hr_r1 : (n : ℝ) * (n : ℝ) ≤ 16 * ((r.choose 2 : ℕ) : ℝ) := by
                have hnat : n * n ≤ 16 * r.choose 2 := by
                  have h1 : 16 * r.choose 2 = 8 * (r * (r - 1)) := by omega
                  rw [h1]
                  have h2 : r ≤ 2 * (r - 1) := by omega
                  have h3 : 2 * r * (2 * r) ≤ 8 * (r * (r - 1)) := by nlinarith
                  have h4 : n * n ≤ 2 * r * (2 * r) := Nat.mul_le_mul hr_ge hr_ge
                  exact h4.trans h3
                exact_mod_cast hnat
              have hn2_r : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
                have : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
                linarith
              nlinarith
      calc ∑ k ∈ K, 1 / ((r.choose (Δ * k / 2 - k) : ℕ) : ℝ)
          ≤ (∑ k ∈ K₁, 1 / ((r.choose (Δ * k / 2 - k) : ℕ) : ℝ)) +
              (∑ k ∈ K₂, 1 / ((r.choose (Δ * k / 2 - k) : ℕ) : ℝ)) := hsum_split
        _ ≤ 2 / (n : ℝ) + 8 / (n : ℝ) := add_le_add hS₁ hS₂
        _ = 10 / (n : ℝ) := by ring

end Connectivity

/-! ### Sparse small subgraphs (Frieze–Karoński Lemma 11.12, `main.tex:789`) -/

section SparseSubgraphs

/-- Number of edges of `G` with both endpoints in `S`. -/
noncomputable def inducedEdgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ S).card

theorem inducedEdgeCount_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    inducedEdgeCount G S = (G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ S).card := by
  rfl

theorem inducedEdgeCount_congr_dec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) (S : Finset V) :
    @inducedEdgeCount V _ _ G d₁ S = @inducedEdgeCount V _ _ G d₂ S := by
  simp only [inducedEdgeCount_eq]
  congr 1
  ext e
  simp [SimpleGraph.mem_edgeFinset]

/-- **Frieze–Karoński Lemma 11.12 (`main.tex:789`)** in the configuration model:
for any fixed `k ≥ 1` and `Δ ≥ 3`, the probability that `C.toSimpleGraph` has a `k`-vertex set
spanning at least `k + 1` edges is `O(1 / n)`. -/
theorem prob_config_exists_dense_subgraph_le {k Δ : ℕ} (hk : 1 ≤ k) (hΔ : 3 ≤ Δ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {n : ℕ} [Nonempty (Config n Δ)],
      4 * (k + 1) ≤ Δ * n → Even (Δ * n) →
      ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
        {C | ∃ S : Finset (Fin n), S.card = k ∧
          k + 1 ≤ inducedEdgeCount C.toSimpleGraph S}).toReal ≤ C₀ / (n : ℝ) := by
  classical
  refine ⟨((2 * (Δ * k) ^ 2 / (Δ : ℝ)) ^ (k + 1) : ℝ), by positivity,
    fun {n} _ hn heven ↦ ?_⟩
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  obtain ⟨m, hm⟩ := heven
  have hm_eq : 2 * m = Δ * n := by omega
  have hr : k + 1 ≤ m := by omega
  have htot : Fintype.card (Config n Δ) = (2 * m - 1)‼ := by rw [card_config ⟨m, hm⟩, hm_eq]
  have htot_pos : (0 : ℝ) < ((2 * m - 1)‼ : ℝ) := Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  let Tup (S : Finset (Fin n)) :=
    (Finset.univ : Finset (Fin (k + 1) → (Fin n × Fin Δ) × (Fin n × Fin Δ))).filter fun f ↦
      (∀ i, (f i).1.1 ∈ S ∧ (f i).2.1 ∈ S) ∧
      (∀ i, (f i).1 ≠ (f i).2) ∧
      (∀ i j, i ≠ j → (f i).1 ≠ (f j).1 ∧ (f i).1 ≠ (f j).2 ∧
        (f i).2 ≠ (f j).1 ∧ (f i).2 ≠ (f j).2)
  have hS_bound : ∀ S : Finset (Fin n), S.card = k →
      (Finset.univ.filter fun C : Config n Δ ↦ k + 1 ≤ inducedEdgeCount C.toSimpleGraph S).card ≤
        (Δ * k) ^ (2 * (k + 1)) * (2 * (m - (k + 1)) - 1)‼ := by
    intro S hSk
    have hsub :
        (Finset.univ.filter fun C : Config n Δ ↦ k + 1 ≤ inducedEdgeCount C.toSimpleGraph S) ⊆
          (Tup S).biUnion fun f ↦
            Finset.univ.filter fun C : Config n Δ ↦ ∀ i : Fin (k + 1), C.val (f i).1 = (f i).2 := by
      intro C hC
      have hge := (Finset.mem_filter.mp hC).2
      obtain ⟨E₀, hE₀_sub, hE₀_card⟩ := Finset.exists_subset_card_eq hge
      let eEquiv : Fin (k + 1) ≃ E₀ := (Fintype.equivFinOfCardEq (by simp [hE₀_card])).symm
      have hreal : ∀ i : Fin (k + 1),
          ∃ p : Fin n × Fin Δ, p.1 ∈ S ∧ (C.val p).1 ∈ S ∧
            s(p.1, (C.val p).1) = (eEquiv i).1 := by
        intro i
        have hmem := hE₀_sub (eEquiv i).2
        simp only [Finset.mem_filter] at hmem
        obtain ⟨he, hboth⟩ := hmem
        generalize hval : (eEquiv i).1 = e at he hboth ⊢
        induction e using Sym2.ind with
        | _ u v =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            Config.toSimpleGraph_adj_iff] at he
          obtain ⟨_, j, hj⟩ := he
          refine ⟨(u, j), hboth u (Sym2.mem_mk_left u v), ?_, ?_⟩
          · rw [hj]; exact hboth v (Sym2.mem_mk_right u v)
          · rw [hj]
      let f : Fin (k + 1) → (Fin n × Fin Δ) × (Fin n × Fin Δ) := fun i ↦
        ((hreal i).choose, C.val (hreal i).choose)
      refine Finset.mem_biUnion.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ rfl⟩⟩
      · intro i; exact ⟨(hreal i).choose_spec.1, (hreal i).choose_spec.2.1⟩
      · intro i; exact (C.apply_ne _).symm
      · intro i j hij
        have hsym_ne : s((f i).1.1, (f i).2.1) ≠ s((f j).1.1, (f j).2.1) := by
          rw [(hreal i).choose_spec.2.2, (hreal j).choose_spec.2.2]
          exact fun h ↦ hij (eEquiv.injective (Subtype.ext h))
        refine ⟨fun h ↦ hsym_ne ?_, fun h ↦ hsym_ne ?_, fun h ↦ hsym_ne ?_, fun h ↦ hsym_ne ?_⟩
        · have h2 : (f i).2 = (f j).2 := by change C.val (f i).1 = C.val (f j).1; rw [h]
          rw [h, h2]
        · have h2 : (f i).2 = (f j).1 := by
            have := congrArg C.val h; change C.val (f i).1 = C.val (f j).2 at this
            simpa [f, C.apply_apply] using this
          rw [h, h2, Sym2.eq_swap]
        · have h2 : (f i).1 = (f j).2 := by
            have := congrArg C.val h; change C.val (f i).2 = C.val (f j).1 at this
            simpa [f, C.apply_apply] using this
          rw [h, h2, Sym2.eq_swap]
        · have h1 : (f i).1 = (f j).1 := C.val.injective h
          rw [h1, h]
    have hTup_card : (Tup S).card ≤ (Δ * k) ^ (2 * (k + 1)) := by
      let P : Finset (Fin n × Fin Δ) := S ×ˢ (Finset.univ : Finset (Fin Δ))
      have hP_card : P.card = Δ * k := by
        rw [Finset.card_product, hSk, Finset.card_univ, Fintype.card_fin, mul_comm]
      have hsubT : Tup S ⊆ Fintype.piFinset fun _ : Fin (k + 1) ↦ P ×ˢ P := by
        intro f hf
        rw [Fintype.mem_piFinset]
        intro i
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hf).2.1 i
        exact Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_univ _⟩,
           Finset.mem_product.mpr ⟨h2, Finset.mem_univ _⟩⟩
      calc (Tup S).card
          ≤ (Fintype.piFinset fun _ : Fin (k + 1) ↦ P ×ˢ P).card := Finset.card_le_card hsubT
        _ = (P.card * P.card) ^ (k + 1) := by
            rw [Fintype.card_piFinset]
            simp [Finset.card_product]
        _ = (Δ * k) ^ (2 * (k + 1)) := by rw [hP_card, ← sq, ← pow_mul]
    calc (Finset.univ.filter fun C : Config n Δ ↦ k + 1 ≤ inducedEdgeCount C.toSimpleGraph S).card
        ≤ ((Tup S).biUnion fun f ↦
            Finset.univ.filter fun C : Config n Δ ↦ ∀ i, C.val (f i).1 = (f i).2).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ f ∈ Tup S,
            (Finset.univ.filter fun C : Config n Δ ↦ ∀ i, C.val (f i).1 = (f i).2).card :=
          Finset.card_biUnion_le
      _ = ∑ _f ∈ Tup S, (2 * (m - (k + 1)) - 1)‼ := by
          refine Finset.sum_congr rfl fun f hf ↦ ?_
          obtain ⟨_, hne, hdisj⟩ := (Finset.mem_filter.mp hf).2
          exact card_perfectMatching_fixing_arcs (α := Fin n × Fin Δ) (r := k + 1) (m := m)
            (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]; omega) hr
            (fun i ↦ (f i).1) (fun i ↦ (f i).2) hne hdisj
      _ = (Tup S).card * (2 * (m - (k + 1)) - 1)‼ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (Δ * k) ^ (2 * (k + 1)) * (2 * (m - (k + 1)) - 1)‼ :=
          Nat.mul_le_mul_right _ hTup_card
  have hU_sub :
      (Finset.univ.filter fun C : Config n Δ ↦
        C ∈ {C | ∃ S : Finset (Fin n), S.card = k ∧
          k + 1 ≤ inducedEdgeCount C.toSimpleGraph S}) ⊆
      (Finset.powersetCard k (Finset.univ : Finset (Fin n))).biUnion fun S ↦
        Finset.univ.filter fun C : Config n Δ ↦ k + 1 ≤ inducedEdgeCount C.toSimpleGraph S := by
    intro C hC
    obtain ⟨S, hSk, hge⟩ := (Finset.mem_filter.mp hC).2
    exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩⟩
  have hcount :
      (Finset.univ.filter fun C : Config n Δ ↦
        C ∈ {C | ∃ S : Finset (Fin n), S.card = k ∧
          k + 1 ≤ inducedEdgeCount C.toSimpleGraph S}).card ≤
      n ^ k * ((Δ * k) ^ (2 * (k + 1)) * (2 * (m - (k + 1)) - 1)‼) := by
    calc _ ≤ ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).biUnion fun S ↦
            Finset.univ.filter fun C : Config n Δ ↦
              k + 1 ≤ inducedEdgeCount C.toSimpleGraph S).card :=
          Finset.card_le_card hU_sub
      _ ≤ ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            (Finset.univ.filter fun C : Config n Δ ↦
              k + 1 ≤ inducedEdgeCount C.toSimpleGraph S).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            ((Δ * k) ^ (2 * (k + 1)) * (2 * (m - (k + 1)) - 1)‼) :=
          Finset.sum_le_sum fun S hS ↦ hS_bound S (Finset.mem_powersetCard.mp hS).2
      _ = n.choose k * ((Δ * k) ^ (2 * (k + 1)) * (2 * (m - (k + 1)) - 1)‼) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
      _ ≤ n ^ k * ((Δ * k) ^ (2 * (k + 1)) * (2 * (m - (k + 1)) - 1)‼) := by
          refine Nat.mul_le_mul_right _ ?_
          calc n.choose k ≤ k ! * n.choose k := Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
            _ = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
            _ ≤ n ^ k := Nat.descFactorial_le_pow n k
  have hprod_ge : ((Δ * n : ℝ) / 2) ^ (k + 1) * ((2 * (m - (k + 1)) - 1)‼ : ℝ) ≤
      ((2 * m - 1)‼ : ℝ) := by
    have hfac := doubleFactorial_eq_prod_mul m hr
    rw [hfac, Nat.cast_mul, Nat.cast_prod]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc ((Δ * n : ℝ) / 2) ^ (k + 1)
        = ∏ _i : Fin (k + 1), ((Δ * n : ℝ) / 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ i : Fin (k + 1), ((2 * m - 2 * i.1 - 1 : ℕ) : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
          have h1 : Δ * n ≤ 2 * (2 * m - 2 * i.1 - 1) := by
            have := i.2; omega
          have h2 : (Δ * n : ℝ) ≤ 2 * ((2 * m - 2 * i.1 - 1 : ℕ) : ℝ) := by exact_mod_cast h1
          linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by nlinarith
    exact Nat.cast_pos.mpr this
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
  rw [htot]
  calc ((Finset.univ.filter fun C : Config n Δ ↦
          C ∈ {C | ∃ S : Finset (Fin n), S.card = k ∧
            k + 1 ≤ inducedEdgeCount C.toSimpleGraph S}).card : ℝ) / ((2 * m - 1)‼ : ℝ)
      ≤ ((n : ℝ) ^ k * (((Δ * k : ℝ) ^ (2 * (k + 1))) * ((2 * (m - (k + 1)) - 1)‼ : ℝ))) /
          ((2 * m - 1)‼ : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ htot_pos.le
        exact_mod_cast hcount
    _ ≤ ((n : ℝ) ^ k * (((Δ * k : ℝ) ^ (2 * (k + 1))) * ((2 * (m - (k + 1)) - 1)‼ : ℝ))) /
          (((Δ * n : ℝ) / 2) ^ (k + 1) * ((2 * (m - (k + 1)) - 1)‼ : ℝ)) := by
        refine div_le_div_of_nonneg_left (by positivity) ?_ hprod_ge
        exact mul_pos (pow_pos (by positivity) _) (Nat.cast_pos.mpr (Nat.doubleFactorial_pos _))
    _ = (2 * (Δ * k : ℝ) ^ 2 / (Δ : ℝ)) ^ (k + 1) / (n : ℝ) := by
        have hdf_ne : ((2 * (m - (k + 1)) - 1)‼ : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
        rw [← mul_assoc ((n : ℝ) ^ k), mul_div_mul_right _ _ hdf_ne, pow_mul, div_pow,
          mul_pow (Δ : ℝ) (n : ℝ), div_pow, mul_pow (2 : ℝ), pow_succ (n : ℝ) k]
        field_simp

end SparseSubgraphs

end Papers.arxiv_2112_04549
