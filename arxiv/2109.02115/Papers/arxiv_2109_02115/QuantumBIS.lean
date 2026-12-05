module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arinta Auza, Troy Lee, "On the query
   complexity of connectivity with global queries", arXiv:2109.02115,
   https://arxiv.org/abs/2109.02115. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02115.Defs
public import Papers.arxiv_2109_02115.Sampling
public import Papers.arxiv_2109_02115.MasterModel
public import Papers.arxiv_2109_02115.QuantumBelovs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Bipartite Independent Set (BIS) Algorithms (Section 5.3)

This module formalizes Corollary 14 (`cor_bipartite`) and Theorem 15 (`thm_bis`) of
Arinta Auza and Troy Lee, *"On the query complexity of connectivity with global queries"*
(`arXiv:2109.02115`, Section 5.3):

1. **Pullback and Majority-Vote Amplification**:
   Pulls back phase-query circuits along non-injective query maps (preserving exact query count)
   and amplifies success probability from $2 / 3$ to $1 - \delta$ in $O(\log(1 / \delta))$
   repetitions via `Cslib.Probability.PMF.iid_card_ge_le`.
2. **Corollary 14 (`cor_bipartite`)**:
   Simulates each master-model query $[A z]_{>0} \circ (1 - z)$ on a simple graph $G$ with error
   at most $1 / n^3$ in $O(\sqrt{n} \log n)$ bipartite independent set (BIS) queries.
3. **Theorem 15 (`thm_bis`)**:
   Compiles `masterSpanningForestAlg` with the amplified BIS subroutine into an
   $O(\sqrt{n} \log^5 n)$ quantum BIS spanning-forest algorithm succeeding with probability
   at least $4 / 5$.

## Main definitions

* `Papers.arxiv_2109_02115.BisQuery`
* `Papers.arxiv_2109_02115.bisOracle`
* `Papers.arxiv_2109_02115.mkBisQuery`
* `Papers.arxiv_2109_02115.bisMasterSub`
* `Papers.arxiv_2109_02115.bisSpanningForestAlg`

## Main results

* `Papers.arxiv_2109_02115.cor_bipartite` — Corollary 14 (`cor:bipartite`)
* `Papers.arxiv_2109_02115.thm_bis` — Theorem 15 (`thm:bis`)
-/

public section

namespace Papers.arxiv_2109_02115

open Finset Cslib.Quantum
open scoped ENNReal

/-! ### Pullback of phase-query circuits and majority-vote amplification -/

/-- Pull back a `phaseStep` quantum circuit along an arbitrary (possibly non-injective) query map
`g : ι₁ → ι₂`, preserving exact query count and measurement probabilities by storing the original
query index in the workspace `ι₁ × W`. -/
private lemma pullback_phaseCircuit {ι₁ ι₂ W O : Type} [Fintype ι₁] [Fintype ι₂] [Fintype W]
    [DecidableEq O] (g : ι₁ → ι₂) (q : ℕ)
    (U : ℕ → ValueState ι₁ Bool W →ₗᵢ[ℂ] ValueState ι₁ Bool W)
    (ψ₀ : ValueState ι₁ Bool W) (hψ₀ : ‖ψ₀‖ = 1) (dec : (ι₁ × Bool × W) → O) :
    ∃ (U' : ℕ → ValueState ι₂ Bool (ι₁ × W) →ₗᵢ[ℂ] ValueState ι₂ Bool (ι₁ × W))
      (ψ₀' : ValueState ι₂ Bool (ι₁ × W)) (_ : ‖ψ₀'‖ = 1)
      (dec' : (ι₂ × Bool × (ι₁ × W)) → O),
      ∀ (h : ι₂ → Bool) (target : O),
        measureProb (runValue Cslib.Quantum.phaseStep U' ψ₀' h q)
          (Finset.univ.filter fun p => dec' p = target) =
        measureProb (runValue Cslib.Quantum.phaseStep U ψ₀ (h ∘ g) q)
          (Finset.univ.filter fun p => dec p = target) := by
  classical
  let emb : (ι₁ × Bool × W) ↪ (ι₂ × Bool × (ι₁ × W)) :=
    { toFun := fun ⟨i, b, w⟩ => (g i, b, (i, w))
      inj' := fun ⟨i₁, b₁, w₁⟩ ⟨i₂, b₂, w₂⟩ heq => by
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨_, rfl, rfl, rfl⟩
        rfl }
  let ext : ValueState ι₁ Bool W →ₗᵢ[ℂ] ValueState ι₂ Bool (ι₁ × W) :=
    LinearIsometry.piLpExtendByZero 2 ℂ ℂ emb
  let liftStep (V : ValueState ι₁ Bool W →ₗᵢ[ℂ] ValueState ι₁ Bool W) :
      ValueState ι₂ Bool (ι₁ × W) →ₗᵢ[ℂ] ValueState ι₂ Bool (ι₁ × W) :=
    { toFun := fun ψ => WithLp.toLp 2 fun p =>
        if hp : p ∈ Set.range emb then
          (V (WithLp.toLp 2 fun q => ψ.ofLp (emb q))).ofLp hp.choose
        else ψ.ofLp p
      map_add' := fun ψ₁ ψ₂ => by
        ext p
        change (if hp : p ∈ Set.range emb then
            (V (WithLp.toLp 2 fun q => (ψ₁ + ψ₂).ofLp (emb q))).ofLp hp.choose
          else (ψ₁ + ψ₂).ofLp p) =
          (if hp : p ∈ Set.range emb then
            (V (WithLp.toLp 2 fun q => ψ₁.ofLp (emb q))).ofLp hp.choose
          else ψ₁.ofLp p) +
          (if hp : p ∈ Set.range emb then
            (V (WithLp.toLp 2 fun q => ψ₂.ofLp (emb q))).ofLp hp.choose
          else ψ₂.ofLp p)
        split_ifs with hp
        · exact congrArg (fun ξ : ValueState ι₁ Bool W => ξ.ofLp hp.choose)
            (map_add V (WithLp.toLp 2 fun q => ψ₁.ofLp (emb q))
              (WithLp.toLp 2 fun q => ψ₂.ofLp (emb q)))
        · rfl
      map_smul' := fun r ψ => by
        ext p
        change (if hp : p ∈ Set.range emb then
            (V (WithLp.toLp 2 fun q => (r • ψ).ofLp (emb q))).ofLp hp.choose
          else (r • ψ).ofLp p) =
          r * (if hp : p ∈ Set.range emb then
            (V (WithLp.toLp 2 fun q => ψ.ofLp (emb q))).ofLp hp.choose
          else ψ.ofLp p)
        split_ifs with hp
        · exact congrArg (fun ξ : ValueState ι₁ Bool W => ξ.ofLp hp.choose)
            (map_smul V r (WithLp.toLp 2 fun q => ψ.ofLp (emb q)))
        · rfl
      norm_map' := fun ψ => by
        let S : Finset (ι₂ × Bool × (ι₁ × W)) := Finset.univ.image emb
        have hmemS : ∀ p, p ∈ S ↔ p ∈ Set.range emb := fun p => by simp [S]
        have hsq : ‖(WithLp.toLp 2 fun p =>
            if hp : p ∈ Set.range emb then
              (V (WithLp.toLp 2 fun q => ψ.ofLp (emb q))).ofLp hp.choose
            else ψ.ofLp p : ValueState ι₂ Bool (ι₁ × W))‖ ^ 2 = ‖ψ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            ← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S]
          congr 1
          · rw [Finset.sum_image (fun a _ b _ hab => emb.injective hab),
              Finset.sum_image (fun a _ b _ hab => emb.injective hab)]
            have hlhs : ∑ q : ι₁ × Bool × W,
                ‖if hp : emb q ∈ Set.range emb then
                  (V (WithLp.toLp 2 fun q' => ψ.ofLp (emb q'))).ofLp hp.choose
                else ψ.ofLp (emb q)‖ ^ 2 =
                ‖V (WithLp.toLp 2 fun q' => ψ.ofLp (emb q'))‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun q _ => ?_
              have hmem : emb q ∈ Set.range emb := ⟨q, rfl⟩
              simp only [hmem, ↓reduceDIte, emb.injective hmem.choose_spec]
            rw [hlhs, V.norm_map, EuclideanSpace.norm_sq_eq]
          · refine Finset.sum_congr rfl fun p hp => ?_
            have hnot : p ∉ Set.range emb := by rw [← hmemS]; exact Finset.mem_compl.mp hp
            simp [hnot]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  have hlift_ext :
      ∀ (V : ValueState ι₁ Bool W →ₗᵢ[ℂ] ValueState ι₁ Bool W) (φ : ValueState ι₁ Bool W),
      liftStep V (ext φ) = ext (V φ) := by
    intro V φ
    ext p
    change (if hp : p ∈ Set.range emb then
        (V (WithLp.toLp 2 fun q => (ext φ).ofLp (emb q))).ofLp hp.choose
      else (ext φ).ofLp p) = (ext (V φ)).ofLp p
    by_cases hp : p ∈ Set.range emb
    · simp only [hp, ↓reduceDIte]
      have hslice : (WithLp.toLp 2 fun q => (ext φ).ofLp (emb q)) = φ := by
        ext q; exact emb.injective.extend_apply φ.ofLp 0 q
      rw [hslice]
      conv_rhs => rw [← hp.choose_spec]
      exact (emb.injective.extend_apply (V φ).ofLp 0 hp.choose).symm
    · simp only [hp, ↓reduceDIte]
      dsimp only [ext]
      rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hp,
        LinearIsometry.piLpExtendByZero_apply_eq_zero hp]
  have horacle_ext : ∀ (h : ι₂ → Bool) (φ : ValueState ι₁ Bool W),
      valueOracle Cslib.Quantum.phaseStep h (ext φ) =
        ext (valueOracle Cslib.Quantum.phaseStep (h ∘ g) φ) := by
    intro h φ
    ext ⟨j, b, ⟨i, w⟩⟩
    rw [valueOracle_apply, phaseStep_apply]
    by_cases hp : (j, b, (i, w)) ∈ Set.range emb
    · obtain ⟨⟨i', b', w'⟩, heq⟩ := hp
      change (g i', b', (i', w')) = (j, b, (i, w)) at heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl⟩
      have h1 := emb.injective.extend_apply φ.ofLp 0 (i', b', w')
      have h2 := emb.injective.extend_apply
        (valueOracle Cslib.Quantum.phaseStep (h ∘ g) φ).ofLp 0 (i', b', w')
      change (if (b' && h (g i')) = true then (-1 : ℂ) else 1) *
          Function.extend emb φ.ofLp 0 (emb (i', b', w')) =
        Function.extend emb (valueOracle Cslib.Quantum.phaseStep (h ∘ g) φ).ofLp 0
          (emb (i', b', w'))
      rw [h1, h2, valueOracle_apply, phaseStep_apply]
      rfl
    · dsimp only [ext]
      rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hp,
        LinearIsometry.piLpExtendByZero_apply_eq_zero hp, mul_zero]
  let U' : ℕ → ValueState ι₂ Bool (ι₁ × W) →ₗᵢ[ℂ] ValueState ι₂ Bool (ι₁ × W) :=
    fun t => liftStep (U t)
  have hrun : ∀ (h : ι₂ → Bool) (t : ℕ),
      runValue Cslib.Quantum.phaseStep U' (ext ψ₀) h t =
        ext (runValue Cslib.Quantum.phaseStep U ψ₀ (h ∘ g) t) := by
    intro h t
    induction t with
    | zero => exact hlift_ext (U 0) ψ₀
    | succ t ih => rw [runValue, runValue, ih, horacle_ext, hlift_ext]
  refine ⟨U', ext ψ₀, by rw [ext.norm_map, hψ₀], fun p => dec (p.2.2.1, p.2.1, p.2.2.2),
    fun h target => ?_⟩
  rw [hrun h q, measureProb, measureProb]
  let S₁ : Finset (ι₁ × Bool × W) := Finset.univ.filter fun p => dec p = target
  let S₂ : Finset (ι₂ × Bool × (ι₁ × W)) :=
    Finset.univ.filter fun p => dec (p.2.2.1, p.2.1, p.2.2.2) = target
  have hsub : S₁.image emb ⊆ S₂ := by
    intro p hp
    obtain ⟨⟨i, b, w⟩, hmem, rfl⟩ := Finset.mem_image.mp hp
    simp only [S₁, S₂, mem_filter, mem_univ, true_and] at hmem ⊢
    exact hmem
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ hab => emb.injective hab)]
    refine Finset.sum_congr rfl fun p _ => ?_
    change ‖Function.extend emb (runValue Cslib.Quantum.phaseStep U ψ₀ (h ∘ g) q).ofLp 0
        (emb p)‖ ^ 2 = _
    rw [emb.injective.extend_apply]
  · intro p hpS₂ hp
    have hnot : p ∉ Set.range emb := by
      rintro ⟨⟨i, b, w⟩, rfl⟩
      apply hp
      exact Finset.mem_image.mpr ⟨(i, b, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hpS₂).2⟩, rfl⟩
    dsimp only [ext]
    rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hnot]
    simp

/-- Execute a `QuantumQueryTree` `k` independent times, collecting all `k` outputs. -/
private noncomputable def repeatQTree {ι O : Type} [Fintype ι] :
    (k : ℕ) → QuantumQueryTree ι Bool Bool Cslib.Quantum.phaseStep O →
      QuantumQueryTree ι Bool Bool Cslib.Quantum.phaseStep (Fin k → O)
  | 0, _ => .leaf Fin.elim0
  | k + 1, t => t.bind fun a => (repeatQTree k t).bind fun rest => .leaf (Fin.cons a rest)

private lemma repeatQTree_queryBound {ι O : Type} [Fintype ι] {B : ℕ}
    (t : QuantumQueryTree ι Bool Bool Cslib.Quantum.phaseStep O) (ht : t.QueryBound B) :
    ∀ k : ℕ, (repeatQTree k t).QueryBound (k * B)
  | 0 => by simp [repeatQTree]
  | k + 1 => by
    have hmul : (k + 1) * B = B + (k * B + 0) := by ring
    rw [hmul, repeatQTree]
    exact QuantumQueryTree.queryBound_bind ht fun _ =>
      QuantumQueryTree.queryBound_bind (repeatQTree_queryBound t ht k) fun _ =>
        QuantumQueryTree.queryBound_leaf 0 _

private lemma repeatQTree_eval {ι O : Type} [Fintype ι]
    (t : QuantumQueryTree ι Bool Bool Cslib.Quantum.phaseStep O) (f : ι → Bool) :
    ∀ k : ℕ, (repeatQTree k t).eval f = Cslib.Probability.PMF.iid (t.eval f) k
  | 0 => by
    ext v
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    subst hv
    rw [repeatQTree, QuantumQueryTree.eval_leaf, PMF.pure_apply,
      Cslib.Probability.PMF.iid_apply]
    simp
  | k + 1 => by
    rw [repeatQTree, QuantumQueryTree.eval_bind]
    simp_rw [QuantumQueryTree.eval_bind, QuantumQueryTree.eval_leaf, repeatQTree_eval t f k]
    ext v
    rw [Cslib.Probability.PMF.iid_apply, Fin.prod_univ_succ, PMF.bind_apply,
      tsum_eq_single (v 0)]
    · rw [PMF.bind_apply, tsum_eq_single (Fin.tail v)]
      · have hcons : Fin.cons (v 0) (Fin.tail v) = v := Fin.cons_self_tail v
        rw [Cslib.Probability.PMF.iid_apply, PMF.pure_apply, hcons]
        simp
        rfl
      · intro w hw
        have hne : v ≠ Fin.cons (v 0) w := fun h => hw (by
          funext i
          have := congrFun h i.succ
          simpa [Fin.tail] using this.symm)
        simp [PMF.pure_apply, hne]
    · intro a ha
      have hzero : (Cslib.Probability.PMF.iid (t.eval f) k).bind
          (fun rest => PMF.pure (Fin.cons a rest)) v = 0 := by
        rw [PMF.bind_apply]
        refine tsum_eq_zero_iff.mpr fun rest => ?_
        have hne : v ≠ Fin.cons a rest := fun h => ha (by
          have := congrFun h 0; simpa using this.symm)
        simp [PMF.pure_apply, hne]
      rw [hzero, mul_zero]

/-- Strict majority decoder over `2 * r` trials: returns the unique element appearing strictly
more than `r` times if one exists, otherwise the default `d₀`. -/
private noncomputable def strictMajority {O : Type*} [DecidableEq O] (d₀ : O) {r : ℕ}
    (v : Fin (2 * r) → O) : O :=
  let : Decidable (∃ a : O, r < (Finset.univ.filter fun i => v i = a).card) :=
    Classical.propDecidable _
  if h : ∃ a : O, r < (Finset.univ.filter fun i => v i = a).card then h.choose else d₀

private lemma strictMajority_eq_of_lt {O : Type*} [DecidableEq O] (d₀ target : O) {r : ℕ}
    {v : Fin (2 * r) → O}
    (hlt : (Finset.univ.filter fun i => v i ≠ target).card < r) :
    strictMajority d₀ v = target := by
  classical
  have hgood : r < (Finset.univ.filter fun i => v i = target).card := by
    have hpart : (Finset.univ.filter fun i => v i = target).card +
        (Finset.univ.filter fun i => v i ≠ target).card = 2 * r := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * r))))
        (p := fun i => v i = target)
      simpa using this
    omega
  have hex : ∃ a : O, r < (Finset.univ.filter fun i => v i = a).card := ⟨target, hgood⟩
  unfold strictMajority
  simp only [hex, ↓reduceDIte]
  by_contra hne
  have hdisj : Disjoint (Finset.univ.filter fun i => v i = hex.choose)
      (Finset.univ.filter fun i => v i = target) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hle : (Finset.univ.filter fun i => v i = hex.choose).card +
      (Finset.univ.filter fun i => v i = target).card ≤ 2 * r := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact le_trans (Finset.card_le_univ _) (by simp)
  have hc := hex.choose_spec
  omega

/-- Majority-vote amplification of a single quantum phase-query circuit with success probability
at least `2 / 3` into an adaptive `QuantumQueryTree` with failure probability at most `δ`. -/
private noncomputable def amplifyPhaseCircuit {ι W O : Type} [Fintype ι] [Fintype W]
    [DecidableEq O] (d₀ : O) (q : ℕ)
    (U : ℕ → ValueState ι Bool W →ₗᵢ[ℂ] ValueState ι Bool W)
    (ψ₀ : ValueState ι Bool W) (hψ₀ : ‖ψ₀‖ = 1) (dec : (ι × Bool × W) → O) (r : ℕ) :
    QuantumQueryTree ι Bool Bool Cslib.Quantum.phaseStep O :=
  let single : QuantumQueryTree ι Bool Bool Cslib.Quantum.phaseStep O :=
    .runStep W q U ψ₀ hψ₀ fun p => .leaf (dec p)
  (repeatQTree (2 * r) single).bind fun v => .leaf (strictMajority d₀ v)

private lemma amplifyPhaseCircuit_queryBound {ι W O : Type} [Fintype ι] [Fintype W]
    [DecidableEq O] (d₀ : O) (q : ℕ)
    (U : ℕ → ValueState ι Bool W →ₗᵢ[ℂ] ValueState ι Bool W)
    (ψ₀ : ValueState ι Bool W) (hψ₀ : ‖ψ₀‖ = 1) (dec : (ι × Bool × W) → O) (r : ℕ) :
    (amplifyPhaseCircuit d₀ q U ψ₀ hψ₀ dec r).QueryBound (2 * r * q) := by
  unfold amplifyPhaseCircuit
  have hsingle : (QuantumQueryTree.runStep W q U ψ₀ hψ₀ fun p => .leaf (dec p) :
      QuantumQueryTree ι Bool Bool Cslib.Quantum.phaseStep O).QueryBound q := by
    rw [QuantumQueryTree.queryBound_runStep_iff]
    exact ⟨le_rfl, fun _ => QuantumQueryTree.queryBound_leaf _ _⟩
  simpa only [add_zero] using QuantumQueryTree.queryBound_bind
    (repeatQTree_queryBound _ hsingle (2 * r)) (fun _ => QuantumQueryTree.queryBound_leaf 0 _)

private lemma amplifyPhaseCircuit_err_le {ι W O : Type} [Fintype ι] [Fintype W]
    [DecidableEq O] (d₀ target : O) (q : ℕ)
    (U : ℕ → ValueState ι Bool W →ₗᵢ[ℂ] ValueState ι Bool W)
    (ψ₀ : ValueState ι Bool W) (hψ₀ : ‖ψ₀‖ = 1) (dec : (ι × Bool × W) → O) (r : ℕ)
    (f : ι → Bool)
    (hsucc : (2 / 3 : ℝ) ≤
      measureProb (runValue Cslib.Quantum.phaseStep U ψ₀ f q)
        (Finset.univ.filter fun p => dec p = target)) :
    ((amplifyPhaseCircuit d₀ q U ψ₀ hψ₀ dec r).eval f).toOuterMeasure {o | o ≠ target} ≤
      ENNReal.ofReal ((8 / 9 : ℝ) ^ r) := by
  classical
  let single : QuantumQueryTree ι Bool Bool Cslib.Quantum.phaseStep O :=
    .runStep W q U ψ₀ hψ₀ fun p => .leaf (dec p)
  have hsingle_err : ((single.eval f).map (fun o => decide (o ≠ target)) true).toReal ≤ 1 / 3 := by
    let ψ := runValue Cslib.Quantum.phaseStep U ψ₀ f q
    have hnorm : ‖ψ‖ = 1 := by rw [norm_runValue, hψ₀]
    have heval : single.eval f = (Cslib.Quantum.measure ψ hnorm).map dec := by
      simp [single, QuantumQueryTree.eval_runStep]
      rfl
    rw [heval, PMF.map_comp, PMF.map_apply, tsum_fintype]
    have hcompl : (∑ b : ι × Bool × W,
          @ite ℝ≥0∞ (true = ((fun o => decide (o ≠ target)) ∘ dec) b) (Classical.propDecidable _)
            (Cslib.Quantum.measure ψ hnorm b) 0) =
        ENNReal.ofReal (measureProb ψ (Finset.univ.filter fun p => dec p ≠ target)) := by
      rw [measureProb, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : dec p = target
      · simp [hp]
      · simp [hp, Cslib.Quantum.measure_apply]
    rw [hcompl, ENNReal.toReal_ofReal (measureProb_nonneg _ _)]
    have hsum1 : measureProb ψ (Finset.univ.filter fun p => dec p = target) +
        measureProb ψ (Finset.univ.filter fun p => dec p ≠ target) = 1 := by
      rw [measureProb, measureProb, ← Finset.sum_union]
      · have hunion : (Finset.univ.filter fun p : ι × Bool × W => dec p = target) ∪
            (Finset.univ.filter fun p => dec p ≠ target) = Finset.univ := by
          ext p; simp [em]
        rw [hunion]
        change measureProb ψ Finset.univ = 1
        rw [measureProb_univ, hnorm, one_pow]
      · rw [Finset.disjoint_left]
        intro p h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    linarith
  have hiid := Cslib.Probability.PMF.iid_card_ge_le
    (q := (single.eval f).map (fun o => decide (o ≠ target))) (ε := 1 / 3)
    hsingle_err (by norm_num) r
  have h89 : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ r = (8 / 9 : ℝ) ^ r := by norm_num
  rw [h89] at hiid
  have heval_amp : (amplifyPhaseCircuit d₀ q U ψ₀ hψ₀ dec r).eval f =
      (Cslib.Probability.PMF.iid (single.eval f) (2 * r)).map (strictMajority d₀) := by
    unfold amplifyPhaseCircuit
    rw [QuantumQueryTree.eval_bind, repeatQTree_eval]
    simp only [QuantumQueryTree.eval_leaf]
    rfl
  rw [heval_amp, PMF.toOuterMeasure_map_apply]
  have hsub : (strictMajority d₀) ⁻¹' {o | o ≠ target} ⊆
      (fun v : Fin (2 * r) → O => fun i => decide (v i ≠ target)) ⁻¹'
        {b | r ≤ (Finset.univ.filter fun i => b i = true).card} := by
    intro v hv
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hv ⊢
    by_contra hlt
    push Not at hlt
    have hlt' : (Finset.univ.filter fun i => v i ≠ target).card < r := by
      simpa using hlt
    exact hv (strictMajority_eq_of_lt d₀ target hlt')
  have hmono : (Cslib.Probability.PMF.iid (single.eval f) (2 * r)).toOuterMeasure
        (strictMajority d₀ ⁻¹' {o | o ≠ target}) ≤
      (Cslib.Probability.PMF.iid (single.eval f) (2 * r)).toOuterMeasure
        ((fun v : Fin (2 * r) → O => fun i => decide (v i ≠ target)) ⁻¹'
          {b | r ≤ (Finset.univ.filter fun i => b i = true).card}) :=
    (Cslib.Probability.PMF.iid (single.eval f) (2 * r)).toOuterMeasure.mono hsub
  have hmap_eq : (Cslib.Probability.PMF.iid (single.eval f) (2 * r)).toOuterMeasure
        ((fun v : Fin (2 * r) → O => fun i => decide (v i ≠ target)) ⁻¹'
          {b | r ≤ (Finset.univ.filter fun i => b i = true).card}) =
      (Cslib.Probability.PMF.iid ((single.eval f).map (fun o => decide (o ≠ target)))
        (2 * r)).toOuterMeasure {b | r ≤ (Finset.univ.filter fun i => b i = true).card} := by
    rw [← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.iid_map]
  rw [hmap_eq] at hmono
  have hne_top : ((Cslib.Probability.PMF.iid ((single.eval f).map (fun o => decide (o ≠ target)))
      (2 * r)).toOuterMeasure {b | r ≤ (Finset.univ.filter fun i => b i = true).card}) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
  exact le_trans hmono ((ENNReal.le_ofReal_iff_toReal_le hne_top (by positivity)).mpr hiid)

private lemma eight_ninths_pow_le {δ : ℝ} (hδ0 : 0 < δ) :
    (8 / 9 : ℝ) ^ (Nat.ceil (9 * Real.log (1 / δ))) ≤ δ := by
  have h1 : (8 / 9 : ℝ) ≤ Real.exp (-1 / 9 : ℝ) := by
    have := Real.add_one_le_exp (-1 / 9 : ℝ)
    linarith
  set k := Nat.ceil (9 * Real.log (1 / δ))
  have h2 : (8 / 9 : ℝ) ^ k ≤ (Real.exp (-1 / 9 : ℝ)) ^ k :=
    pow_le_pow_left₀ (by norm_num) h1 k
  have h3 : (Real.exp (-1 / 9 : ℝ)) ^ k = Real.exp ((k : ℝ) * (-1 / 9 : ℝ)) := by
    rw [← Real.exp_nat_mul]
  have hk_ge : 9 * Real.log (1 / δ) ≤ (k : ℝ) := Nat.le_ceil _
  have hexp_le : (k : ℝ) * (-1 / 9 : ℝ) ≤ Real.log δ := by
    have hlog : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
    rw [hlog] at hk_ge
    linarith
  calc (8 / 9 : ℝ) ^ k
      ≤ Real.exp ((k : ℝ) * (-1 / 9 : ℝ)) := h3 ▸ h2
    _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hexp_le
    _ = δ := Real.exp_log hδ0

/-! ### Bipartite Independent Set (BIS) Oracle, Corollary 14, and Theorem 15 -/

/-- A valid bipartite independent set (BIS) query: a pair of disjoint vertex subsets
`y, z ∈ {0, 1}^n`. -/
abbrev BisQuery (n : ℕ) : Type :=
  {p : (Fin n → Bool) × (Fin n → Bool) // ∀ i : Fin n, ¬ (p.1 i = true ∧ p.2 i = true)}

/-- Bipartite independent set (BIS) oracle for a simple graph $G$: given disjoint
$y, z \in \{0, 1\}^n$, returns `true` iff there is an edge between $y$ and $z$
(i.e. $[y^T A z]_{>0}$). -/
def bisOracle {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (q : BisQuery n) : Bool :=
  decide (∃ u v : Fin n, q.1.1 u = true ∧ q.1.2 v = true ∧ G.Adj u v)

/-- Construct the valid BIS query $(y \circ (1 - z), z)$ for any $y, z \in \{0, 1\}^n$. -/
def mkBisQuery {n : ℕ} (y z : Fin n → Bool) : BisQuery n :=
  ⟨(boolHadamard y (boolComplement z), z), fun i ⟨h1, h2⟩ => by
    simp only [boolHadamard_apply, boolComplement_apply, Bool.and_eq_true,
      Bool.not_eq_true'] at h1
    change z i = true at h2
    rw [h1.2] at h2
    exact Bool.noConfusion h2⟩

theorem bisOracle_mkBisQuery_eq_orQuery {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (y z : Fin n → Bool) :
    bisOracle G (mkBisQuery y z) =
      orQuery (masterQuery (WeightedGraph.ofSimpleGraph G).adjMatrix z) y := by
  apply Bool.eq_iff_iff.mpr
  rw [bisOracle, orQuery_apply, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨u, v, hu, hv, hadj⟩
    refine ⟨u, ?_, ?_⟩
    · cases hyu : y u
      · simp [mkBisQuery, boolHadamard_apply, hyu] at hu
      · rfl
    · rw [masterQuery_apply, boolHadamard_apply, boolComplement_apply]
      have hzu : z u = false := by
        cases h : z u
        · rfl
        · simp [mkBisQuery, boolHadamard_apply, boolComplement_apply, h] at hu
      rw [hzu, Bool.not_false, Bool.and_true, posIndicator_eq_true_iff]
      unfold Matrix.mulVec dotProduct
      simp only [boolToReal_apply]
      have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ (WeightedGraph.ofSimpleGraph G).adjMatrix u j * (if z j = true then 1 else 0) := by
        intro j _
        split_ifs
        · simpa using (WeightedGraph.ofSimpleGraph G).adjMatrix_nonneg u j
        · simp
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnonneg (Finset.mem_univ v))
      have hpos : 0 < (WeightedGraph.ofSimpleGraph G).adjMatrix u v := by
        rw [WeightedGraph.adjMatrix_pos_iff, WeightedGraph.ofSimpleGraph_supportGraph]
        exact hadj
      have hzv : z v = true := hv
      simpa [hzv] using hpos
  · rintro ⟨u, hyu, hmu⟩
    rw [masterQuery_apply, boolHadamard_apply, boolComplement_apply, Bool.and_eq_true,
      posIndicator_eq_true_iff] at hmu
    have hzu : z u = false := by
      cases h : z u
      · rfl
      · simp [h] at hmu
    have hpos : 0 < (WeightedGraph.ofSimpleGraph G).adjMatrix.mulVec (boolToReal z) u := hmu.1
    unfold Matrix.mulVec dotProduct at hpos
    simp only [boolToReal_apply] at hpos
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ (WeightedGraph.ofSimpleGraph G).adjMatrix u j * (if z j = true then 1 else 0) := by
      intro j _
      split_ifs
      · simpa using (WeightedGraph.ofSimpleGraph G).adjMatrix_nonneg u j
      · simp
    obtain ⟨v, _, hvpos⟩ := (Finset.sum_pos_iff_of_nonneg hnonneg).mp hpos
    have hzv : z v = true := by
      cases h : z v
      · simp [h] at hvpos
      · rfl
    have hadj : G.Adj u v := by
      rw [← WeightedGraph.ofSimpleGraph_supportGraph G, ← WeightedGraph.adjMatrix_pos_iff]
      simpa [hzv] using hvpos
    exact ⟨u, v,
      by simp [mkBisQuery, boolHadamard_apply, boolComplement_apply, hyu, hzu], hzv, hadj⟩

/-- Repetition parameter `r(δ) = max 1 ⌈9 ln(1 / δ)⌉` for amplifying `2 / 3` to `1 - δ`. -/
noncomputable def bisAmpReps (δ : ℝ) : ℕ :=
  max 1 (Nat.ceil (9 * Real.log (1 / δ)))

/-- Amplified BIS query count per master-model query at target error `δ`. -/
noncomputable def bisAmplifiedQueries (n : ℕ) (δ : ℝ) : ℕ :=
  2 * bisAmpReps δ * belovsQueries n

private theorem exists_bisMasterSub (n : ℕ) (δ : ℝ) (z : Fin n → Bool) :
    ∃ t : QuantumQueryTree (BisQuery n) Bool Bool Cslib.Quantum.phaseStep (Fin n → Bool),
      t.QueryBound (bisAmplifiedQueries n δ) ∧
      (0 < δ → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (t.eval (bisOracle G)).toOuterMeasure
            {x | x ≠ masterQuery (WeightedGraph.ofSimpleGraph G).adjMatrix z} ≤
          ENNReal.ofReal δ) := by
  obtain ⟨W, instW, U, ψ₀, hψ₀, dec, hsucc⟩ := (thm_belovs n).2
  obtain ⟨U', ψ₀', hψ₀', dec', hpb_eq⟩ :=
    pullback_phaseCircuit (fun y => mkBisQuery y z) (belovsQueries n) U ψ₀ hψ₀ dec
  refine ⟨amplifyPhaseCircuit (fun _ => false) (belovsQueries n) U' ψ₀' hψ₀' dec' (bisAmpReps δ),
    amplifyPhaseCircuit_queryBound _ _ _ _ _ _ _, fun hδ0 G _ => ?_⟩
  have hsucc' : (2 / 3 : ℝ) ≤
      measureProb (runValue Cslib.Quantum.phaseStep U' ψ₀' (bisOracle G) (belovsQueries n))
        (Finset.univ.filter fun p =>
          dec' p = masterQuery (WeightedGraph.ofSimpleGraph G).adjMatrix z) := by
    rw [hpb_eq (bisOracle G)]
    have hcomp : bisOracle G ∘ (fun y => mkBisQuery y z) =
        orQuery (masterQuery (WeightedGraph.ofSimpleGraph G).adjMatrix z) := by
      funext y
      exact bisOracle_mkBisQuery_eq_orQuery G y z
    rw [hcomp]
    exact hsucc _
  have herr := amplifyPhaseCircuit_err_le (fun _ => false)
    (masterQuery (WeightedGraph.ofSimpleGraph G).adjMatrix z) (belovsQueries n)
    U' ψ₀' hψ₀' dec' (bisAmpReps δ) (bisOracle G) hsucc'
  have hpow : (8 / 9 : ℝ) ^ (bisAmpReps δ) ≤ δ := by
    calc (8 / 9 : ℝ) ^ (bisAmpReps δ)
        ≤ (8 / 9 : ℝ) ^ (Nat.ceil (9 * Real.log (1 / δ))) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
      _ ≤ δ := eight_ninths_pow_le hδ0
  exact le_trans herr (ENNReal.ofReal_le_ofReal hpow)

/-- Quantum BIS subroutine simulating a single master-model query $[A z]_{>0} \circ (1 - z)$
with error probability at most `δ`. -/
noncomputable def bisMasterSub (n : ℕ) (δ : ℝ) (z : Fin n → Bool) :
    QuantumQueryTree (BisQuery n) Bool Bool Cslib.Quantum.phaseStep (Fin n → Bool) :=
  (exists_bisMasterSub n δ z).choose

private lemma bisMasterSub_queryBound (n : ℕ) (δ : ℝ) (z : Fin n → Bool) :
    (bisMasterSub n δ z).QueryBound (bisAmplifiedQueries n δ) :=
  (exists_bisMasterSub n δ z).choose_spec.1

private lemma bisMasterSub_err_le (n : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (z : Fin n → Bool)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ((bisMasterSub n δ z).eval (bisOracle G)).toOuterMeasure
        {x | x ≠ masterQuery (WeightedGraph.ofSimpleGraph G).adjMatrix z} ≤
      ENNReal.ofReal δ :=
  (exists_bisMasterSub n δ z).choose_spec.2 hδ0 G

/-- Query count for Corollary 14 (`cor:bipartite`). -/
noncomputable def bisBipartiteQueries (n : ℕ) : ℕ :=
  bisAmplifiedQueries n (((n : ℝ) ^ 3)⁻¹)

/-- **Corollary 14 (`cor:bipartite`, `main.tex:616-626`)**:
For any $n \ge 2$ and $z \in \{0, 1\}^n$, `bisMasterSub n (n ^ 3)⁻¹ z` makes
`bisBipartiteQueries n` $= O(\sqrt{n} \log n)$ bipartite independent set (BIS) queries to an
$n$-vertex simple graph $G$ and computes the master-model vector $[A z]_{>0} \circ (1 - z)$
with probability at least $1 - 1 / n^3$. -/
theorem cor_bipartite (n : ℕ) (hn : 2 ≤ n) (z : Fin n → Bool) :
    (bisMasterSub n (((n : ℝ) ^ 3)⁻¹) z).QueryBound (bisBipartiteQueries n) ∧
    (bisBipartiteQueries n : ℝ) ≤ 80000 * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ) ∧
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      1 - ((n : ℝ) ^ 3)⁻¹ ≤
        (((bisMasterSub n (((n : ℝ) ^ 3)⁻¹) z).eval (bisOracle G)).toOuterMeasure
          {x | x = masterQuery (WeightedGraph.ofSimpleGraph G).adjMatrix z}).toReal := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hδ0 : 0 < ((n : ℝ) ^ 3)⁻¹ := by positivity
  refine ⟨bisMasterSub_queryBound n _ z, ?_, fun G _ => ?_⟩
  · have hL_ge : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos, Real.rpow_one]
      exact_mod_cast hn
    have hlog_le : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have hlog2 : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
      exact mul_le_of_le_one_right (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) hlog2
    have hinv : 1 / ((n : ℝ) ^ 3)⁻¹ = (n : ℝ) ^ 3 := by rw [one_div, inv_inv]
    have hlog3 : Real.log (1 / ((n : ℝ) ^ 3)⁻¹) ≤ 3 * Real.logb 2 (n : ℝ) := by
      rw [hinv, Real.log_pow]
      push_cast
      linarith
    have hreps : (bisAmpReps (((n : ℝ) ^ 3)⁻¹) : ℝ) ≤ 28 * Real.logb 2 (n : ℝ) := by
      unfold bisAmpReps
      have h1 : (1 : ℝ) ≤ 28 * Real.logb 2 (n : ℝ) := by linarith
      have h2 : (Nat.ceil (9 * Real.log (1 / ((n : ℝ) ^ 3)⁻¹)) : ℝ) ≤
          28 * Real.logb 2 (n : ℝ) := by
        have hnn : 0 ≤ 9 * Real.log (1 / ((n : ℝ) ^ 3)⁻¹) := by
          rw [hinv, Real.log_pow]
          have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)
          positivity
        have hlt := Nat.ceil_lt_add_one hnn
        linarith
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le h1 h2
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hn_pos.le]; norm_num; exact_mod_cast (by omega : 1 ≤ n)
    have hbel : (belovsQueries n : ℝ) ≤ 1300 * Real.sqrt (n : ℝ) := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have hb := belovsQueries_le n
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have hcast : (bisBipartiteQueries n : ℝ) =
        2 * (bisAmpReps (((n : ℝ) ^ 3)⁻¹) : ℝ) * (belovsQueries n : ℝ) := by
      simp [bisBipartiteQueries, bisAmplifiedQueries]
    rw [hcast]
    calc 2 * (bisAmpReps (((n : ℝ) ^ 3)⁻¹) : ℝ) * (belovsQueries n : ℝ)
        ≤ 2 * (28 * Real.logb 2 (n : ℝ)) * (1300 * Real.sqrt (n : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hreps (by norm_num : (0 : ℝ) ≤ 2)
          exact mul_le_mul h1 hbel (Nat.cast_nonneg _) (by positivity)
      _ ≤ 80000 * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ) := by
          have : 0 ≤ Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ) := by positivity
          nlinarith
  · have herr := bisMasterSub_err_le n hδ0 z G
    set μ := (bisMasterSub n (((n : ℝ) ^ 3)⁻¹) z).eval (bisOracle G)
    set E : Set (Fin n → Bool) := {x | x = masterQuery (WeightedGraph.ofSimpleGraph G).adjMatrix z}
    have hsum1 : (μ.toOuterMeasure E).toReal + (μ.toOuterMeasure Eᶜ).toReal = 1 :=
      Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ E
    have herr_r : (μ.toOuterMeasure Eᶜ).toReal ≤ ((n : ℝ) ^ 3)⁻¹ := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top herr
      rw [ENNReal.toReal_ofReal hδ0.le] at h1
      exact h1
    linarith

/-- Per-query error budget for Theorem 15 (`thm:bis`): $\delta_{\mathrm{BIS}}(n) =
\frac{1}{10 \max(1, Q_{\mathrm{master}}(n))}$. -/
noncomputable def bisPerQueryDelta (n : ℕ) : ℝ :=
  (10 * (max 1 (masterConQueries n) : ℕ))⁻¹

/-- Worst-case quantum BIS query count for Theorem 15 (`thm:bis`). -/
noncomputable def bisConQueries (n : ℕ) : ℕ :=
  masterConQueries n * bisAmplifiedQueries n (bisPerQueryDelta n)

/-- Quantum spanning-forest algorithm with bipartite independent set (BIS) queries (Theorem 15):
compiles `masterSpanningForestAlg n` (Theorem 8) with the amplified BIS subroutine
`bisMasterSub n (bisPerQueryDelta n)`. -/
noncomputable def bisSpanningForestAlg (n : ℕ) :
    RandQuantumQueryAlg (BisQuery n) Bool Bool Cslib.Quantum.phaseStep (SimpleGraph (Fin n)) :=
  RandQuantumQueryAlg.compile (bisMasterSub n (bisPerQueryDelta n)) (masterSpanningForestAlg n)

/-- **Theorem 15 (`thm:bis`, `main.tex:628-639`)**:
For every $n$-vertex simple graph $G$, `bisSpanningForestAlg n` makes at most
`bisConQueries n` $= O(\sqrt{n} \log^5 n)$ quantum bipartite independent set (BIS) queries on
`Cslib.Quantum.runValue Cslib.Quantum.phaseStep` and outputs a spanning forest of $G$ with
probability at least $4 / 5$. -/
theorem thm_bis (n : ℕ) :
    (bisSpanningForestAlg n).UsesAtMost (bisConQueries n) ∧
    (2 ≤ n → (bisConQueries n : ℝ) ≤
      600000000000000 * Real.sqrt (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 5) ∧
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (4 / 5 : ℝ) ≤
        (((bisSpanningForestAlg n).run (bisOracle G)).toOuterMeasure
          {F | (WeightedGraph.ofSimpleGraph G).IsSpanningForest F}).toReal := by
  have hmaster := thm_con_master n
  refine ⟨RandQuantumQueryAlg.usesAtMost_compile _ (bisMasterSub_queryBound n _) hmaster.1,
    ?_, fun G _ => ?_⟩
  · intro hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hL_ge : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos, Real.rpow_one]
      exact hn2
    have hlog2_le : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog_le : Real.log (n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
      exact mul_le_of_le_one_right (Real.log_nonneg (by linarith)) hlog2_le
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp_neg : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hinv : (Real.exp (-1 / 2 : ℝ))⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) hexp_neg
        rw [← Real.exp_neg] at hinv
        norm_num at hinv
        exact hinv
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact hexp_le
    have hL_le_2n : Real.logb 2 (n : ℝ) ≤ 2 * (n : ℝ) := by
      calc Real.logb 2 (n : ℝ) = Real.log (n : ℝ) / Real.log 2 := rfl
        _ ≤ Real.log (n : ℝ) / (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by norm_num) hlog2_ge
        _ = 2 * Real.log (n : ℝ) := by ring
        _ ≤ 2 * (n : ℝ) := by linarith [Real.log_le_sub_one_of_pos hn_pos]
    have hm_le : (masterConQueries n : ℝ) ≤ 600000000 * (Real.logb 2 (n : ℝ)) ^ 4 :=
      hmaster.2.1 hn
    have hmax_le : ((max 1 (masterConQueries n) : ℕ) : ℝ) ≤
        600000000 * (Real.logb 2 (n : ℝ)) ^ 4 := by
      have h1 : (1 : ℝ) ≤ 600000000 * (Real.logb 2 (n : ℝ)) ^ 4 := by
        have hpow : (1 : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ 4 := one_le_pow₀ hL_ge
        linarith
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le h1 hm_le
    have hinv_eq : 1 / bisPerQueryDelta n = 10 * ((max 1 (masterConQueries n) : ℕ) : ℝ) := by
      unfold bisPerQueryDelta
      rw [one_div, inv_inv]
    have hinv_pos : 0 < 1 / bisPerQueryDelta n := by
      rw [hinv_eq]
      have : 0 < (max 1 (masterConQueries n) : ℕ) :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      positivity
    have hinv_le : 1 / bisPerQueryDelta n ≤ (2 : ℝ) ^ 37 * (n : ℝ) ^ 4 := by
      rw [hinv_eq]
      have hL4 : (Real.logb 2 (n : ℝ)) ^ 4 ≤ (2 * (n : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by linarith) hL_le_2n 4
      calc 10 * ((max 1 (masterConQueries n) : ℕ) : ℝ)
          ≤ 10 * (600000000 * (Real.logb 2 (n : ℝ)) ^ 4) := by linarith
        _ ≤ 10 * (600000000 * (2 * (n : ℝ)) ^ 4) := by nlinarith
        _ = 96000000000 * (n : ℝ) ^ 4 := by ring
        _ ≤ (2 : ℝ) ^ 37 * (n : ℝ) ^ 4 := by
            have : (96000000000 : ℝ) ≤ (2 : ℝ) ^ 37 := by norm_num
            nlinarith [pow_nonneg hn_pos.le 4]
    have hlog_inv_le : Real.log (1 / bisPerQueryDelta n) ≤ 41 * Real.logb 2 (n : ℝ) := by
      calc Real.log (1 / bisPerQueryDelta n)
          ≤ Real.log ((2 : ℝ) ^ 37 * (n : ℝ) ^ 4) :=
            Real.log_le_log hinv_pos hinv_le
        _ = 37 * Real.log 2 + 4 * Real.log (n : ℝ) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
            norm_num
        _ ≤ 37 * 1 + 4 * Real.logb 2 (n : ℝ) := by linarith
        _ ≤ 41 * Real.logb 2 (n : ℝ) := by linarith
    have hreps : (bisAmpReps (bisPerQueryDelta n) : ℝ) ≤ 370 * Real.logb 2 (n : ℝ) := by
      unfold bisAmpReps
      have h1 : (1 : ℝ) ≤ 370 * Real.logb 2 (n : ℝ) := by linarith
      have h2 : (Nat.ceil (9 * Real.log (1 / bisPerQueryDelta n)) : ℝ) ≤
          370 * Real.logb 2 (n : ℝ) := by
        have hge1 : (1 : ℝ) ≤ 1 / bisPerQueryDelta n := by
          rw [hinv_eq]
          have : (1 : ℝ) ≤ ((max 1 (masterConQueries n) : ℕ) : ℝ) := by
            exact_mod_cast le_max_left 1 (masterConQueries n)
          linarith
        have hnn : 0 ≤ 9 * Real.log (1 / bisPerQueryDelta n) :=
          mul_nonneg (by norm_num) (Real.log_nonneg hge1)
        have hlt := Nat.ceil_lt_add_one hnn
        linarith
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le h1 h2
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hn_pos.le]; norm_num; linarith
    have hbel : (belovsQueries n : ℝ) ≤ 1300 * Real.sqrt (n : ℝ) := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have hb := belovsQueries_le n
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have hamp : (bisAmplifiedQueries n (bisPerQueryDelta n) : ℝ) ≤
        962000 * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ) := by
      have hcast : (bisAmplifiedQueries n (bisPerQueryDelta n) : ℝ) =
          2 * (bisAmpReps (bisPerQueryDelta n) : ℝ) * (belovsQueries n : ℝ) := by
        simp [bisAmplifiedQueries]
      rw [hcast]
      calc 2 * (bisAmpReps (bisPerQueryDelta n) : ℝ) * (belovsQueries n : ℝ)
          ≤ 2 * (370 * Real.logb 2 (n : ℝ)) * (1300 * Real.sqrt (n : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hreps (by norm_num : (0 : ℝ) ≤ 2)
            exact mul_le_mul h1 hbel (Nat.cast_nonneg _) (by positivity)
        _ = 962000 * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ) := by ring
    have hcast : (bisConQueries n : ℝ) =
        (masterConQueries n : ℝ) * (bisAmplifiedQueries n (bisPerQueryDelta n) : ℝ) := by
      simp [bisConQueries]
    rw [hcast]
    calc (masterConQueries n : ℝ) * (bisAmplifiedQueries n (bisPerQueryDelta n) : ℝ)
        ≤ (600000000 * (Real.logb 2 (n : ℝ)) ^ 4) *
            (962000 * Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ)) :=
          mul_le_mul hm_le hamp (Nat.cast_nonneg _) (by positivity)
      _ = 577200000000000 * Real.sqrt (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 5 := by ring
      _ ≤ 600000000000000 * Real.sqrt (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 5 := by
          have : 0 ≤ Real.sqrt (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 5 := by positivity
          nlinarith
  · set δ := bisPerQueryDelta n
    have hδ0 : 0 < δ := by
      unfold δ bisPerQueryDelta
      have : 0 < (max 1 (masterConQueries n) : ℕ) :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      positivity
    set WG := WeightedGraph.ofSimpleGraph G
    set Accept : Set (SimpleGraph (Fin n)) := {F | WG.IsSpanningForest F}
    have hrun : (bisSpanningForestAlg n).run (bisOracle G) =
        (masterSpanningForestAlg n).runPMF (fun z => (bisMasterSub n δ z).eval (bisOracle G)) :=
      RandQuantumQueryAlg.run_compile _ _ _
    rw [hrun]
    have hcomp := RandQueryAlg.toOuterMeasure_runPMF_compl_le
      (alg := masterSpanningForestAlg n) (detOracle := masterQuery WG.adjMatrix)
      (randOracle := fun z => (bisMasterSub n δ z).eval (bisOracle G))
      (Accept := Accept) (B := masterConQueries n) (δ := ENNReal.ofReal δ)
      hmaster.1 (fun z => bisMasterSub_err_le n hδ0 z G)
    have hmaster_err : ((masterSpanningForestAlg n).run (masterQuery WG.adjMatrix)).toOuterMeasure
        Acceptᶜ ≤ ENNReal.ofReal (1 / 50 : ℝ) := (hmaster.2.2 WG).1
    have hprod_le :
        ((masterConQueries n : ℝ≥0∞) * ENNReal.ofReal δ) ≤ ENNReal.ofReal (1 / 10 : ℝ) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      unfold δ bisPerQueryDelta
      have hmax_pos : (0 : ℝ) < ((max 1 (masterConQueries n) : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
      have hle_max : (masterConQueries n : ℝ) ≤ ((max 1 (masterConQueries n) : ℕ) : ℝ) := by
        exact_mod_cast le_max_right 1 (masterConQueries n)
      calc (masterConQueries n : ℝ) * (10 * ((max 1 (masterConQueries n) : ℕ) : ℝ))⁻¹
          ≤ ((max 1 (masterConQueries n) : ℕ) : ℝ) *
              (10 * ((max 1 (masterConQueries n) : ℕ) : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right hle_max (by positivity)
        _ = 1 / 10 := by field_simp [hmax_pos.ne']
    have herr_tot : (((masterSpanningForestAlg n).runPMF
          (fun z => (bisMasterSub n δ z).eval (bisOracle G))).toOuterMeasure Acceptᶜ) ≤
        ENNReal.ofReal (1 / 5 : ℝ) := by
      calc _ ≤ ENNReal.ofReal (1 / 50 : ℝ) + ENNReal.ofReal (1 / 10 : ℝ) :=
            le_trans hcomp (add_le_add hmaster_err hprod_le)
        _ = ENNReal.ofReal (1 / 50 + 1 / 10 : ℝ) :=
            (ENNReal.ofReal_add (by norm_num) (by norm_num)).symm
        _ ≤ ENNReal.ofReal (1 / 5 : ℝ) := ENNReal.ofReal_le_ofReal (by norm_num)
    set μ := (masterSpanningForestAlg n).runPMF (fun z => (bisMasterSub n δ z).eval (bisOracle G))
    have hsum1 : (μ.toOuterMeasure Accept).toReal + (μ.toOuterMeasure Acceptᶜ).toReal = 1 :=
      Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ Accept
    have herr_r : (μ.toOuterMeasure Acceptᶜ).toReal ≤ 1 / 5 := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top herr_tot
      rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 5)] at h1
      exact h1
    linarith

end Papers.arxiv_2109_02115
