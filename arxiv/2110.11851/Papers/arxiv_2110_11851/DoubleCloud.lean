module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Méot, Arnaud de Mesmay, Moritz
   Mühlenthaler, Alantha Newman, "Voting algorithms for unique games on complete graphs",
   arXiv:2110.11851, https://arxiv.org/abs/2110.11851. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2110_11851.HardnessDefs
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Product
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Double-Cloud Gadget and Graph Blow-Up (`arXiv:2110.11851`, Appendix C)

Formalizes the probabilistic gadget and blow-up lemmas powering **Theorem 5.2**
(`\label{thm:random-hardness}`, `main.tex:1381–1521`):
- **Lemma C.1 (`\label{lem:double-cloud}`, `main.tex:1384–1445`)**: `doubleCloud_exists` and
  `doubleCloud_linearEq_exists` on `K_{ℓ, ℓ}`, proved via Hoeffding's inequality
  (`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`) and a union bound over all `q^{2ℓ}`
  vertex labelings.
- **Bit-string sampling bias**: `bitsModPMF` and `bitsModPMF_bias` (`|(p z).toReal - 1/q| ≤ 2⁻ᵇ`).
- **Blow-up `G^k` and `G^k_⋆` (`main.tex:1447–1518`)**:
  - **Claim C.2** (`blowup_optVal_approx`): `|val(G^k) - val(G^k_⋆) - k^2 |B| (q-1)/q| ≤ |B| * E`.
  - **Claim C.3** (`blowupStar_optVal_le`): `val(G^k_⋆) ≤ k^2 * val(G)`.
  - **Claim C.4** (`le_blowupStar_optVal`): `k^2 * val(G) ≤ val(G^k_⋆)`.
-/

public section

namespace Papers.arxiv_2110_11851

open SimpleGraph Turing.MultiTapeTM

/-! ### Complete Bipartite `K_{ℓ, ℓ}` Gadget and Lemma C.1 -/

section DoubleCloud

/-- The complete bipartite graph `K_{ℓ, ℓ}` on `Fin ℓ ⊕ Fin ℓ`. -/
def completeBipartiteGraph (ℓ : ℕ) : SimpleGraph (Fin ℓ ⊕ Fin ℓ) where
  Adj u v := match u, v with
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h => by cases u <;> simp at h⟩

theorem completeBipartiteGraph_adj (ℓ : ℕ) (u v : Fin ℓ ⊕ Fin ℓ) :
    (completeBipartiteGraph ℓ).Adj u v ↔ (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft) := by
  cases u <;> cases v <;> simp [completeBipartiteGraph]

instance instDecidableRelCompleteBipartite (ℓ : ℕ) :
    DecidableRel (completeBipartiteGraph ℓ).Adj := fun u v =>
  decidable_of_iff _ (completeBipartiteGraph_adj ℓ u v).symm

/-- Canonical `LinearEqInstance` on `K_{ℓ, ℓ}` induced by a constraint matrix
`C : Fin ℓ → Fin ℓ → ZMod q` oriented from left (`Sum.inl`) to right (`Sum.inr`). -/
def bipartiteLinearEq {q ℓ : ℕ} (C : Fin ℓ → Fin ℓ → ZMod q) :
    LinearEqInstance (Fin ℓ ⊕ Fin ℓ) (completeBipartiteGraph ℓ) q where
  c u v := match u, v with
    | .inl i, .inr j => C i j
    | .inr j, .inl i => -C i j
    | _, _ => 0
  c_skew u v := by cases u <;> cases v <;> simp
  c_diag u := by cases u <;> simp

/-- Number of equations `x i - y j = C i j` satisfied by `(x, y)` on `K_{ℓ, ℓ}`. -/
def bipartiteSatCount {q ℓ : ℕ} (C : Fin ℓ → Fin ℓ → ZMod q)
    (x y : Fin ℓ → ZMod q) : ℕ :=
  (Finset.univ.filter fun p : Fin ℓ × Fin ℓ => x p.1 - y p.2 = C p.1 p.2).card

theorem bipartiteLinearEq_satCount {q ℓ : ℕ} (hq : 0 < q) (C : Fin ℓ → Fin ℓ → ZMod q)
    (x y : Fin ℓ → ZMod q) :
    have : NeZero q := ⟨by omega⟩
    (bipartiteLinearEq C).toUG.satCount (Sum.elim x y) = bipartiteSatCount C x y := by
  classical
  have : NeZero q := ⟨by omega⟩
  change (bipartiteLinearEq C).toUG.satCount (Sum.elim x y) = bipartiteSatCount C x y
  rw [UniqueGamesInstance.satCount_eq_card_satEdges, bipartiteSatCount]
  refine (Finset.card_bij (fun (p : Fin ℓ × Fin ℓ) _ => s(Sum.inl p.1, Sum.inr p.2))
    ?_ ?_ ?_).symm
  · intro ⟨i, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [UniqueGamesInstance.mem_satEdges, SimpleGraph.mem_edgeFinset,
      UniqueGamesInstance.satisfiesSym2_mk, LinearEqInstance.toUG_π_apply]
    refine ⟨trivial, ?_⟩
    simp only [bipartiteLinearEq, Sum.elim_inl, Sum.elim_inr]
    rw [← hp]; ring
  · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · cases h1
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [UniqueGamesInstance.mem_satEdges, SimpleGraph.mem_edgeFinset,
        UniqueGamesInstance.satisfiesSym2_mk, LinearEqInstance.toUG_π_apply] at he
      cases u with
      | inl i =>
        cases v with
        | inl _ => simp [completeBipartiteGraph] at he
        | inr j =>
          refine ⟨(i, j), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h := he.2
          simp only [bipartiteLinearEq, Sum.elim_inl, Sum.elim_inr] at h
          rw [h]; ring
      | inr j =>
        cases v with
        | inl i =>
          refine ⟨(i, j), ?_, Sym2.eq_swap⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have h := he.2
          simp only [bipartiteLinearEq, Sum.elim_inl, Sum.elim_inr] at h
          have := congrArg (fun z => z - y j + C i j) h
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
        | inr _ => simp [completeBipartiteGraph] at he

theorem completeBipartiteGraph_card_edges (ℓ : ℕ) :
    (completeBipartiteGraph ℓ).edgeFinset.card = ℓ * ℓ := by
  classical
  have hbij : (completeBipartiteGraph ℓ).edgeFinset.card =
      (Finset.univ : Finset (Fin ℓ × Fin ℓ)).card := by
    refine (Finset.card_bij (fun (p : Fin ℓ × Fin ℓ) _ => s(Sum.inl p.1, Sum.inr p.2))
      ?_ ?_ ?_).symm
    · intro ⟨i, j⟩ _
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, completeBipartiteGraph_adj]
      simp
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · cases h1
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        cases u with
        | inl i =>
          cases v with
          | inl _ => simp [completeBipartiteGraph] at he
          | inr j => exact ⟨(i, j), Finset.mem_univ _, rfl⟩
        | inr j =>
          cases v with
          | inl i => exact ⟨(i, j), Finset.mem_univ _, Sym2.eq_swap⟩
          | inr _ => simp [completeBipartiteGraph] at he
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-- Hoeffding + union bound over all `q^{2ℓ}` labelings of `K_{ℓ, ℓ}` for any product distribution
`p` on edge constraints whose per-entry pointwise bias from `1/q` is at most `η`. -/
theorem bipartiteSatCount_hoeffding_union {q ℓ : ℕ} [NeZero q]
    (p : Fin ℓ × Fin ℓ → PMF (ZMod q)) {η t : ℝ} (ht : 0 ≤ t)
    (hbias : ∀ (e : Fin ℓ × Fin ℓ) (z : ZMod q), |(p e z).toReal - 1 / (q : ℝ)| ≤ η) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      { C : Fin ℓ × Fin ℓ → ZMod q |
        ∃ x y : Fin ℓ → ZMod q,
          (ℓ : ℝ) ^ 2 * (t + η) ≤
            |(bipartiteSatCount (fun i j => C (i, j)) x y : ℝ) -
              (ℓ : ℝ) ^ 2 / (q : ℝ)| }).toReal ≤
      (q : ℝ) ^ (2 * ℓ) * (2 * Real.exp (-2 * (ℓ : ℝ) ^ 2 * t ^ 2)) := by
  classical
  let P := Cslib.Probability.PMF.pi p
  let badPair : ((Fin ℓ → ZMod q) × (Fin ℓ → ZMod q)) → Finset (Fin ℓ × Fin ℓ → ZMod q) :=
    fun xy => Finset.univ.filter fun C =>
      (ℓ : ℝ) ^ 2 * (t + η) ≤
        |(bipartiteSatCount (fun i j => C (i, j)) xy.1 xy.2 : ℝ) - (ℓ : ℝ) ^ 2 / (q : ℝ)|
  let badAll : Finset (Fin ℓ × Fin ℓ → ZMod q) := Finset.univ.filter fun C =>
    ∃ x y : Fin ℓ → ZMod q,
      (ℓ : ℝ) ^ 2 * (t + η) ≤
        |(bipartiteSatCount (fun i j => C (i, j)) x y : ℝ) - (ℓ : ℝ) ^ 2 / (q : ℝ)|
  have hbad_set : { C : Fin ℓ × Fin ℓ → ZMod q |
      ∃ x y : Fin ℓ → ZMod q,
        (ℓ : ℝ) ^ 2 * (t + η) ≤
          |(bipartiteSatCount (fun i j => C (i, j)) x y : ℝ) - (ℓ : ℝ) ^ 2 / (q : ℝ)| } =
      (badAll : Set (Fin ℓ × Fin ℓ → ZMod q)) := by
    ext C; simp [badAll]
  have hsub : badAll ⊆ Finset.univ.biUnion badPair := by
    intro C hC
    obtain ⟨x, y, hxy⟩ := (Finset.mem_filter.mp hC).2
    exact Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ C, hxy⟩⟩
  have hper : ∀ xy : (Fin ℓ → ZMod q) × (Fin ℓ → ZMod q),
      (P.toOuterMeasure (badPair xy : Set (Fin ℓ × Fin ℓ → ZMod q))).toReal ≤
        2 * Real.exp (-2 * (ℓ : ℝ) ^ 2 * t ^ 2) := by
    intro ⟨x, y⟩
    let sc : Fin ℓ × Fin ℓ → ZMod q → ℝ := fun e c =>
      if x e.1 - y e.2 = c then 1 else 0
    have hhoeff := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul p sc
      (fun _ _ _ => by dsimp only [sc]; split_ifs <;> norm_num) ht
    have hcard_idx : (Fintype.card (Fin ℓ × Fin ℓ) : ℝ) = (ℓ : ℝ) ^ 2 := by
      simp [Fintype.card_prod, sq]
    rw [hcard_idx] at hhoeff
    have hmean_e : ∀ e : Fin ℓ × Fin ℓ,
        ∑ c : ZMod q, (p e c).toReal * sc e c = (p e (x e.1 - y e.2)).toReal := by
      intro e
      rw [Finset.sum_eq_single (x e.1 - y e.2)]
      · simp [sc]
      · intro c _ hne; simp [sc, Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmean_diff : |(∑ e : Fin ℓ × Fin ℓ, ∑ c : ZMod q, (p e c).toReal * sc e c) -
        (ℓ : ℝ) ^ 2 / (q : ℝ)| ≤ (ℓ : ℝ) ^ 2 * η := by
      simp_rw [hmean_e]
      have hconst : (ℓ : ℝ) ^ 2 / (q : ℝ) = ∑ _e : Fin ℓ × Fin ℓ, (1 / (q : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      rw [hconst, ← Finset.sum_sub_distrib]
      calc |∑ e : Fin ℓ × Fin ℓ, ((p e (x e.1 - y e.2)).toReal - 1 / (q : ℝ))|
          ≤ ∑ e : Fin ℓ × Fin ℓ, |(p e (x e.1 - y e.2)).toReal - 1 / (q : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e : Fin ℓ × Fin ℓ, η := Finset.sum_le_sum fun e _ => hbias e (x e.1 - y e.2)
        _ = (ℓ : ℝ) ^ 2 * η := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul]; push_cast; ring
    refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top P _)
      (PMF.toOuterMeasure_mono P fun C hC => ?_)).trans hhoeff
    replace hC := hC.1
    simp only [Finset.mem_coe, badPair, Finset.mem_filter, Finset.mem_univ, true_and] at hC
    simp only [Set.mem_ofPred_eq]
    have hsat_eq : (∑ e : Fin ℓ × Fin ℓ, sc e (C e)) =
        (bipartiteSatCount (fun i j => C (i, j)) x y : ℝ) := by
      unfold bipartiteSatCount
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ => by dsimp only [sc]; split_ifs <;> simp
    rw [hsat_eq]
    have htri := abs_sub_le (bipartiteSatCount (fun i j => C (i, j)) x y : ℝ)
      (∑ e : Fin ℓ × Fin ℓ, ∑ c : ZMod q, (p e c).toReal * sc e c) ((ℓ : ℝ) ^ 2 / (q : ℝ))
    linarith
  have htoReal_finset : ∀ s : Finset (Fin ℓ × Fin ℓ → ZMod q),
      (P.toOuterMeasure (s : Set (Fin ℓ × Fin ℓ → ZMod q))).toReal = ∑ C ∈ s, (P C).toReal := by
    intro s
    rw [PMF.toOuterMeasure_apply_finset, ENNReal.toReal_sum (fun C _ => PMF.apply_ne_top P C)]
  rw [hbad_set, htoReal_finset]
  calc ∑ C ∈ badAll, (P C).toReal
      ≤ ∑ C ∈ Finset.univ.biUnion badPair, (P C).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ENNReal.toReal_nonneg)
    _ ≤ ∑ C ∈ Finset.univ.biUnion badPair,
          ∑ xy : (Fin ℓ → ZMod q) × (Fin ℓ → ZMod q),
            (if C ∈ badPair xy then (P C).toReal else 0) :=
        Finset.sum_le_sum fun C hC => by
          obtain ⟨xy, _, hxy⟩ := Finset.mem_biUnion.mp hC
          simpa [hxy] using Finset.single_le_sum
            (f := fun xy => if C ∈ badPair xy then (P C).toReal else 0)
            (fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
            (Finset.mem_univ xy)
    _ = ∑ xy : (Fin ℓ → ZMod q) × (Fin ℓ → ZMod q),
          ∑ C ∈ Finset.univ.biUnion badPair, (if C ∈ badPair xy then (P C).toReal else 0) :=
        Finset.sum_comm
    _ ≤ ∑ xy : (Fin ℓ → ZMod q) × (Fin ℓ → ZMod q), ∑ C ∈ badPair xy, (P C).toReal :=
        Finset.sum_le_sum fun xy _ => by
          rw [← Finset.sum_filter]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun C hC => (Finset.mem_filter.mp hC).2)
            (fun _ _ _ => ENNReal.toReal_nonneg)
    _ = ∑ xy : (Fin ℓ → ZMod q) × (Fin ℓ → ZMod q),
          (P.toOuterMeasure (badPair xy : Set (Fin ℓ × Fin ℓ → ZMod q))).toReal := by
        refine Finset.sum_congr rfl fun xy _ => (htoReal_finset _).symm
    _ ≤ ∑ _xy : (Fin ℓ → ZMod q) × (Fin ℓ → ZMod q), (2 * Real.exp (-2 * (ℓ : ℝ) ^ 2 * t ^ 2)) :=
        Finset.sum_le_sum fun xy _ => hper xy
    _ = (q : ℝ) ^ (2 * ℓ) * (2 * Real.exp (-2 * (ℓ : ℝ) ^ 2 * t ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
          ZMod.card, Fintype.card_fin, nsmul_eq_mul]
        push_cast; rw [← pow_add, ← two_mul]

/-- **Lemma C.1 (`\label{lem:double-cloud}`, `main.tex:1384–1392`)**:
For any positive integers `q` and `ℓ`, there exists a constraint matrix `C : Fin ℓ → Fin ℓ → ZMod q`
on `K_{ℓ, ℓ}` such that for EVERY vertex labeling `(x, y)` of `K_{ℓ, ℓ}`, the number of satisfied
equations satisfies `|sat(C, x, y) - ℓ^2 / q| ≤ √(log q + 2) * ℓ^(3/2)` (in particular
`ℓ^2/q ± Θ_q(ℓ^{3/2})`). -/
theorem doubleCloud_exists {q ℓ : ℕ} (hq : 0 < q) (hℓ : 0 < ℓ) :
    ∃ C : Fin ℓ → Fin ℓ → ZMod q,
      ∀ x y : Fin ℓ → ZMod q,
        |(bipartiteSatCount C x y : ℝ) - (ℓ : ℝ) ^ 2 / (q : ℝ)| ≤
          Real.sqrt (Real.log (q : ℝ) + 2) * (ℓ : ℝ) ^ (3 / 2 : ℝ) := by
  classical
  have : NeZero q := ⟨by omega⟩
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqR
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  let p : Fin ℓ × Fin ℓ → PMF (ZMod q) := fun _ => Cslib.Probability.PMF.uniformOfFintype (ZMod q)
  have hbias : ∀ (e : Fin ℓ × Fin ℓ) (z : ZMod q), |(p e z).toReal - 1 / (q : ℝ)| ≤ 0 := by
    intro e z
    simp only [p, Cslib.Probability.PMF.uniformOfFintype_apply, ZMod.card, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, one_div, sub_self, abs_zero, le_refl]
  let t : ℝ := Real.sqrt ((Real.log (q : ℝ) + 2) / (ℓ : ℝ))
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have hunion := bipartiteSatCount_hoeffding_union p ht_nn hbias
  have hbound_lt_one : (q : ℝ) ^ (2 * ℓ) * (2 * Real.exp (-2 * (ℓ : ℝ) ^ 2 * t ^ 2)) < 1 := by
    have ht_sq : t ^ 2 = (Real.log (q : ℝ) + 2) / (ℓ : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hexp_arg : -2 * (ℓ : ℝ) ^ 2 * t ^ 2 =
        -((2 * ℓ : ℕ) : ℝ) * Real.log (q : ℝ) - 4 * (ℓ : ℝ) := by
      rw [ht_sq]; push_cast; field_simp; ring
    have hqpow : (q : ℝ) ^ (2 * ℓ) = Real.exp (((2 * ℓ : ℕ) : ℝ) * Real.log (q : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
    rw [hqpow, hexp_arg, mul_left_comm, ← Real.exp_add]
    have hsimp : ((2 * ℓ : ℕ) : ℝ) * Real.log (q : ℝ) +
        (-((2 * ℓ : ℕ) : ℝ) * Real.log (q : ℝ) - 4 * (ℓ : ℝ)) = -(4 * (ℓ : ℝ)) := by ring
    rw [hsimp, Real.exp_neg]
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4_le_e4 : (4 : ℝ) ≤ Real.exp (4 * (ℓ : ℝ)) := by
      have h1 : (4 : ℝ) ≤ Real.exp 4 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2_le_e 4
        rw [← Real.exp_nat_mul] at this
        norm_num at this
        linarith
      have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      have h3 : (4 : ℝ) ≤ 4 * (ℓ : ℝ) := by linarith
      exact h1.trans (Real.exp_le_exp.mpr h3)
    rw [mul_inv_lt_iff₀ (Real.exp_pos _)]
    linarith
  have hlt1 : ((Cslib.Probability.PMF.pi p).toOuterMeasure
      { C : Fin ℓ × Fin ℓ → ZMod q |
        ∃ x y : Fin ℓ → ZMod q,
          (ℓ : ℝ) ^ 2 * (t + 0) ≤
            |(bipartiteSatCount (fun i j => C (i, j)) x y : ℝ) -
              (ℓ : ℝ) ^ 2 / (q : ℝ)| }).toReal < 1 :=
    lt_of_le_of_lt hunion hbound_lt_one
  have hex : ∃ C : Fin ℓ × Fin ℓ → ZMod q,
      ¬ ∃ x y : Fin ℓ → ZMod q,
          (ℓ : ℝ) ^ 2 * (t + 0) ≤
            |(bipartiteSatCount (fun i j => C (i, j)) x y : ℝ) -
              (ℓ : ℝ) ^ 2 / (q : ℝ)| := by
    by_contra hall
    push Not at hall
    have huniv : { C : Fin ℓ × Fin ℓ → ZMod q |
        ∃ x y : Fin ℓ → ZMod q,
          (ℓ : ℝ) ^ 2 * (t + 0) ≤
            |(bipartiteSatCount (fun i j => C (i, j)) x y : ℝ) -
              (ℓ : ℝ) ^ 2 / (q : ℝ)| } = Set.univ := by
      ext C; exact ⟨fun _ => trivial, fun _ => hall C⟩
    rw [huniv] at hlt1
    have hone : ((Cslib.Probability.PMF.pi p).toOuterMeasure Set.univ).toReal = 1 := by
      rw [← Finset.coe_univ, PMF.toOuterMeasure_apply_finset]
      have hts := (Cslib.Probability.PMF.pi p).tsum_coe
      rw [tsum_fintype] at hts
      rw [hts, ENNReal.toReal_one]
    linarith
  obtain ⟨C, hC⟩ := hex
  refine ⟨fun i j => C (i, j), fun x y => ?_⟩
  push Not at hC
  have hxy := (hC x y).le
  have hprod_eq : (ℓ : ℝ) ^ 2 * (t + 0) =
      Real.sqrt (Real.log (q : ℝ) + 2) * (ℓ : ℝ) ^ (3 / 2 : ℝ) := by
    rw [add_zero]
    dsimp only [t]
    rw [Real.sqrt_div (by positivity)]
    have hsqrt_rpow : Real.sqrt (ℓ : ℝ) = (ℓ : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hpow2 : (ℓ : ℝ) ^ 2 = (ℓ : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast (ℓ : ℝ) 2).symm
    rw [hsqrt_rpow, hpow2, mul_div_left_comm, ← Real.rpow_sub hℓR]
    norm_num
  rwa [hprod_eq] at hxy

/-- `LinearEqInstance` carrier corollary of **Lemma C.1**. -/
theorem doubleCloud_linearEq_exists {q ℓ : ℕ} (hq : 0 < q) (hℓ : 0 < ℓ) :
    have : NeZero q := ⟨by omega⟩
    ∃ I : LinearEqInstance (Fin ℓ ⊕ Fin ℓ) (completeBipartiteGraph ℓ) q,
      ∀ z : Fin ℓ ⊕ Fin ℓ → ZMod q,
        |(I.toUG.satCount z : ℝ) - (ℓ : ℝ) ^ 2 / (q : ℝ)| ≤
          Real.sqrt (Real.log (q : ℝ) + 2) * (ℓ : ℝ) ^ (3 / 2 : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨C, hC⟩ := doubleCloud_exists hq hℓ
  refine ⟨bipartiteLinearEq C, fun z => ?_⟩
  have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
    ext u; cases u <;> rfl
  rw [hz, bipartiteLinearEq_satCount hq C]
  exact hC (z ∘ Sum.inl) (z ∘ Sum.inr)

end DoubleCloud

/-! ### Pointwise Bias of `b`-Bit Uniform Integers Modulo `q` -/

section BitsModBias

/-- Distribution of `(ofBits (List.ofFn bs) : ZMod q)` for a uniform `b`-bit string `bs`. -/
noncomputable def bitsModPMF (q b : ℕ) (hq : 0 < q) : PMF (ZMod q) :=
  have : NeZero q := ⟨by omega⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin b → Bool)).map
    (fun bs => ((ofBits (List.ofFn bs) : ℕ) : ZMod q))

theorem bitsModPMF_eq (q b : ℕ) (hq : 0 < q) :
    have : NeZero q := ⟨by omega⟩
    bitsModPMF q b hq =
      (Cslib.Probability.PMF.uniformOfFintype (Fin b → Bool)).map
        (fun bs => ((ofBits (List.ofFn bs) : ℕ) : ZMod q)) := by
  unfold bitsModPMF; rfl

/-- Reducing a uniform `b`-bit integer modulo `q` deviates pointwise from `1 / q` by at most
`1 / 2^b`. -/
theorem bitsModPMF_bias {q b : ℕ} (hq : 0 < q) (z : ZMod q) :
    |(bitsModPMF q b hq z).toReal - 1 / (q : ℝ)| ≤ 1 / (2 : ℝ) ^ b := by
  classical
  have : NeZero q := ⟨by omega⟩
  let S : Finset (Fin b → Bool) := Finset.univ.filter fun bs =>
    ((ofBits (List.ofFn bs) : ℕ) : ZMod q) = z
  have hprob : (bitsModPMF q b hq z).toReal = (S.card : ℝ) / (2 : ℝ) ^ b := by
    have hmap : bitsModPMF q b hq z =
        ∑ bs ∈ S, Cslib.Probability.PMF.uniformOfFintype (Fin b → Bool) bs := by
      unfold bitsModPMF
      rw [PMF.map_apply, tsum_fintype]
      simp_rw [eq_comm (a := z)]
      rw [← Finset.sum_filter]
    rw [hmap]
    simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, div_eq_mul_inv]
  -- Count `S.card` via the bijection `equivFin b : (Fin b → Bool) ≃ Fin (2 ^ b)`.
  let d := 2 ^ b / q
  let r := 2 ^ b % q
  have hdiv_mod : q * d + r = 2 ^ b := Nat.div_add_mod (2 ^ b) q
  have hr_lt : r < q := Nat.mod_lt _ hq
  have hz_lt : z.val < q := ZMod.val_lt z
  have hScard : S.card = d + if z.val < r then 1 else 0 := by
    have hbij1 : S.card = (Finset.univ.filter fun m : Fin (2 ^ b) => m.val % q = z.val).card := by
      refine Finset.card_bij (fun bs _ => Cslib.BitString.equivFin b bs) ?_ ?_ ?_
      · intro bs hbs
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hbs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← ofBits_ofFn bs]
        have := congrArg ZMod.val hbs
        rwa [ZMod.val_natCast] at this
      · intro _ _ _ _ h; exact (Cslib.BitString.equivFin b).injective h
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        refine ⟨(Cslib.BitString.equivFin b).symm m, ?_,
          (Cslib.BitString.equivFin b).apply_symm_apply m⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ofBits_ofFn, (Cslib.BitString.equivFin b).apply_symm_apply]
        apply ZMod.val_injective q
        rw [ZMod.val_natCast, hm]
    rw [hbij1, ← Fintype.card_fin (d + if z.val < r then 1 else 0), ← Finset.card_univ]
    refine (Finset.card_bij (fun (j : Fin (d + if z.val < r then 1 else 0)) _ =>
        (⟨j.val * q + z.val, by
          have hj := j.isLt
          split_ifs at hj with hzr
          · have : j.val * q ≤ d * q := Nat.mul_le_mul_right q (by omega)
            rw [Nat.mul_comm] at hdiv_mod; omega
          · have : (j.val + 1) * q ≤ d * q := Nat.mul_le_mul_right q (by omega)
            rw [Nat.succ_mul] at this
            rw [Nat.mul_comm] at hdiv_mod; omega⟩ : Fin (2 ^ b))) ?_ ?_ ?_).symm
    · intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Nat.mul_add_mod_of_lt hz_lt]
    · intro j₁ _ j₂ _ h
      have hv := congrArg Fin.val h
      dsimp only at hv
      have : j₁.val * q = j₂.val * q := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hq this)
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      have hj_lt : m.val / q < d + if z.val < r then 1 else 0 := by
        have hdm := Nat.div_add_mod m.val q
        have hmlt := m.isLt
        rw [hm] at hdm
        split_ifs with hzr
        · by_contra hge; push Not at hge
          have : (d + 1) * q ≤ (m.val / q) * q := Nat.mul_le_mul_right q hge
          rw [Nat.succ_mul] at this
          rw [Nat.mul_comm] at hdm hdiv_mod; omega
        · by_contra hge; push Not at hge
          have : d * q ≤ (m.val / q) * q := Nat.mul_le_mul_right q hge
          rw [Nat.mul_comm] at hdm hdiv_mod; omega
      refine ⟨⟨m.val / q, hj_lt⟩, Finset.mem_univ _, Fin.ext ?_⟩
      have hdm := Nat.div_add_mod m.val q
      rw [hm, Nat.mul_comm] at hdm; exact hdm
  rw [hprob, hScard]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hnum_eq : ((d + if z.val < r then 1 else 0 : ℕ) : ℝ) / (2 : ℝ) ^ b - 1 / (q : ℝ) =
      ((q : ℝ) * ((d + if z.val < r then 1 else 0 : ℕ) : ℝ) - (2 : ℝ) ^ b) /
        ((q : ℝ) * (2 : ℝ) ^ b) := by
    field_simp
  rw [hnum_eq, abs_div, abs_of_pos (mul_pos hq_pos h2b_pos), div_le_iff₀ (mul_pos hq_pos h2b_pos)]
  have hdivR : (q : ℝ) * (d : ℝ) + (r : ℝ) = (2 : ℝ) ^ b := by exact_mod_cast hdiv_mod
  have hrR_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hrR_lt : (r : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hr_lt
  have hrhs : 1 / (2 : ℝ) ^ b * ((q : ℝ) * (2 : ℝ) ^ b) = (q : ℝ) := by field_simp
  rw [hrhs]
  split_ifs with hzr
  · push_cast
    rw [show (q : ℝ) * ((d : ℝ) + 1) - (2 : ℝ) ^ b = (q : ℝ) - (r : ℝ) by linarith]
    rw [abs_of_nonneg (by linarith)]; linarith
  · push_cast
    rw [show (q : ℝ) * ((d : ℝ) + 0) - (2 : ℝ) ^ b = -(r : ℝ) by linarith]
    rw [abs_neg, abs_of_nonneg hrR_nn]; linarith

end BitsModBias

/-! ### Graph Blow-Up `G^k` and `G^k_⋆` (Claims C.2, C.3, C.4) -/

section GraphBlowup

/-- Subgraph `G^k_⋆ = (V^k, A^k ∪ C^k)` (`main.tex:1477–1478`): complete graphs inside each cloud
plus complete bipartite graphs between clouds adjacent in `G`. -/
def blowupStarGraph {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    SimpleGraph (Fin n × Fin k) where
  Adj p q := (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ G.Adj p.1 q.1
  symm := ⟨fun p q h => by
    rcases h with ⟨h1, h2⟩ | hadj
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr hadj.symm⟩
  loopless := ⟨fun p h => by
    rcases h with ⟨_, h2⟩ | hadj
    · exact h2 rfl
    · exact G.loopless.irrefl p.1 hadj⟩

theorem blowupStarGraph_adj {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (p q : Fin n × Fin k) :
    (blowupStarGraph G k).Adj p q ↔ (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ G.Adj p.1 q.1 := Iff.rfl

instance instDecidableRelBlowupStar {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) : DecidableRel (blowupStarGraph G k).Adj := fun p q =>
  decidable_of_iff _ (blowupStarGraph_adj G k p q).symm

/-- The partial blow-up `LinearEqInstance` `G^k_⋆` (`main.tex:1463–1478`): `0` inside each cloud,
`I.c u v` across original edges of `G`. -/
def blowupStar {n q : ℕ} {G : SimpleGraph (Fin n)} (I : LinearEqInstance (Fin n) G q) (k : ℕ) :
    LinearEqInstance (Fin n × Fin k) (blowupStarGraph G k) q where
  c p r := if p.1 = r.1 then 0 else I.c p.1 r.1
  c_skew p r := by
    by_cases h : p.1 = r.1
    · simp [h]
    · simp only [h, Ne.symm h, ↓reduceIte]
      exact I.c_skew p.1 r.1
  c_diag p := by simp

/-- The complete-graph blow-up `LinearEqInstance` `G^k` (`main.tex:1453–1468`): agrees with
`blowupStar` on `A^k ∪ C^k` and places `gadgets u v` (`u < v`) on every non-edge of `G`. -/
def blowupFull {n q : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (I : LinearEqInstance (Fin n) G q) (k : ℕ)
    (gadgets : Fin n → Fin n → Fin k → Fin k → ZMod q) :
    LinearEqInstance (Fin n × Fin k) (⊤ : SimpleGraph (Fin n × Fin k)) q where
  c p r :=
    if p.1 = r.1 then 0
    else if G.Adj p.1 r.1 then I.c p.1 r.1
    else if p.1.val < r.1.val then gadgets p.1 r.1 p.2 r.2
    else -(gadgets r.1 p.1 r.2 p.2)
  c_skew p r := by
    by_cases h1 : p.1 = r.1
    · simp [h1]
    · have h1' : r.1 ≠ p.1 := Ne.symm h1
      by_cases hadj : G.Adj p.1 r.1
      · have hadj' : G.Adj r.1 p.1 := hadj.symm
        simp only [h1, h1', hadj, hadj', ↓reduceIte]
        exact I.c_skew p.1 r.1
      · have hadj' : ¬ G.Adj r.1 p.1 := fun h => hadj h.symm
        rcases lt_or_gt_of_ne (fun h => h1 (Fin.ext h)) with hlt | hgt
        · have hngt : ¬ r.1.val < p.1.val := by omega
          simp only [h1, h1', hadj, hadj', hlt, hngt, ↓reduceIte]
        · have hnlt : ¬ p.1.val < r.1.val := by omega
          simp only [h1, h1', hadj, hadj', hgt, hnlt, ↓reduceIte, neg_neg]
  c_diag p := by simp

theorem blowupFull_c {n q : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (I : LinearEqInstance (Fin n) G q) (k : ℕ)
    (gadgets : Fin n → Fin n → Fin k → Fin k → ZMod q) (p r : Fin n × Fin k) :
    (blowupFull I k gadgets).c p r =
      if p.1 = r.1 then 0
      else if G.Adj p.1 r.1 then I.c p.1 r.1
      else if p.1.val < r.1.val then gadgets p.1 r.1 p.2 r.2
      else -(gadgets r.1 p.1 r.2 p.2) := by
  unfold blowupFull; rfl

/-- The set `B` of non-edges of `G` (`main.tex:1469–1470`). -/
def nonEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Sym2 (Fin n)) :=
  (⊤ : SimpleGraph (Fin n)).edgeFinset \ G.edgeFinset

/-- Ordered pairs `(u, v)` (`u < v`) forming non-edges of `G`. -/
def nonEdgePairs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1.val < p.2.val ∧ ¬ G.Adj p.1 p.2

theorem mem_nonEdgePairs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Fin n × Fin n) :
    p ∈ nonEdgePairs G ↔ p.1.val < p.2.val ∧ ¬ G.Adj p.1 p.2 := by
  unfold nonEdgePairs; simp

theorem nonEdgePairs_card {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (nonEdgePairs G).card = (nonEdges G).card := by
  classical
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    simp only [nonEdgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [nonEdges, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.top_adj]
    exact ⟨fun h => by have := congrArg Fin.val h; omega, hp.2⟩
  · intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
    simp only [nonEdgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · have hlt1 : u₁.val < v₁.val := h1.1
      have hlt2 : v₁.val < u₁.val := h2.1
      omega
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      simp only [nonEdges, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.top_adj] at he
      rcases lt_or_gt_of_ne (fun h => he.1 (Fin.ext h)) with hlt | hgt
      · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, he.2⟩, rfl⟩
      · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, fun h => he.2 h.symm⟩,
          Sym2.eq_swap⟩

/-- Exact decomposition of `unsatCount` on `G^k` into `G^k_⋆` plus the non-edge gadgets `B^k`. -/
theorem blowupFull_unsatCount_eq {n q k : ℕ} (hq : 0 < q) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (I : LinearEqInstance (Fin n) G q)
    (gadgets : Fin n → Fin n → Fin k → Fin k → ZMod q) (f : Fin n × Fin k → ZMod q) :
    have : NeZero q := ⟨by omega⟩
    (blowupFull I k gadgets).toUG.unsatCount f =
      (blowupStar I k).toUG.unsatCount f +
        ∑ p ∈ nonEdgePairs G,
          (k * k -
            bipartiteSatCount (gadgets p.1 p.2) (fun i => f (p.1, i)) (fun j => f (p.2, j))) := by
  classical
  have : NeZero q := ⟨by omega⟩
  change (blowupFull I k gadgets).toUG.unsatCount f = _
  rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges,
    UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
  let eStar : Finset (Sym2 (Fin n × Fin k)) :=
    ((blowupFull I k gadgets).toUG.unsatEdges f).filter fun e =>
      e ∈ (blowupStarGraph G k).edgeFinset
  let eB : Finset (Sym2 (Fin n × Fin k)) :=
    ((blowupFull I k gadgets).toUG.unsatEdges f).filter fun e =>
      e ∉ (blowupStarGraph G k).edgeFinset
  have hdisj_s : Disjoint eStar eB := by
    rw [Finset.disjoint_left]; intro e h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion_s : eStar ∪ eB = (blowupFull I k gadgets).toUG.unsatEdges f := by
    ext e; simp only [Finset.mem_union, eStar, eB, Finset.mem_filter]; tauto
  have hsplit : eStar.card + eB.card = ((blowupFull I k gadgets).toUG.unsatEdges f).card := by
    rw [← Finset.card_union_of_disjoint hdisj_s, hunion_s]
  have hstar_eq : eStar = (blowupStar I k).toUG.unsatEdges f := by
    ext e
    induction e using Sym2.ind with
    | _ p r =>
      change s(p, r) ∈ ((blowupFull I k gadgets).toUG.unsatEdges f).filter
          (fun e => e ∈ (blowupStarGraph G k).edgeFinset) ↔
        s(p, r) ∈ (blowupStar I k).toUG.unsatEdges f
      rw [Finset.mem_filter, UniqueGamesInstance.mem_unsatEdges,
        UniqueGamesInstance.mem_unsatEdges, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet,
        SimpleGraph.top_adj, blowupStarGraph_adj, UniqueGamesInstance.satisfiesSym2_mk,
        UniqueGamesInstance.satisfiesSym2_mk, LinearEqInstance.toUG_π_apply,
        LinearEqInstance.toUG_π_apply]
      simp only [blowupFull, blowupStar]
      constructor
      · rintro ⟨⟨_, hns⟩, hstar⟩
        refine ⟨hstar, ?_⟩
        rcases hstar with ⟨h1, _⟩ | hadj
        · simpa [h1] using hns
        · have hne : p.1 ≠ r.1 := G.ne_of_adj hadj
          simpa [hne, hadj] using hns
      · rintro ⟨hstar, hns⟩
        refine ⟨⟨?_, ?_⟩, hstar⟩
        · rcases hstar with ⟨_, h2⟩ | hadj
          · exact fun h => h2 (congrArg Prod.snd h)
          · exact fun h => G.ne_of_adj hadj (congrArg Prod.fst h)
        · rcases hstar with ⟨h1, _⟩ | hadj
          · simpa [h1] using hns
          · have hne : p.1 ≠ r.1 := G.ne_of_adj hadj
            simpa [hne, hadj] using hns
  -- Partition `eB` by non-edge pair `(u, v) ∈ nonEdgePairs G` and `(i, j) : Fin k × Fin k`.
  let perPair : Fin n × Fin n → Finset (Sym2 (Fin n × Fin k)) := fun uv =>
    (Finset.univ.filter fun ij : Fin k × Fin k =>
      f (uv.1, ij.1) - f (uv.2, ij.2) ≠ gadgets uv.1 uv.2 ij.1 ij.2).image
      fun ij => s((uv.1, ij.1), (uv.2, ij.2))
  have hper_card : ∀ uv ∈ nonEdgePairs G,
      (perPair uv).card =
        k * k -
          bipartiteSatCount (gadgets uv.1 uv.2) (fun i => f (uv.1, i)) (fun j => f (uv.2, j)) := by
    intro ⟨u, v⟩ huv
    simp only [nonEdgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at huv
    have huv_ne : u ≠ v := fun h => by subst h; omega
    have hinj : Set.InjOn (fun ij : Fin k × Fin k => s((u, ij.1), (v, ij.2)))
        (Finset.univ.filter fun ij : Fin k × Fin k =>
          f (u, ij.1) - f (v, ij.2) ≠ gadgets u v ij.1 ij.2) := by
      intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (congrArg (Prod.snd : Fin n × Fin k → Fin k) h1)
          (congrArg (Prod.snd : Fin n × Fin k → Fin k) h2)
      · exact (huv_ne (congrArg Prod.fst h1)).elim
    rw [Finset.card_image_of_injOn hinj]
    have hcomp : (Finset.univ.filter fun ij : Fin k × Fin k =>
        f (u, ij.1) - f (v, ij.2) ≠ gadgets u v ij.1 ij.2) =
        (Finset.univ.filter fun ij : Fin k × Fin k =>
          f (u, ij.1) - f (v, ij.2) = gadgets u v ij.1 ij.2)ᶜ := by
      ext ij; simp
    rw [hcomp, Finset.card_compl, Fintype.card_prod, Fintype.card_fin]
    rfl
  have heB_eq : eB = (nonEdgePairs G).biUnion perPair := by
    ext e
    induction e using Sym2.ind with
    | _ p r =>
      change s(p, r) ∈ ((blowupFull I k gadgets).toUG.unsatEdges f).filter
          (fun e => e ∉ (blowupStarGraph G k).edgeFinset) ↔
        s(p, r) ∈ (nonEdgePairs G).biUnion perPair
      rw [Finset.mem_filter, UniqueGamesInstance.mem_unsatEdges, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet,
        SimpleGraph.top_adj, blowupStarGraph_adj, UniqueGamesInstance.satisfiesSym2_mk,
        LinearEqInstance.toUG_π_apply, Finset.mem_biUnion]
      simp only [blowupFull, perPair, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, nonEdgePairs, not_or, not_and]
      constructor
      · rintro ⟨⟨hpr, hns⟩, h1, hnad⟩
        have hu_ne : p.1 ≠ r.1 := fun h => h1 h (fun h2 => hpr (Prod.ext h h2))
        rcases lt_or_gt_of_ne (fun h => hu_ne (Fin.ext h)) with hlt | hgt
        · refine ⟨(p.1, r.1), ⟨hlt, hnad⟩, (p.2, r.2), ?_, rfl⟩
          simp only [hu_ne, hnad, hlt, ↓reduceIte] at hns
          intro heq; apply hns; rw [← heq]; ring
        · have hnad' : ¬ G.Adj r.1 p.1 := fun h => hnad h.symm
          refine ⟨(r.1, p.1), ⟨hgt, hnad'⟩, (r.2, p.2), ?_, Sym2.eq_swap⟩
          have hnlt : ¬ p.1.val < r.1.val := by omega
          simp only [hu_ne, hnad, hnlt, ↓reduceIte] at hns
          intro heq; apply hns
          have : f r - f p = gadgets r.1 p.1 r.2 p.2 := heq
          rw [← this]; ring
      · rintro ⟨⟨u, v⟩, ⟨hlt, hnad⟩, ⟨i, j⟩, hne_eq, heq⟩
        dsimp only at hlt hnad hne_eq heq
        have huv_ne : u ≠ v := fun h => by subst h; omega
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨⟨fun h => huv_ne (congrArg Prod.fst h), ?_⟩, fun h => (huv_ne h).elim, hnad⟩
          simp only [huv_ne, hnad, hlt, ↓reduceIte]
          intro hsat; apply hne_eq; rw [hsat]; ring
        · have hvu_ne : v ≠ u := huv_ne.symm
          have hnad' : ¬ G.Adj v u := fun h => hnad h.symm
          have hnlt : ¬ v.val < u.val := by omega
          refine ⟨⟨fun h => hvu_ne (congrArg Prod.fst h), ?_⟩, fun h => (hvu_ne h).elim, hnad'⟩
          simp only [hvu_ne, hnad', hnlt, ↓reduceIte]
          intro hsat; apply hne_eq
          have := congrArg (fun z => z - f (v, j) + gadgets u v i j) hsat
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
  have hdisj : Set.PairwiseDisjoint (nonEdgePairs G : Set (Fin n × Fin n)) perPair := by
    intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 hne
    simp only [Finset.mem_coe, nonEdgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [Function.onFun, Finset.disjoint_left]
    intro e he1 he2
    simp only [perPair, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
    obtain ⟨⟨i₁, j₁⟩, _, rfl⟩ := he1
    obtain ⟨⟨i₂, j₂⟩, _, heq⟩ := he2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hne (Prod.ext (congrArg Prod.fst ha).symm (congrArg Prod.fst hb).symm)
    · have hfa := congrArg Prod.fst ha; have hfb := congrArg Prod.fst hb
      dsimp only at h1 h2 hfa hfb; subst hfa; subst hfb; omega
  have heB_card : eB.card = ∑ p ∈ nonEdgePairs G,
      (k * k -
        bipartiteSatCount (gadgets p.1 p.2) (fun i => f (p.1, i)) (fun j => f (p.2, j))) := by
    rw [heB_eq, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl hper_card
  rw [← hsplit, ← hstar_eq, heB_card]

/-- **Claim C.2 (`main.tex:1483–1486`)**:
If every non-edge gadget `gadgets u v` (`u < v`, `¬ G.Adj u v`) satisfies
`|bipartiteSatCount (gadgets u v) x y - k^2 / q| ≤ E` for all `x, y`, then
`|val(G^k) - val(G^k_⋆) - k^2 * |B| * (q - 1) / q| ≤ |B| * E`. -/
theorem blowup_optVal_approx {n q k : ℕ} (hq : 0 < q) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (I : LinearEqInstance (Fin n) G q)
    (gadgets : Fin n → Fin n → Fin k → Fin k → ZMod q) {E : ℝ}
    (hgad : ∀ u v : Fin n, u.val < v.val → ¬ G.Adj u v →
      ∀ x y : Fin k → ZMod q,
        |(bipartiteSatCount (gadgets u v) x y : ℝ) - (k : ℝ) ^ 2 / (q : ℝ)| ≤ E) :
    have : NeZero q := ⟨by omega⟩
    |((blowupFull I k gadgets).toUG.optVal : ℝ) - ((blowupStar I k).toUG.optVal : ℝ) -
        (k : ℝ) ^ 2 * ((nonEdges G).card : ℝ) * (((q : ℝ) - 1) / (q : ℝ))| ≤
      ((nonEdges G).card : ℝ) * E := by
  classical
  have : NeZero q := ⟨by omega⟩
  change |((blowupFull I k gadgets).toUG.optVal : ℝ) - ((blowupStar I k).toUG.optVal : ℝ) -
      (k : ℝ) ^ 2 * ((nonEdges G).card : ℝ) * (((q : ℝ) - 1) / (q : ℝ))| ≤
    ((nonEdges G).card : ℝ) * E
  have hper_f : ∀ f : Fin n × Fin k → ZMod q,
      |((blowupFull I k gadgets).toUG.unsatCount f : ℝ) -
          ((blowupStar I k).toUG.unsatCount f : ℝ) -
          (k : ℝ) ^ 2 * ((nonEdges G).card : ℝ) * (((q : ℝ) - 1) / (q : ℝ))| ≤
        ((nonEdges G).card : ℝ) * E := by
    intro f
    have heq := blowupFull_unsatCount_eq hq I gadgets f
    have heqR : ((blowupFull I k gadgets).toUG.unsatCount f : ℝ) -
        ((blowupStar I k).toUG.unsatCount f : ℝ) =
        ∑ p ∈ nonEdgePairs G,
          ((k : ℝ) ^ 2 - (bipartiteSatCount (gadgets p.1 p.2)
            (fun i => f (p.1, i)) (fun j => f (p.2, j)) : ℝ)) := by
      have hcast : ((blowupFull I k gadgets).toUG.unsatCount f : ℝ) =
          ((blowupStar I k).toUG.unsatCount f : ℝ) +
            ∑ p ∈ nonEdgePairs G, ((k * k - bipartiteSatCount (gadgets p.1 p.2)
              (fun i => f (p.1, i)) (fun j => f (p.2, j)) : ℕ) : ℝ) := by
        exact_mod_cast heq
      rw [hcast, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hle : bipartiteSatCount (gadgets p.1 p.2) (fun i => f (p.1, i)) (fun j => f (p.2, j)) ≤
          k * k := by
        unfold bipartiteSatCount
        exact (Finset.card_filter_le _ _).trans (by simp [Fintype.card_prod])
      rw [Nat.cast_sub hle]; push_cast; ring
    have hconst : (k : ℝ) ^ 2 * ((nonEdges G).card : ℝ) * (((q : ℝ) - 1) / (q : ℝ)) =
        ∑ _p ∈ nonEdgePairs G, ((k : ℝ) ^ 2 * (((q : ℝ) - 1) / (q : ℝ))) := by
      rw [Finset.sum_const, nsmul_eq_mul, nonEdgePairs_card]; ring
    rw [heqR, hconst, ← Finset.sum_sub_distrib]
    calc |∑ p ∈ nonEdgePairs G,
            (((k : ℝ) ^ 2 - (bipartiteSatCount (gadgets p.1 p.2)
              (fun i => f (p.1, i)) (fun j => f (p.2, j)) : ℝ)) -
              (k : ℝ) ^ 2 * (((q : ℝ) - 1) / (q : ℝ)))|
        ≤ ∑ p ∈ nonEdgePairs G,
            |((k : ℝ) ^ 2 - (bipartiteSatCount (gadgets p.1 p.2)
              (fun i => f (p.1, i)) (fun j => f (p.2, j)) : ℝ)) -
              (k : ℝ) ^ 2 * (((q : ℝ) - 1) / (q : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ nonEdgePairs G, E := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [nonEdgePairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hrew : ((k : ℝ) ^ 2 - (bipartiteSatCount (gadgets p.1 p.2)
              (fun i => f (p.1, i)) (fun j => f (p.2, j)) : ℝ)) -
              (k : ℝ) ^ 2 * (((q : ℝ) - 1) / (q : ℝ)) =
              -((bipartiteSatCount (gadgets p.1 p.2)
                (fun i => f (p.1, i)) (fun j => f (p.2, j)) : ℝ) - (k : ℝ) ^ 2 / (q : ℝ)) := by
            have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp; ring
          rw [hrew, abs_neg]
          exact hgad p.1 p.2 hp.1 hp.2 _ _
      _ = ((nonEdges G).card : ℝ) * E := by
          rw [Finset.sum_const, nsmul_eq_mul, nonEdgePairs_card]
  obtain ⟨fFull, hfFull⟩ := (blowupFull I k gadgets).toUG.exists_optimal
  obtain ⟨fStar, hfStar⟩ := (blowupStar I k).toUG.exists_optimal
  have h1 := (abs_le.mp (hper_f fStar)).2
  have h2 := (abs_le.mp (hper_f fFull)).1
  have hopt_full_le : ((blowupFull I k gadgets).toUG.optVal : ℝ) ≤
      ((blowupFull I k gadgets).toUG.unsatCount fStar : ℝ) :=
    Nat.cast_le.mpr ((blowupFull I k gadgets).toUG.optVal_le fStar)
  have hopt_star_le : ((blowupStar I k).toUG.optVal : ℝ) ≤
      ((blowupStar I k).toUG.unsatCount fFull : ℝ) :=
    Nat.cast_le.mpr ((blowupStar I k).toUG.optVal_le fFull)
  rw [hfStar] at h1
  rw [hfFull] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Claim C.3 (`main.tex:1490–1503`)**: `val(G^k_⋆) ≤ k^2 * val(G)`. -/
theorem blowupStar_optVal_le {n q k : ℕ} (hq : 0 < q) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (I : LinearEqInstance (Fin n) G q) :
    have : NeZero q := ⟨by omega⟩
    (blowupStar I k).toUG.optVal ≤ k ^ 2 * I.toUG.optVal := by
  classical
  have : NeZero q := ⟨by omega⟩
  change (blowupStar I k).toUG.optVal ≤ k ^ 2 * I.toUG.optVal
  obtain ⟨x, hx⟩ := I.toUG.exists_optimal
  let f : Fin n × Fin k → ZMod q := fun p => x p.1
  have hcnt : (blowupStar I k).toUG.unsatCount f = k ^ 2 * I.toUG.unsatCount x := by
    rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges,
      UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
    let eG := I.toUG.unsatEdges x
    let lift : Sym2 (Fin n) → Finset (Sym2 (Fin n × Fin k)) := fun e =>
      (Finset.univ : Finset (Fin k × Fin k)).image fun ij =>
        Sym2.lift ⟨fun u v => if u.val < v.val then s((u, ij.1), (v, ij.2))
          else s((v, ij.1), (u, ij.2)),
          fun u v => by
            dsimp only
            by_cases h1 : u.val < v.val
            · have h2 : ¬ v.val < u.val := by omega
              simp [h1, h2]
            · by_cases h2 : v.val < u.val
              · simp [h1, h2]
              · have huv : u = v := Fin.ext (by omega)
                subst huv; simp⟩ e
    have hcard_lift : ∀ e ∈ eG, (lift e).card = k ^ 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        simp only [eG, UniqueGamesInstance.mem_unsatEdges, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet] at he
        have huv : u ≠ v := G.ne_of_adj he.1
        have hinj : Set.InjOn (fun ij : Fin k × Fin k =>
            if u.val < v.val then s((u, ij.1), (v, ij.2)) else s((v, ij.1), (u, ij.2)))
            (Finset.univ : Finset (Fin k × Fin k)) := by
          intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
          split_ifs at h
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
            · exact Prod.ext (congrArg (Prod.snd : Fin n × Fin k → Fin k) h1)
                (congrArg (Prod.snd : Fin n × Fin k → Fin k) h2)
            · exact (huv (congrArg Prod.fst h1)).elim
          · rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, h2⟩ | ⟨h1, _⟩
            · exact Prod.ext (congrArg (Prod.snd : Fin n × Fin k → Fin k) h1)
                (congrArg (Prod.snd : Fin n × Fin k → Fin k) h2)
            · exact (huv.symm (congrArg Prod.fst h1)).elim
        dsimp only [lift]
        simp only [Sym2.lift_mk]
        rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, sq]
    have hdisj : Set.PairwiseDisjoint (eG : Set (Sym2 (Fin n))) lift := by
      intro e₁ h1 e₂ h2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          simp only [lift, Finset.mem_image, Finset.mem_univ, true_and, Sym2.lift_mk] at he1 he2
          obtain ⟨⟨i₁, j₁⟩, rfl⟩ := he1
          obtain ⟨⟨i₂, j₂⟩, heq⟩ := he2
          apply hne
          have hmap := congrArg (Sym2.map Prod.fst) heq
          split_ifs at hmap <;> simp only [Sym2.map_mk] at hmap
          · exact hmap.symm
          · exact Sym2.eq_swap.trans hmap.symm
          · exact hmap.symm.trans Sym2.eq_swap
          · exact Sym2.eq_swap.trans (hmap.symm.trans Sym2.eq_swap)
    have hunion : (blowupStar I k).toUG.unsatEdges f = eG.biUnion lift := by
      ext e
      induction e using Sym2.ind with
      | _ p r =>
        rw [UniqueGamesInstance.mem_unsatEdges, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, blowupStarGraph_adj,
          UniqueGamesInstance.satisfiesSym2_mk, LinearEqInstance.toUG_π_apply]
        simp only [blowupStar, f, Finset.mem_biUnion, lift, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hstar, hns⟩
          rcases hstar with ⟨h1, _⟩ | hadj
          · simp [h1] at hns
          · have hne : p.1 ≠ r.1 := G.ne_of_adj hadj
            simp only [hne, ↓reduceIte] at hns
            refine ⟨s(p.1, r.1), ?_, ?_⟩
            · rw [show eG = I.toUG.unsatEdges x from rfl, UniqueGamesInstance.mem_unsatEdges,
                SimpleGraph.mem_edgeFinset, UniqueGamesInstance.satisfiesSym2_mk,
                LinearEqInstance.toUG_π_apply]
              exact ⟨hadj, hns⟩
            · rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
              · exact ⟨(p.2, r.2), by simp only [Sym2.lift_mk, hlt, ↓reduceIte]⟩
              · exact ⟨(r.2, p.2), by
                  simp only [Sym2.lift_mk, show ¬ p.1.val < r.1.val by omega, ↓reduceIte,
                    Sym2.eq_swap]⟩
        · rintro ⟨e0, he0, ⟨i, j⟩, heq⟩
          induction e0 using Sym2.ind with
          | _ u v =>
            rw [show eG = I.toUG.unsatEdges x from rfl, UniqueGamesInstance.mem_unsatEdges,
              SimpleGraph.mem_edgeFinset, UniqueGamesInstance.satisfiesSym2_mk,
              LinearEqInstance.toUG_π_apply] at he0
            simp only [Sym2.lift_mk] at heq
            have huv : u ≠ v := G.ne_of_adj he0.1
            have hflip : ¬ x u = x v - I.c v u := by
              intro hsat; apply he0.2
              rw [I.c_skew u v] at hsat
              have := congrArg (fun z => z - I.c u v) hsat
              simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this.symm
            split_ifs at heq
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨Or.inr he0.1, by simp [huv, he0.2]⟩
              · exact ⟨Or.inr he0.1.symm, by simp [huv.symm, hflip]⟩
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨Or.inr he0.1.symm, by simp [huv.symm, hflip]⟩
              · exact ⟨Or.inr he0.1, by simp [huv, he0.2]⟩
    rw [hunion, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard_lift,
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hx, ← hcnt]
  exact (blowupStar I k).toUG.optVal_le f

/-- **Claim C.4 (`main.tex:1505–1518`)**: `k^2 * val(G) ≤ val(G^k_⋆)` for every `k ≥ 1`. -/
theorem le_blowupStar_optVal {n q k : ℕ} (hq : 0 < q) (hk : 0 < k) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (I : LinearEqInstance (Fin n) G q) :
    have : NeZero q := ⟨by omega⟩
    k ^ 2 * I.toUG.optVal ≤ (blowupStar I k).toUG.optVal := by
  classical
  have : NeZero q := ⟨by omega⟩
  change k ^ 2 * I.toUG.optVal ≤ (blowupStar I k).toUG.optVal
  by_cases hn2 : n < 2
  · have hopt0 : I.toUG.optVal = 0 := by
      have h0 : I.toUG.unsatCount (fun _ => 0) = 0 := by
        rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have hadj := (SimpleGraph.mem_edgeFinset.mp ((I.toUG.mem_unsatEdges _ _).mp he).1)
          exact G.ne_of_adj hadj (Fin.ext (by omega))
      exact Nat.eq_zero_of_le_zero ((I.toUG.optVal_le _).trans_eq h0)
    rw [hopt0, mul_zero]; exact Nat.zero_le _
  push Not at hn2
  obtain ⟨f, hf⟩ := (blowupStar I k).toUG.exists_optimal
  -- Sum `I.toUG.unsatCount (fun u => f (u, r u))` over all `k^n` choices `r : Fin n → Fin k`.
  have hlhs : k ^ n * I.toUG.optVal ≤
      ∑ r : Fin n → Fin k, I.toUG.unsatCount (fun u => f (u, r u)) := by
    calc k ^ n * I.toUG.optVal
        = ∑ _r : Fin n → Fin k, I.toUG.optVal := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ r : Fin n → Fin k, I.toUG.unsatCount (fun u => f (u, r u)) :=
          Finset.sum_le_sum fun r _ => I.toUG.optVal_le _
  -- Swap sums: each edge `s(u, v) ∈ G.edgeFinset` contributes `k^(n-2) * (# unsat (i, j) pairs)`.
  have hrhs : ∑ r : Fin n → Fin k, I.toUG.unsatCount (fun u => f (u, r u)) ≤
      k ^ (n - 2) * (blowupStar I k).toUG.unsatCount f := by
    have hrew : ∀ r : Fin n → Fin k, I.toUG.unsatCount (fun u => f (u, r u)) =
        ∑ e ∈ G.edgeFinset, if ¬ I.toUG.SatisfiesSym2 (fun u => f (u, r u)) e then 1 else 0 := by
      intro r
      rw [UniqueGamesInstance.unsatCount_eq_card_unsatEdges, ← Finset.sum_filter,
        Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext e
      simp [UniqueGamesInstance.mem_unsatEdges]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    -- For each `e ∈ G.edgeFinset`, let `badE e` be the set of unsatisfied lifted edges above `e`.
    let badE : Sym2 (Fin n) → Finset (Sym2 (Fin n × Fin k)) := fun e =>
      ((blowupStar I k).toUG.unsatEdges f).filter fun e' => Sym2.map Prod.fst e' = e
    have hper_e : ∀ e ∈ G.edgeFinset,
        ∑ r : Fin n → Fin k,
          (if ¬ I.toUG.SatisfiesSym2 (fun u => f (u, r u)) e then 1 else 0) =
        k ^ (n - 2) * (badE e).card := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        have huv : u ≠ v := G.ne_of_adj hadj
        -- Factor `Fin n → Fin k` into `(Fin k × Fin k) × ({w // w ≠ u ∧ w ≠ v} → Fin k)`.
        let Rest := { w : Fin n // w ≠ u ∧ w ≠ v }
        let equivR : (Fin n → Fin k) ≃ (Fin k × Fin k) × (Rest → Fin k) :=
          { toFun := fun r => ((r u, r v), fun w => r w.val)
            invFun := fun p w => if hwu : w = u then p.1.1
              else if hwv : w = v then p.1.2
              else p.2 ⟨w, hwu, hwv⟩
            left_inv := fun r => by
              ext w; dsimp only; split_ifs with h1 h2
              · subst h1; rfl
              · subst h2; rfl
              · rfl
            right_inv := fun ⟨⟨i, j⟩, g⟩ => by
              ext
              · simp
              · simp [huv.symm]
              · rename_i w; simp [w.prop.1, w.prop.2] }
        have hcard_rest : Fintype.card Rest = n - 2 := by
          have h1 : Fintype.card Rest = ((Finset.univ.erase u).erase v).card := by
            rw [Fintype.card_subtype]
            congr 1; ext w; simp [and_comm]
          rw [h1, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
          omega
        rw [Fintype.sum_equiv equivR _ (fun p =>
          if ¬ I.toUG.SatisfiesEdge (fun w => f (w, equivR.symm p w)) u v then 1 else 0)
          (fun r => by
            simp only [UniqueGamesInstance.satisfiesSym2_mk, UniqueGamesInstance.satisfiesEdge_iff,
              equivR.symm_apply_apply])]
        rw [Fintype.sum_prod_type]
        have hindep : ∀ (ij : Fin k × Fin k) (g : Rest → Fin k),
            I.toUG.SatisfiesEdge (fun w => f (w, equivR.symm (ij, g) w)) u v ↔
            (blowupStar I k).toUG.SatisfiesEdge f (u, ij.1) (v, ij.2) := by
          intro ⟨i, j⟩ g
          rw [UniqueGamesInstance.satisfiesEdge_iff, UniqueGamesInstance.satisfiesEdge_iff,
            LinearEqInstance.toUG_π_apply, LinearEqInstance.toUG_π_apply]
          simp only [blowupStar, huv, ↓reduceIte, equivR, Equiv.coe_fn_symm_mk, huv.symm,
            ↓reduceDIte]
        simp_rw [hindep, Finset.sum_const, Finset.card_univ, Fintype.card_fun, hcard_rest,
          Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
        congr 1
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        refine Finset.card_bij (fun (ij : Fin k × Fin k) _ => s((u, ij.1), (v, ij.2))) ?_ ?_ ?_
        · intro ⟨i, j⟩ hij
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
          rw [show badE s(u, v) = ((blowupStar I k).toUG.unsatEdges f).filter
              (fun e' => Sym2.map Prod.fst e' = s(u, v)) from rfl,
            Finset.mem_filter, UniqueGamesInstance.mem_unsatEdges, SimpleGraph.mem_edgeFinset,
            UniqueGamesInstance.satisfiesSym2_mk, ← UniqueGamesInstance.satisfiesEdge_iff,
            Sym2.map_mk]
          exact ⟨⟨Or.inr hadj, hij⟩, rfl⟩
        · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact Prod.ext (congrArg (Prod.snd : Fin n × Fin k → Fin k) h1)
              (congrArg (Prod.snd : Fin n × Fin k → Fin k) h2)
          · exact (huv (congrArg Prod.fst h1)).elim
        · intro e' he'
          induction e' using Sym2.ind with
          | _ p r =>
            rw [show badE s(u, v) = ((blowupStar I k).toUG.unsatEdges f).filter
                (fun e' => Sym2.map Prod.fst e' = s(u, v)) from rfl,
              Finset.mem_filter, UniqueGamesInstance.mem_unsatEdges,
              UniqueGamesInstance.satisfiesSym2_mk, ← UniqueGamesInstance.satisfiesEdge_iff,
              Sym2.map_mk, Sym2.eq_iff] at he'
            rcases he'.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨(p.2, r.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.1.2⟩, rfl⟩
            · exact ⟨(r.2, p.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun h => he'.1.2 ((blowupStar I k).toUG.satisfiesEdge_comm f _ _ |>.mpr h)⟩,
                Sym2.eq_swap⟩
    rw [Finset.sum_congr rfl hper_e, ← Finset.mul_sum]
    refine Nat.mul_le_mul_left _ ?_
    have hdisj : Set.PairwiseDisjoint (G.edgeFinset : Set (Sym2 (Fin n))) badE := by
      intro e₁ _ e₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e' h1 h2
      simp only [badE, Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    rw [← Finset.card_biUnion hdisj, UniqueGamesInstance.unsatCount_eq_card_unsatEdges]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
  have hcomb : k ^ (n - 2) * (k ^ 2 * I.toUG.optVal) ≤
      k ^ (n - 2) * (blowupStar I k).toUG.optVal := by
    rw [← hf, ← mul_assoc, ← pow_add, show n - 2 + 2 = n by omega]
    exact hlhs.trans hrhs
  exact Nat.le_of_mul_le_mul_left hcomb (pow_pos hk (n - 2))

/-- Exact equality `val(G^k_⋆) = k^2 * val(G)` (combining Claims C.3 and C.4). -/
theorem blowupStar_optVal_eq {n q k : ℕ} (hq : 0 < q) (hk : 0 < k) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (I : LinearEqInstance (Fin n) G q) :
    have : NeZero q := ⟨by omega⟩
    (blowupStar I k).toUG.optVal = k ^ 2 * I.toUG.optVal :=
  le_antisymm (blowupStar_optVal_le hq I) (le_blowupStar_optVal hq hk I)

end GraphBlowup

end Papers.arxiv_2110_11851
