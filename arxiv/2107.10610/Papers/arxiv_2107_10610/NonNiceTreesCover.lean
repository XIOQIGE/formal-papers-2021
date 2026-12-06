module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, "Generalized Turán problems
   for $K_{2,t}$", arXiv:2107.10610, https://arxiv.org/abs/2107.10610, DOI:
   https://doi.org/10.37236/10588. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_10610.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# 2-Covers and Parent-Augmented Free-Vertex Formulas (`arxiv-2107.10610`)

Develops the 2-cover framework (`HasTwoCover`), the non-asymptotic $K_{2,t}$-free embedding bound
(`pinnedCopyCount_le_of_hasTwoCover`), parent-augmented trees (`addParent`), and the free-vertex
formulas (`freeCount`, `otherScore2`) underlying the 3-state rooted-tree dynamic program for
arbitrary trees.

## Main declarations (`Papers.arxiv_2107_10610`)

* `HasTwoCover`, `hasTwoCover_iff`, `HasTwoCover.mono`: existence of vertex set `X` (weight `2`)
  and edge set `E` (weight `3`) whose 2-closure with `S` is `Finset.univ`.
* `pinnedCopyCount_le_of_hasTwoCover`: non-asymptotic $K_{2,t}$-free embedding bound from a
  2-cover.
* `addParent`, `freeCount`, `otherScore2`: parent-augmented graph, free-vertex count in a
  component of `T \ H`, and `score2` decomposition formulas for `addParent`.
-/

public section

noncomputable section

open Finset Function SimpleGraph

namespace Papers.arxiv_2107_10610

/-! ### 1. 2-Covers and $K_{2,t}$-Free Embedding Upper Bounds -/

section TwoCover

/-- A *2-cover* of `(T, S)` of cost at most `cost` consists of vertices `X` (cost `2` each) and
edges `E` of `T` (cost `3` each) such that `twoClosure T (S ∪ X ∪ V(E)) = Finset.univ`. -/
def HasTwoCover {W : Type*} [Fintype W] (T : SimpleGraph W) (S : Finset W) (cost : ℕ) : Prop := by
  classical
  exact ∃ (X : Finset W) (E : Finset (W × W)),
    (∀ e ∈ E, T.Adj e.1 e.2) ∧
    twoClosure T (S ∪ X ∪ E.biUnion fun e ↦ {e.1, e.2}) = Finset.univ ∧
    2 * #X + 3 * #E ≤ cost

/-- Unfolding characterization of `HasTwoCover`. -/
theorem hasTwoCover_iff {W : Type*} [Fintype W] [DecidableEq W] (T : SimpleGraph W)
    (S : Finset W) (cost : ℕ) :
    HasTwoCover T S cost ↔
      ∃ (X : Finset W) (E : Finset (W × W)),
        (∀ e ∈ E, T.Adj e.1 e.2) ∧
        twoClosure T (S ∪ X ∪ E.biUnion fun e ↦ {e.1, e.2}) = Finset.univ ∧
        2 * #X + 3 * #E ≤ cost := by
  unfold HasTwoCover
  convert Iff.rfl

/-- `HasTwoCover` is monotone in the cost bound. -/
theorem HasTwoCover.mono {W : Type*} [Fintype W] {T : SimpleGraph W} {S : Finset W}
    {c₁ c₂ : ℕ} (h : HasTwoCover T S c₁) (hle : c₁ ≤ c₂) : HasTwoCover T S c₂ := by
  classical
  rw [hasTwoCover_iff] at h ⊢
  rcases h with ⟨X, E, hE, hcl, hcost⟩
  exact ⟨X, E, hE, hcl, hcost.trans hle⟩

/-- `twoClosure` is monotone with respect to subset inclusion. -/
theorem twoClosure_mono {W : Type*} [Fintype W] (T : SimpleGraph W)
    {S₁ S₂ : Finset W} (hS : S₁ ⊆ S₂) : twoClosure T S₁ ⊆ twoClosure T S₂ :=
  twoClosure_subset_of_isTwoClosed T (hS.trans (subset_twoClosure T S₂))
    (isTwoClosed_twoClosure T S₂)

private lemma twoClosure_eq_of_subset_twoClosure {W : Type*} [Fintype W] (T : SimpleGraph W)
    {S₁ S₂ : Finset W} (h₁ : S₁ ⊆ S₂) (h₂ : S₂ ⊆ twoClosure T S₁) :
    twoClosure T S₂ = twoClosure T S₁ :=
  Finset.Subset.antisymm
    (twoClosure_subset_of_isTwoClosed T h₂ (isTwoClosed_twoClosure T S₁))
    (twoClosure_mono T h₁)

/-- Pinning one additional vertex `r` can be absorbed into a 2-cover at cost `+2`. -/
theorem hasTwoCover_of_insert_vertex {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} {S : Finset W} {r : W} {c : ℕ}
    (h : HasTwoCover T (insert r S) c) : HasTwoCover T S (c + 2) := by
  rw [hasTwoCover_iff] at h ⊢
  rcases h with ⟨X, E, hE, hcl, hcost⟩
  refine ⟨insert r X, E, hE, ?_, ?_⟩
  · have heq : S ∪ insert r X ∪ E.biUnion (fun e ↦ {e.1, e.2}) =
        insert r S ∪ X ∪ E.biUnion fun e ↦ {e.1, e.2} := by
      ext w; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rw [heq]; exact hcl
  · have hcard : #(insert r X) ≤ #X + 1 := Finset.card_insert_le r X
    omega

private lemma pinnedCopyCount_univ_le_one {W V : Type*} [Fintype W] (T : SimpleGraph W)
    (G : SimpleGraph V) (y : W → V) : pinnedCopyCount T Finset.univ G y ≤ 1 := by
  rw [pinnedCopyCount_def]
  have hsub : Subsingleton {f : T.Copy G // ∀ w ∈ (Finset.univ : Finset W), f w = y w} :=
    ⟨fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ ↦ Subtype.ext <| Copy.ext fun w ↦
      (hf₁ w (Finset.mem_univ w)).trans (hf₂ w (Finset.mem_univ w)).symm⟩
  let _ := Fintype.ofFinite {f : T.Copy G // ∀ w ∈ (Finset.univ : Finset W), f w = y w}
  rw [← Fintype.card_eq_nat_card]
  exact Fintype.card_le_one_iff_subsingleton.mpr hsub

private lemma pinnedCopyCount_le_of_twoClosure_aux {W V : Type*} [Fintype W] [Finite V]
    [DecidableEq W] (T : SimpleGraph W) {G : SimpleGraph V}
    {t : ℕ} (ht : 1 ≤ t) (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) :
    ∀ n : ℕ, ∀ (S₀ : Finset W) (M : ℕ),
      #(twoClosure T S₀ \ S₀) = n →
      (∀ y : W → V, pinnedCopyCount T (twoClosure T S₀) G y ≤ M) →
      ∀ x : W → V, pinnedCopyCount T S₀ G x ≤ (t - 1) ^ n * M := by
  classical
  let _ := Fintype.ofFinite V
  intro n
  induction n with
  | zero =>
      intro S₀ M hn hM x
      have heq : S₀ = twoClosure T S₀ := by
        refine Finset.Subset.antisymm (subset_twoClosure T S₀) fun w hw ↦ ?_
        by_contra hnot
        have hpos : 0 < #(twoClosure T S₀ \ S₀) :=
          Finset.card_pos.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hw, hnot⟩⟩
        omega
      rw [pow_zero, one_mul, heq]
      exact hM x
  | succ m ih =>
      intro S₀ M hn hM x
      have hnot_cl : ¬IsTwoClosed T S₀ := by
        intro hcl
        have hsub : twoClosure T S₀ ⊆ S₀ := twoClosure_subset_of_isTwoClosed T Subset.rfl hcl
        have hempty : twoClosure T S₀ \ S₀ = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
        rw [hempty, Finset.card_empty] at hn; omega
      rw [isTwoClosed_def] at hnot_cl
      push Not at hnot_cl
      obtain ⟨v, hv, u₁, hu₁, u₂, hu₂, hadj₁, hadj₂, hne⟩ := hnot_cl
      have hv_cl : v ∈ twoClosure T S₀ := by
        by_contra hv_not
        exact hne ((isTwoClosed_def T _).mp (isTwoClosed_twoClosure T S₀) v hv_not
          u₁ (subset_twoClosure T S₀ hu₁) u₂ (subset_twoClosure T S₀ hu₂) hadj₁ hadj₂)
      have hcl_ins : twoClosure T (insert v S₀) = twoClosure T S₀ :=
        twoClosure_eq_of_subset_twoClosure T (Finset.subset_insert v S₀)
          (Finset.insert_subset_iff.mpr ⟨hv_cl, subset_twoClosure T S₀⟩)
      have hcard_ins : #(twoClosure T (insert v S₀) \ insert v S₀) = m := by
        rw [hcl_ins]
        have hsdiff : twoClosure T S₀ \ insert v S₀ = (twoClosure T S₀ \ S₀).erase v := by
          ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [hsdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hv_cl, hv⟩), hn]
        omega
      have hstep := pinnedCopyCount_two_neighbors_le T hv hu₁ hu₂ hne hadj₁ hadj₂ ht hfree x
        ((t - 1) ^ m * M) fun y _ ↦
          ih (insert v S₀) M hcard_ins (fun z ↦ hcl_ins ▸ hM z) (Function.update x v y)
      calc pinnedCopyCount T S₀ G x
          ≤ (t - 1) * ((t - 1) ^ m * M) := hstep
        _ = (t - 1) ^ (m + 1) * M := by rw [pow_succ', mul_assoc]

private lemma pinnedCopyCount_le_of_twoClosure_eq_univ {W V : Type*} [Fintype W] [Finite V]
    (T : SimpleGraph W) {S₀ : Finset W}
    (hcl : twoClosure T S₀ = Finset.univ) {G : SimpleGraph V}
    {t : ℕ} (ht : 2 ≤ t) (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G)
    (x : W → V) : pinnedCopyCount T S₀ G x ≤ (t - 1) ^ Fintype.card W := by
  classical
  have h1 := pinnedCopyCount_le_of_twoClosure_aux T (by omega) hfree
    #(twoClosure T S₀ \ S₀) S₀ 1 rfl
    (fun y ↦ hcl ▸ pinnedCopyCount_univ_le_one T G y) x
  rw [mul_one] at h1
  refine h1.trans (Nat.pow_le_pow_right (by omega) ?_)
  exact (Finset.card_le_univ _).trans_eq Finset.card_univ

private lemma pinnedCopyCount_le_of_union_edge {W V : Type*} [Finite W] [Fintype V]
    [DecidableEq W] (T : SimpleGraph W) {S : Finset W} {u v : W} (huv : T.Adj u v)
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : ℕ)
    (hM : ∀ y : W → V, pinnedCopyCount T (S ∪ {u, v}) G y ≤ M) (x : W → V) :
    pinnedCopyCount T S G x ≤ (2 * #G.edgeFinset) * M := by
  classical
  have _ : Finite (T.Copy G) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have _ : Finite ((⊤ : SimpleGraph (Fin 2)) →g G) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let π : {f : T.Copy G // ∀ w ∈ S, f w = x w} → ((⊤ : SimpleGraph (Fin 2)) →g G) :=
    fun f ↦
      { toFun := ![f.1 u, f.1 v]
        map_rel' := by
          intro i j hij
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact f.1.toHom.map_rel huv
          · exact (f.1.toHom.map_rel huv).symm
          · exact absurd rfl hij }
  rw [pinnedCopyCount_def, Nat.card_congr (Equiv.sigmaFiberEquiv π).symm, Nat.card_sigma]
  have hfib : ∀ φ : (⊤ : SimpleGraph (Fin 2)) →g G,
      Nat.card {f : {f : T.Copy G // ∀ w ∈ S, f w = x w} // π f = φ} ≤ M := by
    intro φ
    let yφ : W → V := fun w ↦ if w = u then φ 0 else if w = v then φ 1 else x w
    have huv_ne : u ≠ v := T.ne_of_adj huv
    let emb : {f : {f : T.Copy G // ∀ w ∈ S, f w = x w} // π f = φ} →
        {f : T.Copy G // ∀ w ∈ S ∪ {u, v}, f w = yφ w} :=
      fun f ↦ ⟨f.1.1, fun w hw ↦ by
        have h0 : f.1.1 u = φ 0 := by simpa [π] using DFunLike.congr_fun f.2 0
        have h1 : f.1.1 v = φ 1 := by simpa [π] using DFunLike.congr_fun f.2 1
        by_cases hwu : w = u
        · subst hwu; simp [yφ, h0]
        · by_cases hwv : w = v
          · subst hwv; simp [yφ, huv_ne.symm, h1]
          · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with hwS | rfl | rfl
            · simp [yφ, hwu, hwv, f.1.2 w hwS]
            · exact absurd rfl hwu
            · exact absurd rfl hwv⟩
    have hinj : Function.Injective emb := fun a b h ↦ by
      have h1 : (emb a).1 = (emb b).1 := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h1)
    refine (Nat.card_le_card_of_injective emb hinj).trans ?_
    simpa [pinnedCopyCount_def] using hM yφ
  calc ∑ φ : (⊤ : SimpleGraph (Fin 2)) →g G,
        Nat.card {f : {f : T.Copy G // ∀ w ∈ S, f w = x w} // π f = φ}
      ≤ ∑ _ : (⊤ : SimpleGraph (Fin 2)) →g G, M := Finset.sum_le_sum fun φ _ ↦ hfib φ
    _ = Fintype.card ((⊤ : SimpleGraph (Fin 2)) →g G) * M := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = (2 * #G.edgeFinset) * M := by
        rw [Fintype.card_eq_nat_card, SimpleGraph.card_top_fin_two_hom]

private lemma pinnedCopyCount_le_of_biUnion_edges {W V : Type*} [Finite W] [Fintype V]
    [DecidableEq W] (T : SimpleGraph W) (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (E : Finset (W × W)), (∀ e ∈ E, T.Adj e.1 e.2) →
      ∀ (S : Finset W) (M : ℕ),
        (∀ y : W → V, pinnedCopyCount T (S ∪ E.biUnion fun e ↦ {e.1, e.2}) G y ≤ M) →
        ∀ x : W → V, pinnedCopyCount T S G x ≤ (2 * #G.edgeFinset) ^ #E * M := by
  intro E
  induction E using Finset.induction_on with
  | empty => intro _ S M hM x; simpa using hM x
  | insert e E' he ih =>
      intro hE S M hM x
      have hE' : ∀ e' ∈ E', T.Adj e'.1 e'.2 :=
        fun e' he' ↦ hE e' (Finset.mem_insert_of_mem he')
      have he_adj : T.Adj e.1 e.2 := hE e (Finset.mem_insert_self e E')
      have hstep := pinnedCopyCount_le_of_union_edge T he_adj G
        ((2 * #G.edgeFinset) ^ #E' * M)
        (fun y ↦ ih hE' (S ∪ {e.1, e.2}) M (fun z ↦ by
          have heq : S ∪ {e.1, e.2} ∪ E'.biUnion (fun e' ↦ {e'.1, e'.2}) =
              S ∪ (insert e E').biUnion fun e' ↦ {e'.1, e'.2} := by
            rw [Finset.biUnion_insert, Finset.union_assoc]
          simpa [heq] using hM z) y) x
      calc pinnedCopyCount T S G x
          ≤ (2 * #G.edgeFinset) * ((2 * #G.edgeFinset) ^ #E' * M) := hstep
        _ = (2 * #G.edgeFinset) ^ #(insert e E') * M := by
            rw [Finset.card_insert_of_notMem he, pow_succ']; ring

private lemma pinnedCopyCount_le_of_union_verts {W V : Type*} [Finite W] [Fintype V]
    [DecidableEq W] (T : SimpleGraph W) (G : SimpleGraph V) (hV : 1 ≤ Fintype.card V) :
    ∀ (X S : Finset W) (M : ℕ),
      (∀ y : W → V, pinnedCopyCount T (S ∪ X) G y ≤ M) →
      ∀ x : W → V, pinnedCopyCount T S G x ≤ (Fintype.card V) ^ #X * M := by
  intro X
  induction X using Finset.induction_on with
  | empty => intro S M hM x; simpa using hM x
  | insert v X' hv ih =>
      intro S M hM x
      have hsub : ∀ y : W → V,
          pinnedCopyCount T (insert v S) G y ≤ (Fintype.card V) ^ #X' * M := fun y ↦
        ih (insert v S) M (fun z ↦ by
          have heq : insert v S ∪ X' = S ∪ insert v X' := by
            ext w; simp only [Finset.mem_union, Finset.mem_insert]; tauto
          simpa [heq] using hM z) y
      have hstep : pinnedCopyCount T S G x ≤ Fintype.card V * ((Fintype.card V) ^ #X' * M) := by
        by_cases hvS : v ∈ S
        · have h1 : insert v S = S := Finset.insert_eq_of_mem hvS
          have hx := hsub x; rw [h1] at hx
          exact hx.trans (Nat.le_mul_of_pos_left _ (by omega))
        · exact pinnedCopyCount_le_card_mul T hvS G x _ fun y ↦ hsub (Function.update x v y)
      calc pinnedCopyCount T S G x
          ≤ Fintype.card V * ((Fintype.card V) ^ #X' * M) := hstep
        _ = (Fintype.card V) ^ #(insert v X') * M := by
            rw [Finset.card_insert_of_notMem hv, pow_succ', mul_assoc]

/-- Non-asymptotic $K_{2,t}$-free embedding bound from a 2-cover of cost `cost`. -/
theorem pinnedCopyCount_le_of_hasTwoCover {W V : Type*} [Fintype W] [Nonempty W] [Fintype V]
    (T : SimpleGraph W) (S : Finset W) (cost : ℕ) (hcov : HasTwoCover T S cost)
    (G : SimpleGraph V) {t : ℕ} (ht : 2 ≤ t)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) (x : W → V) :
    (pinnedCopyCount T S G x : ℝ) ≤
      (((t : ℝ) - 1) ^ Fintype.card W * (Real.sqrt ((t : ℝ) - 1) + 1) ^ cost) *
        (Fintype.card V : ℝ) ^ ((cost : ℝ) / 2) := by
  classical
  have ht1 : (0 : ℝ) ≤ (t : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ t from Nat.cast_le.mpr ht]
  by_cases hV0 : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
    have : IsEmpty {f : T.Copy G // ∀ w ∈ S, f w = x w} :=
      ⟨fun ⟨f, _⟩ ↦ isEmptyElim (f (Classical.arbitrary W))⟩
    rw [pinnedCopyCount_def, Nat.card_of_isEmpty, Nat.cast_zero]
    positivity
  · have hV1 : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero hV0
    have hn1 : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.mpr hV1
    have hn_pos : (0 : ℝ) < Fintype.card V := by linarith
    rw [hasTwoCover_iff] at hcov
    rcases hcov with ⟨X, E, hE, hcl, hcost⟩
    have hnat : pinnedCopyCount T S G x ≤
        (Fintype.card V) ^ #X * ((2 * #G.edgeFinset) ^ #E * (t - 1) ^ Fintype.card W) := by
      refine pinnedCopyCount_le_of_union_verts T G hV1 X S _ (fun y ↦ ?_) x
      exact pinnedCopyCount_le_of_biUnion_edges T G E hE (S ∪ X) _
        (fun z ↦ pinnedCopyCount_le_of_twoClosure_eq_univ T hcl ht hfree z) y
    have hedge : (2 * #G.edgeFinset : ℝ) ≤
        (Real.sqrt ((t : ℝ) - 1) + 1) * (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) := by
      have hsum := sum_degree_le_of_free_k2t (by omega : 1 ≤ t) hfree
      have h2e : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
        exact_mod_cast G.sum_degrees_eq_twice_card_edges
      rw [h2e] at hsum
      have hr32 : (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) =
          (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        conv_lhs => enter [1]; rw [← Real.rpow_one (Fintype.card V : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card V : ℝ) := by
        simpa using Real.sqrt_le_sqrt hn1
      have hn_le : (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← hr32]; nlinarith
      rw [mul_assoc, hr32] at hsum
      linarith
    have hcast : (pinnedCopyCount T S G x : ℝ) ≤
        (Fintype.card V : ℝ) ^ #X *
          ((2 * (#G.edgeFinset : ℝ)) ^ #E * ((t : ℝ) - 1) ^ Fintype.card W) := by
      have hnat_r : (pinnedCopyCount T S G x : ℝ) ≤
          ((Fintype.card V : ℝ) ^ #X *
            ((2 * (#G.edgeFinset : ℝ)) ^ #E * ((t - 1 : ℕ) : ℝ) ^ Fintype.card W)) := by
        exact_mod_cast hnat
      rwa [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at hnat_r
    have hpow_e : (2 * (#G.edgeFinset : ℝ)) ^ #E ≤
        (Real.sqrt ((t : ℝ) - 1) + 1) ^ #E *
          ((Fintype.card V : ℝ) ^ (3 / 2 : ℝ)) ^ #E := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hedge #E
    have hrpow_comb : (Fintype.card V : ℝ) ^ #X * ((Fintype.card V : ℝ) ^ (3 / 2 : ℝ)) ^ #E =
        (Fintype.card V : ℝ) ^ (((2 * #X + 3 * #E : ℕ) : ℝ) / 2) := by
      rw [← Real.rpow_natCast (Fintype.card V : ℝ) #X,
        ← Real.rpow_natCast ((Fintype.card V : ℝ) ^ (3 / 2 : ℝ)) #E,
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
      congr 1; push_cast; ring
    have hrpow_le : (Fintype.card V : ℝ) ^ (((2 * #X + 3 * #E : ℕ) : ℝ) / 2) ≤
        (Fintype.card V : ℝ) ^ ((cost : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by
        have hcost_r : ((2 * #X + 3 * #E : ℕ) : ℝ) ≤ cost := Nat.cast_le.mpr hcost
        linarith)
    have hcoeff_le : (Real.sqrt ((t : ℝ) - 1) + 1) ^ #E ≤
        (Real.sqrt ((t : ℝ) - 1) + 1) ^ cost :=
      pow_le_pow_right₀ (by linarith [Real.sqrt_nonneg ((t : ℝ) - 1)]) (by omega)
    calc (pinnedCopyCount T S G x : ℝ)
        ≤ (Fintype.card V : ℝ) ^ #X *
            (((Real.sqrt ((t : ℝ) - 1) + 1) ^ #E *
              ((Fintype.card V : ℝ) ^ (3 / 2 : ℝ)) ^ #E) *
              ((t : ℝ) - 1) ^ Fintype.card W) := by
          refine hcast.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow_e (by positivity)) (by positivity))
      _ = (((t : ℝ) - 1) ^ Fintype.card W * (Real.sqrt ((t : ℝ) - 1) + 1) ^ #E) *
            ((Fintype.card V : ℝ) ^ #X * ((Fintype.card V : ℝ) ^ (3 / 2 : ℝ)) ^ #E) := by ring
      _ ≤ (((t : ℝ) - 1) ^ Fintype.card W * (Real.sqrt ((t : ℝ) - 1) + 1) ^ cost) *
            (Fintype.card V : ℝ) ^ ((cost : ℝ) / 2) := by
          rw [hrpow_comb]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hcoeff_le (by positivity))
            hrpow_le (by positivity) (by positivity)

/-- Any `2`-cover of `(T, S)` of cost `cost` minimizing `2 * #X + 3 * #E` has `S`, `X`, and all
edge endpoint pairs `{e.1, e.2}` (`e ∈ E`) pairwise disjoint. -/
theorem exists_minimal_twoCover_disjoint {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (S : Finset W) {cost : ℕ} (hcov : HasTwoCover T S cost) :
    ∃ (X : Finset W) (E : Finset (W × W)),
      (∀ e ∈ E, T.Adj e.1 e.2) ∧
      twoClosure T (S ∪ X ∪ E.biUnion fun e ↦ {e.1, e.2}) = Finset.univ ∧
      2 * #X + 3 * #E ≤ cost ∧
      #(S ∪ X ∪ E.biUnion fun e ↦ {e.1, e.2}) = #S + #X + 2 * #E := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ (X : Finset W) (E : Finset (W × W)),
    (∀ e ∈ E, T.Adj e.1 e.2) ∧
    twoClosure T (S ∪ X ∪ E.biUnion fun e ↦ {e.1, e.2}) = Finset.univ ∧
    2 * #X + 3 * #E = m
  have hex : ∃ m, P m := by
    rw [hasTwoCover_iff] at hcov
    rcases hcov with ⟨X, E, hE, hcl, _⟩
    exact ⟨2 * #X + 3 * #E, X, E, hE, hcl, rfl⟩
  let m₀ := Nat.find hex
  have hm₀_le : m₀ ≤ cost := by
    rw [hasTwoCover_iff] at hcov
    rcases hcov with ⟨X, E, hE, hcl, hcost⟩
    exact (Nat.find_min' hex ⟨X, E, hE, hcl, rfl⟩).trans hcost
  obtain ⟨X, E, hE, hcl, hcost⟩ := Nat.find_spec hex
  have hmin : ∀ (X' : Finset W) (E' : Finset (W × W)),
      (∀ e ∈ E', T.Adj e.1 e.2) →
      twoClosure T (S ∪ X' ∪ E'.biUnion fun e ↦ {e.1, e.2}) = Finset.univ →
      2 * #X + 3 * #E ≤ 2 * #X' + 3 * #E' := by
    intro X' E' hE' hcl'
    rw [hcost]
    exact Nat.find_min' hex ⟨X', E', hE', hcl', rfl⟩
  have hSX : Disjoint S X := by
    rw [Finset.disjoint_left]
    intro v hvS hvX
    have hcl' : twoClosure T (S ∪ X.erase v ∪ E.biUnion fun e ↦ {e.1, e.2}) = Finset.univ := by
      convert hcl using 2
      ext w
      simp only [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro ((hw | ⟨_, hw⟩) | hw) <;> tauto
      · rintro ((hw | hw) | hw)
        · exact Or.inl (Or.inl hw)
        · by_cases hwv : w = v
          · subst hwv; exact Or.inl (Or.inl hvS)
          · exact Or.inl (Or.inr ⟨hwv, hw⟩)
        · exact Or.inr hw
    have hle := hmin (X.erase v) E hE hcl'
    have hcard : #(X.erase v) + 1 = #X := Finset.card_erase_add_one hvX
    omega
  have hVE_disj : ∀ e ∈ E, e.1 ∉ S ∪ X ∧ e.2 ∉ S ∪ X := by
    intro e he
    have hstep : ∀ {a b : W}, (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1) → a ∉ S ∪ X := by
      rintro a b hab ha
      have hcl' : twoClosure T (S ∪ insert b X ∪ (E.erase e).biUnion fun e' ↦ {e'.1, e'.2}) =
          Finset.univ := by
        have hsub : S ∪ X ∪ E.biUnion (fun e' ↦ {e'.1, e'.2}) ⊆
            S ∪ insert b X ∪ (E.erase e).biUnion fun e' ↦ {e'.1, e'.2} := by
          intro w hw
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_erase] at hw ⊢
          rcases hw with (hw | hw) | ⟨e', he', hw⟩
          · exact Or.inl (Or.inl hw)
          · exact Or.inl (Or.inr (Or.inr hw))
          · by_cases hee : e' = e
            · subst hee
              rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rcases hw with rfl | rfl
                · rcases Finset.mem_union.mp ha with haS | haX
                  · exact Or.inl (Or.inl haS)
                  · exact Or.inl (Or.inr (Or.inr haX))
                · exact Or.inl (Or.inr (Or.inl rfl))
              · rcases hw with rfl | rfl
                · exact Or.inl (Or.inr (Or.inl rfl))
                · rcases Finset.mem_union.mp ha with haS | haX
                  · exact Or.inl (Or.inl haS)
                  · exact Or.inl (Or.inr (Or.inr haX))
            · exact Or.inr ⟨e', ⟨hee, he'⟩, hw⟩
        exact Finset.univ_subset_iff.mp (hcl ▸ twoClosure_mono T hsub)
      have hle := hmin (insert b X) (E.erase e) (fun e' he' ↦ hE e' (Finset.mem_of_mem_erase he'))
        hcl'
      have hc1 : #(insert b X) ≤ #X + 1 := Finset.card_insert_le b X
      have hc2 : #(E.erase e) + 1 = #E := Finset.card_erase_add_one he
      omega
    exact ⟨hstep (Or.inl ⟨rfl, rfl⟩), hstep (Or.inr ⟨rfl, rfl⟩)⟩
  have hE_disj : (E : Set (W × W)).PairwiseDisjoint fun e ↦ ({e.1, e.2} : Finset W) := by
    intro e₁ he₁ e₂ he₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    by_cases hset : ({e₁.1, e₁.2} : Finset W) = {e₂.1, e₂.2}
    · have hcl' : twoClosure T (S ∪ X ∪ (E.erase e₂).biUnion fun e ↦ {e.1, e.2}) =
          Finset.univ := by
        have hsub : S ∪ X ∪ E.biUnion (fun e ↦ {e.1, e.2}) ⊆
            S ∪ X ∪ (E.erase e₂).biUnion fun e ↦ {e.1, e.2} := by
          intro w hw
          simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase] at hw ⊢
          rcases hw with (hw | hw) | ⟨e', he', hw⟩
          · exact Or.inl (Or.inl hw)
          · exact Or.inl (Or.inr hw)
          · by_cases he2 : e' = e₂
            · subst he2
              refine Or.inr ⟨e₁, ⟨hne, he₁⟩, ?_⟩
              rwa [hset]
            · exact Or.inr ⟨e', ⟨he2, he'⟩, hw⟩
        exact Finset.univ_subset_iff.mp (hcl ▸ twoClosure_mono T hsub)
      have hle := hmin X (E.erase e₂) (fun e' he' ↦ hE e' (Finset.mem_of_mem_erase he')) hcl'
      have hc2 : #(E.erase e₂) + 1 = #E := Finset.card_erase_add_one he₂
      omega
    · have hadj1 := hE e₁ he₁
      have hadj2 := hE e₂ he₂
      have hne1 : e₁.1 ≠ e₁.2 := T.ne_of_adj hadj1
      have hne2 : e₂.1 ≠ e₂.2 := T.ne_of_adj hadj2
      obtain ⟨u₁, hu₁_mem, hu₁_ne, hadj_u1⟩ : ∃ u₁ ∈ ({e₁.1, e₁.2} : Finset W),
          u₁ ≠ v ∧ T.Adj v u₁ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁
        rcases hv₁ with rfl | rfl
        · exact ⟨e₁.2, by simp, hne1.symm, hadj1⟩
        · exact ⟨e₁.1, by simp, hne1, hadj1.symm⟩
      obtain ⟨u₂, hu₂_mem, hu₂_ne, hadj_u2⟩ : ∃ u₂ ∈ ({e₂.1, e₂.2} : Finset W),
          u₂ ≠ v ∧ T.Adj v u₂ := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv₂
        rcases hv₂ with rfl | rfl
        · exact ⟨e₂.2, by simp, hne2.symm, hadj2⟩
        · exact ⟨e₂.1, by simp, hne2, hadj2.symm⟩
      have hu12 : u₁ ≠ u₂ := by
        intro heq; subst heq; apply hset
        have he1_eq : ({e₁.1, e₁.2} : Finset W) = {v, u₁} := by
          ext w
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁ hu₁_mem ⊢
          rcases hv₁ with rfl | rfl <;> rcases hu₁_mem with h1 | h1
          · exact absurd h1 hu₁_ne
          · rw [h1]
          · rw [h1]; tauto
          · exact absurd h1 hu₁_ne
        have he2_eq : ({e₂.1, e₂.2} : Finset W) = {v, u₁} := by
          ext w
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv₂ hu₂_mem ⊢
          rcases hv₂ with rfl | rfl <;> rcases hu₂_mem with h2 | h2
          · exact absurd h2 hu₂_ne
          · rw [h2]
          · rw [h2]; tauto
          · exact absurd h2 hu₂_ne
        exact he1_eq.trans he2_eq.symm
      let X' := insert u₁ (insert u₂ X)
      let E' := (E.erase e₁).erase e₂
      have hv_cl : v ∈ twoClosure T (S ∪ X' ∪ E'.biUnion fun e ↦ {e.1, e.2}) := by
        by_contra hv_not
        have h2c := (isTwoClosed_def T _).mp (isTwoClosed_twoClosure T
          (S ∪ X' ∪ E'.biUnion fun e ↦ {e.1, e.2}))
        have hu1_cl : u₁ ∈ twoClosure T (S ∪ X' ∪ E'.biUnion fun e ↦ {e.1, e.2}) :=
          subset_twoClosure T _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_insert_self u₁ _)))
        have hu2_cl : u₂ ∈ twoClosure T (S ∪ X' ∪ E'.biUnion fun e ↦ {e.1, e.2}) :=
          subset_twoClosure T _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_insert_self u₂ _))))
        exact hu12 (h2c v hv_not u₁ hu1_cl u₂ hu2_cl hadj_u1 hadj_u2)
      have hsub_cl : S ∪ X ∪ E.biUnion (fun e ↦ {e.1, e.2}) ⊆
          twoClosure T (S ∪ X' ∪ E'.biUnion fun e ↦ {e.1, e.2}) := by
        intro w hw
        simp only [Finset.mem_union, Finset.mem_biUnion] at hw
        rcases hw with (hwS | hwX) | ⟨e', he', hwe⟩
        · exact subset_twoClosure T _ (Finset.mem_union_left _ (Finset.mem_union_left _ hwS))
        · exact subset_twoClosure T _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwX))))
        · by_cases he2 : e' = e₂
          · subst he2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hwe hv₂ hu₂_mem
            rcases hwe with rfl | rfl
            · rcases hv₂ with h | h <;> rcases hu₂_mem with h' | h'
              · exact absurd (h'.trans h.symm) hu₂_ne
              · exact h ▸ hv_cl
              · exact h' ▸ subset_twoClosure T _ (Finset.mem_union_left _
                  (Finset.mem_union_right _
                    (Finset.mem_insert_of_mem (Finset.mem_insert_self u₂ _))))
              · exact absurd (h'.trans h.symm) hu₂_ne
            · rcases hv₂ with h | h <;> rcases hu₂_mem with h' | h'
              · exact absurd (h'.trans h.symm) hu₂_ne
              · exact h' ▸ subset_twoClosure T _ (Finset.mem_union_left _
                  (Finset.mem_union_right _
                    (Finset.mem_insert_of_mem (Finset.mem_insert_self u₂ _))))
              · exact h ▸ hv_cl
              · exact absurd (h'.trans h.symm) hu₂_ne
          · by_cases he1 : e' = e₁
            · subst he1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hwe hv₁ hu₁_mem
              rcases hwe with rfl | rfl
              · rcases hv₁ with h | h <;> rcases hu₁_mem with h' | h'
                · exact absurd (h'.trans h.symm) hu₁_ne
                · exact h ▸ hv_cl
                · exact h' ▸ subset_twoClosure T _ (Finset.mem_union_left _
                    (Finset.mem_union_right _ (Finset.mem_insert_self u₁ _)))
                · exact absurd (h'.trans h.symm) hu₁_ne
              · rcases hv₁ with h | h <;> rcases hu₁_mem with h' | h'
                · exact absurd (h'.trans h.symm) hu₁_ne
                · exact h' ▸ subset_twoClosure T _ (Finset.mem_union_left _
                    (Finset.mem_union_right _ (Finset.mem_insert_self u₁ _)))
                · exact h ▸ hv_cl
                · exact absurd (h'.trans h.symm) hu₁_ne
            · exact subset_twoClosure T _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨e', Finset.mem_erase.mpr
                  ⟨he2, Finset.mem_erase.mpr ⟨he1, he'⟩⟩, hwe⟩))
      have hcl' : twoClosure T (S ∪ X' ∪ E'.biUnion fun e ↦ {e.1, e.2}) = Finset.univ :=
        Finset.univ_subset_iff.mp
          (hcl ▸ twoClosure_subset_of_isTwoClosed T hsub_cl (isTwoClosed_twoClosure T _))
      have hle := hmin X' E'
        (fun e' he' ↦ hE e' (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he'))) hcl'
      have hcX : #X' ≤ #X + 2 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
      have hcE1 : #(E.erase e₁) + 1 = #E := Finset.card_erase_add_one he₁
      have hcE2 : #E' + 1 = #(E.erase e₁) :=
        Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hne.symm, he₂⟩)
      omega
  refine ⟨X, E, hE, hcl, hcost ▸ hm₀_le, ?_⟩
  have hdisj_SX_VE : Disjoint (S ∪ X) (E.biUnion fun e ↦ {e.1, e.2}) := by
    rw [Finset.disjoint_right]
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨e, he, hwe⟩
    rcases Finset.mem_insert.mp hwe with rfl | hwe2
    · exact (hVE_disj e he).1
    · rw [Finset.mem_singleton.mp hwe2]; exact (hVE_disj e he).2
  have hcard_VE : #(E.biUnion fun e ↦ {e.1, e.2}) = 2 * #E := by
    rw [Finset.card_biUnion hE_disj]
    have htwo : ∀ e ∈ E, #({e.1, e.2} : Finset W) = 2 := fun e he ↦
      Finset.card_pair (T.ne_of_adj (hE e he))
    rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.card_union_of_disjoint hdisj_SX_VE, Finset.card_union_of_disjoint hSX, hcard_VE]

/-- Exact non-asymptotic pinned-copy bound for a disjoint `2`-cover `(X, E)` of `(T, S)` with
`twoClosure T (S ∪ X ∪ V(E)) = Finset.univ`. -/
theorem pinnedCopyCount_le_of_hasTwoCover_exact {W V : Type*} [Fintype W] [Fintype V]
    [DecidableEq W] (T : SimpleGraph W) {S X : Finset W} {E : Finset (W × W)}
    (hE : ∀ e ∈ E, T.Adj e.1 e.2)
    (hcl : twoClosure T (S ∪ X ∪ E.biUnion fun e ↦ {e.1, e.2}) = Finset.univ)
    (hcard : #(S ∪ X ∪ E.biUnion fun e ↦ {e.1, e.2}) = #S + #X + 2 * #E)
    (G : SimpleGraph V) {t : ℕ} (ht : 2 ≤ t)
    (hfree : (completeBipartiteGraph (Fin 2) (Fin t)).Free G) (x : W → V) :
    (pinnedCopyCount T S G x : ℝ) ≤
      (Fintype.card V : ℝ) ^ #X *
        (Real.sqrt ((t : ℝ) - 1) * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) +
          (Fintype.card V : ℝ)) ^ #E *
        ((t : ℝ) - 1) ^ (Fintype.card W - (#S + #X + 2 * #E)) := by
  classical
  by_cases hV0 : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
    by_cases hW0 : IsEmpty W
    · have hx : #S + #X + 2 * #E = 0 := by
        have := hcard ▸ (Finset.card_le_univ (S ∪ X ∪ E.biUnion fun e ↦ {e.1, e.2}))
        rw [Fintype.card_eq_zero] at this; omega
      have hX0 : #X = 0 := by omega
      have hE0 : #E = 0 := by omega
      rw [hX0, hE0, pow_zero, pow_zero, mul_one, Fintype.card_eq_zero, Nat.zero_sub, pow_zero,
        mul_one]
      exact_mod_cast (pinnedCopyCount_mono_left T (Finset.empty_subset S) G x).trans
        (by
          have hsub : Subsingleton (T.Copy G) := ⟨fun f g ↦ Copy.ext fun w ↦ isEmptyElim w⟩
          rw [pinnedCopyCount_empty, labelledCopyCount, Fintype.card_eq_nat_card]
          exact (Nat.card_le_card_of_injective (fun _ ↦ (0 : Fin 1))
            fun _ _ _ ↦ Subsingleton.elim _ _).trans (by simp))
    · rw [not_isEmpty_iff] at hW0
      have : IsEmpty {f : T.Copy G // ∀ w ∈ S, f w = x w} :=
        ⟨fun ⟨f, _⟩ ↦ isEmptyElim (f (Classical.arbitrary W))⟩
      rw [pinnedCopyCount_def, Nat.card_of_isEmpty, Nat.cast_zero]
      have ht1 : (0 : ℝ) ≤ (t : ℝ) - 1 := by
        linarith [show (2 : ℝ) ≤ t from Nat.cast_le.mpr ht]
      positivity
  · have hV1 : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero hV0
    let S₀ := S ∪ X ∪ E.biUnion fun e ↦ {e.1, e.2}
    have hcl_card : #(twoClosure T S₀ \ S₀) = Fintype.card W - (#S + #X + 2 * #E) := by
      rw [hcl, Finset.sdiff_eq_inter_compl, Finset.univ_inter, Finset.card_compl, hcard]
    have hnat : pinnedCopyCount T S G x ≤
        (Fintype.card V) ^ #X *
          ((2 * #G.edgeFinset) ^ #E * (t - 1) ^ (Fintype.card W - (#S + #X + 2 * #E))) := by
      refine pinnedCopyCount_le_of_union_verts T G hV1 X S _ (fun y ↦ ?_) x
      refine pinnedCopyCount_le_of_biUnion_edges T G E hE (S ∪ X) _ (fun z ↦ ?_) y
      have haux := pinnedCopyCount_le_of_twoClosure_aux T (by omega) hfree
        (Fintype.card W - (#S + #X + 2 * #E)) S₀ 1 hcl_card
        (fun w ↦ hcl ▸ pinnedCopyCount_univ_le_one T G w) z
      rw [mul_one] at haux
      exact haux
    have hsum := sum_degree_le_of_free_k2t (by omega : 1 ≤ t) hfree
    have h2e : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rw [h2e] at hsum
    have hcast : (pinnedCopyCount T S G x : ℝ) ≤
        (Fintype.card V : ℝ) ^ #X *
          ((2 * (#G.edgeFinset : ℝ)) ^ #E *
            ((t : ℝ) - 1) ^ (Fintype.card W - (#S + #X + 2 * #E))) := by
      have hnat_r : (pinnedCopyCount T S G x : ℝ) ≤
          ((Fintype.card V : ℝ) ^ #X *
            ((2 * (#G.edgeFinset : ℝ)) ^ #E *
              ((t - 1 : ℕ) : ℝ) ^ (Fintype.card W - (#S + #X + 2 * #E)))) := by
        exact_mod_cast hnat
      rwa [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at hnat_r
    have ht1 : (0 : ℝ) ≤ (t : ℝ) - 1 := by
      linarith [show (2 : ℝ) ≤ t from Nat.cast_le.mpr ht]
    have hpow : (2 * (#G.edgeFinset : ℝ)) ^ #E ≤
        (Real.sqrt ((t : ℝ) - 1) * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) +
          (Fintype.card V : ℝ)) ^ #E :=
      pow_le_pow_left₀ (by positivity) hsum #E
    calc (pinnedCopyCount T S G x : ℝ)
        ≤ (Fintype.card V : ℝ) ^ #X *
            ((2 * (#G.edgeFinset : ℝ)) ^ #E *
              ((t : ℝ) - 1) ^ (Fintype.card W - (#S + #X + 2 * #E))) := hcast
      _ ≤ (Fintype.card V : ℝ) ^ #X *
            ((Real.sqrt ((t : ℝ) - 1) * (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ) +
              (Fintype.card V : ℝ)) ^ #E *
              ((t : ℝ) - 1) ^ (Fintype.card W - (#S + #X + 2 * #E))) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
      _ = _ := by ring

end TwoCover

/-! ### 2. Parent-Augmented Graphs and Free-Vertex Formula for `score2` -/

section AddParentAndFreeCount

/-- Graph obtained from `T` by attaching a new parent vertex `none` adjacent solely to `some r`. -/
@[expose] def addParent {W : Type*} (T : SimpleGraph W) (r : W) : SimpleGraph (Option W) where
  Adj a b :=
    match a, b with
    | none, some v => v = r
    | some u, none => u = r
    | some u, some v => T.Adj u v
    | none, none => False
  symm := ⟨by
    rintro (_ | u) (_ | v) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | u) h
    · exact h
    · exact T.loopless.irrefl u h⟩

/-- `none` is not adjacent to itself in `addParent T r`. -/
theorem addParent_adj_none_none {W : Type*} (T : SimpleGraph W) (r : W) :
    ¬(addParent T r).Adj none none := id

@[simp] theorem addParent_adj_none_some {W : Type*} (T : SimpleGraph W) (r v : W) :
    (addParent T r).Adj none (some v) ↔ v = r := Iff.rfl

@[simp] theorem addParent_adj_some_none {W : Type*} (T : SimpleGraph W) (r u : W) :
    (addParent T r).Adj (some u) none ↔ u = r := Iff.rfl

@[simp] theorem addParent_adj_some_some {W : Type*} (T : SimpleGraph W) (r u v : W) :
    (addParent T r).Adj (some u) (some v) ↔ T.Adj u v := Iff.rfl

/-- Number of vertices in component `C` of `T \ H` having no neighbor in `H`. -/
noncomputable def freeCount {W : Type*} (T : SimpleGraph W) (H : Finset W)
    (C : (T.induce (Hᶜ : Set W)).ConnectedComponent) : ℕ := by
  classical
  exact Nat.card {w : ↥(Hᶜ : Set W) //
    (T.induce (Hᶜ : Set W)).connectedComponentMk w = C ∧ ∀ h ∈ H, ¬T.Adj w.1 h}

/-- Definitional unfolding of `freeCount`. -/
theorem freeCount_def {W : Type*} (T : SimpleGraph W) (H : Finset W)
    (C : (T.induce (Hᶜ : Set W)).ConnectedComponent) :
    freeCount T H C =
      Nat.card {w : ↥(Hᶜ : Set W) //
        (T.induce (Hᶜ : Set W)).connectedComponentMk w = C ∧ ∀ h ∈ H, ¬T.Adj w.1 h} := by
  unfold freeCount; rfl

private lemma compCard_eq_freeCount_add_compBridgeCount {W : Type*} [Finite W]
    (T : SimpleGraph W) {H : Finset W} (hH : IsTwoClosed T H)
    (C : (T.induce (Hᶜ : Set W)).ConnectedComponent) :
    compCard T H C = freeCount T H C + compBridgeCount T H C := by
  classical
  cases nonempty_fintype W
  rw [compCard_def, freeCount_def, compBridgeCount_eq_sum]
  let S := {w : ↥(Hᶜ : Set W) // (T.induce (Hᶜ : Set W)).connectedComponentMk w = C}
  have hfree : Nat.card {w : ↥(Hᶜ : Set W) //
      (T.induce (Hᶜ : Set W)).connectedComponentMk w = C ∧ ∀ h ∈ H, ¬T.Adj w.1 h} =
      ∑ w : S, if ∀ h ∈ H, ¬T.Adj w.1.1 h then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id, ← Fintype.card_coe, Fintype.card_eq_nat_card]
    exact Nat.card_congr
      { toFun := fun ⟨w, hmk, hf⟩ ↦ ⟨⟨w, hmk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩⟩
        invFun := fun ⟨⟨w, hmk⟩, hw⟩ ↦ ⟨w, hmk, (Finset.mem_filter.mp hw).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hfree, ← Finset.sum_add_distrib, ← Fintype.card_eq_nat_card, ← Finset.card_univ,
    Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hle : #(H.filter fun h ↦ T.Adj w.1.1 h) ≤ 1 :=
    (isTwoClosed_iff T H).mp hH w.1.1 w.1.2
  by_cases hf : ∀ h ∈ H, ¬T.Adj w.1.1 h
  · have hempty : H.filter (fun h ↦ T.Adj w.1.1 h) = ∅ :=
      Finset.filter_eq_empty_iff.mpr hf
    split_ifs
    simp [hempty]
  · push Not at hf
    obtain ⟨h, hh, hadj⟩ := hf
    have hpos : 0 < #(H.filter fun h' ↦ T.Adj w.1.1 h') :=
      Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨hh, hadj⟩⟩
    have hnot : ¬∀ h ∈ H, ¬T.Adj w.1.1 h := fun hall ↦ hall h hh hadj
    simp only [hnot, ↓reduceIte, zero_add]
    omega

/-- Free-vertex formula for `score2 T H` when `H` is 2-closed. -/
theorem score2_eq_sum_freeCount {W : Type*} [Fintype W] (T : SimpleGraph W)
    {H : Finset W} (hH : IsTwoClosed T H)
    [Fintype (T.induce (Hᶜ : Set W)).ConnectedComponent] :
    score2 T H = ∑ C : (T.induce (Hᶜ : Set W)).ConnectedComponent,
      (1 + max 1 (freeCount T H C)) := by
  rw [score2_eq]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  have heq := compCard_eq_freeCount_add_compBridgeCount T hH C
  omega

/-- Sum of `1 + max 1 (freeCount T H C)` over all components `C` of `T \ H` other than the
component containing `r`. -/
noncomputable def otherScore2 {W : Type*} [Fintype W] (T : SimpleGraph W)
    (H : Finset W) {r : W} (hr : r ∉ H) : ℕ := by
  classical
  have : Finite (T.induce (Hᶜ : Set W)).ConnectedComponent :=
    Finite.of_surjective _ Quot.mk_surjective
  let _ := Fintype.ofFinite (T.induce (Hᶜ : Set W)).ConnectedComponent
  let C_r := (T.induce (Hᶜ : Set W)).connectedComponentMk ⟨r, hr⟩
  exact ∑ C ∈ Finset.univ.erase C_r, (1 + max 1 (freeCount T H C))

/-- Explicit sum characterization of `otherScore2` over the Finset of non-root components. -/
theorem otherScore2_eq {W : Type*} [Fintype W] (T : SimpleGraph W)
    (H : Finset W) {r : W} (hr : r ∉ H)
    (s : Finset (T.induce (Hᶜ : Set W)).ConnectedComponent)
    (hs : ∀ C, C ∈ s ↔ C ≠ (T.induce (Hᶜ : Set W)).connectedComponentMk ⟨r, hr⟩) :
    otherScore2 T H hr = ∑ C ∈ s, (1 + max 1 (freeCount T H C)) := by
  classical
  unfold otherScore2
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext C
  simp [hs]

/-- Splitting `score2 T H` into `otherScore2 T H hr` and the root component's contribution. -/
theorem score2_eq_otherScore2_add {W : Type*} [Fintype W] (T : SimpleGraph W)
    {H : Finset W} (hH : IsTwoClosed T H) {r : W} (hr : r ∉ H) :
    score2 T H = otherScore2 T H hr +
      (1 + max 1 (freeCount T H ((T.induce (Hᶜ : Set W)).connectedComponentMk ⟨r, hr⟩))) := by
  classical
  have : Finite (T.induce (Hᶜ : Set W)).ConnectedComponent :=
    Finite.of_surjective _ Quot.mk_surjective
  let _ := Fintype.ofFinite (T.induce (Hᶜ : Set W)).ConnectedComponent
  let C_r := (T.induce (Hᶜ : Set W)).connectedComponentMk ⟨r, hr⟩
  rw [score2_eq_sum_freeCount T hH, otherScore2_eq T H hr (Finset.univ.erase C_r) (by simp [C_r]),
    add_comm]
  exact (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm

/-- Characterization of 2-closed sets containing `none` in `addParent T r`. -/
theorem isTwoClosed_addParent_iff {W : Type*} [DecidableEq W] (T : SimpleGraph W)
    (r : W) (H : Finset W) :
    IsTwoClosed (addParent T r) (insert none (H.image some)) ↔
      IsTwoClosed T H ∧ (r ∉ H → ∀ h ∈ H, ¬T.Adj r h) := by
  rw [isTwoClosed_def, isTwoClosed_def]
  constructor
  · intro hcl
    refine ⟨fun v hv u₁ hu₁ u₂ hu₂ h₁ h₂ ↦ ?_, fun hr h hh hadj ↦ ?_⟩
    · have hv' : some v ∉ insert none (H.image some) := by simp [hv]
      have h_eq := hcl (some v) hv' (some u₁) (by simp [hu₁]) (some u₂) (by simp [hu₂]) h₁ h₂
      exact Option.some.inj h_eq
    · have hr' : some r ∉ insert none (H.image some) := by simp [hr]
      have h_eq := hcl (some r) hr' none (by simp) (some h) (by simp [hh]) rfl hadj
      cases h_eq
  · rintro ⟨hcl, hfree⟩ v hv u₁ hu₁ u₂ hu₂ h₁ h₂
    cases v with
    | none => exact absurd (Finset.mem_insert_self none _) hv
    | some w =>
        have hw : w ∉ H := fun h ↦ hv (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some h))
        cases u₁ with
        | none =>
            have hwr : w = r := h₁; subst hwr
            cases u₂ with
            | none => rfl
            | some y =>
                have hy : y ∈ H := by simpa using hu₂
                exact absurd h₂ (hfree hw y hy)
        | some y₁ =>
            have hy₁ : y₁ ∈ H := by simpa using hu₁
            cases u₂ with
            | none =>
                have hwr : w = r := h₂; subst hwr
                exact absurd h₁ (hfree hw y₁ hy₁)
            | some y₂ =>
                have hy₂ : y₂ ∈ H := by simpa using hu₂
                exact congrArg some (hcl w hw y₁ hy₁ y₂ hy₂ h₁ h₂)

/-- Graph isomorphism between `T \ H` and `(addParent T r) \ (insert none (H.image some))`. -/
@[expose] def addParentComplIso {W : Type*} [DecidableEq W] (T : SimpleGraph W) (r : W)
    (H : Finset W) :
    T.induce (Hᶜ : Set W) ≃g
      (addParent T r).induce
        ((insert none (H.image some) : Finset (Option W))ᶜ : Set (Option W)) where
  toFun := fun ⟨w, hw⟩ ↦ ⟨some w, by simpa using hw⟩
  invFun := fun ⟨v, hv⟩ ↦ match v, hv with
    | none, hv => absurd (Finset.mem_insert_self none _) hv
    | some w, hv => ⟨w, by simpa using hv⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := by
    rintro ⟨_ | w, hv⟩
    · exact absurd (Finset.mem_insert_self none _) hv
    · rfl
  map_rel_iff' := fun {_ _} ↦ Iff.rfl

/-- When `r ∈ H`, attaching a pinned parent does not change `score2`. -/
theorem score2_addParent_eq_of_mem {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (r : W) {H : Finset W} (hr : r ∈ H) (hH : IsTwoClosed T H) :
    score2 (addParent T r) (insert none (H.image some)) = score2 T H := by
  classical
  let H' : Finset (Option W) := insert none (H.image some)
  have : Finite (T.induce (Hᶜ : Set W)).ConnectedComponent :=
    Finite.of_surjective _ Quot.mk_surjective
  have : Finite ((addParent T r).induce (H'ᶜ : Set (Option W))).ConnectedComponent :=
    Finite.of_surjective _ Quot.mk_surjective
  let _ := Fintype.ofFinite (T.induce (Hᶜ : Set W)).ConnectedComponent
  let _ := Fintype.ofFinite ((addParent T r).induce (H'ᶜ : Set (Option W))).ConnectedComponent
  have hH' : IsTwoClosed (addParent T r) H' :=
    (isTwoClosed_addParent_iff T r H).mpr ⟨hH, fun h ↦ absurd hr h⟩
  let iso := addParentComplIso T r H
  rw [score2_eq_sum_freeCount (addParent T r) hH', score2_eq_sum_freeCount T hH]
  refine (Fintype.sum_equiv iso.connectedComponentEquiv _ _ fun C ↦ ?_).symm
  congr 2
  rw [freeCount_def, freeCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨w, hmk, hf⟩ ↦ ⟨iso w, by rw [← hmk]; rfl, by
        rintro (_ | y) hy hadj
        · have hwr : w.1 = r := hadj; exact w.2 (hwr ▸ hr)
        · exact hf y (by simpa [H'] using hy) hadj⟩
      invFun := fun ⟨v, hmk, hf⟩ ↦ ⟨iso.symm v, by
        have h1 : iso.connectedComponentEquiv
            ((T.induce (Hᶜ : Set W)).connectedComponentMk (iso.symm v)) =
            iso.connectedComponentEquiv C := by
          have : iso (iso.symm v) = v := iso.apply_symm_apply v
          simpa [Iso.connectedComponentEquiv, this] using hmk
        exact iso.connectedComponentEquiv.injective h1, fun y hy hadj ↦ by
        rcases v with ⟨_ | w, hv⟩
        · exact absurd (Finset.mem_insert_self none _) hv
        · exact hf (some y) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hy)) hadj⟩
      left_inv := fun ⟨w, _, _⟩ ↦ Subtype.ext (iso.symm_apply_apply w)
      right_inv := fun ⟨v, _, _⟩ ↦ Subtype.ext (iso.apply_symm_apply v) }

/-- When `r ∉ H` and `insert none (H.image some)` is 2-closed in `addParent T r`, `r` is free in
`T \ H` and attaching the pinned parent decrements the root component's `freeCount` by `1`. -/
theorem score2_addParent_eq_of_notMem {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (r : W) {H : Finset W} (hr : r ∉ H)
    (hH : IsTwoClosed (addParent T r) (insert none (H.image some))) :
    1 ≤ freeCount T H ((T.induce (Hᶜ : Set W)).connectedComponentMk ⟨r, hr⟩) ∧
      score2 (addParent T r) (insert none (H.image some)) =
        otherScore2 T H hr +
          (1 + max 1 (freeCount T H
            ((T.induce (Hᶜ : Set W)).connectedComponentMk ⟨r, hr⟩) - 1)) := by
  classical
  obtain ⟨_, hr_free'⟩ := (isTwoClosed_addParent_iff T r H).mp hH
  have hr_free : ∀ h ∈ H, ¬T.Adj r h := hr_free' hr
  let H' : Finset (Option W) := insert none (H.image some)
  have : Finite (T.induce (Hᶜ : Set W)).ConnectedComponent :=
    Finite.of_surjective _ Quot.mk_surjective
  have : Finite ((addParent T r).induce (H'ᶜ : Set (Option W))).ConnectedComponent :=
    Finite.of_surjective _ Quot.mk_surjective
  let _ := Fintype.ofFinite (T.induce (Hᶜ : Set W)).ConnectedComponent
  let _ := Fintype.ofFinite ((addParent T r).induce (H'ᶜ : Set (Option W))).ConnectedComponent
  let C_r := (T.induce (Hᶜ : Set W)).connectedComponentMk ⟨r, hr⟩
  have h1 : 1 ≤ freeCount T H C_r := by
    rw [freeCount_def]
    have : Nonempty {w : ↥(Hᶜ : Set W) //
        (T.induce (Hᶜ : Set W)).connectedComponentMk w = C_r ∧ ∀ h ∈ H, ¬T.Adj w.1 h} :=
      ⟨⟨⟨r, hr⟩, rfl, hr_free⟩⟩
    exact Nat.card_pos
  refine ⟨h1, ?_⟩
  let iso := addParentComplIso T r H
  have hfree_ne : ∀ C ≠ C_r,
      freeCount (addParent T r) H' (iso.connectedComponentEquiv C) = freeCount T H C := by
    intro C hne
    rw [freeCount_def, freeCount_def]
    refine (Nat.card_congr
      { toFun := fun ⟨w, hmk, hf⟩ ↦ ⟨iso w, by rw [← hmk]; rfl, by
          rintro (_ | y) hy hadj
          · have hwr : w.1 = r := hadj
            have hweq : w = ⟨r, hr⟩ := Subtype.ext hwr
            exact hne (hmk.symm.trans (by rw [hweq]))
          · exact hf y (by simpa [H'] using hy) hadj⟩
        invFun := fun ⟨v, hmk, hf⟩ ↦ ⟨iso.symm v, by
          have h1 : iso.connectedComponentEquiv
              ((T.induce (Hᶜ : Set W)).connectedComponentMk (iso.symm v)) =
              iso.connectedComponentEquiv C := by
            have : iso (iso.symm v) = v := iso.apply_symm_apply v
            simpa [Iso.connectedComponentEquiv, this] using hmk
          exact iso.connectedComponentEquiv.injective h1, fun y hy hadj ↦ by
          rcases v with ⟨_ | w, hv⟩
          · exact absurd (Finset.mem_insert_self none _) hv
          · exact hf (some y) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hy)) hadj⟩
        left_inv := fun ⟨w, _, _⟩ ↦ Subtype.ext (iso.symm_apply_apply w)
        right_inv := fun ⟨v, _, _⟩ ↦ Subtype.ext (iso.apply_symm_apply v) }).symm
  have hfree_r :
      freeCount (addParent T r) H' (iso.connectedComponentEquiv C_r) + 1 = freeCount T H C_r := by
    rw [freeCount_def, freeCount_def]
    let A := {v : ↥(H'ᶜ : Set (Option W)) //
      ((addParent T r).induce (H'ᶜ : Set (Option W))).connectedComponentMk v =
        iso.connectedComponentEquiv C_r ∧ ∀ h' ∈ H', ¬(addParent T r).Adj v.1 h'}
    let B := {w : ↥(Hᶜ : Set W) //
      (T.induce (Hᶜ : Set W)).connectedComponentMk w = C_r ∧ ∀ h ∈ H, ¬T.Adj w.1 h}
    have heqv : A ⊕ Unit ≃ B :=
      { toFun := fun
          | Sum.inl ⟨v, hmk, hf⟩ => ⟨iso.symm v, by
              have h1 : iso.connectedComponentEquiv
                  ((T.induce (Hᶜ : Set W)).connectedComponentMk (iso.symm v)) =
                  iso.connectedComponentEquiv C_r := by
                have : iso (iso.symm v) = v := iso.apply_symm_apply v
                simpa [Iso.connectedComponentEquiv, this] using hmk
              exact iso.connectedComponentEquiv.injective h1, fun y hy hadj ↦ by
              rcases v with ⟨_ | w, hv⟩
              · exact absurd (Finset.mem_insert_self none _) hv
              · exact hf (some y)
                  (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hy)) hadj⟩
          | Sum.inr () => ⟨⟨r, hr⟩, rfl, hr_free⟩
        invFun := fun ⟨w, hmk, hf⟩ ↦
          if hwr : w.1 = r then Sum.inr ()
          else Sum.inl ⟨iso w, by rw [← hmk]; rfl, by
            rintro (_ | y) hy hadj
            · exact hwr hadj
            · exact hf y (by simpa [H'] using hy) hadj⟩
        left_inv := by
          rintro (⟨⟨_ | w, hv⟩, hmk, hf⟩ | ⟨⟩)
          · exact absurd (Finset.mem_insert_self none _) hv
          · have hne : w ≠ r := fun h ↦
              hf none (Finset.mem_insert_self none _) (by simp [h])
            simp [iso, addParentComplIso, hne]
          · simp
        right_inv := fun ⟨w, hmk, hf⟩ ↦ by
          by_cases hwr : w.1 = r
          · simp only [hwr, ↓reduceDIte]
            exact Subtype.ext (Subtype.ext hwr.symm)
          · simp [hwr, iso, addParentComplIso] }
    have hcard := Nat.card_congr heqv
    have hunit : Nat.card Unit = 1 := Nat.card_unique
    rw [Nat.card_sum, hunit] at hcard
    exact hcard
  rw [score2_eq_sum_freeCount (addParent T r) hH]
  rw [← Fintype.sum_equiv iso.connectedComponentEquiv
    (fun C ↦ 1 + max 1 (freeCount (addParent T r) H' (iso.connectedComponentEquiv C)))
    (fun C' ↦ 1 + max 1 (freeCount (addParent T r) H' C')) (fun _ ↦ rfl)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ C_r), add_comm,
    otherScore2_eq T H hr (Finset.univ.erase C_r) (by simp [C_r])]
  congr 1
  · refine Finset.sum_congr rfl fun C hC ↦ ?_
    rw [hfree_ne C (Finset.ne_of_mem_erase hC)]
  · change 1 + max 1 (freeCount (addParent T r) H' (iso.connectedComponentEquiv C_r)) =
      1 + max 1 (freeCount T H C_r - 1)
    omega

end AddParentAndFreeCount

end Papers.arxiv_2107_10610
