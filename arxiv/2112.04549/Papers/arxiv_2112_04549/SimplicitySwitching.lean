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

public import Papers.arxiv_2112_04549.ConfigurationModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simplicity Switching for Random Regular Configurations

Proves from first principles (under standard Lean axioms, without external axioms) that a
uniformly random `Δ`-regular configuration (`Δ ≥ 3`, `Even (Δ * n)`) is simple and connected with
probability bounded away from `0` by a positive constant `c(Δ) > 0` for all sufficiently large `n`
(Bollobás 1980 / Wormald 1999, cited at `main.tex:343, 650`).

## Main results

* `prob_config_isSimple_ge`: for every `Δ ≥ 3`, `P_C[C.IsSimple] ≥ c(Δ) > 0` for all large `n`
  with `Even (Δ * n)`, proved by first-moment Markov truncation and
  `TauCeti.PerfectMatching.reconnect` switching for self-loops and multiple edges.
* `prob_config_simple_and_connected_ge`: combines `prob_config_isSimple_ge` with
  `prob_config_disconnected_le` (`≤ 10 / n`) to show
  `P_C[C.IsSimple ∧ C.toSimpleGraph.Connected] ≥ c'(Δ) > 0`.
* `nonempty_connectedRegular_of_ge`: existence of connected `Δ`-regular simple graphs on `Fin n`
  for every `Δ ≥ 3` and all sufficiently large `n` with `Even (Δ * n)`.
-/

public section

open Finset
open scoped Nat

namespace Papers.arxiv_2112_04549

/-! ### Loop and excess-multiplicity statistics -/

section DefectCounts

/-- Number of half-edges belonging to self-loops of `C`. -/
private def halfLoopCount {n Δ : ℕ} (C : Config n Δ) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin Δ ↦ (C.val p).1 = p.1).card

/-- Number of self-loop edges of `C`. -/
private def loopCount {n Δ : ℕ} (C : Config n Δ) : ℕ :=
  halfLoopCount C / 2

/-- Number of half-edges at `u` matched to half-edges at `v`. -/
private def pairMult {n Δ : ℕ} (C : Config n Δ) (u v : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin Δ ↦ (C.val (u, i)).1 = v).card

/-- Total excess edge multiplicity `∑_{u < v} max(pairMult C u v - 1, 0)`. -/
private def excessMult {n Δ : ℕ} (C : Config n Δ) : ℕ :=
  ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v), (pairMult C u v - 1)

/-- Layer of configurations with exactly `j` self-loops and `k` excess parallel edges. -/
private def configLayer (n Δ j k : ℕ) : Finset (Config n Δ) :=
  Finset.univ.filter fun C : Config n Δ ↦ loopCount C = j ∧ excessMult C = k

private theorem even_halfLoopCount {n Δ : ℕ} (C : Config n Δ) : Even (halfLoopCount C) := by
  unfold halfLoopCount
  refine C.prop.even_card_of_mapsTo fun p hp ↦ ?_
  have h1 : (C.val p).1 = p.1 := (Finset.mem_filter.mp hp).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [C.apply_apply, h1]⟩

private theorem two_mul_loopCount {n Δ : ℕ} (C : Config n Δ) :
    2 * loopCount C = halfLoopCount C := by
  obtain ⟨r, hr⟩ := even_halfLoopCount C
  unfold loopCount
  omega

private theorem pairMult_comm {n Δ : ℕ} (C : Config n Δ) (u v : Fin n) :
    pairMult C u v = pairMult C v u := by
  unfold pairMult
  refine Finset.card_bij (fun i _ ↦ (C.val (u, i)).2) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
    (fun j hj ↦ ?_)
  · have h1 : (C.val (u, i)).1 = v := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hpair : (v, (C.val (u, i)).2) = C.val (u, i) := Prod.ext h1.symm rfl
    rw [hpair, C.apply_apply]
  · have h1 : (C.val (u, i₁)).1 = v := (Finset.mem_filter.mp hi₁).2
    have h2 : (C.val (u, i₂)).1 = v := (Finset.mem_filter.mp hi₂).2
    have hEq : C.val (u, i₁) = C.val (u, i₂) := Prod.ext (h1.trans h2.symm) h
    exact (Prod.mk.inj (C.val.injective hEq)).2
  · have h1 : (C.val (v, j)).1 = u := (Finset.mem_filter.mp hj).2
    refine ⟨(C.val (v, j)).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hpair : (u, (C.val (v, j)).2) = C.val (v, j) := Prod.ext h1.symm rfl
      rw [hpair, C.apply_apply]
    · have hpair : (u, (C.val (v, j)).2) = C.val (v, j) := Prod.ext h1.symm rfl
      rw [hpair, C.apply_apply]

private theorem isSimple_iff_loopCount_and_excessMult {n Δ : ℕ} (C : Config n Δ) :
    C.IsSimple ↔ loopCount C = 0 ∧ excessMult C = 0 := by
  rw [Config.isSimple_iff]
  constructor
  · rintro ⟨hnl, hnp⟩
    have hhl : halfLoopCount C = 0 := by
      rw [halfLoopCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _
      exact hnl p
    refine ⟨by simp [loopCount, hhl], ?_⟩
    rw [excessMult, Finset.sum_eq_zero_iff]
    intro u _
    rw [Finset.sum_eq_zero_iff]
    intro v _
    have hle1 : pairMult C u v ≤ 1 := by
      rw [pairMult, Finset.card_le_one]
      intro i hi j hj
      exact hnp u i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
    omega
  · rintro ⟨hl, he⟩
    have hhl : halfLoopCount C = 0 := by
      have := two_mul_loopCount C
      omega
    have hnl : ∀ p : Fin n × Fin Δ, (C.val p).1 ≠ p.1 := by
      intro p
      exact Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hhl) (Finset.mem_univ p)
    refine ⟨hnl, fun u i j hij ↦ ?_⟩
    set v := (C.val (u, i)).1
    have huv : u ≠ v := (hnl (u, i)).symm
    have hle1 : pairMult C u v ≤ 1 := by
      have hlt_le : ∀ a b : Fin n, a < b → pairMult C a b ≤ 1 := by
        intro a b hab
        have hu0 := Finset.sum_eq_zero_iff.mp he a (Finset.mem_univ a)
        have hv0 := Finset.sum_eq_zero_iff.mp hu0 b
          (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab⟩)
        omega
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact hlt_le u v hlt
      · rw [pairMult_comm]; exact hlt_le v u hgt
    exact Finset.card_le_one.mp hle1 i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩)
      j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij.symm⟩)

private theorem excessMult_eq_sum_lt {n Δ : ℕ} (C : Config n Δ) :
    excessMult C = ∑ uv ∈ Finset.univ.filter (fun uv : Fin n × Fin n ↦ uv.1 < uv.2),
      (pairMult C uv.1 uv.2 - 1) := by
  unfold excessMult
  simp only [Finset.sum_filter]
  rw [Fintype.sum_prod_type]

private theorem card_multiEdge_halfEdges_le {n Δ : ℕ} (C : Config n Δ) :
    (Finset.univ.filter fun p : Fin n × Fin Δ ↦
      (C.val p).1 ≠ p.1 ∧ 2 ≤ pairMult C p.1 (C.val p).1).card ≤ 4 * excessMult C := by
  let S := Finset.univ.filter fun p : Fin n × Fin Δ ↦
    (C.val p).1 ≠ p.1 ∧ 2 ≤ pairMult C p.1 (C.val p).1
  let f : Fin n × Fin Δ → Fin n × Fin n := fun p ↦ (p.1, (C.val p).1)
  have hmaps : ∀ p ∈ S, f p ∈ Finset.univ.filter (fun uv : Fin n × Fin n ↦ uv.1 ≠ uv.2) := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1.symm⟩
  have hcard : S.card = ∑ uv ∈ Finset.univ.filter (fun uv : Fin n × Fin n ↦ uv.1 ≠ uv.2),
      (S.filter fun p ↦ f p = uv).card := Finset.card_eq_sum_card_fiberwise hmaps
  have hfib : ∀ uv : Fin n × Fin n, uv.1 ≠ uv.2 →
      (S.filter fun p ↦ f p = uv).card ≤ 2 * (pairMult C uv.1 uv.2 - 1) := by
    rintro ⟨u, v⟩ huv
    dsimp only
    by_cases h2 : 2 ≤ pairMult C u v
    · have hle : (S.filter fun p ↦ f p = (u, v)).card ≤ pairMult C u v := by
        unfold pairMult
        refine Finset.card_le_card_of_injOn Prod.snd (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
        · have hf := (Finset.mem_filter.mp hp).2
          have hp1 : p.1 = u := (Prod.mk.inj hf).1
          have hp2 : (C.val p).1 = v := (Prod.mk.inj hf).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hp1]; exact hp2⟩
        · have hf1 := (Prod.mk.inj (Finset.mem_filter.mp hp₁).2).1
          have hf2 := (Prod.mk.inj (Finset.mem_filter.mp hp₂).2).1
          exact Prod.ext (hf1.trans hf2.symm) h
      omega
    · have hempty : S.filter (fun p ↦ f p = (u, v)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp hf
        have h1 : p.1 = u := (Prod.mk.inj hf).1
        have h2' : (C.val p).1 = v := (Prod.mk.inj hf).2
        have hp2 := (Finset.mem_filter.mp hp).2.2
        rw [h1, h2'] at hp2
        exact h2 hp2
      simp [hempty]
  have hsum_ne : ∑ uv ∈ Finset.univ.filter (fun uv : Fin n × Fin n ↦ uv.1 ≠ uv.2),
      (pairMult C uv.1 uv.2 - 1) = 2 * excessMult C := by
    let P_lt := Finset.univ.filter fun uv : Fin n × Fin n ↦ uv.1 < uv.2
    let P_gt := Finset.univ.filter fun uv : Fin n × Fin n ↦ uv.2 < uv.1
    have hunion : Finset.univ.filter (fun uv : Fin n × Fin n ↦ uv.1 ≠ uv.2) = P_lt ∪ P_gt := by
      ext ⟨u, v⟩
      simp only [P_lt, P_gt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint P_lt P_gt :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hlt_eq : ∑ uv ∈ P_lt, (pairMult C uv.1 uv.2 - 1) = excessMult C :=
      (excessMult_eq_sum_lt C).symm
    have hgt_eq : ∑ uv ∈ P_gt, (pairMult C uv.1 uv.2 - 1) =
        ∑ uv ∈ P_lt, (pairMult C uv.1 uv.2 - 1) := by
      refine Finset.sum_bij (fun uv _ ↦ (uv.2, uv.1)) (fun uv huv ↦ ?_)
        (fun uv₁ _ uv₂ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        (fun uv huv ↦ ⟨(uv.2, uv.1), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (Finset.mem_filter.mp huv).2⟩, rfl⟩)
        (fun uv _ ↦ by rw [pairMult_comm])
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huv).2⟩
    rw [hunion, Finset.sum_union hdisj, hgt_eq, hlt_eq, two_mul]
  calc S.card
      = ∑ uv ∈ Finset.univ.filter (fun uv : Fin n × Fin n ↦ uv.1 ≠ uv.2),
          (S.filter fun p ↦ f p = uv).card := hcard
    _ ≤ ∑ uv ∈ Finset.univ.filter (fun uv : Fin n × Fin n ↦ uv.1 ≠ uv.2),
          2 * (pairMult C uv.1 uv.2 - 1) :=
        Finset.sum_le_sum fun uv huv ↦ hfib uv (Finset.mem_filter.mp huv).2
    _ = 2 * ∑ uv ∈ Finset.univ.filter (fun uv : Fin n × Fin n ↦ uv.1 ≠ uv.2),
          (pairMult C uv.1 uv.2 - 1) := (Finset.mul_sum _ _ _).symm
    _ = 4 * excessMult C := by rw [hsum_ne]; ring

private theorem card_neighbors_halfEdges_le {n Δ : ℕ} (C : Config n Δ) (u : Fin n) :
    (Finset.univ.filter fun q : Fin n × Fin Δ ↦ 0 < pairMult C u q.1).card ≤ Δ ^ 2 := by
  let N : Finset (Fin n) := Finset.univ.image fun i : Fin Δ ↦ (C.val (u, i)).1
  have hsub : (Finset.univ.filter fun q : Fin n × Fin Δ ↦ 0 < pairMult C u q.1) ⊆
      N ×ˢ (Finset.univ : Finset (Fin Δ)) := by
    intro ⟨v, r⟩ hq
    have hpos : 0 < pairMult C u v := (Finset.mem_filter.mp hq).2
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr
      ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _⟩
  calc _ ≤ (N ×ˢ (Finset.univ : Finset (Fin Δ))).card := Finset.card_le_card hsub
    _ = N.card * Δ := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    _ ≤ Δ * Δ := Nat.mul_le_mul_right Δ
        (Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fin]))
    _ = Δ ^ 2 := (sq Δ).symm

private theorem card_partner_neighbors_halfEdges_le {n Δ : ℕ} (C : Config n Δ) (u : Fin n) :
    (Finset.univ.filter fun q : Fin n × Fin Δ ↦ 0 < pairMult C u (C.val q).1).card ≤ Δ ^ 2 := by
  have heq : (Finset.univ.filter fun q : Fin n × Fin Δ ↦ 0 < pairMult C u (C.val q).1).card =
      (Finset.univ.filter fun q : Fin n × Fin Δ ↦ 0 < pairMult C u q.1).card := by
    refine Finset.card_bij (fun q _ ↦ C.val q)
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)
      (fun _ _ _ _ h ↦ C.val.injective h)
      (fun q hq ↦ ⟨C.val q, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [C.apply_apply]; exact (Finset.mem_filter.mp hq).2⟩,
        C.apply_apply q⟩)
  rw [heq]
  exact card_neighbors_halfEdges_le C u

private theorem card_vertex_halfEdges {n Δ : ℕ} (u : Fin n) :
    (Finset.univ.filter fun q : Fin n × Fin Δ ↦ q.1 = u).card = Δ := by
  refine Finset.card_bij (fun q _ ↦ q.2) (fun _ _ ↦ Finset.mem_univ _)
    (fun q₁ h₁ q₂ h₂ h ↦ Prod.ext
      ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm) h)
    (fun i _ ↦ ⟨(u, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
  |>.trans (by rw [Finset.card_univ, Fintype.card_fin])

private theorem card_partner_vertex_halfEdges {n Δ : ℕ} (C : Config n Δ) (u : Fin n) :
    (Finset.univ.filter fun q : Fin n × Fin Δ ↦ (C.val q).1 = u).card = Δ := by
  have heq : (Finset.univ.filter fun q : Fin n × Fin Δ ↦ (C.val q).1 = u).card =
      (Finset.univ.filter fun q : Fin n × Fin Δ ↦ q.1 = u).card := by
    refine Finset.card_bij (fun q _ ↦ C.val q)
      (fun q hq ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)
      (fun _ _ _ _ h ↦ C.val.injective h)
      (fun q hq ↦ ⟨C.val q, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [C.apply_apply]; exact (Finset.mem_filter.mp hq).2⟩,
        C.apply_apply q⟩)
  rw [heq]
  exact card_vertex_halfEdges u

end DefectCounts

/-! ### First-moment bounds and Markov truncation -/

section FirstMoments

private theorem sum_loopCount_le {n Δ : ℕ} (hn : 2 ≤ Δ * n) (heven : Even (Δ * n)) :
    ∑ C : Config n Δ, loopCount C ≤ (Δ - 1) * Fintype.card (Config n Δ) := by
  obtain ⟨m, hm⟩ := heven
  have hm_eq : 2 * m = Δ * n := by omega
  have hm1 : 1 ≤ m := by omega
  have hcard_all : Fintype.card (Config n Δ) = (2 * m - 1)‼ := by
    rw [card_config ⟨m, hm⟩, hm_eq]
  have hcard_prod : Fintype.card (Fin n × Fin Δ) = 2 * m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, hm_eq]
  have hsum_half : ∑ C : Config n Δ, halfLoopCount C =
      Δ * n * (Δ - 1) * (2 * (m - 1) - 1)‼ := by
    have h1 : ∑ C : Config n Δ, halfLoopCount C =
        ∑ p : Fin n × Fin Δ, (Finset.univ.filter fun C : Config n Δ ↦ (C.val p).1 = p.1).card := by
      simp only [halfLoopCount, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [h1]
    have hfix : ∀ p : Fin n × Fin Δ,
        (Finset.univ.filter fun C : Config n Δ ↦ (C.val p).1 = p.1).card =
          (Δ - 1) * (2 * (m - 1) - 1)‼ := by
      intro ⟨u, i⟩
      have hpart : (Finset.univ.filter fun C : Config n Δ ↦ (C.val (u, i)).1 = u) =
          (Finset.univ.erase i).biUnion fun j ↦
            Finset.univ.filter fun C : Config n Δ ↦ C.val (u, i) = (u, j) := by
        ext C
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_erase]
        constructor
        · intro h1
          exact ⟨(C.val (u, i)).2, ⟨fun heq ↦ C.apply_ne (u, i) (Prod.ext h1 heq), trivial⟩,
            Prod.ext h1 rfl⟩
        · rintro ⟨j, _, hj⟩
          exact congrArg Prod.fst hj
      rw [hpart, Finset.card_biUnion]
      · have heach : ∀ j ∈ (Finset.univ : Finset (Fin Δ)).erase i,
            (Finset.univ.filter fun C : Config n Δ ↦ C.val (u, i) = (u, j)).card =
              (2 * (m - 1) - 1)‼ := by
          intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have h := card_perfectMatching_fixing_arcs (α := Fin n × Fin Δ) (r := 1) (m := m)
            hcard_prod hm1 (fun _ ↦ (u, i)) (fun _ ↦ (u, j))
            (fun _ heq ↦ hji (Prod.mk.inj heq).2.symm)
            (fun a b hab ↦ absurd (Subsingleton.elim a b) hab)
          have hEq : (Finset.univ.filter fun C : Config n Δ ↦ C.val (u, i) = (u, j)) =
              (Finset.univ.filter fun C : Config n Δ ↦
                ∀ _ : Fin 1, C.val (u, i) = (u, j)) := by
            ext C
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h _ ↦ h, fun h ↦ h 0⟩
          exact (congrArg Finset.card hEq).trans h
        rw [Finset.sum_const_nat heach, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]
        intro C _ h1 h2
        exact hne (Prod.mk.inj (h1.symm.trans h2)).2
    simp only [hfix, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      smul_eq_mul]
    ring
  have htwo : 2 * ∑ C : Config n Δ, loopCount C = ∑ C : Config n Δ, halfLoopCount C := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun C _ ↦ two_mul_loopCount C
  have hfac : (2 * m - 1)‼ = (2 * m - 1) * (2 * (m - 1) - 1)‼ := by
    have h := doubleFactorial_eq_prod_mul m (r := 1) hm1
    simpa using h
  have h2m : Δ * n ≤ 2 * (2 * m - 1) := by omega
  have hmul : 2 * ∑ C : Config n Δ, loopCount C ≤ 2 * ((Δ - 1) * Fintype.card (Config n Δ)) := by
    rw [htwo, hsum_half, hcard_all, hfac]
    calc Δ * n * (Δ - 1) * (2 * (m - 1) - 1)‼
        ≤ (2 * (2 * m - 1)) * (Δ - 1) * (2 * (m - 1) - 1)‼ :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2m)
      _ = 2 * ((Δ - 1) * ((2 * m - 1) * (2 * (m - 1) - 1)‼)) := by ring
  omega

private theorem sum_excessMult_le {n Δ : ℕ} (hn : 6 ≤ Δ * n) (heven : Even (Δ * n)) :
    ∑ C : Config n Δ, excessMult C ≤ 4 * Δ ^ 2 * Fintype.card (Config n Δ) := by
  obtain ⟨m, hm⟩ := heven
  have hm_eq : 2 * m = Δ * n := by omega
  have hm2 : 2 ≤ m := by omega
  have hcard_all : Fintype.card (Config n Δ) = (2 * m - 1)‼ := by
    rw [card_config ⟨m, hm⟩, hm_eq]
  have hcard_prod : Fintype.card (Fin n × Fin Δ) = 2 * m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm, hm_eq]
  let Q : Finset ((Fin n × Fin n) × (Fin Δ × Fin Δ) × (Fin Δ × Fin Δ)) :=
    Finset.univ.filter fun q ↦ q.1.1 < q.1.2 ∧ q.2.1.1 ≠ q.2.1.2 ∧ q.2.2.1 ≠ q.2.2.2
  have hpoint : ∀ C : Config n Δ, excessMult C ≤
      (Q.filter fun q ↦ C.val (q.1.1, q.2.1.1) = (q.1.2, q.2.2.1) ∧
        C.val (q.1.1, q.2.1.2) = (q.1.2, q.2.2.2)).card := by
    intro C
    have hle_sum : excessMult C ≤ ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v),
        pairMult C u v * (pairMult C u v - 1) := by
      unfold excessMult
      refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
      rcases Nat.eq_zero_or_pos (pairMult C u v) with h0 | hpos
      · simp [h0]
      · exact Nat.le_mul_of_pos_left _ hpos
    refine hle_sum.trans ?_
    have hEq : ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v),
        pairMult C u v * (pairMult C u v - 1) =
        (Q.filter fun q ↦ C.val (q.1.1, q.2.1.1) = (q.1.2, q.2.2.1) ∧
          C.val (q.1.1, q.2.1.2) = (q.1.2, q.2.2.2)).card := by
      let f : ((Fin n × Fin n) × (Fin Δ × Fin Δ) × (Fin Δ × Fin Δ)) → Fin n × Fin n :=
        fun q ↦ q.1
      let S := Q.filter fun q ↦ C.val (q.1.1, q.2.1.1) = (q.1.2, q.2.2.1) ∧
        C.val (q.1.1, q.2.1.2) = (q.1.2, q.2.2.2)
      let T := Finset.univ.filter fun uv : Fin n × Fin n ↦ uv.1 < uv.2
      have hmaps : ∀ q ∈ S, f q ∈ T := by
        intro q hq
        have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hsum_T : ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ u < v),
          pairMult C u v * (pairMult C u v - 1) =
          ∑ uv ∈ T, pairMult C uv.1 uv.2 * (pairMult C uv.1 uv.2 - 1) := by
        simp only [Finset.sum_filter, T]
        rw [Fintype.sum_prod_type]
      rw [hsum_T, Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun uv huv ↦ ?_
      rcases uv with ⟨u, v⟩
      have huv_lt : u < v := (Finset.mem_filter.mp huv).2
      let A := Finset.univ.filter fun i : Fin Δ ↦ (C.val (u, i)).1 = v
      have hcardA : A.card = pairMult C u v := rfl
      have hpair : (A.offDiag).card = pairMult C u v * (pairMult C u v - 1) := by
        rw [Finset.offDiag_card, hcardA]
        cases pairMult C u v with
        | zero => simp
        | succ t => rw [Nat.add_sub_cancel]; ring_nf; omega
      rw [← hpair]
      refine Finset.card_bij
        (fun i12 _ ↦ ((u, v), (i12.1, i12.2), ((C.val (u, i12.1)).2, (C.val (u, i12.2)).2)))
        (fun i12 hi ↦ ?_)
        (fun a _ b _ h ↦ Prod.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).1
          (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).1).2)
        (fun q hq ↦ ?_)
      · obtain ⟨h1, h2, hne⟩ := Finset.mem_offDiag.mp hi
        have hv1 : (C.val (u, i12.1)).1 = v := (Finset.mem_filter.mp h1).2
        have hv2 : (C.val (u, i12.2)).1 = v := (Finset.mem_filter.mp h2).2
        have hjne : (C.val (u, i12.1)).2 ≠ (C.val (u, i12.2)).2 := by
          intro h
          have hEqC : C.val (u, i12.1) = C.val (u, i12.2) := Prod.ext (hv1.trans hv2.symm) h
          exact hne (Prod.mk.inj (C.val.injective hEqC)).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, huv_lt, hne, hjne⟩,
          Prod.ext hv1 rfl, Prod.ext hv2 rfl⟩, rfl⟩
      · have hqS := (Finset.mem_filter.mp hq).1
        have hqf : q.1 = (u, v) := (Finset.mem_filter.mp hq).2
        have hqQ := (Finset.mem_filter.mp hqS).1
        have hqC := (Finset.mem_filter.mp hqS).2
        have hq1 : q.1.1 = u := congrArg Prod.fst hqf
        have hq2 : q.1.2 = v := congrArg Prod.snd hqf
        refine ⟨(q.2.1.1, q.2.1.2),
          Finset.mem_offDiag.mpr ⟨?_, ?_, (Finset.mem_filter.mp hqQ).2.2.1⟩, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [← hq1, hqC.1, hq2]⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [← hq1, hqC.2, hq2]⟩
        · rcases q with ⟨⟨a, b⟩, ⟨i1, i2⟩, ⟨j1, j2⟩⟩
          dsimp only at hq1 hq2 hqC ⊢
          subst hq1; subst hq2
          rw [hqC.1, hqC.2]
    exact hEq.le
  have hQ_card : Q.card ≤ n ^ 2 * Δ ^ 4 := by
    calc Q.card ≤ Fintype.card ((Fin n × Fin n) × (Fin Δ × Fin Δ) × (Fin Δ × Fin Δ)) :=
          Finset.card_le_univ Q
      _ = n ^ 2 * Δ ^ 4 := by
          simp only [Fintype.card_prod, Fintype.card_fin]
          ring
  have hsum_le : ∑ C : Config n Δ, excessMult C ≤
      n ^ 2 * Δ ^ 4 * (2 * (m - 2) - 1)‼ := by
    calc ∑ C : Config n Δ, excessMult C
        ≤ ∑ C : Config n Δ, (Q.filter fun q ↦ C.val (q.1.1, q.2.1.1) = (q.1.2, q.2.2.1) ∧
            C.val (q.1.1, q.2.1.2) = (q.1.2, q.2.2.2)).card :=
          Finset.sum_le_sum fun C _ ↦ hpoint C
      _ = ∑ q ∈ Q, (Finset.univ.filter fun C : Config n Δ ↦
            C.val (q.1.1, q.2.1.1) = (q.1.2, q.2.2.1) ∧
            C.val (q.1.1, q.2.1.2) = (q.1.2, q.2.2.2)).card := by
          simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
          rw [Finset.sum_comm]
      _ = ∑ _q ∈ Q, (2 * (m - 2) - 1)‼ := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          obtain ⟨huv, hi, hj⟩ := (Finset.mem_filter.mp hq).2
          have hne_uv : q.1.1 ≠ q.1.2 := huv.ne
          let a : Fin 2 → Fin n × Fin Δ := ![ (q.1.1, q.2.1.1), (q.1.1, q.2.1.2) ]
          let b : Fin 2 → Fin n × Fin Δ := ![ (q.1.2, q.2.2.1), (q.1.2, q.2.2.2) ]
          have hfilt : (Finset.univ.filter fun C : Config n Δ ↦
                C.val (q.1.1, q.2.1.1) = (q.1.2, q.2.2.1) ∧
                C.val (q.1.1, q.2.1.2) = (q.1.2, q.2.2.2)) =
              Finset.univ.filter fun C : Config n Δ ↦ ∀ t : Fin 2, C.val (a t) = b t := by
            ext C
            simp [Fin.forall_fin_two, a, b]
          rw [hfilt]
          exact card_perfectMatching_fixing_arcs (α := Fin n × Fin Δ) (r := 2) (m := m)
            hcard_prod hm2 a b
            (fun t h ↦ by fin_cases t <;> exact hne_uv (Prod.mk.inj h).1)
            (fun s t hst ↦ by
              fin_cases s <;> fin_cases t
              · exact absurd rfl hst
              · exact ⟨fun h ↦ hi (Prod.mk.inj h).2, fun h ↦ hne_uv (Prod.mk.inj h).1,
                  fun h ↦ hne_uv (Prod.mk.inj h).1.symm, fun h ↦ hj (Prod.mk.inj h).2⟩
              · exact ⟨fun h ↦ hi (Prod.mk.inj h).2.symm, fun h ↦ hne_uv (Prod.mk.inj h).1,
                  fun h ↦ hne_uv (Prod.mk.inj h).1.symm, fun h ↦ hj (Prod.mk.inj h).2.symm⟩
              · exact absurd rfl hst)
      _ = Q.card * (2 * (m - 2) - 1)‼ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n ^ 2 * Δ ^ 4 * (2 * (m - 2) - 1)‼ := Nat.mul_le_mul_right _ hQ_card
  have hfac : (2 * m - 1)‼ = (2 * m - 1) * (2 * m - 3) * (2 * (m - 2) - 1)‼ := by
    have h := doubleFactorial_eq_prod_mul m (r := 2) hm2
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, mul_zero, Nat.sub_zero, mul_one] at h
    have hsub : 2 * m - 2 - 1 = 2 * m - 3 := by omega
    rwa [hsub] at h
  have hlb1 : Δ * n ≤ 2 * (2 * m - 1) := by omega
  have hlb2 : Δ * n ≤ 2 * (2 * m - 3) := by omega
  have hlb_sq : (Δ * n) ^ 2 ≤ 4 * ((2 * m - 1) * (2 * m - 3)) := by nlinarith
  refine hsum_le.trans ?_
  rw [hcard_all, hfac]
  calc n ^ 2 * Δ ^ 4 * (2 * (m - 2) - 1)‼
      = Δ ^ 2 * (Δ * n) ^ 2 * (2 * (m - 2) - 1)‼ := by ring
    _ ≤ Δ ^ 2 * (4 * ((2 * m - 1) * (2 * m - 3))) * (2 * (m - 2) - 1)‼ :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlb_sq)
    _ = 4 * Δ ^ 2 * ((2 * m - 1) * (2 * m - 3) * (2 * (m - 2) - 1)‼) := by ring

private theorem card_good_configs_ge {n Δ : ℕ} (hΔ : 3 ≤ Δ) (hn : 6 ≤ Δ * n)
    (heven : Even (Δ * n)) :
    Fintype.card (Config n Δ) ≤
      2 * (Finset.univ.filter fun C : Config n Δ ↦
        loopCount C + excessMult C ≤ 10 * Δ ^ 2).card := by
  let K := 10 * Δ ^ 2
  let bad := Finset.univ.filter fun C : Config n Δ ↦ K < loopCount C + excessMult C
  let good := Finset.univ.filter fun C : Config n Δ ↦ loopCount C + excessMult C ≤ K
  have hsum : ∑ C : Config n Δ, (loopCount C + excessMult C) ≤
      5 * Δ ^ 2 * Fintype.card (Config n Δ) := by
    rw [Finset.sum_add_distrib]
    have h1 := sum_loopCount_le (by omega) heven
    have h2 := sum_excessMult_le hn heven
    have h3 : Δ - 1 ≤ Δ ^ 2 := by
      have : Δ ≤ Δ ^ 2 := Nat.le_self_pow (by norm_num) Δ
      omega
    calc ∑ C : Config n Δ, loopCount C + ∑ C : Config n Δ, excessMult C
        ≤ (Δ - 1) * Fintype.card (Config n Δ) + 4 * Δ ^ 2 * Fintype.card (Config n Δ) :=
          Nat.add_le_add h1 h2
      _ ≤ Δ ^ 2 * Fintype.card (Config n Δ) + 4 * Δ ^ 2 * Fintype.card (Config n Δ) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ h3) _
      _ = 5 * Δ ^ 2 * Fintype.card (Config n Δ) := by ring
  have hmarkov : K * bad.card ≤ ∑ C : Config n Δ, (loopCount C + excessMult C) := by
    calc K * bad.card
        = ∑ _C ∈ bad, K := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ C ∈ bad, (loopCount C + excessMult C) :=
          Finset.sum_le_sum fun C hC ↦ le_of_lt (Finset.mem_filter.mp hC).2
      _ ≤ ∑ C : Config n Δ, (loopCount C + excessMult C) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hbad_le : 2 * bad.card ≤ Fintype.card (Config n Δ) := by
    have h1 : 5 * Δ ^ 2 * (2 * bad.card) ≤ 5 * Δ ^ 2 * Fintype.card (Config n Δ) := by
      have : 5 * Δ ^ 2 * (2 * bad.card) = K * bad.card := by simp only [K]; ring
      rw [this]
      exact hmarkov.trans hsum
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have hpart : good.card + bad.card = Fintype.card (Config n Δ) := by
    have hdisj : Disjoint good bad :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : good ∪ bad = Finset.univ := by
      ext C
      simp only [good, bad, K, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (le_or_gt _ _)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  change Fintype.card (Config n Δ) ≤ 2 * good.card
  omega

end FirstMoments

/-! ### Loop switching and excess-multiplicity switching via `PerfectMatching.reconnect` -/

section Switching

private abbrev reconn {n Δ : ℕ} (C : Config n Δ) (p q : Fin n × Fin Δ) : Config n Δ :=
  TauCeti.PerfectMatching.reconnect C p q

private theorem reconn_self {n Δ : ℕ} (C : Config n Δ) {p q : Fin n × Fin Δ} (hpq : q ≠ p) :
    (reconn C p q).val p = q := TauCeti.PerfectMatching.reconnect_val_self (D := C) hpq

private theorem reconn_right {n Δ : ℕ} (C : Config n Δ) {p q : Fin n × Fin Δ} (hpq : q ≠ p) :
    (reconn C p q).val q = p := TauCeti.PerfectMatching.reconnect_val_right (D := C) hpq

private theorem reconn_val_self {n Δ : ℕ} (C : Config n Δ) {p q : Fin n × Fin Δ} (hpq : q ≠ p) :
    (reconn C p q).val (C.val p) = C.val q :=
  TauCeti.PerfectMatching.reconnect_val_val_self (D := C) hpq

private theorem reconn_val_right {n Δ : ℕ} (C : Config n Δ) {p q : Fin n × Fin Δ} (hpq : q ≠ p) :
    (reconn C p q).val (C.val q) = C.val p :=
  TauCeti.PerfectMatching.reconnect_val_val_right (D := C) hpq

private theorem reconn_of_ne {n Δ : ℕ} (C : Config n Δ) {p q x : Fin n × Fin Δ}
    (h1 : x ≠ p) (h2 : x ≠ q) (h3 : x ≠ C.val p) (h4 : x ≠ C.val q) :
    (reconn C p q).val x = C.val x :=
  TauCeti.PerfectMatching.reconnect_val_of_ne (D := C) h1 h2 h3 h4

private theorem reconn_inv {n Δ : ℕ} (C : Config n Δ) (p q : Fin n × Fin Δ) :
    reconn (reconn C p q) p (C.val p) = C :=
  TauCeti.PerfectMatching.reconnect_reconnect_val (D := C)

/-- Helper: effect of `reconn C p q` on `pairMult` at an unordered pair `{a, b}` disjoint from
all endpoints of the four switched pairs. -/
private theorem pairMult_reconnect_eq_of_ne {n Δ : ℕ} (C : Config n Δ)
    {p q : Fin n × Fin Δ} (hpq : q ≠ p)
    {a b : Fin n}
    (h1 : s(a, b) ≠ s(p.1, (C.val p).1))
    (h2 : s(a, b) ≠ s(q.1, (C.val q).1))
    (h3 : s(a, b) ≠ s(p.1, q.1))
    (h4 : s(a, b) ≠ s((C.val p).1, (C.val q).1)) :
    pairMult (reconn C p q) a b = pairMult C a b := by
  unfold pairMult
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hp : (a, r) = p
  · rw [hp, reconn_self C hpq]
    have ha : a = p.1 := congrArg Prod.fst hp
    exact ⟨fun h ↦ absurd (by rw [ha, h]) h3, fun h ↦ absurd (by rw [ha, h]) h1⟩
  · by_cases hq : (a, r) = q
    · rw [hq, reconn_right C hpq]
      have ha : a = q.1 := congrArg Prod.fst hq
      exact ⟨fun h ↦ absurd (by rw [ha, h, Sym2.eq_swap]) h3, fun h ↦ absurd (by rw [ha, h]) h2⟩
    · by_cases hp' : (a, r) = C.val p
      · rw [hp', reconn_val_self C hpq]
        have ha : a = (C.val p).1 := congrArg Prod.fst hp'
        exact ⟨fun h ↦ absurd (by rw [ha, h]) h4, fun h ↦ by
          rw [C.apply_apply] at h; exact absurd (by rw [ha, h, Sym2.eq_swap]) h1⟩
      · by_cases hq' : (a, r) = C.val q
        · rw [hq', reconn_val_right C hpq]
          have ha : a = (C.val q).1 := congrArg Prod.fst hq'
          exact ⟨fun h ↦ absurd (by rw [ha, h, Sym2.eq_swap]) h4, fun h ↦ by
            rw [C.apply_apply] at h; exact absurd (by rw [ha, h, Sym2.eq_swap]) h2⟩
        · rw [reconn_of_ne C hp hq hp' hq']

/-- Loop switching removes exactly one self-loop and leaves `excessMult` unchanged. -/
private theorem loop_switch_preserves {n Δ : ℕ} (C : Config n Δ)
    {p q : Fin n × Fin Δ}
    (hloop : (C.val p).1 = p.1)
    (hq_nl : (C.val q).1 ≠ q.1)
    (hv_ne : q.1 ≠ p.1)
    (hw_ne : (C.val q).1 ≠ p.1)
    (huv0 : pairMult C p.1 q.1 = 0)
    (huw0 : pairMult C p.1 (C.val q).1 = 0)
    (hvw1 : pairMult C q.1 (C.val q).1 = 1) :
    loopCount (reconn C p q) + 1 = loopCount C ∧
      excessMult (reconn C p q) = excessMult C := by
  have hpq : q ≠ p := fun h ↦ hv_ne (congrArg Prod.fst h)
  have hpp' : p ≠ C.val p := (C.apply_ne p).symm
  let C' : Config n Δ := reconn C p q
  have hloop_eq : halfLoopCount C' + 2 = halfLoopCount C := by
    let S := Finset.univ.filter fun x : Fin n × Fin Δ ↦ (C.val x).1 = x.1
    let S' := Finset.univ.filter fun x : Fin n × Fin Δ ↦ (C'.val x).1 = x.1
    have hpair_sub : ({p, C.val p} : Finset (Fin n × Fin Δ)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hloop⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [C.apply_apply, hloop]⟩
    have hS'_eq : S' = S \ {p, C.val p} := by
      ext x
      simp only [S, S', C', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      by_cases hxp : x = p
      · subst hxp; rw [reconn_self C hpq]; simp [hv_ne]
      · by_cases hxp' : x = C.val p
        · subst hxp'; rw [reconn_val_self C hpq, hloop]; simp [hw_ne]
        · by_cases hxq : x = q
          · subst hxq; rw [reconn_right C hpq]; simp [hv_ne.symm, hq_nl]
          · by_cases hxq' : x = C.val q
            · subst hxq'; rw [reconn_val_right C hpq, hloop, C.apply_apply]
              simp [hw_ne.symm, hq_nl.symm]
            · rw [reconn_of_ne C hxp hxq hxp' hxq']; simp [hxp, hxp']
    have hcard_sdiff : S'.card = S.card - 2 := by
      rw [hS'_eq, Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair hpp']
    have h2le : 2 ≤ S.card :=
      (Finset.card_pair hpp').symm.le.trans (Finset.card_le_card hpair_sub)
    change S'.card + 2 = S.card; omega
  have hlc : loopCount C' + 1 = loopCount C := by
    have := two_mul_loopCount C; have := two_mul_loopCount C'; omega
  have hpm_vw : pairMult C' q.1 (C.val q).1 = 0 := by
    unfold pairMult
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _
    by_cases hr : (q.1, r) = q
    · dsimp only [C']; rw [hr, reconn_right C hpq]; exact hw_ne.symm
    · have hne_p : (q.1, r) ≠ p := fun h ↦ hv_ne (by simpa using congrArg Prod.fst h)
      have hne_p' : (q.1, r) ≠ C.val p :=
        fun h ↦ hv_ne ((by simpa using congrArg Prod.fst h : q.1 = (C.val p).1).trans hloop)
      have hne_q' : (q.1, r) ≠ C.val q :=
        fun h ↦ hq_nl (by simpa using (congrArg Prod.fst h).symm)
      dsimp only [C']; rw [reconn_of_ne C hne_p hr hne_p' hne_q']
      intro heq
      have hrq2 : r = q.2 := Finset.card_le_one.mp hvw1.le r
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩) q.2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      exact hr (Prod.ext rfl hrq2)
  have hpm_uv : pairMult C' p.1 q.1 = 1 := by
    have hfilt : (Finset.univ.filter fun r : Fin Δ ↦ (C'.val (p.1, r)).1 = q.1) = {p.2} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, C']
      by_cases hrp : r = p.2
      · subst hrp; have hpair : (p.1, p.2) = p := rfl; rw [hpair, reconn_self C hpq]; simp
      · have hne_p : (p.1, r) ≠ p := fun h ↦ hrp (Prod.mk.inj h).2
        have hne_q : (p.1, r) ≠ q := fun h ↦ hv_ne (congrArg Prod.fst h).symm
        have hne_q' : (p.1, r) ≠ C.val q := fun h ↦ hw_ne (congrArg Prod.fst h).symm
        by_cases hrp' : (p.1, r) = C.val p
        · rw [hrp', reconn_val_self C hpq]; simp [hq_nl, hrp]
        · rw [reconn_of_ne C hne_p hne_q hrp' hne_q']
          have h0 : (C.val (p.1, r)).1 ≠ q.1 :=
            Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp huv0) (Finset.mem_univ r)
          simp [h0, hrp]
    unfold pairMult; rw [hfilt, Finset.card_singleton]
  have hpm_uw : pairMult C' p.1 (C.val q).1 = 1 := by
    have hfilt : (Finset.univ.filter fun r : Fin Δ ↦ (C'.val (p.1, r)).1 = (C.val q).1) =
        {(C.val p).2} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, C']
      by_cases hrp' : r = (C.val p).2
      · subst hrp'
        have hpair : (p.1, (C.val p).2) = C.val p := Prod.ext hloop.symm rfl
        rw [hpair, reconn_val_self C hpq]; simp
      · have hne_p' : (p.1, r) ≠ C.val p := fun h ↦ hrp' (Prod.mk.inj h).2
        have hne_q : (p.1, r) ≠ q := fun h ↦ hv_ne (congrArg Prod.fst h).symm
        have hne_q' : (p.1, r) ≠ C.val q := fun h ↦ hw_ne (congrArg Prod.fst h).symm
        by_cases hrp : (p.1, r) = p
        · rw [hrp, reconn_self C hpq]; simp [hq_nl.symm, hrp']
        · rw [reconn_of_ne C hrp hne_q hne_p' hne_q']
          have h0 : (C.val (p.1, r)).1 ≠ (C.val q).1 :=
            Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp huw0) (Finset.mem_univ r)
          simp [h0, hrp']
    unfold pairMult; rw [hfilt, Finset.card_singleton]
  refine ⟨hlc, ?_⟩
  unfold excessMult
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b hb ↦ ?_
  have hab : a ≠ b := (Finset.mem_filter.mp hb).2.ne
  by_cases hvw : s(a, b) = s(q.1, (C.val q).1)
  · rcases Sym2.eq_iff.mp hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hpm_vw, hvw1]
    · rw [pairMult_comm C', hpm_vw, pairMult_comm C, hvw1]
  · by_cases huv : s(a, b) = s(p.1, q.1)
    · rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hpm_uv, huv0]
      · rw [pairMult_comm C', hpm_uv, pairMult_comm C, huv0]
    · by_cases huw : s(a, b) = s(p.1, (C.val q).1)
      · rcases Sym2.eq_iff.mp huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hpm_uw, huw0]
        · rw [pairMult_comm C', hpm_uw, pairMult_comm C, huw0]
      · have hne1 : s(a, b) ≠ s(p.1, (C.val p).1) := by
          rw [hloop]; intro h
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hab rfl
        have hne4 : s(a, b) ≠ s((C.val p).1, (C.val q).1) := by rw [hloop]; exact huw
        rw [pairMult_reconnect_eq_of_ne C hpq hne1 hvw huv hne4]

/-- **Loop switching layer bound**: `|configLayer (j + 1) k| ≤ Δ * |configLayer j k|`. -/
private theorem card_configLayer_succ_left_le {n Δ j k : ℕ} (hΔ : 3 ≤ Δ)
    (hn : 4 * Δ + 4 * Δ ^ 2 + 12 * (j + k) + 16 ≤ Δ * n) :
    (configLayer n Δ (j + 1) k).card ≤ Δ * (configLayer n Δ j k).card := by
  let ValidQ (C : Config n Δ) (p : Fin n × Fin Δ) : Finset (Fin n × Fin Δ) :=
    Finset.univ.filter fun q ↦
      (C.val q).1 ≠ q.1 ∧ q.1 ≠ p.1 ∧ (C.val q).1 ≠ p.1 ∧
        pairMult C p.1 q.1 = 0 ∧ pairMult C p.1 (C.val q).1 = 0 ∧
        pairMult C q.1 (C.val q).1 = 1
  let ValidPairs (C : Config n Δ) : Finset ((Fin n × Fin Δ) × (Fin n × Fin Δ)) :=
    (Finset.univ.filter fun p : Fin n × Fin Δ ↦ (C.val p).1 = p.1).biUnion fun p ↦
      (ValidQ C p).image fun q ↦ (p, q)
  have hQ_ge : ∀ C ∈ configLayer n Δ (j + 1) k, ∀ p : Fin n × Fin Δ,
      Δ * n / 2 ≤ (ValidQ C p).card := by
    intro C hC p
    obtain ⟨hlc, hem⟩ := (Finset.mem_filter.mp hC).2
    let B1 := Finset.univ.filter fun q : Fin n × Fin Δ ↦ (C.val q).1 = q.1
    let B2 := Finset.univ.filter fun q : Fin n × Fin Δ ↦ q.1 = p.1
    let B3 := Finset.univ.filter fun q : Fin n × Fin Δ ↦ (C.val q).1 = p.1
    let B4 := Finset.univ.filter fun q : Fin n × Fin Δ ↦ 0 < pairMult C p.1 q.1
    let B5 := Finset.univ.filter fun q : Fin n × Fin Δ ↦ 0 < pairMult C p.1 (C.val q).1
    let B6 := Finset.univ.filter fun q : Fin n × Fin Δ ↦
      (C.val q).1 ≠ q.1 ∧ 2 ≤ pairMult C q.1 (C.val q).1
    have hcompl : (ValidQ C p)ᶜ ⊆ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 := by
      intro q hq
      have hnot : ¬ ((C.val q).1 ≠ q.1 ∧ q.1 ≠ p.1 ∧ (C.val q).1 ≠ p.1 ∧
          pairMult C p.1 q.1 = 0 ∧ pairMult C p.1 (C.val q).1 = 0 ∧
          pairMult C q.1 (C.val q).1 = 1) := by
        simpa [ValidQ] using hq
      simp only [B1, B2, B3, B4, B5, B6, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      by_cases h1 : (C.val q).1 = q.1
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
      · by_cases h2 : q.1 = p.1
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
        · by_cases h3 : (C.val q).1 = p.1
          · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
          · by_cases h4 : pairMult C p.1 q.1 = 0
            · by_cases h5 : pairMult C p.1 (C.val q).1 = 0
              · right
                have hpos : 1 ≤ pairMult C q.1 (C.val q).1 :=
                  Finset.card_pos.mpr ⟨q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
                have hne1 : pairMult C q.1 (C.val q).1 ≠ 1 := fun h6 ↦
                  hnot ⟨h1, h2, h3, h4, h5, h6⟩
                exact ⟨h1, by omega⟩
              · exact Or.inl (Or.inr (Nat.pos_of_ne_zero h5))
            · exact Or.inl (Or.inl (Or.inr (Nat.pos_of_ne_zero h4)))
    have hB_le : (ValidQ C p)ᶜ.card ≤ 2 * (j + 1) + 2 * Δ + 2 * Δ ^ 2 + 4 * k := by
      have hB1 : B1.card = 2 * (j + 1) := by
        have := two_mul_loopCount C
        rw [hlc] at this
        exact this.symm
      have hB2 : B2.card = Δ := card_vertex_halfEdges p.1
      have hB3 : B3.card = Δ := card_partner_vertex_halfEdges C p.1
      have hB4 : B4.card ≤ Δ ^ 2 := card_neighbors_halfEdges_le C p.1
      have hB5 : B5.card ≤ Δ ^ 2 := card_partner_neighbors_halfEdges_le C p.1
      have hB6 : B6.card ≤ 4 * k := by
        have := card_multiEdge_halfEdges_le C
        rwa [hem] at this
      have hu : (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6).card ≤
          B1.card + B2.card + B3.card + B4.card + B5.card + B6.card := by
        calc _ ≤ (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5).card + B6.card := Finset.card_union_le _ _
          _ ≤ (B1 ∪ B2 ∪ B3 ∪ B4).card + B5.card + B6.card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ (B1 ∪ B2 ∪ B3).card + B4.card + B5.card + B6.card :=
              Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
          _ ≤ (B1 ∪ B2).card + B3.card + B4.card + B5.card + B6.card := by
              have := Finset.card_union_le (B1 ∪ B2) B3; omega
          _ ≤ B1.card + B2.card + B3.card + B4.card + B5.card + B6.card := by
              have := Finset.card_union_le B1 B2; omega
      have hle := (Finset.card_le_card hcompl).trans hu
      omega
    have htot := Finset.card_add_card_compl (ValidQ C p)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at htot
    omega
  have hVP_ge : ∀ C ∈ configLayer n Δ (j + 1) k, 2 * (Δ * n / 2) ≤ (ValidPairs C).card := by
    intro C hC
    have hdisj : Set.PairwiseDisjoint
        ↑(Finset.univ.filter fun p : Fin n × Fin Δ ↦ (C.val p).1 = p.1)
        (fun p ↦ (ValidQ C p).image fun q ↦ (p, q)) := by
      intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hx₂
      exact hne (Prod.mk.inj hEq).1.symm
    rw [Finset.card_biUnion hdisj]
    have hhl :
        (Finset.univ.filter fun p : Fin n × Fin Δ ↦ (C.val p).1 = p.1).card = 2 * (j + 1) := by
      have := two_mul_loopCount C
      rw [(Finset.mem_filter.mp hC).2.1] at this
      exact this.symm
    calc 2 * (Δ * n / 2)
        ≤ 2 * (j + 1) * (Δ * n / 2) := Nat.mul_le_mul_right _ (by omega)
      _ = ∑ _p ∈ Finset.univ.filter (fun p : Fin n × Fin Δ ↦ (C.val p).1 = p.1), (Δ * n / 2) := by
          rw [Finset.sum_const, hhl, smul_eq_mul]
      _ ≤ ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin Δ ↦ (C.val p).1 = p.1),
            ((ValidQ C p).image fun q ↦ (p, q)).card := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]
          exact hQ_ge C hC p
  let LHS := (configLayer n Δ (j + 1) k).sigma ValidPairs
  let RHS := (configLayer n Δ j k) ×ˢ
    ((Finset.univ : Finset (Fin n × Fin Δ)) ×ˢ (Finset.univ : Finset (Fin Δ)))
  have hinj_map : LHS.card ≤ RHS.card := by
    refine Finset.card_le_card_of_injOn
      (fun x ↦ (reconn x.1 x.2.1 x.2.2, (x.2.1, (x.1.val x.2.1).2)))
      (fun x hx ↦ ?_) (fun x hx y hy hEq ↦ ?_)
    · obtain ⟨hC, hvp⟩ := Finset.mem_sigma.mp hx
      obtain ⟨p, hp, hq_img⟩ := Finset.mem_biUnion.mp hvp
      obtain ⟨q, hq, hpq_eq⟩ := Finset.mem_image.mp hq_img
      rcases x with ⟨C, ⟨p', q'⟩⟩
      dsimp only at hC hp hq hpq_eq ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq_eq
      have hloop : (C.val p).1 = p.1 := (Finset.mem_filter.mp hp).2
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (Finset.mem_filter.mp hq).2
      have hpres := loop_switch_preserves C hloop h1 h2 h3 h4 h5 h6
      obtain ⟨hlc, hem⟩ := (Finset.mem_filter.mp hC).2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        Finset.mem_univ _⟩
      · dsimp only; omega
      · dsimp only; exact hpres.2.trans hem
    · rcases x with ⟨C₁, ⟨p₁, q₁⟩⟩
      rcases y with ⟨C₂, ⟨p₂, q₂⟩⟩
      dsimp only at hEq
      have hC' : reconn C₁ p₁ q₁ = reconn C₂ p₂ q₂ := (Prod.mk.inj hEq).1
      have hp_eq : p₁ = p₂ := (Prod.mk.inj (Prod.mk.inj hEq).2).1
      have hi'_eq : (C₁.val p₁).2 = (C₂.val p₂).2 := (Prod.mk.inj (Prod.mk.inj hEq).2).2
      subst hp_eq
      have hloop1 : (C₁.val p₁).1 = p₁.1 := by
        obtain ⟨p, hp, hq_img⟩ := Finset.mem_biUnion.mp (Finset.mem_sigma.mp hx).2
        obtain ⟨q, _, hpq_eq⟩ := Finset.mem_image.mp hq_img
        rw [← (Prod.mk.inj hpq_eq).1]; exact (Finset.mem_filter.mp hp).2
      have hloop2 : (C₂.val p₁).1 = p₁.1 := by
        obtain ⟨p, hp, hq_img⟩ := Finset.mem_biUnion.mp (Finset.mem_sigma.mp hy).2
        obtain ⟨q, _, hpq_eq⟩ := Finset.mem_image.mp hq_img
        rw [← (Prod.mk.inj hpq_eq).1]; exact (Finset.mem_filter.mp hp).2
      have hCp_eq : C₁.val p₁ = C₂.val p₁ := Prod.ext (hloop1.trans hloop2.symm) hi'_eq
      have hC_eq : C₁ = C₂ := by
        calc C₁ = reconn (reconn C₁ p₁ q₁) p₁ (C₁.val p₁) := (reconn_inv C₁ p₁ q₁).symm
          _ = reconn (reconn C₂ p₁ q₂) p₁ (C₂.val p₁) := by rw [hC', hCp_eq]
          _ = C₂ := reconn_inv C₂ p₁ q₂
      subst hC_eq
      have hq1_ne : q₁ ≠ p₁ := by
        obtain ⟨p, _, hq_img⟩ := Finset.mem_biUnion.mp (Finset.mem_sigma.mp hx).2
        obtain ⟨q, hq, hpq_eq⟩ := Finset.mem_image.mp hq_img
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq_eq
        exact fun h ↦ (Finset.mem_filter.mp hq).2.2.1 (congrArg Prod.fst h)
      have hq2_ne : q₂ ≠ p₁ := by
        obtain ⟨p, _, hq_img⟩ := Finset.mem_biUnion.mp (Finset.mem_sigma.mp hy).2
        obtain ⟨q, hq, hpq_eq⟩ := Finset.mem_image.mp hq_img
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq_eq
        exact fun h ↦ (Finset.mem_filter.mp hq).2.2.1 (congrArg Prod.fst h)
      have hq_eq : q₁ = q₂ := by
        rw [← reconn_self C₁ hq1_ne, hC', reconn_self C₁ hq2_ne]
      subst hq_eq
      rfl
  have hLHS_ge : (configLayer n Δ (j + 1) k).card * (2 * (Δ * n / 2)) ≤ LHS.card := by
    rw [Finset.card_sigma]
    calc (configLayer n Δ (j + 1) k).card * (2 * (Δ * n / 2))
        = ∑ _C ∈ configLayer n Δ (j + 1) k, (2 * (Δ * n / 2)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ C ∈ configLayer n Δ (j + 1) k, (ValidPairs C).card :=
          Finset.sum_le_sum hVP_ge
  have hRHS_eq : RHS.card = (configLayer n Δ j k).card * (Δ * n * Δ) := by
    simp only [RHS, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  have hstep : (configLayer n Δ (j + 1) k).card * (2 * (Δ * n / 2)) ≤
      (configLayer n Δ j k).card * (Δ * n * Δ) :=
    hLHS_ge.trans (hinj_map.trans_eq hRHS_eq)
  have h2pos : 0 < Δ * n := by omega
  by_cases hempty : (configLayer n Δ (j + 1) k).card = 0
  · rw [hempty]; exact Nat.zero_le _
  · obtain ⟨C₀, _⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
    have hev := TauCeti.even_card_of_nonempty_perfectMatching (Fin n × Fin Δ) ⟨C₀⟩
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at hev
    obtain ⟨m, hm⟩ := hev
    have h2eq : 2 * (Δ * n / 2) = Δ * n := by omega
    rw [h2eq] at hstep
    have hmul : Δ * n * (configLayer n Δ (j + 1) k).card ≤
        Δ * n * (Δ * (configLayer n Δ j k).card) := by
      calc Δ * n * (configLayer n Δ (j + 1) k).card
          = (configLayer n Δ (j + 1) k).card * (Δ * n) := mul_comm _ _
        _ ≤ (configLayer n Δ j k).card * (Δ * n * Δ) := hstep
        _ = Δ * n * (Δ * (configLayer n Δ j k).card) := by ring
    exact Nat.le_of_mul_le_mul_left hmul h2pos

/-- Excess-multiplicity switching on a loopless configuration preserves `loopCount = 0` and
decreases `excessMult` by exactly `1`. -/
private theorem multi_switch_preserves {n Δ : ℕ} (C : Config n Δ)
    (hnl : ∀ x : Fin n × Fin Δ, (C.val x).1 ≠ x.1)
    {p q : Fin n × Fin Δ}
    (hp_mult : 2 ≤ pairMult C p.1 (C.val p).1)
    (hx_ne_u : q.1 ≠ p.1)
    (hx_ne_v : q.1 ≠ (C.val p).1)
    (hy_ne_u : (C.val q).1 ≠ p.1)
    (hy_ne_v : (C.val q).1 ≠ (C.val p).1)
    (hxy1 : pairMult C q.1 (C.val q).1 = 1)
    (hux0 : pairMult C p.1 q.1 = 0)
    (hvy0 : pairMult C (C.val p).1 (C.val q).1 = 0) :
    loopCount (reconn C p q) = 0 ∧
      excessMult (reconn C p q) + 1 = excessMult C := by
  have hpq : q ≠ p := fun h ↦ hx_ne_u (congrArg Prod.fst h)
  have huv : p.1 ≠ (C.val p).1 := (hnl p).symm
  have hxy : q.1 ≠ (C.val q).1 := (hnl q).symm
  let C' : Config n Δ := reconn C p q
  have hnl' : ∀ z : Fin n × Fin Δ, (C'.val z).1 ≠ z.1 := by
    intro z; dsimp only [C']
    by_cases hzp : z = p
    · subst hzp; rw [reconn_self C hpq]; exact hx_ne_u
    · by_cases hzq : z = q
      · subst hzq; rw [reconn_right C hpq]; exact hx_ne_u.symm
      · by_cases hzp' : z = C.val p
        · subst hzp'; rw [reconn_val_self C hpq]; exact hy_ne_v
        · by_cases hzq' : z = C.val q
          · subst hzq'; rw [reconn_val_right C hpq]; exact hy_ne_v.symm
          · rw [reconn_of_ne C hzp hzq hzp' hzq']; exact hnl z
  have hlc' : loopCount C' = 0 := by
    have hhl : halfLoopCount C' = 0 := by
      unfold halfLoopCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun z _ ↦ hnl' z
    simp [loopCount, hhl]
  have hpm_uv : pairMult C' p.1 (C.val p).1 + 1 = pairMult C p.1 (C.val p).1 := by
    have hfilt : (Finset.univ.filter fun r : Fin Δ ↦ (C'.val (p.1, r)).1 = (C.val p).1) =
        (Finset.univ.filter fun r : Fin Δ ↦ (C.val (p.1, r)).1 = (C.val p).1).erase p.2 := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, C']
      by_cases hrp : r = p.2
      · subst hrp; have hpair : (p.1, p.2) = p := rfl
        rw [hpair, reconn_self C hpq]; simp [hx_ne_v]
      · have hne_p : (p.1, r) ≠ p := fun h ↦ hrp (Prod.mk.inj h).2
        have hne_q : (p.1, r) ≠ q :=
          fun h ↦ hx_ne_u (by simpa using (congrArg Prod.fst h).symm)
        have hne_p' : (p.1, r) ≠ C.val p := fun h ↦ huv (by simpa using congrArg Prod.fst h)
        have hne_q' : (p.1, r) ≠ C.val q :=
          fun h ↦ hy_ne_u (by simpa using (congrArg Prod.fst h).symm)
        rw [reconn_of_ne C hne_p hne_q hne_p' hne_q']; simp [hrp]
    have hp2_mem : p.2 ∈ Finset.univ.filter fun r : Fin Δ ↦ (C.val (p.1, r)).1 = (C.val p).1 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    unfold pairMult; rw [hfilt, Finset.card_erase_of_mem hp2_mem]
    have hpos : 1 ≤ (Finset.univ.filter fun r : Fin Δ ↦ (C.val (p.1, r)).1 = (C.val p).1).card :=
      Finset.card_pos.mpr ⟨p.2, hp2_mem⟩
    omega
  have hpm_xy : pairMult C' q.1 (C.val q).1 = 0 := by
    unfold pairMult; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _
    by_cases hrq : r = q.2
    · subst hrq; have hpair : (q.1, q.2) = q := rfl
      dsimp only [C']; rw [hpair, reconn_right C hpq]; exact hy_ne_u.symm
    · have hne_q : (q.1, r) ≠ q := fun h ↦ hrq (Prod.mk.inj h).2
      have hne_p : (q.1, r) ≠ p := fun h ↦ hx_ne_u (by simpa using congrArg Prod.fst h)
      have hne_p' : (q.1, r) ≠ C.val p := fun h ↦ hx_ne_v (by simpa using congrArg Prod.fst h)
      have hne_q' : (q.1, r) ≠ C.val q := fun h ↦ hxy (by simpa using congrArg Prod.fst h)
      dsimp only [C']; rw [reconn_of_ne C hne_p hne_q hne_p' hne_q']
      intro heq
      exact hrq (Finset.card_le_one.mp hxy1.le r
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩) q.2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
  have hpm_ux : pairMult C' p.1 q.1 = 1 := by
    have hfilt : (Finset.univ.filter fun r : Fin Δ ↦ (C'.val (p.1, r)).1 = q.1) = {p.2} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, C']
      by_cases hrp : r = p.2
      · subst hrp; have hpair : (p.1, p.2) = p := rfl; rw [hpair, reconn_self C hpq]; simp
      · have hne_p : (p.1, r) ≠ p := fun h ↦ hrp (Prod.mk.inj h).2
        have hne_q : (p.1, r) ≠ q :=
          fun h ↦ hx_ne_u (by simpa using (congrArg Prod.fst h).symm)
        have hne_p' : (p.1, r) ≠ C.val p := fun h ↦ huv (by simpa using congrArg Prod.fst h)
        have hne_q' : (p.1, r) ≠ C.val q :=
          fun h ↦ hy_ne_u (by simpa using (congrArg Prod.fst h).symm)
        rw [reconn_of_ne C hne_p hne_q hne_p' hne_q']
        have h0 : (C.val (p.1, r)).1 ≠ q.1 :=
          Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hux0) (Finset.mem_univ r)
        simp [h0, hrp]
    unfold pairMult; rw [hfilt, Finset.card_singleton]
  have hpm_vy : pairMult C' (C.val p).1 (C.val q).1 = 1 := by
    have hfilt : (Finset.univ.filter fun r : Fin Δ ↦ (C'.val ((C.val p).1, r)).1 = (C.val q).1) =
        {(C.val p).2} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, C']
      by_cases hrp' : r = (C.val p).2
      · subst hrp'; have hpair : ((C.val p).1, (C.val p).2) = C.val p := rfl
        rw [hpair, reconn_val_self C hpq]; simp
      · have hne_p' : ((C.val p).1, r) ≠ C.val p := fun h ↦ hrp' (Prod.mk.inj h).2
        have hne_p : ((C.val p).1, r) ≠ p := fun h ↦ huv (congrArg Prod.fst h).symm
        have hne_q : ((C.val p).1, r) ≠ q := fun h ↦ hx_ne_v (congrArg Prod.fst h).symm
        have hne_q' : ((C.val p).1, r) ≠ C.val q := fun h ↦ hy_ne_v (congrArg Prod.fst h).symm
        rw [reconn_of_ne C hne_p hne_q hne_p' hne_q']
        have h0 : (C.val ((C.val p).1, r)).1 ≠ (C.val q).1 :=
          Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hvy0) (Finset.mem_univ r)
        simp [h0, hrp']
    unfold pairMult; rw [hfilt, Finset.card_singleton]
  refine ⟨hlc', ?_⟩
  let P_lt := Finset.univ.filter fun ab : Fin n × Fin n ↦ ab.1 < ab.2
  rw [excessMult_eq_sum_lt C', excessMult_eq_sum_lt C]
  let a₀ : Fin n := min p.1 (C.val p).1
  let b₀ : Fin n := max p.1 (C.val p).1
  have hab₀ : (a₀, b₀) ∈ P_lt := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · simp [a₀, b₀, min_eq_left hlt.le, max_eq_right hlt.le, hlt]
    · simp [a₀, b₀, min_eq_right hgt.le, max_eq_left hgt.le, hgt]
  have hsym0 : s(a₀, b₀) = s(p.1, (C.val p).1) := by
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · simp [a₀, b₀, min_eq_left hlt.le, max_eq_right hlt.le]
    · simp [a₀, b₀, min_eq_right hgt.le, max_eq_left hgt.le, Sym2.eq_swap]
  have hterm0 : (pairMult C' a₀ b₀ - 1) + 1 = pairMult C a₀ b₀ - 1 := by
    rcases Sym2.eq_iff.mp hsym0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; omega
    · rw [h1, h2, pairMult_comm C', pairMult_comm C]; omega
  have hother : ∀ ab ∈ P_lt.erase (a₀, b₀),
      pairMult C' ab.1 ab.2 - 1 = pairMult C ab.1 ab.2 - 1 := by
    intro ab hab
    obtain ⟨hne0, hlt⟩ := Finset.mem_erase.mp hab
    have hne_uv : s(ab.1, ab.2) ≠ s(p.1, (C.val p).1) := by
      rw [← hsym0]; intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne0 (Prod.ext h1 h2)
      · have hlt1 : ab.1 < ab.2 := (Finset.mem_filter.mp hlt).2
        have hlt2 : a₀ < b₀ := (Finset.mem_filter.mp hab₀).2
        rw [h1, h2] at hlt1; exact lt_asymm hlt1 hlt2
    by_cases hxy_eq : s(ab.1, ab.2) = s(q.1, (C.val q).1)
    · rcases Sym2.eq_iff.mp hxy_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hpm_xy, hxy1]
      · rw [h1, h2, pairMult_comm C', hpm_xy, pairMult_comm C, hxy1]
    · by_cases hux_eq : s(ab.1, ab.2) = s(p.1, q.1)
      · rcases Sym2.eq_iff.mp hux_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, hpm_ux, hux0]
        · rw [h1, h2, pairMult_comm C', hpm_ux, pairMult_comm C, hux0]
      · by_cases hvy_eq : s(ab.1, ab.2) = s((C.val p).1, (C.val q).1)
        · rcases Sym2.eq_iff.mp hvy_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2, hpm_vy, hvy0]
          · rw [h1, h2, pairMult_comm C', hpm_vy, pairMult_comm C, hvy0]
        · rw [pairMult_reconnect_eq_of_ne C hpq hne_uv hxy_eq hux_eq hvy_eq]
  change (∑ ab ∈ P_lt, (pairMult C' ab.1 ab.2 - 1)) + 1 = ∑ ab ∈ P_lt, (pairMult C ab.1 ab.2 - 1)
  rw [← Finset.add_sum_erase _ _ hab₀, ← Finset.add_sum_erase _ _ hab₀,
    Finset.sum_congr rfl hother]
  dsimp only
  omega

/-- **Excess-multiplicity switching layer bound**:
`|configLayer 0 (k + 1)| ≤ Δ ^ 2 * |configLayer 0 k|`. -/
private theorem card_configLayer_zero_succ_le {n Δ k : ℕ} (hΔ : 3 ≤ Δ)
    (hn : 8 * Δ + 4 * Δ ^ 2 + 8 * k + 16 ≤ Δ * n) :
    (configLayer n Δ 0 (k + 1)).card ≤ Δ ^ 2 * (configLayer n Δ 0 k).card := by
  let ValidQ (C : Config n Δ) (p : Fin n × Fin Δ) : Finset (Fin n × Fin Δ) :=
    Finset.univ.filter fun q ↦
      q.1 ≠ p.1 ∧ q.1 ≠ (C.val p).1 ∧ (C.val q).1 ≠ p.1 ∧ (C.val q).1 ≠ (C.val p).1 ∧
        pairMult C q.1 (C.val q).1 = 1 ∧ pairMult C p.1 q.1 = 0 ∧
        pairMult C (C.val p).1 (C.val q).1 = 0
  let MultP (C : Config n Δ) : Finset (Fin n × Fin Δ) :=
    Finset.univ.filter fun p : Fin n × Fin Δ ↦ 2 ≤ pairMult C p.1 (C.val p).1
  let ValidPairs (C : Config n Δ) : Finset ((Fin n × Fin Δ) × (Fin n × Fin Δ)) :=
    (MultP C).biUnion fun p ↦ (ValidQ C p).image fun q ↦ (p, q)
  have hnl_of : ∀ C ∈ configLayer n Δ 0 (k + 1), ∀ x : Fin n × Fin Δ, (C.val x).1 ≠ x.1 := by
    intro C hC x
    have hhl : halfLoopCount C = 0 := by
      have := two_mul_loopCount C
      rw [(Finset.mem_filter.mp hC).2.1] at this
      omega
    exact Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hhl) (Finset.mem_univ x)
  have hQ_ge : ∀ C ∈ configLayer n Δ 0 (k + 1), ∀ p : Fin n × Fin Δ,
      Δ * n / 2 ≤ (ValidQ C p).card := by
    intro C hC p
    have hnl := hnl_of C hC
    have hem : excessMult C = k + 1 := (Finset.mem_filter.mp hC).2.2
    let B1 := Finset.univ.filter fun q : Fin n × Fin Δ ↦ q.1 = p.1
    let B2 := Finset.univ.filter fun q : Fin n × Fin Δ ↦ q.1 = (C.val p).1
    let B3 := Finset.univ.filter fun q : Fin n × Fin Δ ↦ (C.val q).1 = p.1
    let B4 := Finset.univ.filter fun q : Fin n × Fin Δ ↦ (C.val q).1 = (C.val p).1
    let B5 := Finset.univ.filter fun q : Fin n × Fin Δ ↦ 0 < pairMult C p.1 q.1
    let B6 := Finset.univ.filter fun q : Fin n × Fin Δ ↦ 0 < pairMult C (C.val p).1 (C.val q).1
    let B7 := Finset.univ.filter fun q : Fin n × Fin Δ ↦
      (C.val q).1 ≠ q.1 ∧ 2 ≤ pairMult C q.1 (C.val q).1
    have hcompl : (ValidQ C p)ᶜ ⊆ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 ∪ B7 := by
      intro q hq
      have hnot : ¬ (q.1 ≠ p.1 ∧ q.1 ≠ (C.val p).1 ∧ (C.val q).1 ≠ p.1 ∧
          (C.val q).1 ≠ (C.val p).1 ∧ pairMult C q.1 (C.val q).1 = 1 ∧
          pairMult C p.1 q.1 = 0 ∧ pairMult C (C.val p).1 (C.val q).1 = 0) := by
        simpa [ValidQ] using hq
      simp only [B1, B2, B3, B4, B5, B6, B7, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      by_cases h1 : q.1 = p.1
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1)))))
      · by_cases h2 : q.1 = (C.val p).1
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2)))))
        · by_cases h3 : (C.val q).1 = p.1
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h3))))
          · by_cases h4 : (C.val q).1 = (C.val p).1
            · exact Or.inl (Or.inl (Or.inl (Or.inr h4)))
            · by_cases h5 : pairMult C p.1 q.1 = 0
              · by_cases h6 : pairMult C (C.val p).1 (C.val q).1 = 0
                · right
                  have hpos : 1 ≤ pairMult C q.1 (C.val q).1 :=
                    Finset.card_pos.mpr ⟨q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
                  have hne1 : pairMult C q.1 (C.val q).1 ≠ 1 := fun h7 ↦
                    hnot ⟨h1, h2, h3, h4, h7, h5, h6⟩
                  exact ⟨hnl q, by omega⟩
                · exact Or.inl (Or.inr (Nat.pos_of_ne_zero h6))
              · exact Or.inl (Or.inl (Or.inr (Nat.pos_of_ne_zero h5)))
    have hB1 : B1.card = Δ := card_vertex_halfEdges p.1
    have hB2 : B2.card = Δ := card_vertex_halfEdges (C.val p).1
    have hB3 : B3.card = Δ := card_partner_vertex_halfEdges C p.1
    have hB4 : B4.card = Δ := card_partner_vertex_halfEdges C (C.val p).1
    have hB5 : B5.card ≤ Δ ^ 2 := card_neighbors_halfEdges_le C p.1
    have hB6 : B6.card ≤ Δ ^ 2 := card_partner_neighbors_halfEdges_le C (C.val p).1
    have hB7 : B7.card ≤ 4 * (k + 1) := by
      have := card_multiEdge_halfEdges_le C; rwa [hem] at this
    have hu : (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 ∪ B7).card ≤
        B1.card + B2.card + B3.card + B4.card + B5.card + B6.card + B7.card := by
      have h6 := Finset.card_union_le (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6) B7
      have h5 := Finset.card_union_le (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5) B6
      have h4 := Finset.card_union_le (B1 ∪ B2 ∪ B3 ∪ B4) B5
      have h3 := Finset.card_union_le (B1 ∪ B2 ∪ B3) B4
      have h2 := Finset.card_union_le (B1 ∪ B2) B3
      have h1 := Finset.card_union_le B1 B2
      omega
    have hle := (Finset.card_le_card hcompl).trans hu
    have htot := Finset.card_add_card_compl (ValidQ C p)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at htot
    omega
  have hMultP_ge : ∀ C ∈ configLayer n Δ 0 (k + 1), 2 ≤ (MultP C).card := by
    intro C hC
    have hem : excessMult C = k + 1 := (Finset.mem_filter.mp hC).2.2
    have hpos : 0 < excessMult C := by omega
    obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    have h2 : 2 ≤ pairMult C u v := by omega
    have hsub : (Finset.univ.filter fun i : Fin Δ ↦ (C.val (u, i)).1 = v).image (fun i ↦ (u, i)) ⊆
        MultP C := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      have hv_eq : (C.val (u, i)).1 = v := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hv_eq]⟩
    calc 2 ≤ pairMult C u v := h2
      _ = ((Finset.univ.filter fun i : Fin Δ ↦ (C.val (u, i)).1 = v).image
            (fun i ↦ (u, i))).card := by
          rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]; rfl
      _ ≤ (MultP C).card := Finset.card_le_card hsub
  have hVP_ge : ∀ C ∈ configLayer n Δ 0 (k + 1), 2 * (Δ * n / 2) ≤ (ValidPairs C).card := by
    intro C hC
    have hdisj : Set.PairwiseDisjoint ↑(MultP C) (fun p ↦ (ValidQ C p).image fun q ↦ (p, q)) := by
      intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hx₂
      exact hne (Prod.mk.inj hEq).1.symm
    rw [Finset.card_biUnion hdisj]
    calc 2 * (Δ * n / 2)
        ≤ (MultP C).card * (Δ * n / 2) := Nat.mul_le_mul_right _ (hMultP_ge C hC)
      _ = ∑ _p ∈ MultP C, (Δ * n / 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ MultP C, ((ValidQ C p).image fun q ↦ (p, q)).card := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2]
          exact hQ_ge C hC p
  have hex_other : ∀ C ∈ configLayer n Δ 0 (k + 1), ∀ p ∈ MultP C, ∀ q ∈ ValidQ C p,
      ∃ i' : Fin Δ, ((reconn C p q).val (p.1, i')).1 = (C.val p).1 := by
    intro C hC p hp q hq
    have hnl := hnl_of C hC
    have hp_mult : 2 ≤ pairMult C p.1 (C.val p).1 := (Finset.mem_filter.mp hp).2
    have hlt : 1 < (Finset.univ.filter fun i : Fin Δ ↦ (C.val (p.1, i)).1 = (C.val p).1).card :=
      hp_mult
    obtain ⟨i₁, hi₁, i₂, hi₂, hne12⟩ := Finset.one_lt_card.mp hlt
    have hi' : ∃ i' : Fin Δ, i' ≠ p.2 ∧ (C.val (p.1, i')).1 = (C.val p).1 := by
      by_cases h1 : i₁ = p.2
      · exact ⟨i₂, fun h ↦ hne12 (h1.trans h.symm), (Finset.mem_filter.mp hi₂).2⟩
      · exact ⟨i₁, h1, (Finset.mem_filter.mp hi₁).2⟩
    obtain ⟨i', hi'ne, hi'v⟩ := hi'
    obtain ⟨hx_u, _, hy_u, _, _, _, _⟩ := (Finset.mem_filter.mp hq).2
    have hne_p : (p.1, i') ≠ p := fun h ↦ hi'ne (Prod.mk.inj h).2
    have hne_q : (p.1, i') ≠ q := fun h ↦ hx_u (congrArg Prod.fst h).symm
    have hne_p' : (p.1, i') ≠ C.val p := fun h ↦ hnl p (congrArg Prod.fst h).symm
    have hne_q' : (p.1, i') ≠ C.val q := fun h ↦ hy_u (congrArg Prod.fst h).symm
    refine ⟨i', ?_⟩
    rw [reconn_of_ne C hne_p hne_q hne_p' hne_q', hi'v]
  classical
  let LHS := (configLayer n Δ 0 (k + 1)).sigma ValidPairs
  let RHS := (configLayer n Δ 0 k) ×ˢ
    ((Finset.univ : Finset (Fin n × Fin Δ)) ×ˢ ((Finset.univ : Finset (Fin Δ)) ×ˢ
      (Finset.univ : Finset (Fin Δ))))
  have hex_lhs : ∀ x ∈ LHS,
      ∃ i' : Fin Δ, ((reconn x.1 x.2.1 x.2.2).val (x.2.1.1, i')).1 = (x.1.val x.2.1).1 := by
    intro x hx
    obtain ⟨hC, hvp⟩ := Finset.mem_sigma.mp hx
    obtain ⟨p, hp, hq_img⟩ := Finset.mem_biUnion.mp hvp
    obtain ⟨q, hq, hpq_eq⟩ := Finset.mem_image.mp hq_img
    obtain ⟨h1, h2⟩ := Prod.mk.inj hpq_eq
    rw [← h1, ← h2]
    exact hex_other x.1 hC p hp q hq
  let chooseOther (x : Σ _C : Config n Δ, (Fin n × Fin Δ) × (Fin n × Fin Δ)) : Fin Δ :=
    if h : x ∈ LHS then (hex_lhs x h).choose else ⟨0, by omega⟩
  have hchoose_spec : ∀ x ∈ LHS,
      ((reconn x.1 x.2.1 x.2.2).val (x.2.1.1, chooseOther x)).1 = (x.1.val x.2.1).1 := by
    intro x hx
    simp only [chooseOther, dite_eq_left hx]
    exact (hex_lhs x hx).choose_spec
  have hinj_map : LHS.card ≤ RHS.card := by
    refine Finset.card_le_card_of_injOn
      (fun x ↦ (reconn x.1 x.2.1 x.2.2, (x.2.1, (chooseOther x, (x.1.val x.2.1).2))))
      (fun x hx ↦ ?_) (fun x hx y hy hEq ↦ ?_)
    · obtain ⟨hC, hvp⟩ := Finset.mem_sigma.mp hx
      obtain ⟨p, hp, hq_img⟩ := Finset.mem_biUnion.mp hvp
      obtain ⟨q, hq, hpq_eq⟩ := Finset.mem_image.mp hq_img
      rcases x with ⟨C, ⟨p', q'⟩⟩
      dsimp only at hC hp hq hpq_eq ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq_eq
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := (Finset.mem_filter.mp hq).2
      have hpres := multi_switch_preserves C (hnl_of C hC) (Finset.mem_filter.mp hp).2
        h1 h2 h3 h4 h5 h6 h7
      have hem : excessMult C = k + 1 := (Finset.mem_filter.mp hC).2.2
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        Finset.mem_univ _⟩
      · dsimp only; exact hpres.1
      · dsimp only; omega
    · have hspec_x := hchoose_spec x hx
      have hspec_y := hchoose_spec y hy
      rcases x with ⟨C₁, ⟨p₁, q₁⟩⟩
      rcases y with ⟨C₂, ⟨p₂, q₂⟩⟩
      dsimp only at hEq hspec_x hspec_y
      have hC' : reconn C₁ p₁ q₁ = reconn C₂ p₂ q₂ := (Prod.mk.inj hEq).1
      have hp_eq : p₁ = p₂ := (Prod.mk.inj (Prod.mk.inj hEq).2).1
      have hi'_eq : chooseOther ⟨C₁, (p₁, q₁)⟩ = chooseOther ⟨C₂, (p₂, q₂)⟩ :=
        (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hEq).2).2).1
      have hj_eq : (C₁.val p₁).2 = (C₂.val p₂).2 :=
        (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hEq).2).2).2
      subst hp_eq
      have hv_eq : (C₁.val p₁).1 = (C₂.val p₁).1 := by
        rw [← hspec_x, hC', hi'_eq, hspec_y]
      have hCp_eq : C₁.val p₁ = C₂.val p₁ := Prod.ext hv_eq hj_eq
      have hC_eq : C₁ = C₂ := by
        calc C₁ = reconn (reconn C₁ p₁ q₁) p₁ (C₁.val p₁) := (reconn_inv C₁ p₁ q₁).symm
          _ = reconn (reconn C₂ p₁ q₂) p₁ (C₂.val p₁) := by rw [hC', hCp_eq]
          _ = C₂ := reconn_inv C₂ p₁ q₂
      subst hC_eq
      have hq1_ne : q₁ ≠ p₁ := by
        obtain ⟨p, _, hq_img⟩ := Finset.mem_biUnion.mp (Finset.mem_sigma.mp hx).2
        obtain ⟨q, hq, hpq_eq⟩ := Finset.mem_image.mp hq_img
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq_eq
        exact fun h ↦ (Finset.mem_filter.mp hq).2.1 (congrArg Prod.fst h)
      have hq2_ne : q₂ ≠ p₁ := by
        obtain ⟨p, _, hq_img⟩ := Finset.mem_biUnion.mp (Finset.mem_sigma.mp hy).2
        obtain ⟨q, hq, hpq_eq⟩ := Finset.mem_image.mp hq_img
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq_eq
        exact fun h ↦ (Finset.mem_filter.mp hq).2.1 (congrArg Prod.fst h)
      have hq_eq : q₁ = q₂ := by
        rw [← reconn_self C₁ hq1_ne, hC', reconn_self C₁ hq2_ne]
      subst hq_eq
      rfl
  have hLHS_ge : (configLayer n Δ 0 (k + 1)).card * (2 * (Δ * n / 2)) ≤ LHS.card := by
    rw [Finset.card_sigma]
    calc (configLayer n Δ 0 (k + 1)).card * (2 * (Δ * n / 2))
        = ∑ _C ∈ configLayer n Δ 0 (k + 1), (2 * (Δ * n / 2)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ C ∈ configLayer n Δ 0 (k + 1), (ValidPairs C).card :=
          Finset.sum_le_sum hVP_ge
  have hRHS_eq : RHS.card = (configLayer n Δ 0 k).card * (Δ * n * Δ ^ 2) := by
    simp only [RHS, Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  have hstep : (configLayer n Δ 0 (k + 1)).card * (2 * (Δ * n / 2)) ≤
      (configLayer n Δ 0 k).card * (Δ * n * Δ ^ 2) :=
    hLHS_ge.trans (hinj_map.trans_eq hRHS_eq)
  by_cases hempty : (configLayer n Δ 0 (k + 1)).card = 0
  · rw [hempty]; exact Nat.zero_le _
  · obtain ⟨C₀, _⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
    have hev := TauCeti.even_card_of_nonempty_perfectMatching (Fin n × Fin Δ) ⟨C₀⟩
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at hev
    obtain ⟨m, hm⟩ := hev
    have h2eq : 2 * (Δ * n / 2) = Δ * n := by omega
    rw [h2eq] at hstep
    have hmul : Δ * n * (configLayer n Δ 0 (k + 1)).card ≤
        Δ * n * (Δ ^ 2 * (configLayer n Δ 0 k).card) := by
      calc Δ * n * (configLayer n Δ 0 (k + 1)).card
          = (configLayer n Δ 0 (k + 1)).card * (Δ * n) := mul_comm _ _
        _ ≤ (configLayer n Δ 0 k).card * (Δ * n * Δ ^ 2) := hstep
        _ = Δ * n * (Δ ^ 2 * (configLayer n Δ 0 k).card) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

end Switching

/-! ### Constant lower bounds on simplicity and simple-connectivity -/

section ConstantProbability

/-- **Simplicity probability lower bound** (`Bollobás 1980` / `Wormald 1999`, `main.tex:343`):
for every `Δ ≥ 3`, there exist `c > 0` and `N₀` such that a uniformly random `Δ`-regular
configuration on `Fin n` (`n ≥ N₀`, `Even (Δ * n)`) is simple with probability at least `c`. -/
theorem prob_config_isSimple_ge {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} [Nonempty (Config n Δ)],
      N₀ ≤ n → Even (Δ * n) →
      c ≤ ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
        {C | C.IsSimple}).toReal := by
  classical
  let K : ℕ := 10 * Δ ^ 2
  let M : ℕ := 2 * (K + 1) ^ 2 * Δ ^ (3 * K)
  have hM_pos : 0 < M := by positivity
  refine ⟨1 / (M : ℝ), by positivity, 130 * Δ ^ 2, fun {n} _ hn heven ↦ ?_⟩
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hΔn_ge : 130 * Δ ^ 3 ≤ Δ * n := by
    calc 130 * Δ ^ 3 = Δ * (130 * Δ ^ 2) := by ring
      _ ≤ Δ * n := Nat.mul_le_mul_left Δ hn
  have hΔn6 : 6 ≤ Δ * n := by nlinarith
  have hgood := card_good_configs_ge hΔ hΔn6 heven
  have hlayer_j : ∀ j k : ℕ, j ≤ K → k ≤ K →
      (configLayer n Δ j k).card ≤ Δ ^ j * (configLayer n Δ 0 k).card := by
    intro j k hj hk
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep := card_configLayer_succ_left_le (n := n) (Δ := Δ) (j := j) (k := k) hΔ (by
        have h1 : 4 * Δ + 4 * Δ ^ 2 + 12 * (j + k) + 16 ≤ 130 * Δ ^ 3 := by
          have : j + k ≤ 20 * Δ ^ 2 := by omega
          nlinarith
        omega)
      calc (configLayer n Δ (j + 1) k).card
          ≤ Δ * (configLayer n Δ j k).card := hstep
        _ ≤ Δ * (Δ ^ j * (configLayer n Δ 0 k).card) := Nat.mul_le_mul_left Δ (ih (by omega))
        _ = Δ ^ (j + 1) * (configLayer n Δ 0 k).card := by ring
  have hlayer_k : ∀ k : ℕ, k ≤ K →
      (configLayer n Δ 0 k).card ≤ (Δ ^ 2) ^ k * (configLayer n Δ 0 0).card := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := card_configLayer_zero_succ_le (n := n) (Δ := Δ) (k := k) hΔ (by
        have h1 : 8 * Δ + 4 * Δ ^ 2 + 8 * k + 16 ≤ 130 * Δ ^ 3 := by
          have : k ≤ 10 * Δ ^ 2 := by omega
          nlinarith
        omega)
      calc (configLayer n Δ 0 (k + 1)).card
          ≤ Δ ^ 2 * (configLayer n Δ 0 k).card := hstep
        _ ≤ Δ ^ 2 * ((Δ ^ 2) ^ k * (configLayer n Δ 0 0).card) :=
            Nat.mul_le_mul_left _ (ih (by omega))
        _ = (Δ ^ 2) ^ (k + 1) * (configLayer n Δ 0 0).card := by ring
  have hlayer_all : ∀ j k : ℕ, j ≤ K → k ≤ K →
      (configLayer n Δ j k).card ≤ Δ ^ (3 * K) * (configLayer n Δ 0 0).card := by
    intro j k hj hk
    calc (configLayer n Δ j k).card
        ≤ Δ ^ j * (configLayer n Δ 0 k).card := hlayer_j j k hj hk
      _ ≤ Δ ^ j * ((Δ ^ 2) ^ k * (configLayer n Δ 0 0).card) :=
          Nat.mul_le_mul_left _ (hlayer_k k hk)
      _ = Δ ^ (j + 2 * k) * (configLayer n Δ 0 0).card := by
          rw [← mul_assoc, ← pow_mul, ← pow_add]
      _ ≤ Δ ^ (3 * K) * (configLayer n Δ 0 0).card :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hgood_sub :
      (Finset.univ.filter fun C : Config n Δ ↦ loopCount C + excessMult C ≤ K) ⊆
        (Finset.Iic K ×ˢ Finset.Iic K).biUnion fun jk ↦ configLayer n Δ jk.1 jk.2 := by
    intro C hC
    have hle := (Finset.mem_filter.mp hC).2
    exact Finset.mem_biUnion.mpr ⟨(loopCount C, excessMult C),
      Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr (by omega), Finset.mem_Iic.mpr (by omega)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩⟩
  have hgood_le :
      (Finset.univ.filter fun C : Config n Δ ↦ loopCount C + excessMult C ≤ K).card ≤
        (K + 1) ^ 2 * Δ ^ (3 * K) * (configLayer n Δ 0 0).card := by
    calc _ ≤ ((Finset.Iic K ×ˢ Finset.Iic K).biUnion fun jk ↦ configLayer n Δ jk.1 jk.2).card :=
          Finset.card_le_card hgood_sub
      _ ≤ ∑ jk ∈ Finset.Iic K ×ˢ Finset.Iic K, (configLayer n Δ jk.1 jk.2).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _jk ∈ Finset.Iic K ×ˢ Finset.Iic K, Δ ^ (3 * K) * (configLayer n Δ 0 0).card := by
          refine Finset.sum_le_sum fun jk hjk ↦ ?_
          obtain ⟨hj, hk⟩ := Finset.mem_product.mp hjk
          exact hlayer_all jk.1 jk.2 (Finset.mem_Iic.mp hj) (Finset.mem_Iic.mp hk)
      _ = (Finset.Iic K ×ˢ Finset.Iic K).card * (Δ ^ (3 * K) * (configLayer n Δ 0 0).card) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = (K + 1) ^ 2 * Δ ^ (3 * K) * (configLayer n Δ 0 0).card := by
          rw [Finset.card_product, Nat.card_Iic, ← sq, mul_assoc]
  have hsimp_eq : (Finset.univ.filter fun C : Config n Δ ↦ C ∈ {C | C.IsSimple}) =
      configLayer n Δ 0 0 := by
    ext C
    simp [configLayer, isSimple_iff_loopCount_and_excessMult]
  have htot_le : Fintype.card (Config n Δ) ≤ M * (configLayer n Δ 0 0).card := by
    calc Fintype.card (Config n Δ)
        ≤ 2 * (Finset.univ.filter fun C : Config n Δ ↦ loopCount C + excessMult C ≤ K).card :=
          hgood
      _ ≤ 2 * ((K + 1) ^ 2 * Δ ^ (3 * K) * (configLayer n Δ 0 0).card) :=
          Nat.mul_le_mul_left 2 hgood_le
      _ = M * (configLayer n Δ 0 0).card := by simp only [M]; ring
  rw [hsimp_eq, div_le_div_iff₀ (Nat.cast_pos.mpr hM_pos) (Nat.cast_pos.mpr Fintype.card_pos),
    one_mul, mul_comm]
  exact_mod_cast htot_le

/-- **Constant probability of simple and connected configurations (`main.tex:343, 650`)**:
for every `Δ ≥ 3`, there exist `c > 0` and `N₀` such that for all `n ≥ N₀` with `Even (Δ * n)`,
a uniformly random `Δ`-regular configuration on `Fin n` is both simple and connected with
probability at least `c`. -/
theorem prob_config_simple_and_connected_ge {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} [Nonempty (Config n Δ)],
      N₀ ≤ n → Even (Δ * n) →
      c ≤ ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
        {C | C.IsSimple ∧ C.toSimpleGraph.Connected}).toReal := by
  classical
  obtain ⟨c₁, hc₁, N₁, hsimp⟩ := prob_config_isSimple_ge hΔ
  let N₀ : ℕ := max (max N₁ 4) (Nat.ceil (20 / c₁) + 1)
  refine ⟨c₁ / 2, by linarith, N₀, fun {n} _ hn heven ↦ ?_⟩
  have hN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left N₁ 4) (le_max_left _ _)) hn
  have h4 : 4 ≤ n := le_trans (le_trans (le_max_right N₁ 4) (le_max_left _ _)) hn
  have hceil : 20 / c₁ ≤ (n : ℝ) := by
    have h1 : Nat.ceil (20 / c₁) ≤ n := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have h1 := hsimp hN₁ heven
  have h2 := prob_config_disconnected_le hΔ h4 heven
  have hsub :
      ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
        {C | C.IsSimple}).toReal ≤
      ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
        {C | C.IsSimple ∧ C.toSimpleGraph.Connected}).toReal +
      ((Cslib.Probability.PMF.uniformOfFintype (Config n Δ)).toOuterMeasure
        {C | ¬ C.toSimpleGraph.Connected}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hnat : (Finset.univ.filter fun C : Config n Δ ↦ C ∈ {C | C.IsSimple}).card ≤
        (Finset.univ.filter fun C : Config n Δ ↦
          C ∈ {C | C.IsSimple ∧ C.toSimpleGraph.Connected}).card +
        (Finset.univ.filter fun C : Config n Δ ↦
          C ∈ {C | ¬ C.toSimpleGraph.Connected}).card := by
      calc _ ≤ ((Finset.univ.filter fun C : Config n Δ ↦
              C ∈ {C | C.IsSimple ∧ C.toSimpleGraph.Connected}) ∪
            (Finset.univ.filter fun C : Config n Δ ↦
              C ∈ {C | ¬ C.toSimpleGraph.Connected})).card := by
            refine Finset.card_le_card fun C hC ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
              Finset.mem_union] at hC ⊢
            by_cases hc : C.toSimpleGraph.Connected
            · exact Or.inl ⟨hC, hc⟩
            · exact Or.inr hc
        _ ≤ _ := Finset.card_union_le _ _
    exact_mod_cast hnat
  have h10n : 10 / (n : ℝ) ≤ c₁ / 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
    have h20 : 20 ≤ (n : ℝ) * c₁ := (div_le_iff₀ hc₁).mp hceil
    linarith
  linarith

/-- For every `Δ ≥ 3`, connected `Δ`-regular simple graphs on `Fin n` exist for all sufficiently
large `n` with `Even (Δ * n)`. -/
theorem nonempty_connectedRegular_of_ge {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n → Even (Δ * n) → Nonempty (ConnectedRegularGraph n Δ) := by
  classical
  obtain ⟨c, hc, N₀, hprob⟩ := prob_config_simple_and_connected_ge hΔ
  refine ⟨N₀, fun {n} hn heven ↦ ?_⟩
  have : Nonempty (Config n Δ) :=
    Fintype.card_pos_iff.mp (by rw [card_config heven]; exact Nat.doubleFactorial_pos _)
  have h := hprob hn heven
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal] at h
  have hcard_pos : 0 < (Finset.univ.filter fun C : Config n Δ ↦
      C ∈ {C | C.IsSimple ∧ C.toSimpleGraph.Connected}).card := by
    exact_mod_cast (div_pos_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos)).mp
      (lt_of_lt_of_le hc h)
  have heq : ((Finset.univ.filter fun C : Config n Δ ↦
      C ∈ {C | C.IsSimple ∧ C.toSimpleGraph.Connected} : Finset (Config n Δ)) :
      Set (Config n Δ)).ncard =
      ({C : Config n Δ | C.IsSimple ∧ C.toSimpleGraph.Connected} : Set (Config n Δ)).ncard := by
    congr 1; ext C; simp
  rw [← Set.ncard_coe_finset, heq] at hcard_pos
  exact nonempty_connectedRegular_of_pos hcard_pos

end ConstantProbability

end Papers.arxiv_2112_04549
