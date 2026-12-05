module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Lu, Qi Wu, "The rank of a signed graph
   in terms of girth", arXiv:2109.02830 (v1), https://arxiv.org/abs/2109.02830. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2109_02830.Defs
public import Papers.arxiv_2109_02830.EvenGirthStructure
public import Papers.arxiv_2109_02830.GraphFamilies
public import Papers.arxiv_2109_02830.LowerBound
public import Papers.arxiv_2109_02830.PathCyclePendant
public import Papers.arxiv_2109_02830.SpecialGraphs

/-!
# Even-Girth Singleton Distance-Layer Case (`|U₂| = 1`) and Full Structure Dichotomy

Formalizes Subcase 1.2 (`|U₂| = 1`) and assembles the full even-girth structural classification
(`even_girth_structure_case`) used by Lemmas 3.8 and 3.9 of Yong Lu and Qi Wu, *"The rank of a
signed graph in terms of girth"* (`arXiv:2109.02830v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_02830.u2_singleton_structure`: classification when `U₂ = {x}` into
  `IsCycleJoinedToStar`, `thetaGraph 5 3 5` (`g = 6`), `thetaGraph 5 5 5` (`g = 8`), or
  `tricyclicT1` (`g = 6`), including the rank lower bound `r(θ(4, 4, 5), σ) ≥ 8` eliminating the
  antipodal `d = 3` case on `C₆`.
* `Papers.arxiv_2109_02830.even_girth_structure_case`: full structural dichotomy for connected
  non-cycle signed graphs of even girth `g ≥ 6` and `signedRank G σ = g`.

## Source correspondence

* Section 3, Lemmas 3.8–3.9 (`The_rank_of_a_signed_graph_in_terms_of_girth.tex`, lines
  341–397), `arXiv:2109.02830v1`.
-/

public section

namespace Papers.arxiv_2109_02830

open SimpleGraph

/-! ### 1. Cyclic Gap Counting and `θ(4, 4, 5)` Rank Lower Bound -/

section SingletonHelpers

private lemma fin_card_mul_gap_le {g : ℕ} (hg : 3 ≤ g) (A : Finset (Fin g)) (d : ℕ)
    (hd : d ≤ g) (hgap : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → d ≤ (b - a).1) :
    A.card * d ≤ g := by
  have : NeZero g := ⟨by omega⟩
  let f : A × Fin d → Fin g := fun p ↦ ⟨(p.1.1.1 + p.2.1) % g, Nat.mod_lt _ (by omega)⟩
  have hfinj : Function.Injective f := by
    rintro ⟨⟨a₁, ha₁⟩, k₁⟩ ⟨⟨a₂, ha₂⟩, k₂⟩ heq
    have hval : (a₁.1 + k₁.1) % g = (a₂.1 + k₂.1) % g := congrArg Fin.val heq
    have hk₁ : k₁.1 < g := Nat.lt_of_lt_of_le k₁.2 hd
    have hk₂ : k₂.1 < g := Nat.lt_of_lt_of_le k₂.2 hd
    by_cases ha : a₁ = a₂
    · subst ha
      have hme : Nat.ModEq g k₁.1 k₂.1 := Nat.ModEq.add_left_cancel' a₁.1 hval
      rw [Nat.ModEq, Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] at hme
      exact Prod.ext rfl (Fin.ext hme)
    · exfalso
      have hfin_eq : a₁ + ⟨k₁.1, hk₁⟩ = a₂ + ⟨k₂.1, hk₂⟩ := Fin.ext <| by
        simpa [Fin.val_add] using hval
      by_cases hle : k₁.1 ≤ k₂.1
      · have hsub : a₁ - a₂ = ⟨k₂.1 - k₁.1, by omega⟩ := by
          rw [sub_eq_iff_eq_add]
          apply add_right_cancel (b := (⟨k₁.1, hk₁⟩ : Fin g))
          have hadd : (⟨k₂.1 - k₁.1, by omega⟩ : Fin g) + ⟨k₁.1, hk₁⟩ = ⟨k₂.1, hk₂⟩ := by
            ext; simp [Fin.val_add, show k₂.1 - k₁.1 + k₁.1 = k₂.1 by omega, Nat.mod_eq_of_lt hk₂]
          rw [hfin_eq, ← hadd]; abel
        have hv : (a₁ - a₂).1 = k₂.1 - k₁.1 := congrArg Fin.val hsub
        have := hgap a₂ ha₂ a₁ ha₁ (Ne.symm ha)
        omega
      · have hsub : a₂ - a₁ = ⟨k₁.1 - k₂.1, by omega⟩ := by
          rw [sub_eq_iff_eq_add]
          apply add_right_cancel (b := (⟨k₂.1, hk₂⟩ : Fin g))
          have hadd : (⟨k₁.1 - k₂.1, by omega⟩ : Fin g) + ⟨k₂.1, hk₂⟩ = ⟨k₁.1, hk₁⟩ := by
            ext; simp [Fin.val_add, show k₁.1 - k₂.1 + k₂.1 = k₁.1 by omega, Nat.mod_eq_of_lt hk₁]
          rw [← hfin_eq, ← hadd]; abel
        have hv : (a₂ - a₁).1 = k₁.1 - k₂.1 := congrArg Fin.val hsub
        have := hgap a₁ ha₁ a₂ ha₂ ha
        omega
  have hc := Fintype.card_le_of_injective f hfinj
  simpa [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] using hc

private def theta445Graph : SimpleGraph (Fin 9) where
  Adj u v :=
    (u.1, v.1) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
                  (0, 6), (6, 7), (7, 8), (8, 3)] ∨
    (v.1, u.1) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
                  (0, 6), (6, 7), (7, 8), (8, 3)]
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

private instance instDecidableRelTheta445Adj : DecidableRel theta445Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.1, v.1) ∈ _ ∨ (v.1, u.1) ∈ _))

private lemma theta445_row_eq_zero {σ : Sym2 (Fin 9) → ℤˣ} {x : Fin 9 → ℝ}
    (hx : x ∈ LinearMap.ker (signedAdjLin theta445Graph σ)) (u : Fin 9) (S : Finset (Fin 9))
    (hN : ∀ v : Fin 9, theta445Graph.Adj u v → v ∈ S) :
    ∑ v ∈ S, signedAdjMatrix theta445Graph σ u v * x v = 0 := by
  have heq := congrFun hx u
  rw [Pi.zero_apply, signedAdjLin_apply] at heq
  rw [← heq]
  exact Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ by
    rw [signedAdjMatrix_apply_of_not_adj (fun h ↦ hv (hN v h)), zero_mul]

private lemma unit_cast_ne0' (z : ℤˣ) : ((z : ℤ) : ℝ) ≠ 0 :=
  Int.cast_ne_zero.mpr (Units.ne_zero z)

private lemma theta445_signedRank_ge_eight (σ : Sym2 (Fin 9) → ℤˣ) :
    8 ≤ signedRank theta445Graph σ := by
  let φ : LinearMap.ker (signedAdjLin theta445Graph σ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x.1 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hker : LinearMap.ker φ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨x, hx⟩ h1
    have hx1 : x 1 = 0 := h1
    have r2 := theta445_row_eq_zero hx 2 {1, 3} (fun v ↦ by fin_cases v <;> decide)
    rw [Finset.sum_pair (by decide), signedAdjMatrix_apply_of_adj (by decide),
      signedAdjMatrix_apply_of_adj (by decide), hx1, mul_zero, zero_add] at r2
    have hx3 : x 3 = 0 := (mul_eq_zero.mp r2).resolve_left (unit_cast_ne0' _)
    have r4 := theta445_row_eq_zero hx 4 {3, 5} (fun v ↦ by fin_cases v <;> decide)
    rw [Finset.sum_pair (by decide), signedAdjMatrix_apply_of_adj (by decide),
      signedAdjMatrix_apply_of_adj (by decide), hx3, mul_zero, zero_add] at r4
    have hx5 : x 5 = 0 := (mul_eq_zero.mp r4).resolve_left (unit_cast_ne0' _)
    have r0 := theta445_row_eq_zero hx 0 {1, 5, 6} (fun v ↦ by fin_cases v <;> decide)
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      signedAdjMatrix_apply_of_adj (by decide), signedAdjMatrix_apply_of_adj (by decide),
      signedAdjMatrix_apply_of_adj (by decide), hx1, hx5, mul_zero, mul_zero,
      zero_add, zero_add] at r0
    have hx6 : x 6 = 0 := (mul_eq_zero.mp r0).resolve_left (unit_cast_ne0' _)
    have r7 := theta445_row_eq_zero hx 7 {6, 8} (fun v ↦ by fin_cases v <;> decide)
    rw [Finset.sum_pair (by decide), signedAdjMatrix_apply_of_adj (by decide),
      signedAdjMatrix_apply_of_adj (by decide), hx6, mul_zero, zero_add] at r7
    have hx8 : x 8 = 0 := (mul_eq_zero.mp r7).resolve_left (unit_cast_ne0' _)
    have r8 := theta445_row_eq_zero hx 8 {3, 7} (fun v ↦ by fin_cases v <;> decide)
    rw [Finset.sum_pair (by decide), signedAdjMatrix_apply_of_adj (by decide),
      signedAdjMatrix_apply_of_adj (by decide), hx3, mul_zero, zero_add] at r8
    have hx7 : x 7 = 0 := (mul_eq_zero.mp r8).resolve_left (unit_cast_ne0' _)
    have r6 := theta445_row_eq_zero hx 6 {0, 7} (fun v ↦ by fin_cases v <;> decide)
    rw [Finset.sum_pair (by decide), signedAdjMatrix_apply_of_adj (by decide),
      signedAdjMatrix_apply_of_adj (by decide), hx7, mul_zero, add_zero] at r6
    have hx0 : x 0 = 0 := (mul_eq_zero.mp r6).resolve_left (unit_cast_ne0' _)
    have r1 := theta445_row_eq_zero hx 1 {0, 2} (fun v ↦ by fin_cases v <;> decide)
    rw [Finset.sum_pair (by decide), signedAdjMatrix_apply_of_adj (by decide),
      signedAdjMatrix_apply_of_adj (by decide), hx0, mul_zero, zero_add] at r1
    have hx2 : x 2 = 0 := (mul_eq_zero.mp r1).resolve_left (unit_cast_ne0' _)
    have r3 := theta445_row_eq_zero hx 3 {2, 4, 8} (fun v ↦ by fin_cases v <;> decide)
    rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      signedAdjMatrix_apply_of_adj (by decide), signedAdjMatrix_apply_of_adj (by decide),
      signedAdjMatrix_apply_of_adj (by decide), hx2, hx8, mul_zero, mul_zero,
      zero_add, add_zero] at r3
    have hx4 : x 4 = 0 := (mul_eq_zero.mp r3).resolve_left (unit_cast_ne0' _)
    ext u; fin_cases u <;> simp [hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8]
  have hfr := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker, finrank_bot, add_zero] at hfr
  have hle1 : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
    simpa [Module.finrank_self] using (LinearMap.range φ).finrank_le
  have hnull : signedNullity theta445Graph σ ≤ 1 := by
    rw [signedNullity_def, ← hfr]; exact hle1
  have hrn := signedRank_add_signedNullity theta445Graph σ
  rw [Fintype.card_fin] at hrn
  omega

end SingletonHelpers

/-! ### 2. Explicit Isomorphism Builders for `θ(4, 4, 5)`, `θ(5, 3, 5)`, `θ(5, 5, 5)`, and `T₁` -/

section ModelBuilders

private lemma signedRank_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] {G₁ : SimpleGraph V}
    {σ₁ : Sym2 V → ℤˣ} {G₂ : SimpleGraph W} {σ₂ : Sym2 W → ℤˣ} (e : G₁ ≃g G₂)
    (hσ : ∀ ⦃u v : V⦄, G₁.Adj u v → σ₂ s(e u, e v) = σ₁ s(u, v)) :
    signedRank G₁ σ₁ = signedRank G₂ σ₂ :=
  IsSwitchingEquiv.signedRank_eq <| by
    rw [isSwitchingEquiv_def]
    exact ⟨e, fun _ ↦ 1, fun _ _ huv ↦ by simp [hσ huv]⟩

private def cycleGraphIsoOfEq {a b : ℕ} (h : a = b) : cycleGraph a ≃g cycleGraph b := by
  subst h; exact Iso.refl

private lemma cycle_edge_iff_cycleGraph {g : ℕ} {V : Type*} {G : SimpleGraph V} {S : Set V}
    (eC : G.induce S ≃g cycleGraph g) (i j : Fin g) :
    G.Adj (eC.symm i).1 (eC.symm j).1 ↔ (cycleGraph g).Adj i j :=
  eC.symm.map_rel_iff

private lemma theta445_cyc_iff (i j : Fin 6) :
    theta445Graph.Adj (Fin.castLE (by decide) i) (Fin.castLE (by decide) j) ↔
      (cycleGraph 6).Adj i j := by
  fin_cases i <;> fin_cases j <;> decide

private lemma theta445_adj_6 (i : Fin 6) :
    theta445Graph.Adj (Fin.castLE (by decide) i) 6 ↔ i = 0 := by
  fin_cases i <;> decide

private lemma theta445_adj_7 (i : Fin 6) :
    ¬ theta445Graph.Adj (Fin.castLE (by decide) i) 7 := by
  fin_cases i <;> decide

private lemma theta445_adj_8 (i : Fin 6) :
    theta445Graph.Adj (Fin.castLE (by decide) i) 8 ↔ i = 3 := by
  fin_cases i <;> decide

private lemma tricyclicT1_cyc_iff (i j : Fin 6) :
    tricyclicT1.Adj (Fin.castLE (by decide) i) (Fin.castLE (by decide) j) ↔
      (cycleGraph 6).Adj i j := by
  fin_cases i <;> fin_cases j <;> decide

private lemma tricyclicT1_adj_6 (i : Fin 6) :
    tricyclicT1.Adj (Fin.castLE (by decide) i) 6 ↔ i = 0 := by
  fin_cases i <;> decide

private lemma tricyclicT1_adj_7 (i : Fin 6) :
    tricyclicT1.Adj (Fin.castLE (by decide) i) 7 ↔ i = 2 := by
  fin_cases i <;> decide

private lemma tricyclicT1_adj_8 (i : Fin 6) :
    tricyclicT1.Adj (Fin.castLE (by decide) i) 8 ↔ i = 4 := by
  fin_cases i <;> decide

private lemma tricyclicT1_adj_9 (i : Fin 6) :
    ¬ tricyclicT1.Adj (Fin.castLE (by decide) i) 9 := by
  fin_cases i <;> decide

private lemma build_theta445_contra {V : Type*} [Fintype V] (G : SimpleGraph V)
    (σ : Sym2 V → ℤˣ) (hrk : signedRank G σ = 6) {S : Set V}
    (eC : G.induce S ≃g cycleGraph 6) {y x y₁ : V}
    (hyS : y ∉ S) (hxS : x ∉ S) (hy₁S : y₁ ∉ S)
    (hyx : y ≠ x) (hy₁x : y₁ ≠ x) (hyy₁ : y ≠ y₁)
    (hxy : G.Adj x y) (hxy₁ : G.Adj x y₁) (hyy₁_na : ¬ G.Adj y y₁)
    (hy_uniq : ∀ z ∈ S, G.Adj y z ↔ z = (eC.symm 0).1)
    (hy₁_uniq : ∀ z ∈ S, G.Adj y₁ z ↔ z = (eC.symm 3).1)
    (hx_noS : ∀ z ∈ S, ¬ G.Adj x z) : False := by
  let T : Set V := S ∪ {y, x, y₁}
  let _ : Fintype T := by classical exact Fintype.ofFinite T
  let f : Fin 9 → T := fun u ↦
    if hu : u.1 < 6 then ⟨(eC.symm ⟨u.1, hu⟩).1, Or.inl (eC.symm _).2⟩
    else if u.1 = 6 then ⟨y, Or.inr (Or.inl rfl)⟩
    else if u.1 = 7 then ⟨x, Or.inr (Or.inr (Or.inl rfl))⟩
    else ⟨y₁, Or.inr (Or.inr (Or.inr rfl))⟩
  let g : T → Fin 9 := by
    classical
    exact fun z ↦
      if hz : z.1 ∈ S then ⟨(eC ⟨z.1, hz⟩).1, by omega⟩
      else if z.1 = y then 6
      else if z.1 = x then 7
      else 8
  have hfl : Function.LeftInverse g f := fun u ↦ by
    by_cases hu : u.1 < 6
    · have hm : (eC.symm ⟨u.1, hu⟩).1 ∈ S := (eC.symm _).2
      simp only [f, g, hu, ↓reduceDIte, hm, Subtype.coe_eta, eC.apply_symm_apply]
    · rcases (by omega : u.1 = 6 ∨ u.1 = 7 ∨ u.1 = 8) with h | h | h
      · have hu6 : u = 6 := Fin.ext h; subst hu6; simp [f, g, hyS]
      · have hu7 : u = 7 := Fin.ext h; subst hu7; simp [f, g, hxS, hyx.symm]
      · have hu8 : u = 8 := Fin.ext h; subst hu8; simp [f, g, hy₁S, hyy₁.symm, hy₁x]
  have hfr : Function.RightInverse g f := fun z ↦ by
    rcases z with ⟨z₀, hzS | rfl | rfl | rfl⟩
    · have h0 := (eC ⟨z₀, hzS⟩).2
      simp only [f, g, hzS, ↓reduceDIte, h0, Fin.eta, RelIso.symm_apply_apply]
    · simp [f, g, hyS]
    · simp [f, g, hxS, hyx.symm]
    · simp [f, g, hy₁S, hyy₁.symm, hy₁x]
  have hf_adj : ∀ u v : Fin 9, theta445Graph.Adj u v ↔ (G.induce T).Adj (f u) (f v) := by
    intro u v
    by_cases hu : u.1 < 6 <;> by_cases hv : v.1 < 6
    · have hu' : Fin.castLE (by decide : 6 ≤ 9) ⟨u.1, hu⟩ = u := Fin.ext rfl
      have hv' : Fin.castLE (by decide : 6 ≤ 9) ⟨v.1, hv⟩ = v := Fin.ext rfl
      have hc := theta445_cyc_iff ⟨u.1, hu⟩ ⟨v.1, hv⟩
      rw [hu', hv'] at hc
      simpa [f, hu, hv, cycle_edge_iff_cycleGraph eC] using hc
    · have hu' : Fin.castLE (by decide : 6 ≤ 9) ⟨u.1, hu⟩ = u := Fin.ext rfl
      rcases (by omega : v.1 = 6 ∨ v.1 = 7 ∨ v.1 = 8) with h | h | h
      · have hv6 : v = 6 := Fin.ext h; subst hv6
        simp only [f, hu, ↓reduceDIte]
        change theta445Graph.Adj u 6 ↔ G.Adj (eC.symm ⟨u.1, hu⟩).1 y
        rw [SimpleGraph.adj_comm (G := G), hy_uniq _ (eC.symm ⟨u.1, hu⟩).2]
        have h1 : theta445Graph.Adj u 6 ↔ (⟨u.1, hu⟩ : Fin 6) = 0 := by
          have := theta445_adj_6 ⟨u.1, hu⟩
          rwa [hu'] at this
        rw [h1]
        exact ⟨fun he ↦ by rw [he], fun he ↦ eC.symm.injective (Subtype.ext he)⟩
      · have hv7 : v = 7 := Fin.ext h; subst hv7
        simp only [f, hu, ↓reduceDIte]
        have h1 : ¬ theta445Graph.Adj u 7 := by
          have := theta445_adj_7 ⟨u.1, hu⟩
          rwa [hu'] at this
        exact iff_of_false h1 fun (had : G.Adj (eC.symm ⟨u.1, hu⟩).1 x) ↦
          hx_noS _ (eC.symm ⟨u.1, hu⟩).2 had.symm
      · have hv8 : v = 8 := Fin.ext h; subst hv8
        simp only [f, hu, ↓reduceDIte]
        change theta445Graph.Adj u 8 ↔ G.Adj (eC.symm ⟨u.1, hu⟩).1 y₁
        rw [SimpleGraph.adj_comm (G := G), hy₁_uniq _ (eC.symm ⟨u.1, hu⟩).2]
        have h1 : theta445Graph.Adj u 8 ↔ (⟨u.1, hu⟩ : Fin 6) = 3 := by
          have := theta445_adj_8 ⟨u.1, hu⟩
          rwa [hu'] at this
        rw [h1]
        exact ⟨fun he ↦ by rw [he], fun he ↦ eC.symm.injective (Subtype.ext he)⟩
    · have hv' : Fin.castLE (by decide : 6 ≤ 9) ⟨v.1, hv⟩ = v := Fin.ext rfl
      rcases (by omega : u.1 = 6 ∨ u.1 = 7 ∨ u.1 = 8) with h | h | h
      · have hu6 : u = 6 := Fin.ext h; subst hu6
        simp only [f, hv, ↓reduceDIte]
        change theta445Graph.Adj 6 v ↔ G.Adj y (eC.symm ⟨v.1, hv⟩).1
        rw [hy_uniq _ (eC.symm ⟨v.1, hv⟩).2]
        have h1 : theta445Graph.Adj 6 v ↔ (⟨v.1, hv⟩ : Fin 6) = 0 := by
          rw [SimpleGraph.adj_comm]
          have := theta445_adj_6 ⟨v.1, hv⟩
          rwa [hv'] at this
        rw [h1]
        exact ⟨fun he ↦ by rw [he], fun he ↦ eC.symm.injective (Subtype.ext he)⟩
      · have hu7 : u = 7 := Fin.ext h; subst hu7
        simp only [f, hv, ↓reduceDIte]
        have h1 : ¬ theta445Graph.Adj 7 v := by
          rw [SimpleGraph.adj_comm]
          have := theta445_adj_7 ⟨v.1, hv⟩
          rwa [hv'] at this
        exact iff_of_false h1 fun (had : G.Adj x (eC.symm ⟨v.1, hv⟩).1) ↦
          hx_noS _ (eC.symm ⟨v.1, hv⟩).2 had
      · have hu8 : u = 8 := Fin.ext h; subst hu8
        simp only [f, hv, ↓reduceDIte]
        change theta445Graph.Adj 8 v ↔ G.Adj y₁ (eC.symm ⟨v.1, hv⟩).1
        rw [hy₁_uniq _ (eC.symm ⟨v.1, hv⟩).2]
        have h1 : theta445Graph.Adj 8 v ↔ (⟨v.1, hv⟩ : Fin 6) = 3 := by
          rw [SimpleGraph.adj_comm]
          have := theta445_adj_8 ⟨v.1, hv⟩
          rwa [hv'] at this
        rw [h1]
        exact ⟨fun he ↦ by rw [he], fun he ↦ eC.symm.injective (Subtype.ext he)⟩
    · rcases (by omega : u.1 = 6 ∨ u.1 = 7 ∨ u.1 = 8) with hu' | hu' | hu' <;>
        rcases (by omega : v.1 = 6 ∨ v.1 = 7 ∨ v.1 = 8) with hv' | hv' | hv'
      · have : u = 6 := Fin.ext hu'; have : v = 6 := Fin.ext hv'; subst u; subst v
        simp [f]
      · have : u = 6 := Fin.ext hu'; have : v = 7 := Fin.ext hv'; subst u; subst v
        exact iff_of_true (by decide) (by simpa [f] using hxy.symm)
      · have : u = 6 := Fin.ext hu'; have : v = 8 := Fin.ext hv'; subst u; subst v
        exact iff_of_false (by decide) (by simpa [f] using hyy₁_na)
      · have : u = 7 := Fin.ext hu'; have : v = 6 := Fin.ext hv'; subst u; subst v
        exact iff_of_true (by decide) (by simpa [f] using hxy)
      · have : u = 7 := Fin.ext hu'; have : v = 7 := Fin.ext hv'; subst u; subst v
        simp [f]
      · have : u = 7 := Fin.ext hu'; have : v = 8 := Fin.ext hv'; subst u; subst v
        exact iff_of_true (by decide) (by simpa [f] using hxy₁)
      · have : u = 8 := Fin.ext hu'; have : v = 6 := Fin.ext hv'; subst u; subst v
        exact iff_of_false (by decide) (by simpa [f] using fun (h : G.Adj y₁ y) ↦ hyy₁_na h.symm)
      · have : u = 8 := Fin.ext hu'; have : v = 7 := Fin.ext hv'; subst u; subst v
        exact iff_of_true (by decide) (by simpa [f] using hxy₁.symm)
      · have : u = 8 := Fin.ext hu'; have : v = 8 := Fin.ext hv'; subst u; subst v
        simp [f]
  let e : theta445Graph ≃g G.induce T :=
    { toEquiv := Equiv.ofBijective f ⟨hfl.injective, hfr.surjective⟩
      map_rel_iff' := fun {u v} ↦ (hf_adj u v).symm }
  let σ' : Sym2 (Fin 9) → ℤˣ := fun ed ↦ induceSign σ T (ed.map e)
  have hiso : signedRank theta445Graph σ' = signedRank (G.induce T) (induceSign σ T) :=
    IsSwitchingEquiv.signedRank_eq <| by
      rw [isSwitchingEquiv_def]
      exact ⟨e, fun _ ↦ 1, fun _ _ _ ↦ by simp [σ']⟩
  have h8 := theta445_signedRank_ge_eight σ'
  have hmono := lemma_2_8 G σ T
  omega

private lemma build_theta535_iso {V : Type*} {G : SimpleGraph V} {S : Set V}
    (eC : G.induce S ≃g cycleGraph 6) {y x y₁ : V}
    (hyS : y ∉ S) (hxS : x ∉ S) (hy₁S : y₁ ∉ S)
    (hyx : y ≠ x) (hy₁x : y₁ ≠ x) (hyy₁ : y ≠ y₁)
    (hxy : G.Adj x y) (hxy₁ : G.Adj x y₁) (hyy₁_na : ¬ G.Adj y y₁)
    (hy_uniq : ∀ z ∈ S, G.Adj y z ↔ z = (eC.symm 0).1)
    (hy₁_uniq : ∀ z ∈ S, G.Adj y₁ z ↔ z = (eC.symm 2).1)
    (hx_noS : ∀ z ∈ S, ¬ G.Adj x z)
    (hcov : ∀ v : V, v ∈ S ∨ v = y ∨ v = x ∨ v = y₁) :
    Nonempty (G ≃g thetaGraph 5 3 5) := by
  let f : ThetaVert 5 3 5 → V
    | .inl 0 => (eC.symm 0).1
    | .inl 1 => (eC.symm 2).1
    | .inr (.inl 0) => (eC.symm 5).1
    | .inr (.inl 1) => (eC.symm 4).1
    | .inr (.inl 2) => (eC.symm 3).1
    | .inr (.inr (.inl 0)) => (eC.symm 1).1
    | .inr (.inr (.inr 0)) => y
    | .inr (.inr (.inr 1)) => x
    | .inr (.inr (.inr 2)) => y₁
  let g : V → ThetaVert 5 3 5 := by
    classical
    exact fun v ↦
      if hv : v ∈ S then
        match (eC ⟨v, hv⟩).1 with
        | 0 => .inl 0
        | 1 => .inr (.inr (.inl 0))
        | 2 => .inl 1
        | 3 => .inr (.inl 2)
        | 4 => .inr (.inl 1)
        | _ => .inr (.inl 0)
      else if v = y then .inr (.inr (.inr 0))
      else if v = x then .inr (.inr (.inr 1))
      else .inr (.inr (.inr 2))
  have hfl : Function.LeftInverse g f := fun a ↦ by
    rcases a with i | (i | i | i) <;> fin_cases i <;>
      simp [f, g, hyS, hxS, hy₁S, hyx.symm, hyy₁.symm, hy₁x]
  have hfr : Function.RightInverse g f := fun v ↦ by
    rcases hcov v with hvS | rfl | rfl | rfl
    · simp only [g, hvS, ↓reduceDIte]
      generalize hk : eC ⟨v, hvS⟩ = k
      have hv_eq : (eC.symm k).1 = v := by rw [← hk, eC.symm_apply_apply]
      revert hv_eq
      fin_cases k <;> intro hv_eq <;> (dsimp only [f]; exact hv_eq)
    · simp [g, hyS]; rfl
    · simp [g, hxS, hyx.symm]; rfl
    · simp [g, hy₁S, hyy₁.symm, hy₁x]; rfl
  have hf_adj : ∀ a b : ThetaVert 5 3 5, (thetaGraph 5 3 5).Adj a b ↔ G.Adj (f a) (f b) := by
    intro a b
    rcases a with i | (i | i | i) <;> rcases b with j | (j | j | j) <;>
      fin_cases i <;> fin_cases j <;>
      simp only [f, thetaGraph_adj, thetaStrandAdj_inl_inr, thetaStrandAdj_inr_inl,
        thetaStrandAdj_inr_inr]
    all_goals solve
      | rw [cycle_edge_iff_cycleGraph eC]; decide
      | rw [SimpleGraph.adj_comm, hy_uniq _ (eC.symm _).2,
          show (eC.symm _).1 = (eC.symm 0).1 ↔ _ = (0 : Fin 6) from
            ⟨fun h ↦ eC.symm.injective (Subtype.ext h), fun h ↦ by rw [h]⟩]; decide
      | rw [hy_uniq _ (eC.symm _).2,
          show (eC.symm _).1 = (eC.symm 0).1 ↔ _ = (0 : Fin 6) from
            ⟨fun h ↦ eC.symm.injective (Subtype.ext h), fun h ↦ by rw [h]⟩]; decide
      | rw [SimpleGraph.adj_comm, hy₁_uniq _ (eC.symm _).2,
          show (eC.symm _).1 = (eC.symm 2).1 ↔ _ = (2 : Fin 6) from
            ⟨fun h ↦ eC.symm.injective (Subtype.ext h), fun h ↦ by rw [h]⟩]; decide
      | rw [hy₁_uniq _ (eC.symm _).2,
          show (eC.symm _).1 = (eC.symm 2).1 ↔ _ = (2 : Fin 6) from
            ⟨fun h ↦ eC.symm.injective (Subtype.ext h), fun h ↦ by rw [h]⟩]; decide
      | exact iff_of_false (by decide) fun h ↦ hx_noS _ (eC.symm _).2 h.symm
      | exact iff_of_false (by decide) fun h ↦ hx_noS _ (eC.symm _).2 h
      | simp
      | exact iff_of_true (by decide) hxy.symm
      | exact iff_of_true (by decide) hxy
      | exact iff_of_false (by decide) hyy₁_na
      | exact iff_of_false (by decide) fun h ↦ hyy₁_na h.symm
      | exact iff_of_true (by decide) hxy₁
      | exact iff_of_true (by decide) hxy₁.symm
  exact ⟨({ toEquiv := Equiv.ofBijective f ⟨hfl.injective, hfr.surjective⟩
            map_rel_iff' := fun {a b} ↦ (hf_adj a b).symm } : thetaGraph 5 3 5 ≃g G).symm⟩

private def theta555Idx8 : ThetaVert 5 5 5 → Option (Fin 8)
  | .inl 0 => some 0
  | .inl 1 => some 4
  | .inr (.inl j) => some ⟨j.1 + 1, by omega⟩
  | .inr (.inr (.inl j)) => some ⟨7 - j.1, by omega⟩
  | .inr (.inr (.inr _)) => none

private lemma theta555Idx8_adj_cycle (a b : ThetaVert 5 5 5) (i j : Fin 8)
    (ha : theta555Idx8 a = some i) (hb : theta555Idx8 b = some j) :
    (thetaGraph 5 5 5).Adj a b ↔ (cycleGraph 8).Adj i j := by
  rcases a with p | (p | p | p) <;> rcases b with q | (q | q | q) <;>
    fin_cases p <;> fin_cases q <;>
    simp only [theta555Idx8, Option.some.injEq, reduceCtorEq] at ha hb
  all_goals
    subst ha; subst hb
    rw [thetaGraph_adj]; dsimp only
    try rw [thetaStrandAdj_inl_inr]
    try rw [thetaStrandAdj_inr_inl]
    try rw [thetaStrandAdj_inr_inr]
    simp only [Fin.isValue, Fin.mk_one, Fin.zero_eta, zero_ne_one, one_ne_zero, ne_eq,
      Nat.reduceEqDiff, Nat.reduceAdd, Nat.reduceSub, zero_add, OfNat.one_ne_ofNat,
      OfNat.ofNat_ne_zero, not_false_eq_true, and_true, and_false, and_self, or_self,
      or_true, or_false, true_iff, false_iff]
    decide

private lemma theta555_adj_none (a : ThetaVert 5 5 5) (i : Fin 8) (ha : theta555Idx8 a = some i)
    (q : Fin (5 - 2)) :
    (thetaGraph 5 5 5).Adj a (.inr (.inr (.inr q))) ↔ (q = 0 ∧ i = 0) ∨ (q = 2 ∧ i = 4) := by
  rcases a with p | (p | p | p) <;> fin_cases p <;>
    simp only [theta555Idx8, Option.some.injEq, reduceCtorEq] at ha
  all_goals
    subst ha
    fin_cases q <;>
      (rw [thetaGraph_adj]; dsimp only; try rw [thetaStrandAdj_inl_inr];
       simp only [Fin.ext_iff]; decide)

private lemma theta555_adj_none0 (a : ThetaVert 5 5 5) (i : Fin 8) (ha : theta555Idx8 a = some i)
    {q : Fin (5 - 2)} (hq : q.1 = 0) :
    (thetaGraph 5 5 5).Adj a (.inr (.inr (.inr q))) ↔ i = 0 := by
  have hq0 : q = 0 := Fin.ext hq
  subst hq0
  rw [theta555_adj_none a i ha 0]
  have h02 : (0 : Fin (5 - 2)) ≠ 2 := by decide
  simp [h02]

private lemma theta555_adj_none1 (a : ThetaVert 5 5 5) (i : Fin 8) (ha : theta555Idx8 a = some i)
    {q : Fin (5 - 2)} (hq : q.1 = 1) :
    ¬ (thetaGraph 5 5 5).Adj a (.inr (.inr (.inr q))) := by
  have hq1 : q = 1 := Fin.ext hq
  subst hq1
  rw [theta555_adj_none a i ha 1]
  have h10 : (1 : Fin (5 - 2)) ≠ 0 := by decide
  have h12 : (1 : Fin (5 - 2)) ≠ 2 := by decide
  simp [h10, h12]

private lemma theta555_adj_none2 (a : ThetaVert 5 5 5) (i : Fin 8) (ha : theta555Idx8 a = some i)
    {q : Fin (5 - 2)} (hq : q.1 = 2) :
    (thetaGraph 5 5 5).Adj a (.inr (.inr (.inr q))) ↔ i = 4 := by
  have hq2 : q = 2 := Fin.ext hq
  subst hq2
  rw [theta555_adj_none a i ha 2]
  have h20 : (2 : Fin (5 - 2)) ≠ 0 := by decide
  simp [h20]

private lemma theta555_adj_none_none (p q : Fin 3) :
    (thetaGraph 5 5 5).Adj (.inr (.inr (.inr p))) (.inr (.inr (.inr q))) ↔
      (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 1) := by
  rw [thetaGraph_adj]
  fin_cases p <;> fin_cases q <;> dsimp only <;> rw [thetaStrandAdj_inr_inr] <;> simp

private lemma build_theta555_iso {V : Type*} {G : SimpleGraph V} {S : Set V}
    (eC : G.induce S ≃g cycleGraph 8) {y x y₁ : V}
    (hyS : y ∉ S) (hxS : x ∉ S) (hy₁S : y₁ ∉ S)
    (hyx : y ≠ x) (hy₁x : y₁ ≠ x) (hyy₁ : y ≠ y₁)
    (hxy : G.Adj x y) (hxy₁ : G.Adj x y₁) (hyy₁_na : ¬ G.Adj y y₁)
    (hy_uniq : ∀ z ∈ S, G.Adj y z ↔ z = (eC.symm 0).1)
    (hy₁_uniq : ∀ z ∈ S, G.Adj y₁ z ↔ z = (eC.symm 4).1)
    (hx_noS : ∀ z ∈ S, ¬ G.Adj x z)
    (hcov : ∀ v : V, v ∈ S ∨ v = y ∨ v = x ∨ v = y₁) :
    Nonempty (G ≃g thetaGraph 5 5 5) := by
  let f : ThetaVert 5 5 5 → V
    | .inl 0 => (eC.symm 0).1
    | .inl 1 => (eC.symm 4).1
    | .inr (.inl j) => (eC.symm ⟨j.1 + 1, by omega⟩).1
    | .inr (.inr (.inl j)) => (eC.symm ⟨7 - j.1, by omega⟩).1
    | .inr (.inr (.inr 0)) => y
    | .inr (.inr (.inr 1)) => x
    | .inr (.inr (.inr 2)) => y₁
  let g : V → ThetaVert 5 5 5 := by
    classical
    exact fun v ↦
      if hv : v ∈ S then
        match (eC ⟨v, hv⟩).1 with
        | 0 => .inl 0
        | 1 => .inr (.inl 0)
        | 2 => .inr (.inl 1)
        | 3 => .inr (.inl 2)
        | 4 => .inl 1
        | 5 => .inr (.inr (.inl 2))
        | 6 => .inr (.inr (.inl 1))
        | _ => .inr (.inr (.inl 0))
      else if v = y then .inr (.inr (.inr 0))
      else if v = x then .inr (.inr (.inr 1))
      else .inr (.inr (.inr 2))
  have hfl : Function.LeftInverse g f := fun a ↦ by
    rcases a with i | (i | i | i) <;> fin_cases i <;>
      simp [f, g, hyS, hxS, hy₁S, hyx.symm, hyy₁.symm, hy₁x]
  have hfr : Function.RightInverse g f := fun v ↦ by
    rcases hcov v with hvS | rfl | rfl | rfl
    · simp only [g, hvS, ↓reduceDIte]
      generalize hk : eC ⟨v, hvS⟩ = k
      have hv_eq : (eC.symm k).1 = v := by rw [← hk, eC.symm_apply_apply]
      revert hv_eq
      fin_cases k <;> intro hv_eq <;> (dsimp only [f]; exact hv_eq)
    · simp [g, hyS]; rfl
    · simp [g, hxS, hyx.symm]; rfl
    · simp [g, hy₁S, hyy₁.symm, hy₁x]; rfl
  have hf_val_of_some : ∀ (a : ThetaVert 5 5 5) (i : Fin 8),
      theta555Idx8 a = some i → f a = (eC.symm i).1 := fun a i ha ↦ by
    rcases a with p | (p | p | p) <;> fin_cases p <;>
      simp only [theta555Idx8, Option.some.injEq, reduceCtorEq] at ha <;> subst ha <;> rfl
  have hf_adj : ∀ a b : ThetaVert 5 5 5, (thetaGraph 5 5 5).Adj a b ↔ G.Adj (f a) (f b) := by
    intro a b
    cases ha : theta555Idx8 a with
    | some i =>
      cases hb : theta555Idx8 b with
      | some j =>
        rw [theta555Idx8_adj_cycle a b i j ha hb, hf_val_of_some a i ha, hf_val_of_some b j hb,
          cycle_edge_iff_cycleGraph eC]
      | none =>
        rcases b with q | (q | q | q) <;> fin_cases q <;> dsimp only <;>
          simp only [theta555Idx8, reduceCtorEq] at hb
        · rw [hf_val_of_some a i ha, theta555_adj_none0 a i ha rfl]
          dsimp only [f]
          rw [SimpleGraph.adj_comm, hy_uniq _ (eC.symm i).2]
          exact ⟨fun h ↦ by rw [h], fun h ↦ eC.symm.injective (Subtype.ext h)⟩
        · rw [hf_val_of_some a i ha]
          exact iff_of_false (theta555_adj_none1 a i ha rfl) fun (h : G.Adj (eC.symm i).1 x) ↦
            hx_noS _ (eC.symm i).2 h.symm
        · rw [hf_val_of_some a i ha, theta555_adj_none2 a i ha rfl]
          dsimp only [f]
          rw [SimpleGraph.adj_comm, hy₁_uniq _ (eC.symm i).2]
          exact ⟨fun h ↦ by rw [h], fun h ↦ eC.symm.injective (Subtype.ext h)⟩
    | none =>
      rcases a with p | (p | p | p) <;> fin_cases p <;> dsimp only <;>
        simp only [theta555Idx8, reduceCtorEq] at ha
      · cases hb : theta555Idx8 b with
        | some j =>
          rw [SimpleGraph.adj_comm (G := thetaGraph 5 5 5),
            SimpleGraph.adj_comm (G := G), hf_val_of_some b j hb,
            theta555_adj_none0 b j hb rfl]
          dsimp only [f]
          rw [SimpleGraph.adj_comm, hy_uniq _ (eC.symm j).2]
          exact ⟨fun h ↦ by rw [h], fun h ↦ eC.symm.injective (Subtype.ext h)⟩
        | none =>
          rcases b with q | (q | q | q) <;> fin_cases q <;> dsimp only <;>
            simp only [theta555Idx8, reduceCtorEq] at hb
          · rw [theta555_adj_none_none]; simp [f]
          · rw [theta555_adj_none_none]
            exact iff_of_true (by decide) (by simpa [f] using hxy.symm)
          · rw [theta555_adj_none_none]
            exact iff_of_false (by decide) (by simpa [f] using hyy₁_na)
      · cases hb : theta555Idx8 b with
        | some j =>
          rw [SimpleGraph.adj_comm (G := thetaGraph 5 5 5),
            SimpleGraph.adj_comm (G := G), hf_val_of_some b j hb]
          exact iff_of_false (theta555_adj_none1 b j hb rfl) fun (h : G.Adj (eC.symm j).1 x) ↦
            hx_noS _ (eC.symm j).2 h.symm
        | none =>
          rcases b with q | (q | q | q) <;> fin_cases q <;> dsimp only <;>
            simp only [theta555Idx8, reduceCtorEq] at hb
          · rw [theta555_adj_none_none]
            exact iff_of_true (by decide) (by simpa [f] using hxy)
          · rw [theta555_adj_none_none]; simp [f]
          · rw [theta555_adj_none_none]
            exact iff_of_true (by decide) (by simpa [f] using hxy₁)
      · cases hb : theta555Idx8 b with
        | some j =>
          rw [SimpleGraph.adj_comm (G := thetaGraph 5 5 5),
            SimpleGraph.adj_comm (G := G), hf_val_of_some b j hb,
            theta555_adj_none2 b j hb rfl]
          dsimp only [f]
          rw [SimpleGraph.adj_comm, hy₁_uniq _ (eC.symm j).2]
          exact ⟨fun h ↦ by rw [h], fun h ↦ eC.symm.injective (Subtype.ext h)⟩
        | none =>
          rcases b with q | (q | q | q) <;> fin_cases q <;> dsimp only <;>
            simp only [theta555Idx8, reduceCtorEq] at hb
          · rw [theta555_adj_none_none]
            exact iff_of_false (by decide)
              (by simpa [f] using fun (h : G.Adj y₁ y) ↦ hyy₁_na h.symm)
          · rw [theta555_adj_none_none]
            exact iff_of_true (by decide) (by simpa [f] using hxy₁.symm)
          · rw [theta555_adj_none_none]; simp [f]
  exact ⟨({ toEquiv := Equiv.ofBijective f ⟨hfl.injective, hfr.surjective⟩
            map_rel_iff' := fun {a b} ↦ (hf_adj a b).symm } : thetaGraph 5 5 5 ≃g G).symm⟩

private lemma build_tricyclicT1_iso {V : Type*} {G : SimpleGraph V} {S : Set V}
    (eC : G.induce S ≃g cycleGraph 6) {y₁ y₂ y₃ x : V}
    (hy₁S : y₁ ∉ S) (hy₂S : y₂ ∉ S) (hy₃S : y₃ ∉ S) (hxS : x ∉ S)
    (h12 : y₁ ≠ y₂) (h13 : y₁ ≠ y₃) (h23 : y₂ ≠ y₃)
    (h1x : y₁ ≠ x) (h2x : y₂ ≠ x) (h3x : y₃ ≠ x)
    (hx1 : G.Adj x y₁) (hx2 : G.Adj x y₂) (hx3 : G.Adj x y₃)
    (hna12 : ¬ G.Adj y₁ y₂) (hna13 : ¬ G.Adj y₁ y₃) (hna23 : ¬ G.Adj y₂ y₃)
    (h₁ : ∀ z ∈ S, G.Adj y₁ z ↔ z = (eC.symm 0).1)
    (h₂ : ∀ z ∈ S, G.Adj y₂ z ↔ z = (eC.symm 2).1)
    (h₃ : ∀ z ∈ S, G.Adj y₃ z ↔ z = (eC.symm 4).1)
    (hx_noS : ∀ z ∈ S, ¬ G.Adj x z)
    (hcov : ∀ v : V, v ∈ S ∨ v = y₁ ∨ v = y₂ ∨ v = y₃ ∨ v = x) :
    Nonempty (G ≃g tricyclicT1) := by
  let f : Fin 10 → V := fun u ↦
    if hu : u.1 < 6 then (eC.symm ⟨u.1, hu⟩).1
    else if u.1 = 6 then y₁
    else if u.1 = 7 then y₂
    else if u.1 = 8 then y₃
    else x
  let g : V → Fin 10 := by
    classical
    exact fun v ↦
      if hv : v ∈ S then ⟨(eC ⟨v, hv⟩).1, by omega⟩
      else if v = y₁ then 6
      else if v = y₂ then 7
      else if v = y₃ then 8
      else 9
  have hfl : Function.LeftInverse g f := fun u ↦ by
    by_cases hu : u.1 < 6
    · have hm : (eC.symm ⟨u.1, hu⟩).1 ∈ S := (eC.symm _).2
      simp only [f, g, hu, ↓reduceDIte, hm, Subtype.coe_eta, eC.apply_symm_apply]
    · rcases (by omega : u.1 = 6 ∨ u.1 = 7 ∨ u.1 = 8 ∨ u.1 = 9) with h | h | h | h
      · have hu6 : u = 6 := Fin.ext h; subst hu6; simp [f, g, hy₁S]
      · have hu7 : u = 7 := Fin.ext h; subst hu7; simp [f, g, hy₂S, h12.symm]
      · have hu8 : u = 8 := Fin.ext h; subst hu8; simp [f, g, hy₃S, h13.symm, h23.symm]
      · have hu9 : u = 9 := Fin.ext h; subst hu9; simp [f, g, hxS, h1x.symm, h2x.symm, h3x.symm]
  have hfr : Function.RightInverse g f := fun v ↦ by
    rcases hcov v with hvS | rfl | rfl | rfl | rfl
    · have h0 := (eC ⟨v, hvS⟩).2
      simp only [f, g, hvS, ↓reduceDIte, h0, Fin.eta, RelIso.symm_apply_apply]
    · simp [f, g, hy₁S]
    · simp [f, g, hy₂S, h12.symm]
    · simp [f, g, hy₃S, h13.symm, h23.symm]
    · simp [f, g, hxS, h1x.symm, h2x.symm, h3x.symm]
  have hf_adj : ∀ u v : Fin 10, tricyclicT1.Adj u v ↔ G.Adj (f u) (f v) := by
    intro u v
    by_cases hu : u.1 < 6 <;> by_cases hv : v.1 < 6
    · have hu' : Fin.castLE (by decide : 6 ≤ 10) ⟨u.1, hu⟩ = u := Fin.ext rfl
      have hv' : Fin.castLE (by decide : 6 ≤ 10) ⟨v.1, hv⟩ = v := Fin.ext rfl
      have hc := tricyclicT1_cyc_iff ⟨u.1, hu⟩ ⟨v.1, hv⟩
      rw [hu', hv'] at hc
      simpa [f, hu, hv, cycle_edge_iff_cycleGraph eC] using hc
    · have hu' : Fin.castLE (by decide : 6 ≤ 10) ⟨u.1, hu⟩ = u := Fin.ext rfl
      rcases (by omega : v.1 = 6 ∨ v.1 = 7 ∨ v.1 = 8 ∨ v.1 = 9) with h | h | h | h
      · have hv6 : v = 6 := Fin.ext h; subst hv6
        simp only [f, hu, ↓reduceDIte]
        change tricyclicT1.Adj u 6 ↔ G.Adj (eC.symm ⟨u.1, hu⟩).1 y₁
        rw [SimpleGraph.adj_comm (G := G), h₁ _ (eC.symm ⟨u.1, hu⟩).2]
        have h1 : tricyclicT1.Adj u 6 ↔ (⟨u.1, hu⟩ : Fin 6) = 0 := by
          have := tricyclicT1_adj_6 ⟨u.1, hu⟩; rwa [hu'] at this
        rw [h1]
        exact ⟨fun he ↦ by rw [he], fun he ↦ eC.symm.injective (Subtype.ext he)⟩
      · have hv7 : v = 7 := Fin.ext h; subst hv7
        simp only [f, hu, ↓reduceDIte]
        change tricyclicT1.Adj u 7 ↔ G.Adj (eC.symm ⟨u.1, hu⟩).1 y₂
        rw [SimpleGraph.adj_comm (G := G), h₂ _ (eC.symm ⟨u.1, hu⟩).2]
        have h1 : tricyclicT1.Adj u 7 ↔ (⟨u.1, hu⟩ : Fin 6) = 2 := by
          have := tricyclicT1_adj_7 ⟨u.1, hu⟩; rwa [hu'] at this
        rw [h1]
        exact ⟨fun he ↦ by rw [he], fun he ↦ eC.symm.injective (Subtype.ext he)⟩
      · have hv8 : v = 8 := Fin.ext h; subst hv8
        simp only [f, hu, ↓reduceDIte]
        change tricyclicT1.Adj u 8 ↔ G.Adj (eC.symm ⟨u.1, hu⟩).1 y₃
        rw [SimpleGraph.adj_comm (G := G), h₃ _ (eC.symm ⟨u.1, hu⟩).2]
        have h1 : tricyclicT1.Adj u 8 ↔ (⟨u.1, hu⟩ : Fin 6) = 4 := by
          have := tricyclicT1_adj_8 ⟨u.1, hu⟩; rwa [hu'] at this
        rw [h1]
        exact ⟨fun he ↦ by rw [he], fun he ↦ eC.symm.injective (Subtype.ext he)⟩
      · have hv9 : v = 9 := Fin.ext h; subst hv9
        simp only [f, hu, ↓reduceDIte]
        have h1 : ¬ tricyclicT1.Adj u 9 := by
          have := tricyclicT1_adj_9 ⟨u.1, hu⟩; rwa [hu'] at this
        exact iff_of_false h1 fun (had : G.Adj (eC.symm ⟨u.1, hu⟩).1 x) ↦
          hx_noS _ (eC.symm ⟨u.1, hu⟩).2 had.symm
    · have hv' : Fin.castLE (by decide : 6 ≤ 10) ⟨v.1, hv⟩ = v := Fin.ext rfl
      rcases (by omega : u.1 = 6 ∨ u.1 = 7 ∨ u.1 = 8 ∨ u.1 = 9) with h | h | h | h
      · have hu6 : u = 6 := Fin.ext h; subst hu6
        simp only [f, hv, ↓reduceDIte]
        change tricyclicT1.Adj 6 v ↔ G.Adj y₁ (eC.symm ⟨v.1, hv⟩).1
        rw [h₁ _ (eC.symm ⟨v.1, hv⟩).2]
        have h1 : tricyclicT1.Adj 6 v ↔ (⟨v.1, hv⟩ : Fin 6) = 0 := by
          rw [SimpleGraph.adj_comm]; have := tricyclicT1_adj_6 ⟨v.1, hv⟩; rwa [hv'] at this
        rw [h1]
        exact ⟨fun he ↦ by rw [he], fun he ↦ eC.symm.injective (Subtype.ext he)⟩
      · have hu7 : u = 7 := Fin.ext h; subst hu7
        simp only [f, hv, ↓reduceDIte]
        change tricyclicT1.Adj 7 v ↔ G.Adj y₂ (eC.symm ⟨v.1, hv⟩).1
        rw [h₂ _ (eC.symm ⟨v.1, hv⟩).2]
        have h1 : tricyclicT1.Adj 7 v ↔ (⟨v.1, hv⟩ : Fin 6) = 2 := by
          rw [SimpleGraph.adj_comm]; have := tricyclicT1_adj_7 ⟨v.1, hv⟩; rwa [hv'] at this
        rw [h1]
        exact ⟨fun he ↦ by rw [he], fun he ↦ eC.symm.injective (Subtype.ext he)⟩
      · have hu8 : u = 8 := Fin.ext h; subst hu8
        simp only [f, hv, ↓reduceDIte]
        change tricyclicT1.Adj 8 v ↔ G.Adj y₃ (eC.symm ⟨v.1, hv⟩).1
        rw [h₃ _ (eC.symm ⟨v.1, hv⟩).2]
        have h1 : tricyclicT1.Adj 8 v ↔ (⟨v.1, hv⟩ : Fin 6) = 4 := by
          rw [SimpleGraph.adj_comm]; have := tricyclicT1_adj_8 ⟨v.1, hv⟩; rwa [hv'] at this
        rw [h1]
        exact ⟨fun he ↦ by rw [he], fun he ↦ eC.symm.injective (Subtype.ext he)⟩
      · have hu9 : u = 9 := Fin.ext h; subst hu9
        simp only [f, hv, ↓reduceDIte]
        have h1 : ¬ tricyclicT1.Adj 9 v := by
          rw [SimpleGraph.adj_comm]; have := tricyclicT1_adj_9 ⟨v.1, hv⟩; rwa [hv'] at this
        exact iff_of_false h1 fun (had : G.Adj x (eC.symm ⟨v.1, hv⟩).1) ↦
          hx_noS _ (eC.symm ⟨v.1, hv⟩).2 had
    · rcases (by omega : u.1 = 6 ∨ u.1 = 7 ∨ u.1 = 8 ∨ u.1 = 9) with hu' | hu' | hu' | hu' <;>
        rcases (by omega : v.1 = 6 ∨ v.1 = 7 ∨ v.1 = 8 ∨ v.1 = 9) with hv' | hv' | hv' | hv'
      · have : u = 6 := Fin.ext hu'; have : v = 6 := Fin.ext hv'; subst u; subst v
        simp [f]
      · have : u = 6 := Fin.ext hu'; have : v = 7 := Fin.ext hv'; subst u; subst v
        exact iff_of_false (by decide) (by simpa [f] using hna12)
      · have : u = 6 := Fin.ext hu'; have : v = 8 := Fin.ext hv'; subst u; subst v
        exact iff_of_false (by decide) (by simpa [f] using hna13)
      · have : u = 6 := Fin.ext hu'; have : v = 9 := Fin.ext hv'; subst u; subst v
        exact iff_of_true (by decide) (by simpa [f] using hx1.symm)
      · have : u = 7 := Fin.ext hu'; have : v = 6 := Fin.ext hv'; subst u; subst v
        exact iff_of_false (by decide) (by simpa [f] using fun (h : G.Adj y₂ y₁) ↦ hna12 h.symm)
      · have : u = 7 := Fin.ext hu'; have : v = 7 := Fin.ext hv'; subst u; subst v
        simp [f]
      · have : u = 7 := Fin.ext hu'; have : v = 8 := Fin.ext hv'; subst u; subst v
        exact iff_of_false (by decide) (by simpa [f] using hna23)
      · have : u = 7 := Fin.ext hu'; have : v = 9 := Fin.ext hv'; subst u; subst v
        exact iff_of_true (by decide) (by simpa [f] using hx2.symm)
      · have : u = 8 := Fin.ext hu'; have : v = 6 := Fin.ext hv'; subst u; subst v
        exact iff_of_false (by decide) (by simpa [f] using fun (h : G.Adj y₃ y₁) ↦ hna13 h.symm)
      · have : u = 8 := Fin.ext hu'; have : v = 7 := Fin.ext hv'; subst u; subst v
        exact iff_of_false (by decide) (by simpa [f] using fun (h : G.Adj y₃ y₂) ↦ hna23 h.symm)
      · have : u = 8 := Fin.ext hu'; have : v = 8 := Fin.ext hv'; subst u; subst v
        simp [f]
      · have : u = 8 := Fin.ext hu'; have : v = 9 := Fin.ext hv'; subst u; subst v
        exact iff_of_true (by decide) (by simpa [f] using hx3.symm)
      · have : u = 9 := Fin.ext hu'; have : v = 6 := Fin.ext hv'; subst u; subst v
        exact iff_of_true (by decide) (by simpa [f] using hx1)
      · have : u = 9 := Fin.ext hu'; have : v = 7 := Fin.ext hv'; subst u; subst v
        exact iff_of_true (by decide) (by simpa [f] using hx2)
      · have : u = 9 := Fin.ext hu'; have : v = 8 := Fin.ext hv'; subst u; subst v
        exact iff_of_true (by decide) (by simpa [f] using hx3)
      · have : u = 9 := Fin.ext hu'; have : v = 9 := Fin.ext hv'; subst u; subst v
        simp [f]
  exact ⟨({ toEquiv := Equiv.ofBijective f ⟨hfl.injective, hfr.surjective⟩
            map_rel_iff' := fun {a b} ↦ (hf_adj a b).symm } : tricyclicT1 ≃g G).symm⟩

end ModelBuilders

/-! ### 3. Singleton `U₂` Classification and Combined Structure Dichotomy -/

section MainStructure

/-- In the even-girth case (`6 ≤ g`, `r(G, σ) = g`), if `U₂ = {x}` then `(G, σ)` is either a
cycle joined to a star, `θ(5, 3, 5)` (`g = 6`), `θ(5, 5, 5)` (`g = 8`), or `T₁` (`g = 6`). -/
theorem u2_singleton_structure {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hAcyc : ¬ G.IsAcyclic) (hg6 : 6 ≤ G.girth) (hEv : Even G.girth)
    (hrk : signedRank G σ = G.girth) {a : V} {c : G.Walk a a} (hc : c.IsCycle)
    (hlen : c.length = G.girth)
    (hu1_uniq : ∀ u ∈ {u : V | u ∉ {v : V | v ∈ c.support} ∧
        ∃ w ∈ {v : V | v ∈ c.support}, G.Adj u w},
      ∃! w : V, w ∈ {v : V | v ∈ c.support} ∧ G.Adj u w)
    (hu2_nbr : ∀ u ∈ {u : V | u ∉ {v : V | v ∈ c.support} ∧
        ¬ ∃ w ∈ {v : V | v ∈ c.support}, G.Adj u w},
      ∃ y ∈ {u : V | u ∉ {v : V | v ∈ c.support} ∧
        ∃ w ∈ {v : V | v ∈ c.support}, G.Adj u w}, G.Adj u y)
    (hu1_indep : ∀ v ∈ {u : V | u ∉ {v : V | v ∈ c.support} ∧
        ∃ w ∈ {v : V | v ∈ c.support}, G.Adj u w},
      ∀ v₁ ∈ {u : V | u ∉ {v : V | v ∈ c.support} ∧
        ∃ w ∈ {v : V | v ∈ c.support}, G.Adj u w}, ¬ G.Adj v v₁)
    {x : V} (hxU2 : x ∈ {u : V | u ∉ {v : V | v ∈ c.support} ∧
      ¬ ∃ w ∈ {v : V | v ∈ c.support}, G.Adj u w})
    (hU2_sub : ∀ u ∈ {u : V | u ∉ {v : V | v ∈ c.support} ∧
      ¬ ∃ w ∈ {v : V | v ∈ c.support}, G.Adj u w}, u = x)
    (bal : Bool)
    (hbal : if bal then IsSignedBalanced (G.induce {v : V | v ∈ c.support})
        (induceSign σ {v : V | v ∈ c.support})
      else ¬ IsSignedBalanced (G.induce {v : V | v ∈ c.support})
        (induceSign σ {v : V | v ∈ c.support})) :
    IsCycleJoinedToStar G σ G.girth bal ∨
    (G.girth = 6 ∧ Nonempty (G ≃g thetaGraph 5 3 5)) ∨
    (G.girth = 8 ∧ Nonempty (G ≃g thetaGraph 5 5 5)) ∨
    (G.girth = 6 ∧ Nonempty (G ≃g tricyclicT1)) := by
  classical
  let S : Set V := {v : V | v ∈ c.support}
  let U₁ : Set V := {u : V | u ∉ S ∧ ∃ w ∈ S, G.Adj u w}
  let U₂ : Set V := {u : V | u ∉ S ∧ ¬ ∃ w ∈ S, G.Adj u w}
  obtain ⟨y, hyU1, hxy⟩ := hu2_nbr x hxU2
  obtain ⟨w₀, ⟨hw₀S, hyw₀⟩, hy_uniq⟩ := hu1_uniq y hyU1
  by_cases hU1_all : ∀ u : V, u ∉ S → (∃ w ∈ S, G.Adj u w) → u = y
  · refine Or.inl (cycleJoinedStar_of_center G σ hAcyc hc hlen hyU1.1 hw₀S
      (fun z hz ↦ ⟨fun had ↦ hy_uniq z ⟨hz, had⟩, fun heq ↦ heq ▸ hyw₀⟩)
      hU1_all ⟨x, hxU2⟩ (fun u huS hno z ↦ ?_) bal hbal)
    have hux : u = x := hU2_sub u ⟨huS, hno⟩
    refine ⟨fun had ↦ ?_, fun heq ↦ by rw [hux, heq]; exact hxy⟩
    by_cases hzS : z ∈ S
    · exact False.elim (hxU2.2 ⟨z, hzS, by rw [← hux]; exact had⟩)
    · by_cases hex : ∃ w ∈ S, G.Adj z w
      · exact hU1_all z hzS hex
      · have hzx : z = x := hU2_sub z ⟨hzS, hex⟩
        rw [hux, hzx] at had
        exact False.elim (G.loopless.irrefl x had)
  · push Not at hU1_all
    obtain ⟨y', hy'S, hy'ex, hy'y⟩ := hU1_all
    have hy'U1 : y' ∈ U₁ := ⟨hy'S, hy'ex⟩
    have hAdj_x : ∀ v ∈ U₁, G.Adj x v := by
      intro v hvU1
      by_cases hvy : v = y
      · exact hvy ▸ hxy
      · by_contra hno
        let T : Set V := S ∪ {x, y, v}
        let _ : Fintype T := Fintype.ofFinite T
        let xT : T := ⟨x, Or.inr (Or.inl rfl)⟩
        let yT : T := ⟨y, Or.inr (Or.inr (Or.inl rfl))⟩
        have hx_uniq : ∀ z : T, (G.induce T).Adj xT z ↔ z = yT := fun z ↦ by
          rcases z with ⟨z₀, hz₀S | hzx | hzy | hzv⟩
          · exact iff_of_false (fun (h : G.Adj x z₀) ↦ hxU2.2 ⟨z₀, hz₀S, h⟩) fun h ↦
              hyU1.1 (by have hv : z₀ = y := congrArg Subtype.val h; exact hv ▸ hz₀S)
          · exact iff_of_false
              (fun (h : G.Adj x z₀) ↦ G.loopless.irrefl x (by rw [hzx] at h; exact h))
              fun h ↦ hxy.ne (by have hv : z₀ = y := congrArg Subtype.val h; rw [← hzx, hv])
          · exact ⟨fun _ ↦ Subtype.ext hzy, fun _ ↦ by change G.Adj x z₀; rw [hzy]; exact hxy⟩
          · exact iff_of_false (fun (h : G.Adj x z₀) ↦ hno (by rw [← hzv]; exact h))
              fun h ↦ hvy (by have hv : z₀ = y := congrArg Subtype.val h; rw [← hzv, hv])
        let _ : Fintype ({xT, yT}ᶜ : Set T) := Fintype.ofFinite _
        have h23 := lemma_2_3 (G.induce T) (induceSign σ T) hx_uniq
        let Sv : Set V := {w : V | w ∈ c.support ∨ w = v}
        let _ : Fintype Sv := Fintype.ofFinite Sv
        let eSv : ((G.induce T).induce ({xT, yT}ᶜ : Set T)) ≃g G.induce Sv :=
          { toFun := fun z ↦ ⟨z.1.1, by
              rcases z.1.2 with hzS | hzx | hzy | hzv
              · exact Or.inl hzS
              · exact False.elim (z.2 (Or.inl (Subtype.ext hzx)))
              · exact False.elim (z.2 (Or.inr (Subtype.ext hzy)))
              · exact Or.inr hzv⟩
            invFun := fun z ↦ ⟨⟨z.1, by
              rcases z.2 with hzS | hzv
              · exact Or.inl hzS
              · exact Or.inr (Or.inr (Or.inr hzv))⟩, fun hm ↦ by
              rcases hm with h1 | h2
              · have heq : z.1 = x := congrArg Subtype.val h1
                rcases z.2 with hzS | hzv
                · exact hxU2.1 (heq ▸ hzS)
                · exact hxU2.2 (by rw [← heq, hzv]; exact hvU1.2)
              · have heq : z.1 = y := congrArg Subtype.val h2
                rcases z.2 with hzS | hzv
                · exact hyU1.1 (heq ▸ hzS)
                · exact hvy (hzv.symm.trans heq)⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        have hisoSv : signedRank ((G.induce T).induce ({xT, yT}ᶜ : Set T))
            (induceSign (induceSign σ T) ({xT, yT}ᶜ : Set T)) =
            signedRank (G.induce Sv) (induceSign σ Sv) :=
          signedRank_eq_of_iso eSv fun _ _ _ ↦ by
            simp only [induceSign_mk]
            rfl
        obtain ⟨wv, ⟨hwvS, hvw⟩, hv_uniq⟩ := hu1_uniq v hvU1
        have hrSv := signedRank_cycle_union_single_neighbor σ hAcyc hc hlen hvU1.1 hwvS
          (fun z hz ↦ ⟨fun had ↦ hv_uniq z ⟨hz, had⟩, fun heq ↦ heq ▸ hvw⟩)
        have hnotOdd : ¬ Odd G.girth := Nat.not_odd_iff_even.mpr hEv
        simp only [hnotOdd, ↓reduceIte] at hrSv
        have hmono := lemma_2_8 G σ T
        rw [h23, hisoSv, hrSv] at hmono
        omega
    let U1Fin : Finset V := Finset.univ.filter fun u ↦ u ∈ U₁
    have h2_U1 : 2 ≤ U1Fin.card := Finset.one_lt_card.mpr ⟨y, Finset.mem_filter.mpr
      ⟨Finset.mem_univ y, hyU1⟩, y', Finset.mem_filter.mpr ⟨Finset.mem_univ y', hy'U1⟩, hy'y.symm⟩
    obtain ⟨m, hm_eq⟩ : ∃ m, G.girth = m + 3 := ⟨G.girth - 3, by omega⟩
    obtain ⟨eC0⟩ := shortest_cycle_isCycleGraph hAcyc hc hlen
    let eC : G.induce S ≃g cycleGraph (m + 3) := eC0.trans (cycleGraphIsoOfEq hm_eq)
    let nbrIdx (u : V) : Fin (m + 3) :=
      if hu : u ∈ U₁ then eC ⟨(hu1_uniq u hu).choose, (hu1_uniq u hu).choose_spec.1.1⟩ else 0
    have hnbr_adj (u : V) (hu : u ∈ U₁) :
        G.Adj u (eC.symm (nbrIdx u)).1 ∧
        (∀ z ∈ S, G.Adj u z ↔ z = (eC.symm (nbrIdx u)).1) := by
      have hn : nbrIdx u = eC ⟨(hu1_uniq u hu).choose, (hu1_uniq u hu).choose_spec.1.1⟩ := by
        simp only [nbrIdx, hu, ↓reduceDIte]
      have hsub : (eC.symm (nbrIdx u)).1 = (hu1_uniq u hu).choose := by
        rw [hn, eC.symm_apply_apply]
      rw [hsub]
      exact ⟨(hu1_uniq u hu).choose_spec.1.2, fun z hz ↦
        ⟨fun had ↦ (hu1_uniq u hu).choose_spec.2 z ⟨hz, had⟩,
         fun heq ↦ heq ▸ (hu1_uniq u hu).choose_spec.1.2⟩⟩
    have hnbr_inj : ∀ u ∈ U₁, ∀ v ∈ U₁, nbrIdx u = nbrIdx v → u = v := by
      intro u hu v hv heq
      by_contra huv
      let w := (eC.symm (nbrIdx u)).1
      have hwS : w ∈ S := (eC.symm (nbrIdx u)).2
      have huw : G.Adj u w := (hnbr_adj u hu).1
      have hvw : G.Adj v w := by dsimp only [w]; rw [heq]; exact (hnbr_adj v hv).1
      have hxu : G.Adj x u := hAdj_x u hu
      have hxv : G.Adj x v := hAdj_x v hv
      have h4 := cycle_of_path_concat_four (S := ({w} : Set V)) rfl rfl
        (by simp [huw.ne]) (by simp [hvw.ne])
        (by simp [show x ≠ w from fun h ↦ hxU2.1 (h ▸ hwS)])
        huv hxu.ne hxv.ne huw.symm hxu.symm hxv hvw
        (Walk.IsPath.nil : (Walk.nil : G.Walk w w).IsPath) (by simp)
      rw [Walk.length_nil] at h4; omega
    let A : Finset (Fin (m + 3)) := U1Fin.image nbrIdx
    have hA_card : A.card = U1Fin.card :=
      Finset.card_image_of_injOn fun u hu v hv heq ↦
        hnbr_inj u (Finset.mem_filter.mp hu).2 v (Finset.mem_filter.mp hv).2 heq
    have hgap_bound : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.girth - 4 ≤ (b - a).1 := by
      intro a ha b hb hab
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
      have hu1 := (Finset.mem_filter.mp hu).2
      have hv1 := (Finset.mem_filter.mp hv).2
      have huv : u ≠ v := fun heq ↦ hab (congrArg nbrIdx heq)
      obtain ⟨⟨p₁, hp₁, hl₁⟩, _⟩ := cycleGraph_two_paths (m := m) (i := nbrIdx u) (j := nbrIdx v)
      let q : G.Walk (eC.symm (nbrIdx u)).1 (eC.symm (nbrIdx v)).1 :=
        (p₁.map eC.symm.toHom).map { toFun := Subtype.val, map_rel' := id }
      have hqp : q.IsPath := (hp₁.map eC.symm.injective).map Subtype.val_injective
      have hqS : ∀ z ∈ q.support, z ∈ S := fun z hz ↦ by
        simp only [q, Walk.support_map, List.mem_map] at hz
        rcases hz with ⟨z', _, rfl⟩
        exact z'.2
      have hle := cycle_of_path_concat_four (eC.symm (nbrIdx v)).2 (eC.symm (nbrIdx u)).2
        hv1.1 hu1.1 hxU2.1 huv.symm (hAdj_x v hv1).ne (hAdj_x u hu1).ne
        (hnbr_adj v hv1).1.symm (hAdj_x v hv1).symm (hAdj_x u hu1) (hnbr_adj u hu1).1 hqp hqS
      simp only [q, Walk.length_map, hl₁] at hle
      omega
    have hmul := fin_card_mul_gap_le (by omega) A (G.girth - 4) (by omega) hgap_bound
    have hg_le8 : G.girth ≤ 8 := by
      have : 2 * (G.girth - 4) ≤ A.card * (G.girth - 4) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hcov_all : ∀ z : V, z ∉ S → z ≠ x → z ∈ U₁ := fun z hzS hzx ↦ by
      by_contra hno
      exact hzx (hU2_sub z ⟨hzS, fun hex ↦ hno ⟨hzS, hex⟩⟩)
    rcases (by rcases hEv with ⟨k, hk⟩; omega : G.girth = 6 ∨ G.girth = 8) with hg6' | hg8'
    · have hA_le3 : A.card ≤ 3 := by
        have hle : A.card * (G.girth - 4) ≤ 6 := hmul.trans (by omega)
        rw [hg6'] at hle
        omega
      have hA_cases : U1Fin.card = 2 ∨ U1Fin.card = 3 := by omega
      rcases hA_cases with h2 | h3
      · obtain ⟨u₁, u₂, hu₁₂, hU1_eq⟩ := Finset.card_eq_two.mp h2
        have hu₁ : u₁ ∈ U₁ := (Finset.mem_filter.mp (hU1_eq ▸ Finset.mem_insert_self u₁ {u₂})).2
        have hu₂ : u₂ ∈ U₁ := (Finset.mem_filter.mp (hU1_eq ▸ Finset.mem_insert_of_mem
          (Finset.mem_singleton_self u₂))).2
        have hmem_U1 : ∀ v ∈ U₁, v = u₁ ∨ v = u₂ := fun v hv ↦ by
          have hvm : v ∈ U1Fin := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
          rw [hU1_eq, Finset.mem_insert, Finset.mem_singleton] at hvm
          exact hvm
        have hm3 : m = 3 := by omega
        subst hm3
        let eC6 : G.induce S ≃g cycleGraph 6 := eC
        let a₁ := nbrIdx u₁; let a₂ := nbrIdx u₂
        have ha₁₂ : a₁ ≠ a₂ := fun heq ↦ hu₁₂ (hnbr_inj u₁ hu₁ u₂ hu₂ heq)
        have hd1 : 2 ≤ (a₂ - a₁).1 := by
          have := hgap_bound a₁ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ u₁, hu₁⟩)) a₂ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ u₂, hu₂⟩)) ha₁₂
          omega
        have hd2 : 2 ≤ (a₁ - a₂).1 := by
          have := hgap_bound a₂ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ u₂, hu₂⟩)) a₁ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ u₁, hu₁⟩)) ha₁₂.symm
          omega
        have hsum := (cycleGraph_sub_add_sub ha₁₂).1
        have hcov2 : ∀ v : V, v ∈ S ∨ v = u₁ ∨ v = x ∨ v = u₂ := fun v ↦ by
          by_cases hvS : v ∈ S
          · exact Or.inl hvS
          · by_cases hvx : v = x
            · exact Or.inr (Or.inr (Or.inl hvx))
            · rcases hmem_U1 v (hcov_all v hvS hvx) with rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inr rfl))
        have hcases : (a₂ - a₁).1 = 2 ∨ (a₂ - a₁).1 = 3 ∨ (a₂ - a₁).1 = 4 := by omega
        rcases hcases with hd | hd | hd
        · let eR : G.induce S ≃g cycleGraph 6 := eC6.trans (cycleGraph_rotIso (-a₁))
          have h0 : (eR.symm 0).1 = (eC6.symm a₁).1 := by simp [eR]
          have h2 : (eR.symm 2).1 = (eC6.symm a₂).1 := by
            have heq : (2 : Fin 6) - (-a₁) = a₂ := by
              have hd' : a₂ - a₁ = 2 := Fin.ext hd
              rw [← hd', sub_neg_eq_add, sub_add_cancel]
            simp [eR, heq]
          refine Or.inr (Or.inl ⟨hg6', build_theta535_iso eR hu₁.1 hxU2.1 hu₂.1
            (hAdj_x u₁ hu₁).ne.symm (hAdj_x u₂ hu₂).ne.symm hu₁₂ (hAdj_x u₁ hu₁) (hAdj_x u₂ hu₂)
            (hu1_indep u₁ hu₁ u₂ hu₂) (fun z hz ↦ h0 ▸ (hnbr_adj u₁ hu₁).2 z hz)
            (fun z hz ↦ h2 ▸ (hnbr_adj u₂ hu₂).2 z hz)
            (fun z hz had ↦ hxU2.2 ⟨z, hz, had⟩) hcov2⟩)
        · let eR : G.induce S ≃g cycleGraph 6 := eC6.trans (cycleGraph_rotIso (-a₁))
          have h0 : (eR.symm 0).1 = (eC6.symm a₁).1 := by simp [eR]
          have h3 : (eR.symm 3).1 = (eC6.symm a₂).1 := by
            have heq : (3 : Fin 6) - (-a₁) = a₂ := by
              have hd' : a₂ - a₁ = 3 := Fin.ext hd
              rw [← hd', sub_neg_eq_add, sub_add_cancel]
            simp [eR, heq]
          exact False.elim (build_theta445_contra G σ (hrk.trans hg6') eR hu₁.1 hxU2.1 hu₂.1
            (hAdj_x u₁ hu₁).ne.symm (hAdj_x u₂ hu₂).ne.symm hu₁₂ (hAdj_x u₁ hu₁) (hAdj_x u₂ hu₂)
            (hu1_indep u₁ hu₁ u₂ hu₂) (fun z hz ↦ h0 ▸ (hnbr_adj u₁ hu₁).2 z hz)
            (fun z hz ↦ h3 ▸ (hnbr_adj u₂ hu₂).2 z hz)
            (fun z hz had ↦ hxU2.2 ⟨z, hz, had⟩))
        · let eR : G.induce S ≃g cycleGraph 6 := eC6.trans (cycleGraph_rotIso (-a₂))
          have h0 : (eR.symm 0).1 = (eC6.symm a₂).1 := by simp [eR]
          have h2 : (eR.symm 2).1 = (eC6.symm a₁).1 := by
            have heq : (2 : Fin 6) - (-a₂) = a₁ := by
              have h12 : a₁ - a₂ = 2 := Fin.ext (by omega : (a₁ - a₂).1 = 2)
              rw [← h12, sub_neg_eq_add, sub_add_cancel]
            simp [eR, heq]
          have hcov2' : ∀ v : V, v ∈ S ∨ v = u₂ ∨ v = x ∨ v = u₁ := fun v ↦ by
            rcases hcov2 v with h | h | h | h <;> tauto
          refine Or.inr (Or.inl ⟨hg6', build_theta535_iso eR hu₂.1 hxU2.1 hu₁.1
            (hAdj_x u₂ hu₂).ne.symm (hAdj_x u₁ hu₁).ne.symm hu₁₂.symm (hAdj_x u₂ hu₂)
            (hAdj_x u₁ hu₁) (hu1_indep u₂ hu₂ u₁ hu₁) (fun z hz ↦ h0 ▸ (hnbr_adj u₂ hu₂).2 z hz)
            (fun z hz ↦ h2 ▸ (hnbr_adj u₁ hu₁).2 z hz)
            (fun z hz had ↦ hxU2.2 ⟨z, hz, had⟩) hcov2'⟩)
      · obtain ⟨u₁, u₂, u₃, hu₁₂, hu₁₃, hu₂₃, hU1_eq⟩ := Finset.card_eq_three.mp h3
        have hmem_f (u : V) (hu : u ∈ ({u₁, u₂, u₃} : Finset V)) : u ∈ U₁ := by
          rw [← hU1_eq] at hu; exact (Finset.mem_filter.mp hu).2
        have hu₁ := hmem_f u₁ (by simp)
        have hu₂ := hmem_f u₂ (by simp)
        have hu₃ := hmem_f u₃ (by simp)
        have hmem_U1 : ∀ v ∈ U₁, v = u₁ ∨ v = u₂ ∨ v = u₃ := fun v hv ↦ by
          have hvm : v ∈ U1Fin := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
          rw [hU1_eq] at hvm; simpa using hvm
        have hm3 : m = 3 := by omega
        subst hm3
        let eC6 : G.induce S ≃g cycleGraph 6 := eC
        let a₁ := nbrIdx u₁; let a₂ := nbrIdx u₂; let a₃ := nbrIdx u₃
        have ha₁₂ : a₁ ≠ a₂ := fun heq ↦ hu₁₂ (hnbr_inj u₁ hu₁ u₂ hu₂ heq)
        have ha₁₃ : a₁ ≠ a₃ := fun heq ↦ hu₁₃ (hnbr_inj u₁ hu₁ u₃ hu₃ heq)
        have ha₂₃ : a₂ ≠ a₃ := fun heq ↦ hu₂₃ (hnbr_inj u₂ hu₂ u₃ hu₃ heq)
        have hgap2 : ∀ u v : V, u ∈ U₁ → v ∈ U₁ → nbrIdx u ≠ nbrIdx v →
            2 ≤ (nbrIdx v - nbrIdx u).1 := fun u v hu hv hne ↦ by
          have := hgap_bound (nbrIdx u) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ u, hu⟩)) (nbrIdx v) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ v, hv⟩)) hne
          omega
        let eR : G.induce S ≃g cycleGraph 6 := eC6.trans (cycleGraph_rotIso (-a₁))
        let b₂ := a₂ - a₁; let b₃ := a₃ - a₁
        have hb₂_ge : 2 ≤ b₂.1 ∧ b₂.1 ≤ 4 := by
          have h1 : 2 ≤ b₂.1 := hgap2 u₁ u₂ hu₁ hu₂ ha₁₂
          have h2 : 2 ≤ (a₁ - a₂).1 := hgap2 u₂ u₁ hu₂ hu₁ ha₁₂.symm
          have hs : b₂.1 + (a₁ - a₂).1 = 6 := (cycleGraph_sub_add_sub ha₁₂).1
          exact ⟨h1, Nat.le_of_add_le_add_right (hs.symm ▸ Nat.add_le_add_left h2 b₂.1)⟩
        have hb₃_ge : 2 ≤ b₃.1 ∧ b₃.1 ≤ 4 := by
          have h1 : 2 ≤ b₃.1 := hgap2 u₁ u₃ hu₁ hu₃ ha₁₃
          have h2 : 2 ≤ (a₁ - a₃).1 := hgap2 u₃ u₁ hu₃ hu₁ ha₁₃.symm
          have hs : b₃.1 + (a₁ - a₃).1 = 6 := (cycleGraph_sub_add_sub ha₁₃).1
          exact ⟨h1, Nat.le_of_add_le_add_right (hs.symm ▸ Nat.add_le_add_left h2 b₃.1)⟩
        have hb₂₃ : b₂ ≠ b₃ := fun h ↦ ha₂₃ (sub_left_injective h)
        have hdiff₂₃ : 2 ≤ (b₃ - b₂).1 ∧ 2 ≤ (b₂ - b₃).1 := by
          have h1 : b₃ - b₂ = a₃ - a₂ := sub_sub_sub_cancel_right a₃ a₂ a₁
          have h2 : b₂ - b₃ = a₂ - a₃ := sub_sub_sub_cancel_right a₂ a₃ a₁
          rw [h1, h2]
          exact ⟨hgap2 u₂ u₃ hu₂ hu₃ ha₂₃, hgap2 u₃ u₂ hu₃ hu₂ ha₂₃.symm⟩
        have hb_not3 : b₂.1 ≠ 3 ∧ b₃.1 ≠ 3 := by
          have hsub (x y : Fin (3 + 3)) (hx : x.1 = 3) (hy : y.1 = 2 ∨ y.1 = 4) :
              (y - x).1 = 1 ∨ (x - y).1 = 1 := by
            rcases hy with hy | hy
            · right; have hlt : (x - y).1 = x.1 - y.1 := by
                rw [Fin.coe_sub_iff_le]; exact Fin.mk_le_mk.mpr (by omega)
              omega
            · left; have hlt : (y - x).1 = y.1 - x.1 := by
                rw [Fin.coe_sub_iff_le]; exact Fin.mk_le_mk.mpr (by omega)
              omega
          have h23a : 2 ≤ (b₃ - b₂).1 := hdiff₂₃.1
          have h23b : 2 ≤ (b₂ - b₃).1 := hdiff₂₃.2
          constructor
          · intro hb2_3
            have hb3_24 : b₃.1 = 2 ∨ b₃.1 = 4 := by
              have : b₂.1 ≠ b₃.1 := fun h ↦ hb₂₃ (Fin.ext h)
              omega
            rcases hsub b₂ b₃ hb2_3 hb3_24 with h | h
            · rw [h] at h23a; exact absurd h23a (by decide)
            · rw [h] at h23b; exact absurd h23b (by decide)
          · intro hb3_3
            have hb2_24 : b₂.1 = 2 ∨ b₂.1 = 4 := by
              have : b₂.1 ≠ b₃.1 := fun h ↦ hb₂₃ (Fin.ext h)
              omega
            rcases hsub b₃ b₂ hb3_3 hb2_24 with h | h
            · rw [h] at h23b; exact absurd h23b (by decide)
            · rw [h] at h23a; exact absurd h23a (by decide)
        have h0 : (eR.symm 0).1 = (eC6.symm a₁).1 := by simp [eR]
        have hcov3 : ∀ v : V, v ∈ S ∨ v = u₁ ∨ v = u₂ ∨ v = u₃ ∨ v = x := fun v ↦ by
          by_cases hvS : v ∈ S
          · exact Or.inl hvS
          · by_cases hvx : v = x
            · exact Or.inr (Or.inr (Or.inr (Or.inr hvx)))
            · rcases hmem_U1 v (hcov_all v hvS hvx) with rfl | rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        rcases (by omega : b₂.1 = 2 ∨ b₂.1 = 4) with hb2 | hb2
        · have hb3 : b₃.1 = 4 := by
            have : b₂.1 ≠ b₃.1 := fun h ↦ hb₂₃ (Fin.ext h)
            omega
          have h2 : (eR.symm 2).1 = (eC6.symm a₂).1 := by
            have heq : (2 : Fin 6) - (-a₁) = a₂ := by
              have hb2' : b₂ = 2 := Fin.ext hb2
              dsimp only [b₂] at hb2'
              rw [← hb2', sub_neg_eq_add, sub_add_cancel]
            simp [eR, heq]
          have h4 : (eR.symm 4).1 = (eC6.symm a₃).1 := by
            have heq : (4 : Fin 6) - (-a₁) = a₃ := by
              have hb3' : b₃ = 4 := Fin.ext hb3
              dsimp only [b₃] at hb3'
              rw [← hb3', sub_neg_eq_add, sub_add_cancel]
            simp [eR, heq]
          refine Or.inr (Or.inr (Or.inr ⟨hg6', build_tricyclicT1_iso eR hu₁.1 hu₂.1 hu₃.1 hxU2.1
            hu₁₂ hu₁₃ hu₂₃ (hAdj_x u₁ hu₁).ne.symm (hAdj_x u₂ hu₂).ne.symm
            (hAdj_x u₃ hu₃).ne.symm (hAdj_x u₁ hu₁) (hAdj_x u₂ hu₂) (hAdj_x u₃ hu₃)
            (hu1_indep u₁ hu₁ u₂ hu₂) (hu1_indep u₁ hu₁ u₃ hu₃) (hu1_indep u₂ hu₂ u₃ hu₃)
            (fun z hz ↦ h0 ▸ (hnbr_adj u₁ hu₁).2 z hz)
            (fun z hz ↦ h2 ▸ (hnbr_adj u₂ hu₂).2 z hz)
            (fun z hz ↦ h4 ▸ (hnbr_adj u₃ hu₃).2 z hz)
            (fun z hz had ↦ hxU2.2 ⟨z, hz, had⟩) hcov3⟩))
        · have hb3 : b₃.1 = 2 := by
            have : b₂.1 ≠ b₃.1 := fun h ↦ hb₂₃ (Fin.ext h)
            omega
          have h2 : (eR.symm 2).1 = (eC6.symm a₃).1 := by
            have heq : (2 : Fin 6) - (-a₁) = a₃ := by
              have hb3' : b₃ = 2 := Fin.ext hb3
              dsimp only [b₃] at hb3'
              rw [← hb3', sub_neg_eq_add, sub_add_cancel]
            simp [eR, heq]
          have h4 : (eR.symm 4).1 = (eC6.symm a₂).1 := by
            have heq : (4 : Fin 6) - (-a₁) = a₂ := by
              have hb2' : b₂ = 4 := Fin.ext hb2
              dsimp only [b₂] at hb2'
              rw [← hb2', sub_neg_eq_add, sub_add_cancel]
            simp [eR, heq]
          have hcov3' : ∀ v : V, v ∈ S ∨ v = u₁ ∨ v = u₃ ∨ v = u₂ ∨ v = x := fun v ↦ by
            rcases hcov3 v with h | h | h | h | h <;> tauto
          refine Or.inr (Or.inr (Or.inr ⟨hg6', build_tricyclicT1_iso eR hu₁.1 hu₃.1 hu₂.1 hxU2.1
            hu₁₃ hu₁₂ hu₂₃.symm (hAdj_x u₁ hu₁).ne.symm (hAdj_x u₃ hu₃).ne.symm
            (hAdj_x u₂ hu₂).ne.symm (hAdj_x u₁ hu₁) (hAdj_x u₃ hu₃) (hAdj_x u₂ hu₂)
            (hu1_indep u₁ hu₁ u₃ hu₃) (hu1_indep u₁ hu₁ u₂ hu₂) (hu1_indep u₃ hu₃ u₂ hu₂)
            (fun z hz ↦ h0 ▸ (hnbr_adj u₁ hu₁).2 z hz)
            (fun z hz ↦ h2 ▸ (hnbr_adj u₃ hu₃).2 z hz)
            (fun z hz ↦ h4 ▸ (hnbr_adj u₂ hu₂).2 z hz)
            (fun z hz had ↦ hxU2.2 ⟨z, hz, had⟩) hcov3'⟩))
    · have hA_eq2 : U1Fin.card = 2 := by
        have hle : A.card * (G.girth - 4) ≤ 8 := hmul.trans (by omega)
        rw [hg8'] at hle
        omega
      obtain ⟨u₁, u₂, hu₁₂, hU1_eq⟩ := Finset.card_eq_two.mp hA_eq2
      have hu₁ : u₁ ∈ U₁ := (Finset.mem_filter.mp (hU1_eq ▸ Finset.mem_insert_self u₁ {u₂})).2
      have hu₂ : u₂ ∈ U₁ := (Finset.mem_filter.mp (hU1_eq ▸ Finset.mem_insert_of_mem
        (Finset.mem_singleton_self u₂))).2
      have hmem_U1 : ∀ v ∈ U₁, v = u₁ ∨ v = u₂ := fun v hv ↦ by
        have hvm : v ∈ U1Fin := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        rw [hU1_eq, Finset.mem_insert, Finset.mem_singleton] at hvm
        exact hvm
      have hm5 : m = 5 := by omega
      subst hm5
      let eC8 : G.induce S ≃g cycleGraph 8 := eC
      let a₁ := nbrIdx u₁; let a₂ := nbrIdx u₂
      have ha₁₂ : a₁ ≠ a₂ := fun heq ↦ hu₁₂ (hnbr_inj u₁ hu₁ u₂ hu₂ heq)
      have hd1 : 4 ≤ (a₂ - a₁).1 := by
        have := hgap_bound a₁ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ u₁, hu₁⟩)) a₂ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ u₂, hu₂⟩)) ha₁₂
        omega
      have hd2 : 4 ≤ (a₁ - a₂).1 := by
        have := hgap_bound a₂ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ u₂, hu₂⟩)) a₁ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ u₁, hu₁⟩)) ha₁₂.symm
        omega
      have hsum := (cycleGraph_sub_add_sub ha₁₂).1
      have hd4 : (a₂ - a₁).1 = 4 := by omega
      let eR : G.induce S ≃g cycleGraph 8 := eC8.trans (cycleGraph_rotIso (-a₁))
      have h0 : (eR.symm 0).1 = (eC8.symm a₁).1 := by simp [eR]
      have h4 : (eR.symm 4).1 = (eC8.symm a₂).1 := by
        have heq : (4 : Fin 8) - (-a₁) = a₂ := by
          have hd' : a₂ - a₁ = 4 := Fin.ext hd4
          rw [← hd', sub_neg_eq_add, sub_add_cancel]
        simp [eR, heq]
      have hcov2 : ∀ v : V, v ∈ S ∨ v = u₁ ∨ v = x ∨ v = u₂ := fun v ↦ by
        by_cases hvS : v ∈ S
        · exact Or.inl hvS
        · by_cases hvx : v = x
          · exact Or.inr (Or.inr (Or.inl hvx))
          · rcases hmem_U1 v (hcov_all v hvS hvx) with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr rfl))
      refine Or.inr (Or.inr (Or.inl ⟨hg8', build_theta555_iso eR hu₁.1 hxU2.1 hu₂.1
        (hAdj_x u₁ hu₁).ne.symm (hAdj_x u₂ hu₂).ne.symm hu₁₂ (hAdj_x u₁ hu₁) (hAdj_x u₂ hu₂)
        (hu1_indep u₁ hu₁ u₂ hu₂) (fun z hz ↦ h0 ▸ (hnbr_adj u₁ hu₁).2 z hz)
        (fun z hz ↦ h4 ▸ (hnbr_adj u₂ hu₂).2 z hz)
        (fun z hz had ↦ hxU2.2 ⟨z, hz, had⟩) hcov2⟩))

/-- Combined structural dichotomy for a connected signed graph `(G, σ)` with even
girth `g ≥ 6` and `signedRank G σ = g`. -/
theorem even_girth_structure_case {V : Type*} [Fintype V] (G : SimpleGraph V) (σ : Sym2 V → ℤˣ)
    (hConn : G.Connected) (hAcyc : ¬ G.IsAcyclic) (hg6 : 6 ≤ G.girth) (hEv : Even G.girth)
    (hrk : signedRank G σ = G.girth) :
    IsCanonicalUnicyclic G ∨
    IsCycleJoinedToStar G σ G.girth (decide (G.girth % 4 = 0)) ∨
    (G.girth = 6 ∧ Nonempty (G ≃g thetaGraph 5 3 5)) ∨
    (G.girth = 8 ∧ Nonempty (G ≃g thetaGraph 5 5 5)) ∨
    (G.girth = 6 ∧ Nonempty (G ≃g tricyclicT1)) := by
  classical
  obtain ⟨a, c, hc, hlen⟩ := exists_girth_eq_length.mpr hAcyc
  let S : Set V := {v : V | v ∈ c.support}
  let U₁ : Set V := {u : V | u ∉ S ∧ ∃ w ∈ S, G.Adj u w}
  let U₂ : Set V := {u : V | u ∉ S ∧ ¬ ∃ w ∈ S, G.Adj u w}
  let _ : Fintype S := Fintype.ofFinite S
  obtain ⟨hu1_uniq, hu2_nbr, hu1_indep⟩ :=
    even_girth_layers_and_u1_indep G σ hConn hAcyc hg6 hEv hrk hc hlen.symm
  obtain ⟨hC_cyc, hC_card⟩ := shortest_cycle_induce_isCycleGraph hAcyc hc hlen.symm
  have hrkS_eq :
      (signedRank (G.induce S) (induceSign σ S) = G.girth - 2 ∧
        (if decide (G.girth % 4 = 0) then IsSignedBalanced (G.induce S) (induceSign σ S)
          else ¬ IsSignedBalanced (G.induce S) (induceSign σ S))) ∨
      signedRank (G.induce S) (induceSign σ S) = G.girth := by
    rcases (by rcases hEv with ⟨k, hk⟩; omega : G.girth % 4 = 0 ∨ G.girth % 4 = 2) with hm0 | hm2
    · have hdec : decide (G.girth % 4 = 0) = true := decide_eq_true hm0
      by_cases hbal : IsSignedBalanced (G.induce S) (induceSign σ S)
      · left; refine ⟨?_, by simp [hdec, hbal]⟩
        have hr := lemma_2_2_a (G.induce S) (induceSign σ S) hC_cyc hbal
        rw [hC_card] at hr
        simpa [hm0] using hr
      · right
        have hr := lemma_2_2_b (G.induce S) (induceSign σ S) hC_cyc hbal
        rw [hC_card] at hr
        simpa [show G.girth % 4 ≠ 2 by omega] using hr
    · have hdec : decide (G.girth % 4 = 0) = false := decide_eq_false (by omega)
      by_cases hbal : IsSignedBalanced (G.induce S) (induceSign σ S)
      · right
        have hr := lemma_2_2_a (G.induce S) (induceSign σ S) hC_cyc hbal
        rw [hC_card] at hr
        simpa [show G.girth % 4 ≠ 0 by omega] using hr
      · left; refine ⟨?_, by simp [hdec, hbal]⟩
        have hr := lemma_2_2_b (G.induce S) (induceSign σ S) hC_cyc hbal
        rw [hC_card] at hr
        simpa [hm2] using hr
  by_cases hU2_empty : ∀ u : V, u ∉ S → ∃ w ∈ S, G.Adj u w
  · exact Or.inl (canonical_of_u2_empty hAcyc hc hlen.symm
      (fun u hu ↦ hu1_uniq u ⟨hu, hU2_empty u hu⟩)
      (fun u v hu hv ↦ hu1_indep u ⟨hu, hU2_empty u hu⟩ v ⟨hv, hU2_empty v hv⟩))
  · push Not at hU2_empty
    obtain ⟨x, hxS, hx_no⟩ := hU2_empty
    have hxU2 : x ∈ U₂ := ⟨hxS, not_exists.mpr fun w ⟨hw, had⟩ ↦ hx_no w hw had⟩
    rcases hrkS_eq with ⟨hrkS, hbal⟩ | hrkS
    · by_cases hnt : U₂.Nontrivial
      · exact Or.inr (Or.inl (u2_nontrivial_structure G σ hAcyc hg6 hEv hrk hc hlen.symm
          hrkS hu1_uniq hu2_nbr hu1_indep hnt _ hbal))
      · rw [Set.not_nontrivial_iff] at hnt
        have hU2_sub : ∀ u ∈ U₂, u = x := fun u hu ↦ hnt hu hxU2
        exact Or.inr (u2_singleton_structure G σ hAcyc hg6 hEv hrk hc hlen.symm
          hu1_uniq hu2_nbr hu1_indep hxU2 hU2_sub _ hbal)
    · exfalso
      obtain ⟨v, hvU1, hxv⟩ := hu2_nbr x hxU2
      obtain ⟨w₀, ⟨hw₀S, hvw₀⟩, hv_uniq⟩ := hu1_uniq v hvU1
      let T : Set V := S ∪ {x, v}
      let _ : Fintype T := Fintype.ofFinite T
      let xT : T := ⟨x, Or.inr (Or.inl rfl)⟩
      let vT : T := ⟨v, Or.inr (Or.inr rfl)⟩
      have hx_uniq : ∀ z : T, (G.induce T).Adj xT z ↔ z = vT := fun z ↦ by
        rcases z with ⟨z₀, hz₀S | hzx | hzv⟩
        · exact iff_of_false (fun (h : G.Adj x z₀) ↦ hxU2.2 ⟨z₀, hz₀S, h⟩) fun h ↦
            hvU1.1 (by have hv : z₀ = v := congrArg Subtype.val h; exact hv ▸ hz₀S)
        · exact iff_of_false
            (fun (h : G.Adj x z₀) ↦ G.loopless.irrefl x (by rw [hzx] at h; exact h))
            fun h ↦ hxv.ne (by have hv : z₀ = v := congrArg Subtype.val h; rw [← hzx, hv])
        · exact ⟨fun _ ↦ Subtype.ext hzv, fun _ ↦ by change G.Adj x z₀; rw [hzv]; exact hxv⟩
      let _ : Fintype ({xT, vT}ᶜ : Set T) := Fintype.ofFinite _
      have h23 := lemma_2_3 (G.induce T) (induceSign σ T) hx_uniq
      let eS : ((G.induce T).induce ({xT, vT}ᶜ : Set T)) ≃g G.induce S :=
        { toFun := fun z ↦ ⟨z.1.1, by
            rcases z.1.2 with hzS | hzx | hzv
            · exact hzS
            · exact False.elim (z.2 (Or.inl (Subtype.ext hzx)))
            · exact False.elim (z.2 (Or.inr (Subtype.ext hzv)))⟩
          invFun := fun z ↦ ⟨⟨z.1, Or.inl z.2⟩, fun hm ↦ by
            rcases hm with h1 | h2
            · have heq : z.1 = x := congrArg Subtype.val h1
              exact hxU2.1 (heq ▸ z.2)
            · have heq : z.1 = v := congrArg Subtype.val h2
              exact hvU1.1 (heq ▸ z.2)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      have hisoS : signedRank ((G.induce T).induce ({xT, vT}ᶜ : Set T))
          (induceSign (induceSign σ T) ({xT, vT}ᶜ : Set T)) =
          signedRank (G.induce S) (induceSign σ S) :=
        signedRank_eq_of_iso eS fun _ _ _ ↦ by
          simp only [induceSign_mk]
          rfl
      have hmono := lemma_2_8 G σ T
      rw [h23, hisoS, hrkS] at hmono
      omega

end MainStructure

end Papers.arxiv_2109_02830
