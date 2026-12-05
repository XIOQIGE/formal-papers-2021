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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2109_02830.Defs
public import Papers.arxiv_2109_02830.GraphFamilies
public import Papers.arxiv_2109_02830.PathCyclePendant

/-!
# Nonsingularity and Rank-Girth Criteria for Special Theta and Tricyclic Graphs

Formalization of Lemmas 3.5 and 3.6 from Section 3 of Yong Lu and Qi Wu, *"The rank of a signed
graph in terms of girth"* (`arXiv:2109.02830v1`), together with connectedness and exact girths of
$\theta(5, 3, 5)$, $\theta(5, 5, 5)$, and $T_1$, under standard Lean axioms.

## Main declarations
* `lemma_3_5`, `signedRank_thetaGraph_even`: nonsingularity and rank of even theta graphs.
* `IsSwitchingEquiv.allCyclesOfLengthUnbalanced_iff`: switching invariance of cycle signs.
* `thetaGraph_535_*`, `thetaGraph_555_*`, `tricyclicT1_*`: connectedness, non-acyclicity, girths.
* `lemma_3_6_a_535`, `lemma_3_6_a_555`, `lemma_3_6_b`, `lemma_3_6`: Lemma 3.6 characterizations.

## Source correspondence
* Section 3, Lemmas 3.5–3.6 (`The_rank_of_a_signed_graph_in_terms_of_girth.tex`, lines 271–323).
-/

public section

namespace Papers.arxiv_2109_02830

open SimpleGraph

/-! ### 1. Signed Linear Equation Helpers and Lemma 3.5 -/

section Lemma35

private lemma beta_step {V : Type*} [Fintype V] {G : SimpleGraph V} {σ : Sym2 V → ℤˣ}
    {β : V → ℝ} (hβ : β ∈ LinearMap.ker (signedAdjLin G σ)) {u a b z : V} (hab : a ≠ b)
    (ha : G.Adj u a) (hb : G.Adj u b) (hN : ∀ v, G.Adj u v → v = a ∨ v = b)
    {s : ℤˣ} (hs : β a = ((s : ℤ) : ℝ) * β z) : ∃ t : ℤˣ, β b = ((t : ℤ) : ℝ) * β z := by
  classical
  have heq := congrFun hβ u
  rw [Pi.zero_apply, signedAdjLin_apply, ← Finset.sum_subset (Finset.subset_univ {a, b})
    (fun v _ hv ↦ by rw [signedAdjMatrix_apply_of_not_adj (mt (fun h ↦ by simpa using hN v h) hv),
      zero_mul]), Finset.sum_pair hab, signedAdjMatrix_apply_of_adj ha,
    signedAdjMatrix_apply_of_adj hb, hs] at heq
  refine ⟨-(σ s(u, b) * σ s(u, a) * s), ?_⟩
  rcases Int.units_eq_one_or (σ s(u, b)) with h | h <;> simp [h] at heq ⊢ <;> linarith

private lemma theta_strand_odd {V : Type*} [Fintype V] {G : SimpleGraph V} {σ : Sym2 V → ℤˣ}
    {β : V → ℝ} (hβ : β ∈ LinearMap.ker (signedAdjLin G σ)) {r : ℕ} (x₁ y₁ : V)
    (ι : Fin (2 * r - 2) → V) (hι : Function.Injective ι) (hx₁ : ∀ a, ι a ≠ x₁)
    (h_adj : ∀ (a : Fin (2 * r - 2)) (v : V), G.Adj (ι a) v ↔ (v = x₁ ∧ a.1 = 0) ∨
      (v = y₁ ∧ a.1 + 1 = 2 * r - 2) ∨ ∃ b, v = ι b ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))
    (j : ℕ) (hj : 2 * j + 1 < 2 * r - 2) :
    ∃ s : ℤˣ, β (ι ⟨2 * j + 1, hj⟩) = ((s : ℤ) : ℝ) * β x₁ := by
  induction j with
  | zero =>
    exact beta_step hβ (hx₁ ⟨1, hj⟩).symm ((h_adj ⟨0, by omega⟩ x₁).mpr (.inl ⟨rfl, rfl⟩))
      ((h_adj ⟨0, by omega⟩ (ι ⟨1, hj⟩)).mpr (.inr (.inr ⟨⟨1, hj⟩, rfl, .inl rfl⟩)))
      (fun v hv ↦ by
        rw [h_adj] at hv; rcases hv with ⟨rfl, _⟩ | ⟨_, h2⟩ | ⟨b, rfl, hb | hb⟩
        exacts [.inl rfl, by dsimp at h2; omega,
          .inr (congrArg ι (Fin.ext (by dsimp at hb ⊢; omega))), by dsimp at hb; omega])
      (s := 1) (by simp)
  | succ k ih =>
    rcases ih (by omega) with ⟨s, hs⟩
    let a : Fin (2 * r - 2) := ⟨2 * k + 2, by omega⟩
    let b₁ : Fin (2 * r - 2) := ⟨2 * k + 1, by omega⟩
    let b₂ : Fin (2 * r - 2) := ⟨2 * (k + 1) + 1, hj⟩
    exact beta_step hβ (fun h ↦ by have := congrArg Fin.val (hι h); dsimp [b₁, b₂] at this; omega)
      ((h_adj a (ι b₁)).mpr (.inr (.inr ⟨b₁, rfl, .inr rfl⟩)))
      ((h_adj a (ι b₂)).mpr (.inr (.inr ⟨b₂, rfl, .inl (by dsimp [a, b₂]; omega)⟩)))
      (fun v hv ↦ by
        rw [h_adj] at hv; dsimp [a] at hv
        rcases hv with ⟨_, h0⟩ | ⟨_, hl⟩ | ⟨b, rfl, hb | hb⟩
        exacts [by omega, by omega,
          .inr (congrArg ι (Fin.ext (by dsimp [b₂] at hb ⊢; omega))),
          .inl (congrArg ι (Fin.ext (by dsimp [b₁] at hb ⊢; omega)))]) hs

private noncomputable def strandNbr {V : Type*} (r : ℕ) (other : V)
    (ι : Fin (2 * r - 2) → V) (iz : Bool) : V :=
  if h : 2 ≤ r then ι (cond iz ⟨0, by omega⟩ ⟨2 * r - 3, by omega⟩) else other

private lemma strand_summary {V : Type*} [Fintype V] {G : SimpleGraph V} {σ : Sym2 V → ℤˣ}
    {β : V → ℝ} (hβ : β ∈ LinearMap.ker (signedAdjLin G σ)) {r : ℕ} (x₁ y₁ : V)
    (ι : Fin (2 * r - 2) → V) (hι : Function.Injective ι) (hx₁ : ∀ a, ι a ≠ x₁)
    (hy₁ : ∀ a, ι a ≠ y₁) (h_adj : ∀ (a : Fin (2 * r - 2)) (v : V), G.Adj (ι a) v ↔
      (v = x₁ ∧ a.1 = 0) ∨ (v = y₁ ∧ a.1 + 1 = 2 * r - 2) ∨
      ∃ b, v = ι b ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)) :
    (∃ s : ℤˣ, β (strandNbr r x₁ ι false) = ((s : ℤ) : ℝ) * β x₁) ∧
    (∃ s : ℤˣ, β (strandNbr r y₁ ι true) = ((s : ℤ) : ℝ) * β y₁) ∧
    (β x₁ = 0 → β y₁ = 0 → ∀ a : Fin (2 * r - 2), β (ι a) = 0) := by
  let ιr : Fin (2 * r - 2) → V := fun a ↦ ι ⟨2 * r - 3 - a.1, by omega⟩
  have hbwd (j : ℕ) (hj : 2 * j < 2 * r - 2) :
      ∃ s : ℤˣ, β (ι ⟨2 * j, hj⟩) = ((s : ℤ) : ℝ) * β y₁ := by
    have hidx : 2 * (r - 2 - j) + 1 < 2 * r - 2 := by omega
    rcases theta_strand_odd hβ y₁ x₁ ιr (fun a b h ↦ by have := Fin.mk.inj (hι h); ext; omega)
      (fun _ ↦ hy₁ _) (fun a v ↦ by
        rw [h_adj]; constructor
        · rintro (⟨rfl, h0⟩ | ⟨rfl, hl⟩ | ⟨b, rfl, hb⟩)
          exacts [.inr (.inl ⟨rfl, by dsimp at h0; omega⟩), .inl ⟨rfl, by dsimp at hl; omega⟩,
            .inr (.inr ⟨⟨2 * r - 3 - b.1, by omega⟩,
              by dsimp [ιr]; congr 2; ext; dsimp; omega, by dsimp at hb ⊢; omega⟩)]
        · rintro (⟨rfl, h0⟩ | ⟨rfl, hl⟩ | ⟨b, rfl, hb⟩)
          exacts [.inr (.inl ⟨rfl, by dsimp; omega⟩), .inl ⟨rfl, by dsimp; omega⟩,
            .inr (.inr ⟨⟨2 * r - 3 - b.1, by omega⟩, rfl, by dsimp at hb ⊢; omega⟩)])
      (r - 2 - j) hidx with ⟨s, hs⟩
    exact ⟨s, by rwa [show ι ⟨2 * j, hj⟩ = ιr ⟨2 * (r - 2 - j) + 1, hidx⟩ by
      dsimp [ιr]; congr 1; ext; dsimp; omega]⟩
  refine ⟨?_, ?_, fun hbx hby a ↦ ?_⟩
  · dsimp [strandNbr]; split_ifs with hr2
    · rcases theta_strand_odd hβ x₁ y₁ ι hι hx₁ h_adj (r - 2) (by omega) with ⟨s, hs⟩
      exact ⟨s, by simp only [Bool.cond_false]; convert hs using 3; ext; dsimp; omega⟩
    · exact ⟨1, by simp⟩
  · dsimp [strandNbr]; split_ifs with hr2
    · simpa [Bool.cond_true] using hbwd 0 (by omega)
    · exact ⟨1, by simp⟩
  · rcases Nat.even_or_odd' a.1 with ⟨j, hj | hj⟩
    · have hj' : 2 * j < 2 * r - 2 := by have := a.2; omega
      rcases hbwd j hj' with ⟨s, hs⟩
      rw [show a = ⟨2 * j, hj'⟩ from Fin.ext hj, hs, hby, mul_zero]
    · have hj' : 2 * j + 1 < 2 * r - 2 := by have := a.2; omega
      rcases theta_strand_odd hβ x₁ y₁ ι hι hx₁ h_adj j hj' with ⟨s, hs⟩
      rw [show a = ⟨2 * j + 1, hj'⟩ from Fin.ext hj, hs, hbx, mul_zero]

private lemma ker_pole_three {V : Type*} [Fintype V] {G : SimpleGraph V} {σ : Sym2 V → ℤˣ}
    {β : V → ℝ} (hβ : β ∈ LinearMap.ker (signedAdjLin G σ)) {p q t₁ t₂ t₃ : V}
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) (ha1 : G.Adj p t₁) (ha2 : G.Adj p t₂)
    (ha3 : G.Adj p t₃) (hN : ∀ v, G.Adj p v → v = t₁ ∨ v = t₂ ∨ v = t₃) {r₁ r₂ r₃ : ℤˣ}
    (hr1 : β t₁ = ((r₁ : ℤ) : ℝ) * β q) (hr2 : β t₂ = ((r₂ : ℤ) : ℝ) * β q)
    (hr3 : β t₃ = ((r₃ : ℤ) : ℝ) * β q) : β q = 0 := by
  classical
  have heq := congrFun hβ p
  rw [Pi.zero_apply, signedAdjLin_apply, ← Finset.sum_subset (Finset.subset_univ {t₁, t₂, t₃})
    (fun v _ hv ↦ by rw [signedAdjMatrix_apply_of_not_adj (mt (fun h ↦ by simpa using hN v h) hv),
      zero_mul]), Finset.sum_insert (fun hm ↦ ((Finset.mem_insert.mp hm).elim h12
      fun hm' ↦ h13 (Finset.mem_singleton.mp hm'))), Finset.sum_pair h23,
    signedAdjMatrix_apply_of_adj ha1, signedAdjMatrix_apply_of_adj ha2,
    signedAdjMatrix_apply_of_adj ha3, hr1, hr2, hr3] at heq
  have hmul : ((((σ s(p, t₁) * r₁ : ℤˣ) : ℤ) : ℝ) + (((σ s(p, t₂) * r₂ : ℤˣ) : ℤ) : ℝ) +
      (((σ s(p, t₃) * r₃ : ℤˣ) : ℤ) : ℝ)) * β q = 0 := by push_cast; linear_combination heq
  refine (mul_eq_zero.mp hmul).resolve_left ?_
  rcases Int.units_eq_one_or (σ s(p, t₁) * r₁) with c1 | c1 <;>
    rcases Int.units_eq_one_or (σ s(p, t₂) * r₂) with c2 | c2 <;>
    rcases Int.units_eq_one_or (σ s(p, t₃) * r₃) with c3 | c3
  all_goals rw [c1, c2, c3]; norm_num

/-- Lemma 3.5 (`le:3.5`): Every signed even theta graph $(\theta(2m, 2k, 2l), \sigma)$ with
$m, k, l \ge 1$ and at most one of $m, k, l$ equal to $1$ is nonsingular. -/
theorem lemma_3_5 {m k l : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hOne : ¬ (m = 1 ∧ k = 1) ∧ ¬ (m = 1 ∧ l = 1) ∧ ¬ (k = 1 ∧ l = 1))
    (σ : Sym2 (ThetaVert (2 * m) (2 * k) (2 * l)) → ℤˣ) :
    IsNonsingular (thetaGraph (2 * m) (2 * k) (2 * l)) σ := by
  classical
  rw [isNonsingular_iff_ker_eq_bot, Submodule.eq_bot_iff]; intro β hβ
  rcases hOne with ⟨hmk, hml, hkl⟩
  let V := ThetaVert (2 * m) (2 * k) (2 * l); let G := thetaGraph (2 * m) (2 * k) (2 * l)
  let x₁ : V := .inl 0; let y₁ : V := .inl 1
  let ι₁ : Fin (2 * m - 2) → V := fun a ↦ .inr (.inl a)
  let ι₂ : Fin (2 * k - 2) → V := fun a ↦ .inr (.inr (.inl a))
  let ι₃ : Fin (2 * l - 2) → V := fun a ↦ .inr (.inr (.inr a))
  rcases strand_summary hβ x₁ y₁ ι₁ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h))
    (by simp [ι₁, x₁]) (by simp [ι₁, y₁]) (fun a v ↦ by
      rcases v with i | (_ | _ | _); · fin_cases i <;> simp [ι₁, x₁, y₁, thetaGraph_adj]
      all_goals simp [ι₁, thetaGraph_adj]) with ⟨⟨s₁, hs₁⟩, ⟨t₁, ht₁⟩, hz₁⟩
  rcases strand_summary hβ x₁ y₁ ι₂ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h)))
    (by simp [ι₂, x₁]) (by simp [ι₂, y₁]) (fun a v ↦ by
      rcases v with i | (_ | _ | _); · fin_cases i <;> simp [ι₂, x₁, y₁, thetaGraph_adj]
      all_goals simp [ι₂, thetaGraph_adj]) with ⟨⟨s₂, hs₂⟩, ⟨t₂, ht₂⟩, hz₂⟩
  rcases strand_summary hβ x₁ y₁ ι₃ (fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))
    (by simp [ι₃, x₁]) (by simp [ι₃, y₁]) (fun a v ↦ by
      rcases v with i | (_ | _ | _); · fin_cases i <;> simp [ι₃, x₁, y₁, thetaGraph_adj]
      all_goals simp [ι₃, thetaGraph_adj]) with ⟨⟨s₃, hs₃⟩, ⟨t₃, ht₃⟩, hz₃⟩
  have hpole : ∀ (p q : Fin 2) (_ : p ≠ q) (iz : Bool)
      (_ : (p = 0 ∧ q = 1 ∧ iz = true) ∨ (p = 1 ∧ q = 0 ∧ iz = false)) (r₁ r₂ r₃ : ℤˣ)
      (_ : β (strandNbr m (.inl q) ι₁ iz) = ((r₁ : ℤ) : ℝ) * β (.inl q))
      (_ : β (strandNbr k (.inl q) ι₂ iz) = ((r₂ : ℤ) : ℝ) * β (.inl q))
      (_ : β (strandNbr l (.inl q) ι₃ iz) = ((r₃ : ℤ) : ℝ) * β (.inl q)), β (.inl q) = 0 := by
    intro p q hpq iz hiz r₁ r₂ r₃ hr1 hr2 hr3
    have hne : ∀ {rₐ r_b} {ιₐ : Fin (2 * rₐ - 2) → V} {ι_b : Fin (2 * r_b - 2) → V},
        (∀ a b, ιₐ a ≠ ι_b b) → (∀ a, ιₐ a ≠ .inl q) → (∀ b, ι_b b ≠ .inl q) →
        ¬ (rₐ = 1 ∧ r_b = 1) → 1 ≤ rₐ → 1 ≤ r_b →
        strandNbr rₐ (.inl q) ιₐ iz ≠ strandNbr r_b (.inl q) ι_b iz := by
      intro rₐ r_b ιₐ ι_b hab hqa hqb hr _ _; dsimp [strandNbr]; split_ifs
      exacts [hab _ _, hqa _, (hqb _).symm, fun _ ↦ hr ⟨by omega, by omega⟩]
    have hstr : ∀ {r} {a : Fin (2 * r - 2)}, (p = 0 ∧ a.1 = 0) ∨ (p = 1 ∧ a.1 + 1 = 2 * r - 2) →
        a = cond iz ⟨0, by have := a.2; omega⟩ ⟨2 * r - 3, by have := a.2; omega⟩ := by
      intro r a hv; ext; rcases hiz with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases hv with ⟨h0, ha⟩ | ⟨h1, ha⟩
      exacts [by simp [ha], by simp at h1, by simp at h0, by simp; omega]
    refine ker_pole_three hβ (p := .inl p)
      (hne (ιₐ := ι₁) (ι_b := ι₂) (by rintro _ _ ⟨⟩) (by rintro _ ⟨⟩) (by rintro _ ⟨⟩) hmk hm hk)
      (hne (ιₐ := ι₁) (ι_b := ι₃) (by rintro _ _ ⟨⟩) (by rintro _ ⟨⟩) (by rintro _ ⟨⟩) hml hm hl)
      (hne (ιₐ := ι₂) (ι_b := ι₃) (by rintro _ _ ⟨⟩) (by rintro _ ⟨⟩) (by rintro _ ⟨⟩) hkl hk hl)
      ?_ ?_ ?_ (fun v hv ↦ by
        change G.Adj (.inl p) v at hv; rw [thetaGraph_adj] at hv; rcases v with i | (a | a | a)
        · have hiq : i = q := by fin_cases p <;> fin_cases q <;> fin_cases i <;>
            first | rfl | exact (hpq rfl).elim | exact (hv.2 rfl).elim
          subst hiq; rcases hv.1 with h2 | h2 | h2
          exacts [.inl (by simp [strandNbr, show ¬ 2 ≤ m by omega]),
            .inr (.inl (by simp [strandNbr, show ¬ 2 ≤ k by omega])),
            .inr (.inr (by simp [strandNbr, show ¬ 2 ≤ l by omega]))]
        · simp only [thetaStrandAdj_inl_inr] at hv
          exact .inl (by simp [strandNbr, show 2 ≤ m by have := a.2; omega, ι₁, hstr hv])
        · simp only [thetaStrandAdj_inl_inr] at hv
          exact .inr (.inl (by simp [strandNbr, show 2 ≤ k by have := a.2; omega, ι₂, hstr hv]))
        · simp only [thetaStrandAdj_inl_inr] at hv
          exact .inr (.inr (by simp [strandNbr, show 2 ≤ l by have := a.2; omega, ι₃, hstr hv])))
      hr1 hr2 hr3
    all_goals rcases hiz with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      dsimp [strandNbr, G, ι₁, ι₂, ι₃] <;> split_ifs <;> rw [thetaGraph_adj] <;> simp <;> omega
  have hβx₁ : β x₁ = 0 := hpole 1 0 (by decide) false (.inr ⟨rfl, rfl, rfl⟩) _ _ _ hs₁ hs₂ hs₃
  have hβy₁ : β y₁ = 0 := hpole 0 1 (by decide) true (.inl ⟨rfl, rfl, rfl⟩) _ _ _ ht₁ ht₂ ht₃
  ext v; rw [Pi.zero_apply]; rcases v with i | (a | a | a)
  · fin_cases i <;> [exact hβx₁; exact hβy₁]
  exacts [hz₁ hβx₁ hβy₁ a, hz₂ hβx₁ hβy₁ a, hz₃ hβx₁ hβy₁ a]

/-- Explicit rank formula for signed even theta graphs $(\theta(2m, 2k, 2l), \sigma)$. -/
theorem signedRank_thetaGraph_even {m k l : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hOne : ¬ (m = 1 ∧ k = 1) ∧ ¬ (m = 1 ∧ l = 1) ∧ ¬ (k = 1 ∧ l = 1))
    (σ : Sym2 (ThetaVert (2 * m) (2 * k) (2 * l)) → ℤˣ) :
    signedRank (thetaGraph (2 * m) (2 * k) (2 * l)) σ = 2 * m + 2 * k + 2 * l - 4 := by
  have hrk := (isNonsingular_iff_signedRank_eq_card _ _).mp (lemma_3_5 hm hk hl hOne σ)
  have hcard : Fintype.card (ThetaVert (2 * m) (2 * k) (2 * l)) = 2 * m + 2 * k + 2 * l - 4 := by
    change Fintype.card (Fin 2 ⊕ Fin (2 * m - 2) ⊕ Fin (2 * k - 2) ⊕ Fin (2 * l - 2)) = _
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  exact hrk.trans hcard

end Lemma35

/-! ### 2. Switching Invariance of `AllCyclesOfLengthUnbalanced` and Cycle/Kernel Helpers -/

section CycleSwitching

private lemma walkSign_switching_aux {V W : Type*} {G₁ : SimpleGraph V} {σ₁ : Sym2 V → ℤˣ}
    {G₂ : SimpleGraph W} {σ₂ : Sym2 W → ℤˣ} (e : G₁ ≃g G₂) (χ : V → ℤˣ)
    (hχ : ∀ ⦃x y : V⦄, G₁.Adj x y → σ₂ s(e x, e y) = χ x * σ₁ s(x, y) * χ y)
    {x y : V} (p : G₁.Walk x y) : walkSign σ₂ (p.map e.toHom) = χ x * walkSign σ₁ p * χ y := by
  induction p with
  | nil => simp [walkSign_nil]
  | @cons a b c hab q ih =>
    simp only [Walk.map_cons, walkSign_cons]; change σ₂ s(e a, e b) * _ = _
    rw [hχ hab, ih]; rcases Int.units_eq_one_or (χ b) with hb | hb <;> simp [hb] <;> ac_rfl

private lemma allCyclesOfLengthUnbalanced_of_isSwitchingEquiv {V W : Type*}
    {G₁ : SimpleGraph V} {σ₁ : Sym2 V → ℤˣ} {G₂ : SimpleGraph W} {σ₂ : Sym2 W → ℤˣ}
    (h : IsSwitchingEquiv G₁ σ₁ G₂ σ₂) {k : ℕ}
    (h₂ : AllCyclesOfLengthUnbalanced G₂ σ₂ k) : AllCyclesOfLengthUnbalanced G₁ σ₁ k := by
  rw [isSwitchingEquiv_def] at h; rcases h with ⟨e, χ, hχ⟩
  rw [allCyclesOfLengthUnbalanced_def] at h₂ ⊢; intro u c hc hlen
  have hw := h₂ (c.map e.toHom) (hc.map e.injective) (by simpa using hlen)
  rw [walkSign_switching_aux e χ hχ c] at hw
  rcases Int.units_eq_one_or (χ u) with hu | hu <;> simpa [hu] using hw

/-- Switching equivalence preserves `AllCyclesOfLengthUnbalanced`. -/
theorem IsSwitchingEquiv.allCyclesOfLengthUnbalanced_iff {V W : Type*}
    {G₁ : SimpleGraph V} {σ₁ : Sym2 V → ℤˣ} {G₂ : SimpleGraph W} {σ₂ : Sym2 W → ℤˣ}
    (h : IsSwitchingEquiv G₁ σ₁ G₂ σ₂) (k : ℕ) :
    AllCyclesOfLengthUnbalanced G₁ σ₁ k ↔ AllCyclesOfLengthUnbalanced G₂ σ₂ k :=
  ⟨allCyclesOfLengthUnbalanced_of_isSwitchingEquiv h.symm,
   allCyclesOfLengthUnbalanced_of_isSwitchingEquiv h⟩

private lemma cycle_edges_two {V : Type*} {G : SimpleGraph V} {u x : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hx : x ∈ c.support) :
    ∃ a b : V, a ≠ b ∧ G.Adj x a ∧ G.Adj x b ∧ s(x, a) ∈ c.edges ∧ s(x, b) ∈ c.edges ∧
      ∀ v : V, s(x, v) ∈ c.edges → v = a ∨ v = b := by
  classical
  have at0 : ∀ {y} (w : G.Walk y y), w.IsCycle → ∃ a b : V, a ≠ b ∧ G.Adj y a ∧ G.Adj y b ∧
      s(y, a) ∈ w.edges ∧ s(y, b) ∈ w.edges ∧ ∀ v, s(y, v) ∈ w.edges → v = a ∨ v = b := by
    intro y w hw; cases w with
    | nil => exact (hw.ne_nil rfl).elim
    | @cons _ a _ h₁ p =>
      have hl : 2 ≤ p.length := by
        have := hw.three_le_length; rw [Walk.length_cons] at this; omega
      have hpr : p.reverse.IsPath := by simpa [Walk.tail_cons] using hw.isPath_tail.reverse
      cases hp : p.reverse with
      | nil =>
        have h := congrArg Walk.length hp; rw [Walk.length_reverse, Walk.length_nil] at h; omega
      | @cons _ b _ h₂ q =>
        have hbm : s(y, b) ∈ p.edges := by
          rw [← List.mem_reverse, ← Walk.edges_reverse, hp]; exact .head _
        have hn := hw.edges_nodup; rw [Walk.edges_cons, List.nodup_cons] at hn
        refine ⟨a, b, fun h ↦ hn.1 (h ▸ hbm), h₁, h₂, .head _, .tail _ hbm, fun v hv ↦ ?_⟩
        rw [Walk.edges_cons, List.mem_cons] at hv; rcases hv with h | h
        · rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨hy, _⟩; exacts [.inl rfl, (h₁.ne hy).elim]
        · right
          have hv' : s(y, v) ∈ p.reverse.edges := by rwa [Walk.edges_reverse, List.mem_reverse]
          rw [hp, Walk.edges_cons, List.mem_cons] at hv'; rcases hv' with h | h
          · rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨hy, _⟩; exacts [rfl, (h₂.ne hy).elim]
          · have hs := hpr.support_nodup; rw [hp, Walk.support_cons, List.nodup_cons] at hs
            exact (hs.1 (q.fst_mem_support_of_mem_edges h)).elim
  rcases at0 (c.rotate x hx) (hc.rotate hx) with ⟨a, b, hne, h1, h2, m1, m2, hall⟩
  exact ⟨a, b, hne, h1, h2, (c.rotate_edges x hx).mem_iff.mp m1,
    (c.rotate_edges x hx).mem_iff.mp m2, fun v hv ↦ hall v ((c.rotate_edges x hx).mem_iff.mpr hv)⟩

private lemma deg3_constraints {V : Type*} {G : SimpleGraph V} {u x w₁ w₂ w₃ : V}
    {c : G.Walk u u} (hc : c.IsCycle) (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (hN : ∀ y, G.Adj x y → y = w₁ ∨ y = w₂ ∨ y = w₃) :
    ¬ (s(x, w₁) ∈ c.edges ∧ s(x, w₂) ∈ c.edges ∧ s(x, w₃) ∈ c.edges) ∧
    (s(x, w₁) ∈ c.edges → s(x, w₂) ∈ c.edges ∨ s(x, w₃) ∈ c.edges) ∧
    (s(x, w₂) ∈ c.edges → s(x, w₁) ∈ c.edges ∨ s(x, w₃) ∈ c.edges) ∧
    (s(x, w₃) ∈ c.edges → s(x, w₁) ∈ c.edges ∨ s(x, w₂) ∈ c.edges) := by
  have step : ∀ {a b d}, s(x, a) ∈ c.edges → (∀ y, G.Adj x y → y = a ∨ y = b ∨ y = d) →
      s(x, b) ∈ c.edges ∨ s(x, d) ∈ c.edges := fun ha hNa ↦ by
    rcases cycle_edges_two hc (c.fst_mem_support_of_mem_edges ha) with
      ⟨v₁, v₂, hne, h1, h2, m1, m2, _⟩
    rcases hNa v₁ h1 with rfl | rfl | rfl
    · rcases hNa v₂ h2 with rfl | rfl | rfl; exacts [(hne rfl).elim, .inl m2, .inr m2]
    exacts [.inl m1, .inr m1]
  refine ⟨fun ⟨e1, e2, e3⟩ ↦ ?_, fun h ↦ step h hN,
    fun h ↦ step h (fun y hy ↦ by rcases hN y hy with rfl | rfl | rfl <;> simp),
    fun h ↦ step h (fun y hy ↦ by rcases hN y hy with rfl | rfl | rfl <;> simp)⟩
  rcases cycle_edges_two hc (c.fst_mem_support_of_mem_edges e1) with ⟨_, _, _, _, _, _, _, hv⟩
  rcases hv w₁ e1 with rfl | rfl <;> rcases hv w₂ e2 with h2 | h2 <;>
    rcases hv w₃ e3 with h3 | h3 <;>
    first | exact h12 h2.symm | exact h13 h3.symm | exact h23 (h2.trans h3.symm)

private lemma deg2_link {V : Type*} {G : SimpleGraph V} {u x a b : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hN : ∀ y, G.Adj x y → y = a ∨ y = b) :
    s(x, b) ∈ c.edges ↔ s(a, x) ∈ c.edges := by
  have step : ∀ {p q}, s(x, p) ∈ c.edges → (∀ y, G.Adj x y → y = p ∨ y = q) →
      s(x, q) ∈ c.edges := fun hp hN' ↦ by
    rcases cycle_edges_two hc (c.fst_mem_support_of_mem_edges hp) with
      ⟨v₁, v₂, hne, h1, h2, m1, m2, _⟩
    rcases hN' v₁ h1 with rfl | rfl <;> rcases hN' v₂ h2 with rfl | rfl
    exacts [(hne rfl).elim, m2, m1, (hne rfl).elim]
  rw [Sym2.eq_swap (a := a) (b := x)]
  exact ⟨fun hb ↦ step hb fun y hy ↦ (hN y hy).symm, fun ha ↦ step ha hN⟩

private lemma deg2_chain4 {V : Type*} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (a x₁ x₂ x₃ b : V) (h1 : ∀ y, G.Adj x₁ y → y = a ∨ y = x₂)
    (h2 : ∀ y, G.Adj x₂ y → y = x₁ ∨ y = x₃) (h3 : ∀ y, G.Adj x₃ y → y = x₂ ∨ y = b) :
    ∀ e ∈ [s(a, x₁), s(x₁, x₂), s(x₂, x₃), s(x₃, b)], e ∈ c.edges ↔ s(a, x₁) ∈ c.edges := by
  have e12 := deg2_link hc h1; have e23 := deg2_link hc h2; have e3b := deg2_link hc h3
  intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  exacts [Iff.rfl, e12, e23.trans e12, e3b.trans (e23.trans e12)]

private def iterP {α : Type*} (f : α → α) : ℕ → α → α
  | 0, x => x | k + 1, x => iterP f k (f x)

private lemma connected_of_parent {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)}
    (p : Fin n → Fin n) (hp : ∀ v : Fin n, v ≠ 0 → G.Adj (p v) v)
    (h0 : ∀ v : Fin n, iterP p n v = 0) : G.Connected := by
  have go : ∀ k (u : Fin n), iterP p k u = 0 → G.Reachable 0 u := fun k ↦ by
    induction k with
    | zero => exact fun u hu ↦ hu ▸ .rfl
    | succ k ih =>
      intro u hu; by_cases hu0 : u = 0; · exact hu0 ▸ .rfl
      · exact (ih (p u) hu).trans (Adj.reachable (hp u hu0))
  rw [connected_iff_exists_forall_reachable]; exact ⟨0, fun v ↦ go n v (h0 v)⟩

private lemma mem_ker_iff_adjL {n : ℕ} {G : SimpleGraph (Fin n)} (σ : Sym2 (Fin n) → ℤˣ)
    (adjL : Fin n → List (Fin n)) (hnod : ∀ u, (adjL u).Nodup)
    (hadj : ∀ u v, G.Adj u v ↔ v ∈ adjL u) (x : Fin n → ℝ) :
    x ∈ LinearMap.ker (signedAdjLin G σ) ↔
      ∀ u : Fin n, ((adjL u).map fun v ↦ ((σ s(u, v) : ℤ) : ℝ) * x v).sum = 0 := by
  classical
  have heq (u : Fin n) :
      signedAdjLin G σ x u = ((adjL u).map fun v ↦ ((σ s(u, v) : ℤ) : ℝ) * x v).sum := by
    rw [signedAdjLin_apply, ← Finset.sum_subset (Finset.subset_univ (adjL u).toFinset)
      (fun v _ hv ↦ by
        rw [signedAdjMatrix_apply_of_not_adj (mt (hadj u v).mp (by simpa using hv)), zero_mul]),
      List.sum_toFinset _ (hnod u)]
    exact congrArg List.sum (List.map_congr_left fun v hv ↦ by
      rw [signedAdjMatrix_apply_of_adj ((hadj u v).mpr hv)])
  simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, heq]

private lemma signedRank_ne_of_ker_pair {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : Sym2 V → ℤˣ} {k : ℕ} (hk : k < Fintype.card V - 2) (i j : V)
    (h : ∀ x : V → ℝ, x ∈ LinearMap.ker (signedAdjLin G σ) → x i = 0 → x j = 0 → x = 0) :
    signedRank G σ ≠ k := by
  let f : LinearMap.ker (signedAdjLin G σ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x ↦ ![x.1 i, x.1 j], map_add' := fun _ _ ↦ by ext a; fin_cases a <;> rfl
      map_smul' := fun _ _ ↦ by ext a; fin_cases a <;> rfl }
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact fun x hx ↦ Subtype.ext (h x.1 x.2 (congrFun hx 0) (congrFun hx 1))
  have hfin : signedNullity G σ ≤ 2 := by
    rw [signedNullity_def]
    simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hf
  have hrn := signedRank_add_signedNullity G σ; omega

private lemma signedRank_eq_sub_of_coords {n k : ℕ} {G : SimpleGraph (Fin n)}
    {σ : Sym2 (Fin n) → ℤˣ} (hk : k ≤ n) (coords : Fin k → Fin n)
    (invF : (Fin k → ℝ) → Fin n → ℝ) (hinv : ∀ f, invF f ∈ LinearMap.ker (signedAdjLin G σ))
    (hl : ∀ x, x ∈ LinearMap.ker (signedAdjLin G σ) → invF (fun i ↦ x (coords i)) = x)
    (hr : ∀ f i, invF f (coords i) = f i) : signedRank G σ = n - k := by
  let e : LinearMap.ker (signedAdjLin G σ) ≃ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun x i ↦ x.1 (coords i), invFun := fun f ↦ ⟨invF f, hinv f⟩
      left_inv := fun x ↦ Subtype.ext (hl x.1 x.2), right_inv := fun f ↦ funext (hr f)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hfin : signedNullity G σ = k := by
    rw [signedNullity_def, e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hrn := signedRank_add_signedNullity G σ; simp only [Fintype.card_fin] at hrn; omega

private lemma iso_switching_eq {V W : Type*} {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    (e : G₁ ≃g G₂) (σ : Sym2 V → ℤˣ) : IsSwitchingEquiv G₁ σ G₂ (fun ed ↦ σ (ed.map e.symm)) := by
  rw [isSwitchingEquiv_def]; exact ⟨e, fun _ ↦ 1, fun u v _ ↦ by
    change σ (Sym2.map e.symm (Sym2.map e s(u, v))) = _; rw [Sym2.map_map]; simp⟩

private lemma perm_of_subset_nodup {α : Type*} {l₁ l₂ : List α} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (h12 : ∀ a ∈ l₁, a ∈ l₂) (h21 : ∀ a ∈ l₂, a ∈ l₁) : List.Perm l₁ l₂ := by
  classical exact (List.subperm_of_subset h₁ h12).antisymm (List.subperm_of_subset h₂ h21)

private lemma cycle_theta3_edges_perm {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (sa sb sc : List (Sym2 V)) (ea eb ec : Sym2 V)
    (hnod : (sa ++ sb ++ sc).Nodup) (hall : ∀ e ∈ c.edges, e ∈ sa ∨ e ∈ sb ∨ e ∈ sc)
    (hsa : ∀ e ∈ sa, e ∈ c.edges ↔ ea ∈ c.edges) (hsb : ∀ e ∈ sb, e ∈ c.edges ↔ eb ∈ c.edges)
    (hsc : ∀ e ∈ sc, e ∈ c.edges ↔ ec ∈ c.edges)
    (h3 : ¬ (ea ∈ c.edges ∧ eb ∈ c.edges ∧ ec ∈ c.edges) ∧
      (ea ∈ c.edges → eb ∈ c.edges ∨ ec ∈ c.edges) ∧
      (eb ∈ c.edges → ea ∈ c.edges ∨ ec ∈ c.edges) ∧
      (ec ∈ c.edges → ea ∈ c.edges ∨ eb ∈ c.edges)) :
    List.Perm (sa ++ sb) c.edges ∨ List.Perm (sc ++ sb) c.edges ∨
      List.Perm (sa ++ sc) c.edges := by
  have mk2 : ∀ {s₁ s₂ s₃ : List (Sym2 V)} {e₁ e₂ e₃}, (s₁ ++ s₂).Nodup →
      (∀ e ∈ s₁, e ∈ c.edges ↔ e₁ ∈ c.edges) → (∀ e ∈ s₂, e ∈ c.edges ↔ e₂ ∈ c.edges) →
      (∀ e ∈ s₃, e ∈ c.edges ↔ e₃ ∈ c.edges) → (∀ e ∈ c.edges, e ∈ s₁ ∨ e ∈ s₂ ∨ e ∈ s₃) →
      e₁ ∈ c.edges → e₂ ∈ c.edges → e₃ ∉ c.edges → List.Perm (s₁ ++ s₂) c.edges :=
    fun h12 hs1 hs2 hs3 hmem he1 he2 he3 ↦ perm_of_subset_nodup h12 hc.edges_nodup
      (fun e he ↦ (List.mem_append.mp he).elim
        (fun h ↦ (hs1 e h).mpr he1) (fun h ↦ (hs2 e h).mpr he2))
      (fun e he ↦ by rcases hmem e he with h|h|h; exacts [List.mem_append_left _ h,
        List.mem_append_right _ h, absurd ((hs3 e h).mp he) he3])
  have hnod' : (sa ++ (sb ++ sc)).Nodup := by simpa [List.append_assoc] using hnod
  have hor : ea ∈ c.edges ∨ eb ∈ c.edges ∨ ec ∈ c.edges := by
    cases c with | nil => exact (hc.ne_nil rfl).elim | cons hadj p =>
      rcases hall _ (.head _) with h | h | h
      exacts [.inl ((hsa _ h).mp (.head _)), .inr (.inl ((hsb _ h).mp (.head _))),
        .inr (.inr ((hsc _ h).mp (.head _)))]
  by_cases ha : ea ∈ c.edges <;> by_cases hb : eb ∈ c.edges <;> by_cases hce : ec ∈ c.edges
  · exact absurd ⟨ha, hb, hce⟩ h3.1
  · exact .inl (mk2 (hnod.sublist (List.sublist_append_left _ _)) hsa hsb hsc hall ha hb hce)
  · exact .inr (.inr (mk2 (hnod'.sublist ((List.Sublist.refl sa).append
      (List.sublist_append_right _ _))) hsa hsc hsb
      (fun e he ↦ by rcases hall e he with h|h|h; exacts [.inl h, .inr (.inr h), .inr (.inl h)])
      ha hce hb))
  · exact ((h3.2.1 ha).elim hb hce).elim
  · exact .inr (.inl (mk2 (List.perm_append_comm.nodup_iff.mp
      (hnod'.sublist (List.sublist_append_right _ _))) hsc hsb hsa
      (fun e he ↦ by rcases hall e he with h|h|h; exacts [.inr (.inr h), .inr (.inl h), .inl h])
      hce hb ha))
  exacts [((h3.2.2.1 hb).elim ha hce).elim, ((h3.2.2.2 hce).elim ha hb).elim,
    (hor.elim ha (fun h ↦ h.elim hb hce)).elim]

private def graphOfPairs {n : ℕ} (E : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private instance instDecRelGraphOfPairs {n : ℕ} {E : List (Fin n × Fin n)} :
    DecidableRel (graphOfPairs E).Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

private lemma mem_edges_of_adj_list {n : ℕ} (G : SimpleGraph (Fin n)) (E : List (Fin n × Fin n))
    (hE : ∀ x y : Fin n, G.Adj x y → (x, y) ∈ E ∨ (y, x) ∈ E) {u : Fin n} (c : G.Walk u u)
    (e : Sym2 (Fin n)) (he : e ∈ c.edges) : e ∈ E.map fun p ↦ s(p.1, p.2) := by
  induction e using Sym2.ind with | _ x y =>
    rcases hE x y (c.adj_of_mem_edges he) with hm | hm
    exacts [List.mem_map.mpr ⟨(x, y), hm, rfl⟩, List.mem_map.mpr ⟨(y, x), hm, Sym2.eq_swap⟩]

private def adjChain {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : List (Fin n) → Bool
  | a :: b :: t => decide (G.Adj a b) && adjChain G (b :: t)
  | _ => true

private lemma mkPath_chain {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (u : Fin n) :
    ∀ (a : Fin n) (l : List (Fin n)), adjChain G (a :: (l ++ [u])) = true →
    (a :: (l ++ [u])).Nodup → ∃ p : G.Walk a u, p.support = a :: (l ++ [u]) ∧
      p.edges = ((a :: l).zip (l ++ [u])).map fun q ↦ s(q.1, q.2)
  | a, [], hadj, _ => by
    simp only [List.nil_append, adjChain, Bool.and_true, decide_eq_true_eq] at hadj
    exact ⟨Walk.cons hadj .nil, rfl, rfl⟩
  | a, b :: t, hadj, hnod => by
    simp only [List.cons_append, adjChain, Bool.and_eq_true, decide_eq_true_eq] at hadj
    rw [List.cons_append, List.nodup_cons] at hnod
    obtain ⟨p, hp1, hp2⟩ := mkPath_chain u b t hadj.2 hnod.2
    exact ⟨Walk.cons hadj.1 p, by simp [hp1], by simp [hp2]⟩

private lemma has_cycle_list {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (u : Fin n) (l : List (Fin n)) (hok : (adjChain G (u :: (l ++ [u])) &&
      decide (u :: l).Nodup && decide (3 ≤ (u :: l).length)) = true) :
    ∃ c : G.Walk u u, c.IsCycle ∧ c.length = (u :: l).length ∧
      c.edges = ((u :: l).zip (l ++ [u])).map fun q ↦ s(q.1, q.2) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; rcases hok with ⟨⟨hadj, hnod⟩, hlen⟩
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> try (simp at hlen; done)
  change (decide (G.Adj u a) && adjChain G (a :: ((b :: t) ++ [u]))) = true at hadj
  rw [Bool.and_eq_true, decide_eq_true_eq] at hadj
  have hnod' : (a :: ((b :: t) ++ [u])).Nodup := by
    simpa using (List.perm_append_comm (l₁ := [u]) (l₂ := a :: b :: t)).nodup_iff.mp hnod
  rw [List.nodup_cons] at hnod
  obtain ⟨p, hp1, hp2⟩ := mkPath_chain u a (b :: t) hadj.2 hnod'
  refine ⟨.cons hadj.1 p,
    (Walk.cons_isCycle_iff _ hadj.1).mpr ⟨Walk.IsPath.mk' (by rwa [hp1]), ?_⟩,
    by have := p.length_support; rw [hp1] at this; simp at this ⊢; omega, by simp [hp2]⟩
  intro hm; rw [hp2, List.mem_map] at hm; rcases hm with ⟨⟨x, y⟩, hxy, heq⟩
  have hx := (List.of_mem_zip hxy).1; rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
  · exact hnod.1 hx
  · rw [List.cons_append, List.zip_cons_cons, List.mem_cons] at hxy; rcases hxy with h | h
    · exact hnod.1 (by rcases Prod.mk.inj h with ⟨_, rfl⟩; simp)
    · exact (List.nodup_cons.mp hnod.2).1 (List.of_mem_zip h).1

private lemma switching_symm_pair {V : Type*} {G : SimpleGraph V} (σ σ' : Sym2 V → ℤˣ)
    (χ : V → ℤˣ) (E : List (V × V)) (hG : ∀ u v, G.Adj u v → (u, v) ∈ E ∨ (v, u) ∈ E)
    (hd : ∀ p ∈ E, σ' s(p.1, p.2) = χ p.1 * σ s(p.1, p.2) * χ p.2) :
    IsSwitchingEquiv G σ G σ' := by
  rw [isSwitchingEquiv_def]; refine ⟨Iso.refl, χ, fun u v huv ↦ ?_⟩
  rcases hG u v huv with h | h
  · exact hd (u, v) h
  · have h' := hd (v, u) h; dsimp only at h'
    change σ' s(u, v) = χ u * σ s(u, v) * χ v
    rw [Sym2.eq_swap (a := u) (b := v), h', Sym2.eq_swap (a := v) (b := u)]; ac_rfl

private def canon2 {n : ℕ} (e₁ e₂ : Sym2 (Fin n)) (s₁ s₃ : ℤˣ) (e : Sym2 (Fin n)) : ℤˣ :=
  if e = e₁ then s₁ else if e = e₂ then s₃ else 1

private lemma unit_sq (z : ℤˣ) : z * z = 1 := by
  rcases Int.units_eq_one_or z with rfl | rfl <;> rfl

private lemma sw_step {a b : ℤˣ} (h : b = 1) : (1 : ℤˣ) = a * b * a := by
  rw [h, mul_one, unit_sq]

private lemma sw_mul_cancel (a b : ℤˣ) : a * b * (a * b) = 1 := unit_sq _

end CycleSwitching

/-! ### 3. $\theta(5, 3, 5)$ and $\theta(5, 5, 5)$: Connectedness, Girth, and Lemma 3.6(a) -/

section SpecialThetas

private def edges535 : List (Fin 9 × Fin 9) :=
  [(0, 2), (2, 3), (3, 4), (4, 1), (0, 5), (5, 1), (0, 6), (6, 7), (7, 8), (8, 1)]

private def adjL535 : Fin 9 → List (Fin 9) :=
  ![[2, 5, 6], [4, 5, 8], [0, 3], [2, 4], [3, 1], [0, 1], [0, 7], [6, 8], [7, 1]]

private abbrev graph535 : SimpleGraph (Fin 9) := graphOfPairs edges535

private def iso535 : thetaGraph 5 3 5 ≃g graph535 where
  toFun
    | .inl 0 => 0 | .inl 1 => 1 | .inr (.inl a) => ⟨a.1 + 2, by omega⟩
    | .inr (.inr (.inl 0)) => 5 | .inr (.inr (.inr a)) => ⟨a.1 + 6, by omega⟩
  invFun := ![.inl 0, .inl 1, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2),
    .inr (.inr (.inl 0)), .inr (.inr (.inr 0)), .inr (.inr (.inr 1)), .inr (.inr (.inr 2))]
  left_inv x := by
    rcases x with i | (a | a | a) <;> [fin_cases i; fin_cases a; fin_cases a; fin_cases a] <;> rfl
  right_inv u := by fin_cases u <;> rfl
  map_rel_iff' {x y} := by
    rcases x with i | (a | a | a) <;> rcases y with j | (b | b | b) <;> (try fin_cases i) <;>
      (try fin_cases a) <;> (try fin_cases j) <;> (try fin_cases b) <;>
      simp only [thetaGraph_adj, thetaStrandAdj_inl_inr, thetaStrandAdj_inr_inl,
        thetaStrandAdj_inr_inr] <;> decide

/-- `thetaGraph 5 3 5` is connected. -/
theorem thetaGraph_535_connected : (thetaGraph 5 3 5).Connected := iso535.connected_iff.mpr
  (connected_of_parent ![0, 5, 0, 2, 3, 0, 0, 6, 7] (by decide) (by decide))

/-- `thetaGraph 5 3 5` is not acyclic. -/
theorem thetaGraph_535_not_isAcyclic : ¬ (thetaGraph 5 3 5).IsAcyclic := fun h ↦ by
  obtain ⟨c, hc, _, _⟩ := has_cycle_list (G := graph535) 0 [2, 3, 4, 1, 5] (by decide)
  exact h (c.map iso535.symm.toHom) (hc.map iso535.symm.injective)

private lemma cycle535_edges_perm {u : Fin 9} {c : graph535.Walk u u} (hc : c.IsCycle) :
    let sa : List (Sym2 (Fin 9)) := [s(0, 2), s(2, 3), s(3, 4), s(4, 1)]
    let sb : List (Sym2 (Fin 9)) := [s(0, 5), s(5, 1)]
    let sc : List (Sym2 (Fin 9)) := [s(0, 6), s(6, 7), s(7, 8), s(8, 1)]
    List.Perm (sa ++ sb) c.edges ∨ List.Perm (sc ++ sb) c.edges ∨ List.Perm (sa ++ sc) c.edges :=
  cycle_theta3_edges_perm hc [s(0, 2), s(2, 3), s(3, 4), s(4, 1)] [s(0, 5), s(5, 1)]
    [s(0, 6), s(6, 7), s(7, 8), s(8, 1)] s(0, 2) s(0, 5) s(0, 6) (by decide)
    (fun e he ↦ by
      simpa [edges535, or_assoc] using mem_edges_of_adj_list graph535 edges535
        (fun _ _ h ↦ h.2) c e he)
    (deg2_chain4 hc 0 2 3 4 1 (by decide) (by decide) (by decide))
    (fun e he ↦ by
      have h5 := deg2_link hc (x := (5 : Fin 9)) (a := 0) (b := 1) (by decide)
      rcases (by simpa using he : e = s(0, 5) ∨ e = s(5, 1)) with rfl | rfl; exacts [Iff.rfl, h5])
    (deg2_chain4 hc 0 6 7 8 1 (by decide) (by decide) (by decide))
    (deg3_constraints hc (x := (0 : Fin 9)) (w₁ := 2) (w₂ := 5) (w₃ := 6)
      (by decide) (by decide) (by decide) (by decide))

/-- The girth of `thetaGraph 5 3 5` is `6`. -/
theorem thetaGraph_535_girth : (thetaGraph 5 3 5).girth = 6 := by
  rw [iso535.girth_eq]
  obtain ⟨c0, hc0, hl0, _⟩ := has_cycle_list (G := graph535) 0 [2, 3, 4, 1, 5] (by decide)
  refine le_antisymm (hc0.girth_le_length.trans hl0.le) ?_
  rcases exists_girth_eq_length.mpr (fun h ↦ h c0 hc0) with ⟨u, c, hc, hl⟩
  rw [hl, ← Walk.length_edges c]
  rcases cycle535_edges_perm hc with hp | hp | hp <;> exact le_trans (by decide) hp.length_eq.le

private abbrev canon535 := canon2 (n := 9) s(4, 1) s(8, 1)

/-- Lemma 3.6(a) for $\theta(5, 3, 5)$ (`le:3.6`): $r(\theta(5, 3, 5), \sigma) = 6$ if and only
if both $6$-cycles in $(\theta(5, 3, 5), \sigma)$ are unbalanced. -/
theorem lemma_3_6_a_535 (σ : Sym2 (ThetaVert 5 3 5) → ℤˣ) :
    signedRank (thetaGraph 5 3 5) σ = 6 ↔ AllCyclesOfLengthUnbalanced (thetaGraph 5 3 5) σ 6 := by
  let σ₀ : Sym2 (Fin 9) → ℤˣ := fun ed ↦ σ (ed.map iso535.symm)
  let χ : Fin 9 → ℤˣ := ![1, σ₀ s(0, 5) * σ₀ s(5, 1), σ₀ s(0, 2), σ₀ s(0, 2) * σ₀ s(2, 3),
    σ₀ s(0, 2) * σ₀ s(2, 3) * σ₀ s(3, 4), σ₀ s(0, 5), σ₀ s(0, 6), σ₀ s(0, 6) * σ₀ s(6, 7),
    σ₀ s(0, 6) * σ₀ s(6, 7) * σ₀ s(7, 8)]
  let s₁ := χ 4 * σ₀ s(4, 1) * χ 1; let s₃ := χ 8 * σ₀ s(8, 1) * χ 1
  have h1 : IsSwitchingEquiv graph535 σ₀ graph535 (canon535 s₁ s₃) :=
    switching_symm_pair σ₀ _ χ edges535 (fun _ _ h ↦ h.2) fun p hp ↦ by
      simp only [edges535, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [canon535, canon2, Sym2.eq_iff, Fin.reduceEq, and_self, and_true,
        or_self, ite_true, ite_false]
      all_goals first
        | rfl
        | (dsimp only [χ]; simp [Sym2.eq_swap])
  have hsw := (iso_switching_eq iso535 σ).trans h1
  rw [hsw.signedRank_eq, hsw.allCyclesOfLengthUnbalanced_iff 6, allCyclesOfLengthUnbalanced_def]
  have eqns {a b : ℤˣ} {x : Fin 9 → ℝ}
      (hx : x ∈ LinearMap.ker (signedAdjLin graph535 (canon535 a b))) :
      x 1 = -x 0 ∧ x 3 = -x 0 ∧ x 4 = -x 2 ∧ x 7 = -x 0 ∧ x 8 = -x 6 ∧
      x 2 + x 5 + x 6 = 0 ∧ ((a : ℤ) : ℝ) * x 4 + x 5 + ((b : ℤ) : ℝ) * x 8 = 0 ∧
      x 3 + ((a : ℤ) : ℝ) * x 1 = 0 ∧ x 7 + ((b : ℤ) : ℝ) * x 1 = 0 := by
    have hk := (mem_ker_iff_adjL _ adjL535 (by decide) (by decide) x).mp hx
    have e0 := hk 0; have e1 := hk 1; have e2 := hk 2; have e3 := hk 3; have e4 := hk 4
    have e5 := hk 5; have e6 := hk 6; have e7 := hk 7; have e8 := hk 8
    simp [adjL535, canon535, canon2] at e0 e1 e2 e3 e4 e5 e6 e7 e8
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
  by_cases hs : s₁ = -1 ∧ s₃ = -1
  · rcases hs with ⟨h1, h3⟩; rw [h1, h3]; refine ⟨fun _ u c hc hlen ↦ ?_, fun _ ↦ ?_⟩
    · rcases cycle535_edges_perm hc with hp | hp | hp
      · simp [walkSign_def, (hp.map _).prod_eq.symm, canon535, canon2]
      · simp [walkSign_def, (hp.map _).prod_eq.symm, canon535, canon2]
      · have hle := hp.length_eq; rw [Walk.length_edges] at hle; simp at hle; omega
    · exact signedRank_eq_sub_of_coords (by decide) ![0, 2, 5]
        (fun f ↦ ![f 0, -f 0, f 1, -f 0, -f 1, f 2, -f 1 - f 2, -f 0, f 1 + f 2])
        (fun f ↦ (mem_ker_iff_adjL _ adjL535 (by decide) (by decide) _).mpr fun u ↦ by
          fin_cases u <;> simp [adjL535, canon535, canon2])
        (fun x hx ↦ by
          rcases eqns hx with ⟨a1, a3, a4, a7, a8, a5, _, _, _⟩
          ext u; fin_cases u <;> simp <;> linarith)
        (fun f i ↦ by fin_cases i <;> rfl)
  · suffices signedRank graph535 (canon535 s₁ s₃) ≠ 6 ∧ ¬ (∀ ⦃u⦄ (c : graph535.Walk u u),
        c.IsCycle → c.length = 6 → walkSign (canon535 s₁ s₃) c = -1)
      from ⟨fun h ↦ (this.1 h).elim, fun h ↦ (this.2 h).elim⟩
    rcases Int.units_eq_one_or s₁ with h1 | h1
    · rw [h1]
      refine ⟨signedRank_ne_of_ker_pair (by decide) 2 6 fun x hx hi hj ↦ ?_, fun hAll ↦ ?_⟩
      · rcases eqns hx with ⟨a1, a3, a4, a7, a8, a5, _, a31, _⟩
        simp at a31; ext u; fin_cases u <;> simp <;> linarith
      · obtain ⟨c, hc, hl, he⟩ := has_cycle_list (G := graph535) 0 [2, 3, 4, 1, 5] (by decide)
        have hw := hAll c hc hl; simp [walkSign_def, he, canon535, canon2] at hw
    · have h3 : s₃ = 1 := (Int.units_eq_one_or s₃).resolve_right fun h ↦ hs ⟨h1, h⟩; rw [h1, h3]
      refine ⟨signedRank_ne_of_ker_pair (by decide) 0 2 fun x hx hi hj ↦ ?_, fun hAll ↦ ?_⟩
      · rcases eqns hx with ⟨a1, a3, a4, a7, a8, a5, a13, _, _⟩
        simp at a13; ext u; fin_cases u <;> simp <;> linarith
      · obtain ⟨c, hc, hl, he⟩ := has_cycle_list (G := graph535) 0 [6, 7, 8, 1, 5] (by decide)
        have hw := hAll c hc hl; simp [walkSign_def, he, canon535, canon2] at hw

private def edges555 : List (Fin 11 × Fin 11) :=
  [(0, 2), (2, 3), (3, 4), (4, 1), (0, 5), (5, 6), (6, 7), (7, 1), (0, 8), (8, 9),
    (9, 10), (10, 1)]

private def adjL555 : Fin 11 → List (Fin 11) :=
  ![[2, 5, 8], [4, 7, 10], [0, 3], [2, 4], [3, 1], [0, 6], [5, 7], [6, 1], [0, 9],
    [8, 10], [9, 1]]

private abbrev graph555 : SimpleGraph (Fin 11) := graphOfPairs edges555

private def iso555 : thetaGraph 5 5 5 ≃g graph555 where
  toFun
    | .inl 0 => 0 | .inl 1 => 1 | .inr (.inl a) => ⟨a.1 + 2, by omega⟩
    | .inr (.inr (.inl a)) => ⟨a.1 + 5, by omega⟩ | .inr (.inr (.inr a)) => ⟨a.1 + 8, by omega⟩
  invFun := ![.inl 0, .inl 1, .inr (.inl 0), .inr (.inl 1), .inr (.inl 2),
    .inr (.inr (.inl 0)), .inr (.inr (.inl 1)), .inr (.inr (.inl 2)),
    .inr (.inr (.inr 0)), .inr (.inr (.inr 1)), .inr (.inr (.inr 2))]
  left_inv x := by
    rcases x with i | (a | a | a) <;> [fin_cases i; fin_cases a; fin_cases a; fin_cases a] <;> rfl
  right_inv u := by fin_cases u <;> rfl
  map_rel_iff' {x y} := by
    rcases x with i | (a | a | a) <;> rcases y with j | (b | b | b) <;> (try fin_cases i) <;>
      (try fin_cases a) <;> (try fin_cases j) <;> (try fin_cases b) <;>
      simp only [thetaGraph_adj, thetaStrandAdj_inl_inr, thetaStrandAdj_inr_inl,
        thetaStrandAdj_inr_inr] <;> decide

/-- `thetaGraph 5 5 5` is connected. -/
theorem thetaGraph_555_connected : (thetaGraph 5 5 5).Connected := iso555.connected_iff.mpr
  (connected_of_parent ![0, 7, 0, 2, 3, 0, 5, 6, 0, 8, 9] (by decide) (by decide))

/-- `thetaGraph 5 5 5` is not acyclic. -/
theorem thetaGraph_555_not_isAcyclic : ¬ (thetaGraph 5 5 5).IsAcyclic := fun h ↦ by
  obtain ⟨c, hc, _, _⟩ := has_cycle_list (G := graph555) 0 [2, 3, 4, 1, 7, 6, 5] (by decide)
  exact h (c.map iso555.symm.toHom) (hc.map iso555.symm.injective)

/-- The girth of `thetaGraph 5 5 5` is `8`. -/
theorem thetaGraph_555_girth : (thetaGraph 5 5 5).girth = 8 := by
  rw [iso555.girth_eq]
  obtain ⟨c0, hc0, hl0, _⟩ := has_cycle_list (G := graph555) 0 [2, 3, 4, 1, 7, 6, 5] (by decide)
  refine le_antisymm (hc0.girth_le_length.trans hl0.le) ?_
  rcases exists_girth_eq_length.mpr (fun h ↦ h c0 hc0) with ⟨u, c, hc, hl⟩
  rw [hl, ← Walk.length_edges c]
  have hp := cycle_theta3_edges_perm hc
    [s(0, 2), s(2, 3), s(3, 4), s(4, 1)] [s(0, 5), s(5, 6), s(6, 7), s(7, 1)]
    [s(0, 8), s(8, 9), s(9, 10), s(10, 1)] s(0, 2) s(0, 5) s(0, 8) (by decide)
    (fun e he ↦ by
      simpa [edges555, or_assoc] using mem_edges_of_adj_list graph555 edges555
        (fun _ _ h ↦ h.2) c e he)
    (deg2_chain4 hc 0 2 3 4 1 (by decide) (by decide) (by decide))
    (deg2_chain4 hc 0 5 6 7 1 (by decide) (by decide) (by decide))
    (deg2_chain4 hc 0 8 9 10 1 (by decide) (by decide) (by decide))
    (deg3_constraints hc (x := (0 : Fin 11)) (w₁ := 2) (w₂ := 5) (w₃ := 8)
      (by decide) (by decide) (by decide) (by decide))
  rcases hp with h | h | h <;> exact le_trans (by decide) h.length_eq.le

private abbrev canon555 := canon2 (n := 11) s(4, 1) s(10, 1)

/-- Lemma 3.6(a) for $\theta(5, 5, 5)$ (`le:3.6`): $r(\theta(5, 5, 5), \sigma) = 8$ if and only
if $(\theta(5, 5, 5), \sigma)$ is balanced. -/
theorem lemma_3_6_a_555 (σ : Sym2 (ThetaVert 5 5 5) → ℤˣ) :
    signedRank (thetaGraph 5 5 5) σ = 8 ↔ IsSignedBalanced (thetaGraph 5 5 5) σ := by
  let σ₀ : Sym2 (Fin 11) → ℤˣ := fun ed ↦ σ (ed.map iso555.symm)
  let χ : Fin 11 → ℤˣ := ![1, σ₀ s(0, 5) * σ₀ s(5, 6) * σ₀ s(6, 7) * σ₀ s(7, 1), σ₀ s(0, 2),
    σ₀ s(0, 2) * σ₀ s(2, 3), σ₀ s(0, 2) * σ₀ s(2, 3) * σ₀ s(3, 4), σ₀ s(0, 5),
    σ₀ s(0, 5) * σ₀ s(5, 6), σ₀ s(0, 5) * σ₀ s(5, 6) * σ₀ s(6, 7), σ₀ s(0, 8),
    σ₀ s(0, 8) * σ₀ s(8, 9), σ₀ s(0, 8) * σ₀ s(8, 9) * σ₀ s(9, 10)]
  let s₁ := χ 4 * σ₀ s(4, 1) * χ 1; let s₃ := χ 10 * σ₀ s(10, 1) * χ 1
  have h1 : IsSwitchingEquiv graph555 σ₀ graph555 (canon555 s₁ s₃) :=
    switching_symm_pair σ₀ _ χ edges555 (fun _ _ h ↦ h.2) fun p hp ↦ by
      simp only [edges555, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [canon555, canon2, Sym2.eq_iff, Fin.reduceEq, and_self, and_true,
        or_self, ite_true, ite_false]
      all_goals first
        | rfl
        | (dsimp only [χ]; simp [Sym2.eq_swap])
  have hsw := (iso_switching_eq iso555 σ).trans h1
  rw [hsw.signedRank_eq, hsw.isSignedBalanced_iff]
  have eqns {a b : ℤˣ} {x : Fin 11 → ℝ}
      (hx : x ∈ LinearMap.ker (signedAdjLin graph555 (canon555 a b))) :
      x 1 = x 0 ∧ x 3 = -x 0 ∧ x 4 = -x 2 ∧ x 6 = -x 0 ∧ x 7 = -x 5 ∧ x 9 = -x 0 ∧
      x 10 = -x 8 ∧ x 2 + x 5 + x 8 = 0 ∧ x 3 + ((a : ℤ) : ℝ) * x 1 = 0 ∧
      x 9 + ((b : ℤ) : ℝ) * x 1 = 0 := by
    have hk := (mem_ker_iff_adjL _ adjL555 (by decide) (by decide) x).mp hx
    have e0 := hk 0; have e2 := hk 2; have e3 := hk 3; have e4 := hk 4; have e5 := hk 5
    have e6 := hk 6; have e7 := hk 7; have e8 := hk 8; have e9 := hk 9; have e10 := hk 10
    simp [adjL555, canon555, canon2] at e0 e2 e3 e4 e5 e6 e7 e8 e9 e10
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith⟩
  by_cases hs : s₁ = 1 ∧ s₃ = 1
  · rcases hs with ⟨h1, h3⟩; rw [h1, h3]
    refine ⟨fun _ ↦ (isSignedBalanced_iff_exists_coloring _ _).mpr ⟨fun _ ↦ 1, fun _ _ _ ↦ by
      simp [canon555, canon2]⟩, fun _ ↦ ?_⟩
    exact signedRank_eq_sub_of_coords (by decide) ![0, 2, 5]
      (fun f ↦ ![f 0, f 0, f 1, -f 0, -f 1, f 2, -f 0, -f 2, -f 1 - f 2, -f 0, f 1 + f 2])
      (fun f ↦ (mem_ker_iff_adjL _ adjL555 (by decide) (by decide) _).mpr fun u ↦ by
        fin_cases u <;> simp [adjL555, canon555, canon2])
      (fun x hx ↦ by
        rcases eqns hx with ⟨a1, a3, a4, a6, a7, a9, a10, a0, _, _⟩
        ext u; fin_cases u <;> simp <;> linarith)
      (fun f i ↦ by fin_cases i <;> rfl)
  · suffices signedRank graph555 (canon555 s₁ s₃) ≠ 8 ∧
        ¬ IsSignedBalanced graph555 (canon555 s₁ s₃)
      from ⟨fun h ↦ (this.1 h).elim, fun h ↦ (this.2 h).elim⟩
    have hne : ∀ {a b}, (a = -1 ∨ b = -1) → signedRank graph555 (canon555 a b) ≠ 8 :=
      fun hab ↦ signedRank_ne_of_ker_pair (by decide) 2 5 fun x hx hi hj ↦ by
        rcases eqns hx with ⟨a1, a3, a4, a6, a7, a9, a10, a0, a31, a91⟩
        rcases hab with rfl | rfl <;> simp at a31 a91 <;>
          (ext u; fin_cases u <;> simp <;> linarith)
    rcases Int.units_eq_one_or s₃ with h3 | h3
    · have h1 : s₁ = -1 := (Int.units_eq_one_or s₁).resolve_left fun h1 ↦ hs ⟨h1, h3⟩
      rw [h1, h3]; refine ⟨hne (.inl rfl), fun hbal ↦ ?_⟩; rw [isSignedBalanced_def] at hbal
      obtain ⟨c, hc, _, he⟩ := has_cycle_list (G := graph555) 0 [2, 3, 4, 1, 7, 6, 5] (by decide)
      have hw := hbal c hc; simp [walkSign_def, he, canon555, canon2] at hw
    · rw [h3]; refine ⟨hne (.inr rfl), fun hbal ↦ ?_⟩; rw [isSignedBalanced_def] at hbal
      obtain ⟨c, hc, _, he⟩ := has_cycle_list (G := graph555) 0 [8, 9, 10, 1, 7, 6, 5] (by decide)
      have hw := hbal c hc; simp [walkSign_def, he, canon555, canon2] at hw

end SpecialThetas

/-! ### 4. Tricyclic $T_1$: Connectedness, Girth $6$, and Lemma 3.6(b) -/

section SpecialT1

private def edgesT1 : List (Fin 10 × Fin 10) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 6), (6, 9), (2, 7), (7, 9), (4, 8), (8, 9)]

private def adjLT1 : Fin 10 → List (Fin 10) :=
  ![[1, 5, 6], [0, 2], [1, 3, 7], [2, 4], [3, 5, 8], [4, 0], [0, 9], [2, 9], [4, 9], [6, 7, 8]]

/-- `tricyclicT1` is connected. -/
theorem tricyclicT1_connected : tricyclicT1.Connected :=
  connected_of_parent ![0, 0, 1, 2, 3, 4, 0, 2, 4, 6] (by decide) (by decide)

/-- `tricyclicT1` is not acyclic. -/
theorem tricyclicT1_not_isAcyclic : ¬ tricyclicT1.IsAcyclic := fun h ↦ by
  obtain ⟨c, hc, _, _⟩ := has_cycle_list (G := tricyclicT1) 0 [1, 2, 3, 4, 5] (by decide)
  exact h c hc

private lemma t1_prop_cases {A B C D E F : Prop}
    (h0 : ¬ (A ∧ C ∧ D) ∧ (A → C ∨ D) ∧ (C → A ∨ D) ∧ (D → A ∨ C))
    (h2 : ¬ (A ∧ B ∧ E) ∧ (A → B ∨ E) ∧ (B → A ∨ E) ∧ (E → A ∨ B))
    (h4 : ¬ (B ∧ C ∧ F) ∧ (B → C ∨ F) ∧ (C → B ∨ F) ∧ (F → B ∨ C))
    (h9 : ¬ (D ∧ E ∧ F) ∧ (D → E ∨ F) ∧ (E → D ∨ F) ∧ (F → D ∨ E))
    (hne : A ∨ B ∨ C ∨ D ∨ E ∨ F) :
    (A ∧ B ∧ C ∧ ¬D ∧ ¬E ∧ ¬F) ∨ (A ∧ ¬B ∧ ¬C ∧ D ∧ E ∧ ¬F) ∨
    (¬A ∧ B ∧ ¬C ∧ ¬D ∧ E ∧ F) ∨ (¬A ∧ ¬B ∧ C ∧ D ∧ ¬E ∧ F) ∨
    (A ∧ C ∧ E ∧ F) ∨ (A ∧ B ∧ D ∧ F) ∨ (B ∧ C ∧ D ∧ E) := by
  by_cases ha : A
  · rcases h2.2.1 ha with hb | he
    · have hne' : ¬E := fun he ↦ h2.1 ⟨ha, hb, he⟩; rcases h4.2.1 hb with hc | hf
      · exact .inl ⟨ha, hb, hc, fun hd ↦ h0.1 ⟨ha, hc, hd⟩, hne', fun hf ↦ h4.1 ⟨hb, hc, hf⟩⟩
      · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨ha, hb,
          (h0.2.1 ha).resolve_left (fun hc ↦ h4.1 ⟨hb, hc, hf⟩), hf⟩)))))
    · have hnb : ¬B := fun hb ↦ h2.1 ⟨ha, hb, he⟩; rcases h9.2.2.1 he with hd | hf
      · have hnc : ¬C := fun hc ↦ h0.1 ⟨ha, hc, hd⟩
        exact .inr (.inl ⟨ha, hnb, hnc, hd, he, fun hf ↦ (h4.2.2.2 hf).elim hnb hnc⟩)
      · exact .inr (.inr (.inr (.inr (.inl ⟨ha, (h4.2.2.2 hf).resolve_left hnb, he, hf⟩))))
  · by_cases hb : B
    · have he : E := (h2.2.2.1 hb).resolve_left ha; by_cases hc : C
      · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨hb, hc, (h0.2.2.1 hc).resolve_left ha, he⟩)))))
      · have hf : F := (h4.2.1 hb).resolve_left hc
        exact .inr (.inr (.inl ⟨ha, hb, hc, fun hd ↦ hc ((h0.2.2.2 hd).resolve_left ha), he, hf⟩))
    · have hne' : ¬E := fun he ↦ ha ((h2.2.2.2 he).resolve_right hb)
      have hcd : C ↔ D := ⟨fun hc ↦ (h0.2.2.1 hc).resolve_left ha,
        fun hd ↦ (h0.2.2.2 hd).resolve_left ha⟩
      have hc : C := by
        rcases hne with h | h | h | h | h | h
        exacts [(ha h).elim, (hb h).elim, h, hcd.mpr h,
          (hne' h).elim, (h4.2.2.2 h).resolve_left hb]
      exact .inr (.inr (.inr (.inl ⟨ha, hb, hc, hcd.mp hc, hne', (h4.2.2.1 hc).resolve_left hb⟩)))

private lemma cycleT1_len_ge_and_six {u : Fin 10} {c : tricyclicT1.Walk u u} (hc : c.IsCycle) :
    6 ≤ c.edges.length ∧ (c.edges.length = 6 →
      List.Perm [s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 5), s(5, 0)] c.edges ∨
      List.Perm [s(0, 1), s(1, 2), s(0, 6), s(6, 9), s(2, 7), s(7, 9)] c.edges ∨
      List.Perm [s(2, 3), s(3, 4), s(2, 7), s(7, 9), s(4, 8), s(8, 9)] c.edges ∨
      List.Perm [s(4, 5), s(5, 0), s(0, 6), s(6, 9), s(4, 8), s(8, 9)] c.edges) := by
  let S : Fin 6 → List (Sym2 (Fin 10)) := ![[s(0, 1), s(1, 2)], [s(2, 3), s(3, 4)],
    [s(4, 5), s(5, 0)], [s(0, 6), s(6, 9)], [s(2, 7), s(7, 9)], [s(4, 8), s(8, 9)]]
  let P (i : Fin 6) : Prop :=
    (![s(0, 1), s(2, 3), s(4, 5), s(0, 6), s(2, 7), s(4, 8)] i) ∈ c.edges
  have h1 := deg2_link hc (x := (1 : Fin 10)) (a := 0) (b := 2) (by decide)
  have h3 := deg2_link hc (x := (3 : Fin 10)) (a := 2) (b := 4) (by decide)
  have h5 := deg2_link hc (x := (5 : Fin 10)) (a := 4) (b := 0) (by decide)
  have h6 := deg2_link hc (x := (6 : Fin 10)) (a := 0) (b := 9) (by decide)
  have h7 := deg2_link hc (x := (7 : Fin 10)) (a := 2) (b := 9) (by decide)
  have h8 := deg2_link hc (x := (8 : Fin 10)) (a := 4) (b := 9) (by decide)
  have hS : ∀ (i : Fin 6), ∀ e ∈ S i, e ∈ c.edges ↔ P i := fun i e he ↦ by
    fin_cases i <;> rcases (by simpa [S] using he : _) with rfl | rfl <;>
      first | exact Iff.rfl | exact h1 | exact h3 | exact h5 | exact h6 | exact h7 | exact h8
  have hmem : ∀ e ∈ c.edges, ∃ i : Fin 6, e ∈ S i := fun e he ↦
    (by decide : ∀ e ∈ edgesT1.map fun p ↦ s(p.1, p.2), ∃ i : Fin 6, e ∈ S i) e
      (mem_edges_of_adj_list tricyclicT1 edgesT1 (by decide) c e he)
  have d3 (x w₁ w₂ w₃ : Fin 10) (i₁ i₂ i₃ : Fin 6) (h12 : w₁ ≠ w₂ := by decide)
      (h13 : w₁ ≠ w₃ := by decide) (h23 : w₂ ≠ w₃ := by decide)
      (hN : ∀ y, tricyclicT1.Adj x y → y = w₁ ∨ y = w₂ ∨ y = w₃ := by decide)
      (m1 : s(x, w₁) ∈ S i₁ := by decide) (m2 : s(x, w₂) ∈ S i₂ := by decide)
      (m3 : s(x, w₃) ∈ S i₃ := by decide) :
      ¬ (P i₁ ∧ P i₂ ∧ P i₃) ∧ (P i₁ → P i₂ ∨ P i₃) ∧
      (P i₂ → P i₁ ∨ P i₃) ∧ (P i₃ → P i₁ ∨ P i₂) := by
    have hd := deg3_constraints hc h12 h13 h23 hN
    simp only [hS i₁ _ m1, hS i₂ _ m2, hS i₃ _ m3] at hd; exact hd
  have hne : P 0 ∨ P 1 ∨ P 2 ∨ P 3 ∨ P 4 ∨ P 5 := by
    cases c with | nil => exact (hc.ne_nil rfl).elim | cons hadj p =>
      obtain ⟨m, hm⟩ := hmem _ (.head _); have hm' := (hS m _ hm).mp (.head _)
      fin_cases m; exacts [.inl hm', .inr (.inl hm'), .inr (.inr (.inl hm')),
        .inr (.inr (.inr (.inl hm'))), .inr (.inr (.inr (.inr (.inl hm')))),
        .inr (.inr (.inr (.inr (.inr hm'))))]
  have hlen2 : ∀ m : Fin 6, (S m).length = 2 := fun m ↦ by fin_cases m <;> rfl
  have mk6 : ∀ (i j k : Fin 6), (S i ++ S j ++ S k).Nodup → P i → P j → P k →
      (∀ m, m ≠ i → m ≠ j → m ≠ k → ¬ P m) → 6 ≤ c.edges.length ∧
        List.Perm (S i ++ S j ++ S k) c.edges := fun i j k hn pi pj pk hnot ↦ by
    have hp := perm_of_subset_nodup hn hc.edges_nodup
      (fun e he ↦ by
        simp only [List.mem_append] at he; rcases he with (h | h) | h
        exacts [(hS i e h).mpr pi, (hS j e h).mpr pj, (hS k e h).mpr pk])
      (fun e he ↦ by
        obtain ⟨m, hm⟩ := hmem e he; have hpm := (hS m e hm).mp he
        by_cases h1 : m = i; · exact List.mem_append_left _ (List.mem_append_left _ (h1 ▸ hm))
        · by_cases h2 : m = j; · exact List.mem_append_left _ (List.mem_append_right _ (h2 ▸ hm))
          · by_cases h3 : m = k; · exact List.mem_append_right _ (h3 ▸ hm)
            · exact absurd hpm (hnot m h1 h2 h3))
    exact ⟨by rw [← hp.length_eq]; simp [List.length_append, hlen2], hp⟩
  have mk8 : ∀ (i j k l : Fin 6), (S i ++ S j ++ S k ++ S l).Nodup → P i → P j → P k → P l →
      6 ≤ c.edges.length ∧ (c.edges.length = 6 → False) := fun i j k l hn pi pj pk pl ↦ by
    classical
    have hle := (List.subperm_of_subset hn fun e he ↦ by
      simp only [List.mem_append] at he; rcases he with ((h | h) | h) | h
      exacts [(hS i e h).mpr pi, (hS j e h).mpr pj, (hS k e h).mpr pk,
        (hS l e h).mpr pl]).length_le
    simp only [List.length_append, hlen2] at hle; omega
  rcases t1_prop_cases (d3 0 1 5 6 0 2 3) (d3 2 1 3 7 0 1 4)
    (d3 4 3 5 8 1 2 5) (d3 9 6 7 8 3 4 5) hne with
    ⟨a, b, d, na, nb, nc⟩ | ⟨a, nb, nc, d, e, nf⟩ | ⟨na, b, nc, nd, e, f⟩ |
      ⟨na, nb, d, e, nf, g⟩ | ⟨a, d, e, f⟩ | ⟨a, b, d, f⟩ | ⟨b, d, e, f⟩
  · have hp := mk6 0 1 2 (by decide) a b d fun m h0 h1 h2 ↦ by
      fin_cases m; exacts [(h0 rfl).elim, (h1 rfl).elim, (h2 rfl).elim, na, nb, nc]
    exact ⟨hp.1, fun _ ↦ .inl hp.2⟩
  · have hp := mk6 0 3 4 (by decide) a d e fun m h0 h1 h2 ↦ by
      fin_cases m; exacts [(h0 rfl).elim, nb, nc, (h1 rfl).elim, (h2 rfl).elim, nf]
    exact ⟨hp.1, fun _ ↦ .inr (.inl hp.2)⟩
  · have hp := mk6 1 4 5 (by decide) b e f fun m h0 h1 h2 ↦ by
      fin_cases m; exacts [na, (h0 rfl).elim, nc, nd, (h1 rfl).elim, (h2 rfl).elim]
    exact ⟨hp.1, fun _ ↦ .inr (.inr (.inl hp.2))⟩
  · have hp := mk6 2 3 5 (by decide) d e g fun m h0 h1 h2 ↦ by
      fin_cases m; exacts [na, nb, (h0 rfl).elim, (h1 rfl).elim, nf, (h2 rfl).elim]
    exact ⟨hp.1, fun _ ↦ .inr (.inr (.inr hp.2))⟩
  · have hg := mk8 0 2 4 5 (by decide) a d e f; exact ⟨hg.1, fun h6 ↦ (hg.2 h6).elim⟩
  · have hg := mk8 0 1 3 5 (by decide) a b d f; exact ⟨hg.1, fun h6 ↦ (hg.2 h6).elim⟩
  · have hg := mk8 1 2 3 4 (by decide) b d e f; exact ⟨hg.1, fun h6 ↦ (hg.2 h6).elim⟩

/-- The girth of `tricyclicT1` is `6`. -/
theorem tricyclicT1_girth : tricyclicT1.girth = 6 := by
  obtain ⟨c0, hc0, hl0, _⟩ := has_cycle_list (G := tricyclicT1) 0 [1, 2, 3, 4, 5] (by decide)
  refine le_antisymm (hc0.girth_le_length.trans hl0.le) ?_
  rcases exists_girth_eq_length.mpr tricyclicT1_not_isAcyclic with ⟨u, c, hc, hlen⟩
  rw [hlen, ← Walk.length_edges c]; exact (cycleT1_len_ge_and_six hc).1

private def canonT1 (s₁ s₂ s₃ : ℤˣ) (e : Sym2 (Fin 10)) : ℤˣ :=
  if e = s(5, 0) then s₁ else if e = s(2, 7) then s₂ else if e = s(8, 9) then s₃ else 1

/-- Lemma 3.6(b) (`le:3.6`): $r(T_1, \sigma) = 6$ if and only if every $6$-cycle in
$(T_1, \sigma)$ is unbalanced. -/
theorem lemma_3_6_b (σ : Sym2 (Fin 10) → ℤˣ) :
    signedRank tricyclicT1 σ = 6 ↔ AllCyclesOfLengthUnbalanced tricyclicT1 σ 6 := by
  let χ : Fin 10 → ℤˣ := ![1, σ s(0, 1), σ s(0, 1) * σ s(1, 2),
    σ s(0, 1) * σ s(1, 2) * σ s(2, 3), σ s(0, 1) * σ s(1, 2) * σ s(2, 3) * σ s(3, 4),
    σ s(0, 1) * σ s(1, 2) * σ s(2, 3) * σ s(3, 4) * σ s(4, 5), σ s(0, 6),
    σ s(0, 6) * σ s(6, 9) * σ s(7, 9),
    σ s(0, 1) * σ s(1, 2) * σ s(2, 3) * σ s(3, 4) * σ s(4, 8), σ s(0, 6) * σ s(6, 9)]
  let s₁ := χ 5 * σ s(5, 0) * χ 0; let s₂ := χ 2 * σ s(2, 7) * χ 7; let s₃ := χ 8 * σ s(8, 9) * χ 9
  have hsw : IsSwitchingEquiv tricyclicT1 σ tricyclicT1 (canonT1 s₁ s₂ s₃) :=
    switching_symm_pair σ _ χ edgesT1 (by decide) fun p hp ↦ by
      simp only [edgesT1, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp only [canonT1, Sym2.eq_iff, Fin.reduceEq, and_self, and_true, and_false,
        or_self, ite_true, ite_false]
      all_goals first
        | rfl
        | (dsimp only [χ]; simp only [Fin.isValue, Matrix.cons_val]
           first
           | exact (unit_sq _).symm
           | (rcases Int.units_eq_one_or (σ s(0, 6)) with ha | ha <;>
              rcases Int.units_eq_one_or (σ s(6, 9)) with hb | hb <;>
              rcases Int.units_eq_one_or (σ s(7, 9)) with hc | hc <;> simp [ha, hb, hc]))
  rw [hsw.signedRank_eq, hsw.allCyclesOfLengthUnbalanced_iff 6, allCyclesOfLengthUnbalanced_def]
  have eqns {a b d : ℤˣ} {x : Fin 10 → ℝ}
      (hx : x ∈ LinearMap.ker (signedAdjLin tricyclicT1 (canonT1 a b d))) :
      x 2 = -x 0 ∧ x 4 = x 0 ∧ x 9 = -x 0 ∧ x 1 + ((a : ℤ) : ℝ) * x 5 + x 6 = 0 ∧
      x 1 + x 3 + ((b : ℤ) : ℝ) * x 7 = 0 ∧ x 3 + x 5 + x 8 = 0 ∧ x 4 + ((a : ℤ) : ℝ) * x 0 = 0 ∧
      ((b : ℤ) : ℝ) * x 2 + x 9 = 0 ∧ x 4 + ((d : ℤ) : ℝ) * x 9 = 0 ∧
      x 6 + x 7 + ((d : ℤ) : ℝ) * x 8 = 0 := by
    have hk := (mem_ker_iff_adjL _ adjLT1 (by decide) (by decide) x).mp hx
    have e0 := hk 0; have e1 := hk 1; have e2 := hk 2; have e3 := hk 3; have e4 := hk 4
    have e5 := hk 5; have e6 := hk 6; have e7 := hk 7; have e8 := hk 8; have e9 := hk 9
    simp [adjLT1, canonT1] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith, by linarith⟩
  by_cases hs : s₁ = -1 ∧ s₂ = -1 ∧ s₃ = 1
  · rcases hs with ⟨h1, h2, h3⟩; rw [h1, h2, h3]; refine ⟨fun _ u c hc hlen ↦ ?_, fun _ ↦ ?_⟩
    · rcases (cycleT1_len_ge_and_six hc).2 (by simpa [Walk.length_edges] using hlen) with
        hp | hp | hp | hp <;> simp [walkSign_def, (hp.map _).prod_eq.symm, canonT1]
    · exact signedRank_eq_sub_of_coords (by decide) ![0, 1, 5, 7]
        (fun f ↦ ![f 0, f 1, -f 0, -f 1 + f 3, f 0, f 2, -f 1 + f 2, f 3, f 1 - f 2 - f 3, -f 0])
        (fun f ↦ (mem_ker_iff_adjL _ adjLT1 (by decide) (by decide) _).mpr fun u ↦ by
          fin_cases u <;> simp [adjLT1, canonT1]; ring)
        (fun x hx ↦ by
          rcases eqns hx with ⟨a2, a4, a9, e0, e2, e4, _, _, _, _⟩
          simp at e0 e2; ext u; fin_cases u <;> simp <;> linarith)
        (fun f i ↦ by fin_cases i <;> rfl)
  · suffices signedRank tricyclicT1 (canonT1 s₁ s₂ s₃) ≠ 6 ∧ ¬ (∀ ⦃u⦄ (c : tricyclicT1.Walk u u),
        c.IsCycle → c.length = 6 → walkSign (canonT1 s₁ s₂ s₃) c = -1)
      from ⟨fun h ↦ (this.1 h).elim, fun h ↦ (this.2 h).elim⟩
    refine ⟨?_, fun hAll ↦ ?_⟩
    · rcases Int.units_eq_one_or s₃ with h3 | h3
      · rcases Int.units_eq_one_or s₁ with h1 | h1
        · rw [h1, h3]; refine signedRank_ne_of_ker_pair (by decide) 1 7 fun x hx hi hj ↦ ?_
          rcases eqns hx with ⟨a2, a4, a9, e0, e2, e4, e5, _, _, e9⟩
          simp [hi, hj] at e0 e2 e5 e9; ext u; fin_cases u <;> simp <;> linarith
        · have h2 : s₂ = 1 := (Int.units_eq_one_or s₂).resolve_right fun h2 ↦ hs ⟨h1, h2, h3⟩
          rw [h1, h2, h3]; refine signedRank_ne_of_ker_pair (by decide) 1 5 fun x hx hi hj ↦ ?_
          rcases eqns hx with ⟨a2, a4, a9, e0, e2, e4, _, e7, _, e9⟩
          simp [hi, hj] at e0 e2 e7 e9; ext u; fin_cases u <;> simp <;> linarith
      · rw [h3]; refine signedRank_ne_of_ker_pair (by decide) 5 7 fun x hx hi hj ↦ ?_
        rcases eqns hx with ⟨a2, a4, a9, e0, e2, e4, _, _, e8, e9⟩
        simp [hi, hj] at e0 e2 e8 e9; ext u; fin_cases u <;> simp <;> linarith
    · rcases Int.units_eq_one_or s₁ with h1 | h1
      · rw [h1] at hAll
        obtain ⟨c, hc, hl, he⟩ := has_cycle_list (G := tricyclicT1) 0 [1, 2, 3, 4, 5] (by decide)
        have hw := hAll c hc hl; simp [walkSign_def, he, canonT1] at hw
      · rcases Int.units_eq_one_or s₂ with h2 | h2
        · rw [h1, h2] at hAll
          obtain ⟨c, hc, hl, he⟩ :=
            has_cycle_list (G := tricyclicT1) 0 [1, 2, 7, 9, 6] (by decide)
          have hw := hAll c hc hl; simp [walkSign_def, he, canonT1] at hw
        · have h3 : s₃ = -1 := (Int.units_eq_one_or s₃).resolve_left fun h3 ↦ hs ⟨h1, h2, h3⟩
          rw [h2, h3] at hAll
          obtain ⟨c, hc, hl, he⟩ :=
            has_cycle_list (G := tricyclicT1) 2 [3, 4, 8, 9, 7] (by decide)
          have hw := hAll c hc hl; simp [walkSign_def, he, canonT1] at hw

/-- Lemma 3.6 (`le:3.6`): combined rank-girth characterizations for $(\theta(5, 3, 5), \sigma)$,
$(\theta(5, 5, 5), \sigma)$, and $(T_1, \sigma)$. -/
theorem lemma_3_6 (σ₁ : Sym2 (ThetaVert 5 3 5) → ℤˣ) (σ₂ : Sym2 (ThetaVert 5 5 5) → ℤˣ)
    (σ₃ : Sym2 (Fin 10) → ℤˣ) :
    (signedRank (thetaGraph 5 3 5) σ₁ = (thetaGraph 5 3 5).girth ↔
      AllCyclesOfLengthUnbalanced (thetaGraph 5 3 5) σ₁ 6) ∧
    (signedRank (thetaGraph 5 5 5) σ₂ = (thetaGraph 5 5 5).girth ↔
      IsSignedBalanced (thetaGraph 5 5 5) σ₂) ∧
    (signedRank tricyclicT1 σ₃ = tricyclicT1.girth ↔
      AllCyclesOfLengthUnbalanced tricyclicT1 σ₃ 6) := by
  rw [thetaGraph_535_girth, thetaGraph_555_girth, tricyclicT1_girth]
  exact ⟨lemma_3_6_a_535 σ₁, lemma_3_6_a_555 σ₂, lemma_3_6_b σ₃⟩

end SpecialT1

end Papers.arxiv_2109_02830
