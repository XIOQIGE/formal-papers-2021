module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Bravo, Florencia Cubría, Marcelo
   Fiori, Vilmar Trevisan, "Characterization of digraphs with three complementarity
   eigenvalues", arXiv:2112.04097 (v2), https://arxiv.org/abs/2112.04097, DOI:
   https://doi.org/10.1007/s10801-023-01218-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.ComplementaritySpectrum
public import PaperLib.Combinatorics.Digraph.Copy
public import Papers.arxiv_2112_04097.Preliminaries
public import Papers.arxiv_2112_04097.InftyDigraph
public import Papers.arxiv_2112_04097.ThetaDigraph

import Mathlib.Data.Set.Card

/-!
# Complementarity Spectrum and Subdigraph Predicates of `θ(a, b, c)`

Induced strongly connected subdigraph classification, complementarity spectrum
`Π(θ) = {0, 1, ρ(θ)}`, `IsThetaDigraph` / `HasThetaSubdigraph` predicates, and absence of
`∞`-subdigraphs for `thetaDigraph a b c` from Sections 3.1 and 3.3 of Diego Bravo, Florencia
Cubría, Marcelo Fiori, and Vilmar Trevisan, *Characterization of digraphs with three
complementarity eigenvalues* (`arXiv:2112.04097v2`).

## Main declarations

- `Papers.arxiv_2112_04097.thetaDigraph_proper_sc_induce_sets`,
  `Papers.arxiv_2112_04097.thetaDigraph_proper_sc_induce`
- `Papers.arxiv_2112_04097.thetaDigraph_complSpectrum`,
  `Papers.arxiv_2112_04097.thetaDigraph_ncard_complSpectrum`,
  `Papers.arxiv_2112_04097.one_lt_spectralRadius_thetaDigraph`
- `Papers.arxiv_2112_04097.IsThetaDigraph`, `Papers.arxiv_2112_04097.HasThetaSubdigraph`,
  `Papers.arxiv_2112_04097.thetaDigraph_not_hasInftySubdigraph`

## Source correspondence

- `arxiv_Characterization_of_digraphs_with_three_complementarity_eigenvalues.tex`
  (`arXiv:2112.04097v2`, Section 3.1 and Section 3.3).
-/

public section

namespace Papers.arxiv_2112_04097

open Digraph Finset Function Relation

section InducedClassification

private lemma val_ne_of_notMem {m : ℕ} {S : Set (Fin m)} {k : ℕ} (hk : k < m)
    (hnot : (⟨k, hk⟩ : Fin m) ∉ S) (x : S) : x.1.val ≠ k :=
  fun h ↦ hnot ((Fin.ext h : x.1 = ⟨k, hk⟩) ▸ x.2)

private lemma mk_mem_of_val_eq {m : ℕ} {S : Set (Fin m)} {x : Fin m} (hx : x ∈ S)
    {k : ℕ} (hk : k < m) (h : x.val = k) : (⟨k, hk⟩ : Fin m) ∈ S :=
  (Fin.ext h.symm : (⟨k, hk⟩ : Fin m) = x) ▸ hx

private lemma theta_stuck_C {a b c : ℕ} {S : Set (Fin (a + b + c + 2))}
    (k : ℕ) (hk1 : a + b + 1 ≤ k) (hk2 : k < a + b + c + 2)
    (hkS : (⟨k, hk2⟩ : Fin (a + b + c + 2)) ∉ S)
    (hvS : (⟨a + b + 1, by omega⟩ : Fin (a + b + c + 2)) ∈ S)
    {z : S} (hz : ReflTransGen ((thetaDigraph a b c).induce S).Adj
      ⟨⟨a + b + 1, by omega⟩, hvS⟩ z) :
    a + b + 1 ≤ z.1.val ∧ z.1.val < k := by
  have hvk : a + b + 1 < k := lt_of_le_of_ne hk1 (fun h ↦ hkS (mk_mem_of_val_eq hvS hk2 h))
  induction hz with
  | refl => exact ⟨le_rfl, hvk⟩
  | @tail p q _ hpq ih =>
    have hpq' := induce_adj.mp hpq
    have hqk := val_ne_of_notMem hk2 hkS q
    rw [thetaDigraph_adj] at hpq'
    omega

private lemma theta_stuck_A_lt {a b c : ℕ} {S : Set (Fin (a + b + c + 2))}
    (k : ℕ) (hk1 : 1 ≤ k) (hka : k ≤ a)
    (hkS : (⟨k, by omega⟩ : Fin (a + b + c + 2)) ∉ S)
    (h0S : (⟨0, by omega⟩ : Fin (a + b + c + 2)) ∈ S)
    {z : S} (hz : ReflTransGen ((thetaDigraph a b c).induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ z) :
    z.1.val < k ∨ a + 1 ≤ z.1.val := by
  induction hz with
  | refl => left; dsimp; omega
  | @tail p q _ hpq ih =>
    have hpq' := induce_adj.mp hpq
    have hqk := val_ne_of_notMem (by omega) hkS q
    rw [thetaDigraph_adj] at hpq'
    rcases hpq' with ((⟨_, h2⟩ | ⟨_, _⟩) | (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) |
        (⟨_, _, _⟩ | ⟨_, _⟩))
    · rcases ih with hlt | hge <;> [left; right] <;> omega
    · right; omega
    · right; omega
    · right; omega
    · right; omega
    · right; omega
    · left; omega

private lemma theta_stuck_A_ge {a b c : ℕ} {S : Set (Fin (a + b + c + 2))}
    (k : ℕ) (hka : k ≤ a) (hkS : (⟨k, by omega⟩ : Fin (a + b + c + 2)) ∉ S)
    {x : S} (hx1 : 1 ≤ x.1.val) (hxk : x.1.val < k)
    {z : S} (hz : ReflTransGen ((thetaDigraph a b c).induce S).Adj x z) :
    1 ≤ z.1.val ∧ z.1.val < k := by
  induction hz with
  | refl => exact ⟨hx1, hxk⟩
  | @tail p q _ hpq ih =>
    have hpq' := induce_adj.mp hpq
    have hqk := val_ne_of_notMem (by omega) hkS q
    rw [thetaDigraph_adj] at hpq'
    omega

private lemma theta_stuck_B_lt {a b c : ℕ} {S : Set (Fin (a + b + c + 2))}
    (k : ℕ) (hk1 : a + 1 ≤ k) (hkab : k ≤ a + b)
    (hkS : (⟨k, by omega⟩ : Fin (a + b + c + 2)) ∉ S)
    (h0S : (⟨0, by omega⟩ : Fin (a + b + c + 2)) ∈ S)
    {z : S} (hz : ReflTransGen ((thetaDigraph a b c).induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ z) :
    z.1.val ≤ a ∨ (a + 1 ≤ z.1.val ∧ z.1.val < k) ∨ a + b + 1 ≤ z.1.val := by
  induction hz with
  | refl => left; dsimp; omega
  | @tail p q _ hpq ih =>
    have hpq' := induce_adj.mp hpq
    have hqk := val_ne_of_notMem (by omega) hkS q
    rw [thetaDigraph_adj] at hpq'
    rcases hpq' with ((⟨_, _⟩ | ⟨_, _⟩) | (⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩) |
        (⟨_, _, _⟩ | ⟨_, _⟩))
    · left; omega
    · right; right; omega
    · right; left; omega
    · rcases ih with h1 | h2 | h3
      · omega
      · right; left; omega
      · omega
    · right; right; omega
    · right; right; omega
    · left; omega

private lemma theta_stuck_B_ge {a b c : ℕ} {S : Set (Fin (a + b + c + 2))}
    (k : ℕ) (hkab : k ≤ a + b) (hkS : (⟨k, by omega⟩ : Fin (a + b + c + 2)) ∉ S)
    {y : S} (hya : a + 1 ≤ y.1.val) (hyk : y.1.val < k)
    {z : S} (hz : ReflTransGen ((thetaDigraph a b c).induce S).Adj y z) :
    a + 1 ≤ z.1.val ∧ z.1.val < k := by
  induction hz with
  | refl => exact ⟨hya, hyk⟩
  | @tail p q _ hpq ih =>
    have hpq' := induce_adj.mp hpq
    have hqk := val_ne_of_notMem (by omega) hkS q
    rw [thetaDigraph_adj] at hpq'
    omega

/-- Exact vertex-set classification of nonempty proper strongly connected induced subdigraphs of
`thetaDigraph a b c` (`0 < b`): any such `S` is either a singleton,
`\vec{P}_{a+2} ∪ \vec{P}_{c+2}`, or `\vec{P}_{b+2} ∪ \vec{P}_{c+2}`. -/
theorem thetaDigraph_proper_sc_induce_sets {a b c : ℕ} (_hb : 0 < b)
    {S : Set (Fin (a + b + c + 2))} (_hSne : S.Nonempty) (hSU : S ≠ Set.univ)
    (hSsc : ((thetaDigraph a b c).induce S).IsStronglyConnected) :
    Subsingleton S ∨
      S = {u | u.val ≤ a ∨ a + b + 1 ≤ u.val} ∨
      S = {u | u.val = 0 ∨ a + 1 ≤ u.val} := by
  rcases subsingleton_or_nontrivial S with hsub | hnt
  · exact Or.inl hsub
  · right
    have h0S : (⟨0, by omega⟩ : Fin (a + b + c + 2)) ∈ S := by
      by_contra h0
      have hmono : ∀ x y : S, ReflTransGen ((thetaDigraph a b c).induce S).Adj x y →
          x.1.val ≤ y.1.val := fun x y hxy ↦ by
        induction hxy with
        | refl => exact le_rfl
        | @tail p q _ hpq ih =>
          have hpq' := induce_adj.mp hpq
          have hq0 := val_ne_of_notMem (by omega) h0 q
          rw [thetaDigraph_adj] at hpq'
          omega
      obtain ⟨x, y, hxy⟩ := exists_pair_ne S
      rcases lt_trichotomy x.1.val y.1.val with h | h | h
      · have := hmono y x (hSsc y x); omega
      · exact hxy (Subtype.ext (Fin.ext h))
      · have := hmono x y (hSsc x y); omega
    have hv0 : ∀ {u : Fin (a + b + c + 2)}, u.val = 0 → u ∈ S := fun {u} hu ↦
      (Fin.ext hu : u = ⟨0, by omega⟩) ▸ h0S
    have hvS : (⟨a + b + 1, by omega⟩ : Fin (a + b + c + 2)) ∈ S := by
      by_contra hv
      obtain ⟨w, hw⟩ := exists_ne (⟨⟨0, by omega⟩, h0S⟩ : S)
      have hw0 : w.1.val ≠ 0 := fun h ↦ hw (Subtype.ext (Fin.ext h))
      have hno_c_from0 : ∀ z : S,
          ReflTransGen ((thetaDigraph a b c).induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ z →
          z.1.val ≤ a + b := fun z hz ↦ by
        induction hz with
        | refl => dsimp; omega
        | @tail p q _ hpq ih =>
          have hpq' := induce_adj.mp hpq
          have hqv := val_ne_of_notMem (by omega) hv q
          rw [thetaDigraph_adj] at hpq'
          omega
      have hw_le : w.1.val ≤ a + b := hno_c_from0 w (hSsc ⟨⟨0, by omega⟩, h0S⟩ w)
      have hno_ret : ∀ z : S, ReflTransGen ((thetaDigraph a b c).induce S).Adj w z →
          1 ≤ z.1.val ∧ z.1.val ≤ a + b := fun z hz ↦ by
        induction hz with
        | refl => exact ⟨by omega, hw_le⟩
        | @tail p q _ hpq ih =>
          have hpq' := induce_adj.mp hpq
          have hqv := val_ne_of_notMem (by omega) hv q
          rw [thetaDigraph_adj] at hpq'
          omega
      have h := hno_ret ⟨⟨0, by omega⟩, h0S⟩ (hSsc w ⟨⟨0, by omega⟩, h0S⟩)
      dsimp at h
      omega
    have hCall : ∀ k : ℕ, a + b + 1 ≤ k → ∀ hk : k < a + b + c + 2,
        (⟨k, hk⟩ : Fin (a + b + c + 2)) ∈ S := by
      intro k hk1 hk2
      by_contra hkS
      have h := theta_stuck_C k hk1 hk2 hkS hvS
        (hSsc ⟨⟨a + b + 1, by omega⟩, hvS⟩ ⟨⟨0, by omega⟩, h0S⟩)
      dsimp at h
      omega
    have hA_of_mem : ∀ x ∈ S, 1 ≤ x.val → x.val ≤ a →
        ∀ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ a), (⟨k, by omega⟩ : Fin (a + b + c + 2)) ∈ S := by
      intro x hxS hx1 hxa k hk1 hka
      by_contra hkS
      have hxlt := x.isLt
      rcases le_or_gt k x.val with hkx | hkx
      · have h := theta_stuck_A_lt k hk1 hka hkS h0S (hSsc ⟨⟨0, by omega⟩, h0S⟩ ⟨x, hxS⟩)
        dsimp at h; omega
      · have h := theta_stuck_A_ge k hka hkS (x := ⟨x, hxS⟩) hx1 hkx
          (hSsc ⟨x, hxS⟩ ⟨⟨0, by omega⟩, h0S⟩)
        dsimp at h; omega
    have hB_of_mem : ∀ y ∈ S, a + 1 ≤ y.val → y.val ≤ a + b →
        ∀ (k : ℕ) (_ : a + 1 ≤ k) (_ : k ≤ a + b),
          (⟨k, by omega⟩ : Fin (a + b + c + 2)) ∈ S := by
      intro y hyS hya hyab k hk1 hkab
      by_contra hkS
      have hylt := y.isLt
      rcases le_or_gt k y.val with hky | hky
      · have h := theta_stuck_B_lt k hk1 hkab hkS h0S (hSsc ⟨⟨0, by omega⟩, h0S⟩ ⟨y, hyS⟩)
        dsimp at h; omega
      · have h := theta_stuck_B_ge k hkab hkS (y := ⟨y, hyS⟩) hya hky
          (hSsc ⟨y, hyS⟩ ⟨⟨0, by omega⟩, h0S⟩)
        dsimp at h; omega
    by_cases hB : ∃ y ∈ S, a + 1 ≤ y.val ∧ y.val ≤ a + b
    · right
      obtain ⟨y, hyS, hya, hyab⟩ := hB
      have hBall := hB_of_mem y hyS hya hyab
      have hnoA : ¬ ∃ x ∈ S, 1 ≤ x.val ∧ x.val ≤ a := by
        rintro ⟨x, hxS, hx1, hxa⟩
        have hAall := hA_of_mem x hxS hx1 hxa
        apply hSU
        ext z
        simp only [Set.mem_univ, iff_true]
        by_cases hz0 : z.val = 0
        · exact hv0 hz0
        · by_cases hza : z.val ≤ a
          · exact mk_mem_of_val_eq (hAall z.val (by omega) hza) z.isLt rfl
          · by_cases hzab : z.val ≤ a + b
            · exact mk_mem_of_val_eq (hBall z.val (by omega) hzab) z.isLt rfl
            · exact mk_mem_of_val_eq (hCall z.val (by omega) z.isLt) z.isLt rfl
      ext u
      change u ∈ S ↔ u.val = 0 ∨ a + 1 ≤ u.val
      constructor
      · intro hu
        by_cases hu0 : u.val = 0
        · exact Or.inl hu0
        · right
          by_contra hua
          exact hnoA ⟨u, hu, by omega, by omega⟩
      · rintro (hu0 | hua)
        · exact hv0 hu0
        · by_cases huab : u.val ≤ a + b
          · exact mk_mem_of_val_eq (hBall u.val hua huab) u.isLt rfl
          · exact mk_mem_of_val_eq (hCall u.val (by omega) u.isLt) u.isLt rfl
    · left
      have hA_or_a0 : ∀ x ∈ S, x.val ≤ a ∨ a + b + 1 ≤ x.val := fun x hxS ↦ by
        by_contra hnot
        exact hB ⟨x, hxS, by omega, by omega⟩
      by_cases ha0 : a = 0
      · ext u
        change u ∈ S ↔ u.val ≤ a ∨ a + b + 1 ≤ u.val
        constructor
        · exact fun hu ↦ hA_or_a0 u hu
        · rintro (hu0 | huc)
          · exact hv0 (by omega)
          · exact mk_mem_of_val_eq (hCall u.val huc u.isLt) u.isLt rfl
      · have hexA : ∃ x ∈ S, 1 ≤ x.val ∧ x.val ≤ a := by
          by_contra hnoA
          have hstuck : ∀ z : S, ReflTransGen ((thetaDigraph a b c).induce S).Adj
              ⟨⟨0, by omega⟩, h0S⟩ z → z.1.val = 0 := fun z hz ↦ by
            induction hz with
            | refl => rfl
            | @tail p q _ hpq ih =>
              have hpq' := induce_adj.mp hpq
              have hq_notB : ¬ (a + 1 ≤ q.1.val ∧ q.1.val ≤ a + b) := fun hqB ↦
                hB ⟨q.1, q.2, hqB⟩
              have hq_notA : ¬ (1 ≤ q.1.val ∧ q.1.val ≤ a) := fun hqA ↦
                hnoA ⟨q.1, q.2, hqA⟩
              rw [thetaDigraph_adj] at hpq'
              omega
          have h0v := hstuck ⟨⟨a + b + 1, by omega⟩, hvS⟩ (hSsc ⟨⟨0, by omega⟩, h0S⟩ ⟨_, hvS⟩)
          dsimp at h0v
          omega
        obtain ⟨x, hxS, hx1, hxa⟩ := hexA
        have hAall := hA_of_mem x hxS hx1 hxa
        ext u
        change u ∈ S ↔ u.val ≤ a ∨ a + b + 1 ≤ u.val
        constructor
        · exact fun hu ↦ hA_or_a0 u hu
        · rintro (hua | huc)
          · by_cases hu0 : u.val = 0
            · exact hv0 hu0
            · exact mk_mem_of_val_eq (hAall u.val (by omega) hua) u.isLt rfl
          · exact mk_mem_of_val_eq (hCall u.val huc u.isLt) u.isLt rfl

/-- Every nonempty proper strongly connected induced subdigraph of `thetaDigraph a b c` (`0 < b`)
is a singleton or a directed cycle digraph. -/
theorem thetaDigraph_proper_sc_induce {a b c : ℕ} (hb : 0 < b)
    {S : Set (Fin (a + b + c + 2))} (hSne : S.Nonempty) (hSU : S ≠ Set.univ)
    (hSsc : ((thetaDigraph a b c).induce S).IsStronglyConnected) :
    Subsingleton S ∨ ((thetaDigraph a b c).induce S).IsCycleDigraph := by
  rcases thetaDigraph_proper_sc_induce_sets hb hSne hSU hSsc with hsub | rfl | rfl
  · exact Or.inl hsub
  · exact Or.inr ⟨a + c + 2, by omega, thetaDigraph_cycleAC_iso a b c hb⟩
  · have ha : 0 < a := by
      by_contra ha0
      apply hSU
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      omega
    exact Or.inr ⟨b + c + 2, by omega, thetaDigraph_cycleBC_iso a b c ha hb⟩

/-- The complementarity spectrum of `thetaDigraph a b c` (`0 < b`) is
`{0, 1, (thetaDigraph a b c).spectralRadius}`. -/
theorem thetaDigraph_complSpectrum {a b c : ℕ} (hb : 0 < b) :
    (thetaDigraph a b c).complSpectrum = {0, 1, (thetaDigraph a b c).spectralRadius} := by
  have _ : Nontrivial (Fin (a + b + c + 2)) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by simp at h⟩⟩
  have hL := thetaDigraph_isLoopless a b c
  have hsc := thetaDigraph_isStronglyConnected (a := a) (c := c) hb
  have hnotC := thetaDigraph_not_isCycleDigraph (a := a) (c := c) hb
  have h3 : (thetaDigraph a b c).complSpectrum.ncard = 3 :=
    (thm_three_complEigenvalues_iff hL hsc hnotC).mpr fun S hSne hSU hSsc ↦
      thetaDigraph_proper_sc_induce hb hSne hSU hSsc
  exact (thm_three_complEigenvalues_necessary hL hsc h3).2.2.2.1

/-- The complementarity spectrum of `thetaDigraph a b c` (`0 < b`) has cardinality `3`. -/
theorem thetaDigraph_ncard_complSpectrum {a b c : ℕ} (hb : 0 < b) :
    (thetaDigraph a b c).complSpectrum.ncard = 3 := by
  have _ : Nontrivial (Fin (a + b + c + 2)) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by simp at h⟩⟩
  exact (thm_three_complEigenvalues_iff (thetaDigraph_isLoopless a b c)
    (thetaDigraph_isStronglyConnected hb)
    (thetaDigraph_not_isCycleDigraph hb)).mpr
      fun _ hSne hSU hSsc ↦ thetaDigraph_proper_sc_induce hb hSne hSU hSsc

/-- The spectral radius of `thetaDigraph a b c` (`0 < b`) is strictly greater than `1`. -/
theorem one_lt_spectralRadius_thetaDigraph {a b c : ℕ} (hb : 0 < b) :
    1 < (thetaDigraph a b c).spectralRadius := by
  have _ : Nontrivial (Fin (a + b + c + 2)) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by simp at h⟩⟩
  exact (thetaDigraph_isStronglyConnected (a := a) (c := c) hb)
    |>.one_lt_spectralRadius_iff_not_isCycleDigraph.mpr (thetaDigraph_not_isCycleDigraph hb)

end InducedClassification

section HasTheta

variable {V W : Type*}

/-- `IsThetaDigraph D` holds when `D` is isomorphic to `thetaDigraph a b c` for some `a ≤ b` and
`0 < b`. -/
def IsThetaDigraph (D : Digraph V) : Prop :=
  ∃ a b c : ℕ, a ≤ b ∧ 0 < b ∧ Nonempty (D.Iso (thetaDigraph a b c))

lemma isThetaDigraph_def (D : Digraph V) :
    IsThetaDigraph D =
      ∃ a b c : ℕ, a ≤ b ∧ 0 < b ∧ Nonempty (D.Iso (thetaDigraph a b c)) := by rfl

@[simp, grind =] theorem isThetaDigraph_iff {D : Digraph V} :
    IsThetaDigraph D ↔
      ∃ a b c : ℕ, a ≤ b ∧ 0 < b ∧ Nonempty (D.Iso (thetaDigraph a b c)) := by rfl

/-- `IsThetaDigraph` is invariant under digraph isomorphism. -/
theorem Iso_isThetaDigraph_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsThetaDigraph D ↔ IsThetaDigraph E := by
  constructor <;> rintro ⟨a, b, c, hab, hb, ⟨ψ⟩⟩
  · exact ⟨a, b, c, hab, hb, ⟨φ.symm.trans ψ⟩⟩
  · exact ⟨a, b, c, hab, hb, ⟨φ.trans ψ⟩⟩

/-- `HasThetaSubdigraph D` holds when `D` contains a copy (not necessarily induced) of
`thetaDigraph a b c` for some `a ≤ b` and `0 < b`. -/
def HasThetaSubdigraph (D : Digraph V) : Prop :=
  ∃ a b c : ℕ, a ≤ b ∧ 0 < b ∧ (thetaDigraph a b c).ContainsCopy D

lemma hasThetaSubdigraph_def (D : Digraph V) :
    HasThetaSubdigraph D =
      ∃ a b c : ℕ, a ≤ b ∧ 0 < b ∧ (thetaDigraph a b c).ContainsCopy D := by rfl

@[simp, grind =] theorem hasThetaSubdigraph_iff {D : Digraph V} :
    HasThetaSubdigraph D ↔
      ∃ a b c : ℕ, a ≤ b ∧ 0 < b ∧ (thetaDigraph a b c).ContainsCopy D := by rfl

/-- `HasThetaSubdigraph` is invariant under digraph isomorphism. -/
theorem Iso_hasThetaSubdigraph_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    HasThetaSubdigraph D ↔ HasThetaSubdigraph E := by
  constructor <;> rintro ⟨a, b, c, hab, hb, h⟩
  · exact ⟨a, b, c, hab, hb, (φ.containsCopy_iff_right).mp h⟩
  · exact ⟨a, b, c, hab, hb, (φ.containsCopy_iff_right).mpr h⟩

/-- `HasThetaSubdigraph` is monotone under copy containment. -/
theorem hasThetaSubdigraph_mono {D : Digraph V} {E : Digraph W}
    (hD : HasThetaSubdigraph D) (hDE : D.ContainsCopy E) : HasThetaSubdigraph E := by
  obtain ⟨a, b, c, hab, hb, h⟩ := hD
  exact ⟨a, b, c, hab, hb, h.trans hDE⟩

/-- Every `θ`-digraph contains a `θ`-subdigraph (itself). -/
theorem IsThetaDigraph.hasThetaSubdigraph {D : Digraph V} (hD : IsThetaDigraph D) :
    HasThetaSubdigraph D := by
  obtain ⟨a, b, c, hab, hb, ⟨φ⟩⟩ := hD
  exact (Iso_hasThetaSubdigraph_iff φ).mpr ⟨a, b, c, hab, hb, ContainsCopy.refl _⟩

/-- `thetaDigraph a b c` (`0 < b`) never contains an `∞`-subdigraph, because no vertex has both
out-degree at least `2` and in-degree at least `2`. -/
theorem thetaDigraph_not_hasInftySubdigraph {a b c : ℕ} (hb : 0 < b) :
    ¬ HasInftySubdigraph (thetaDigraph a b c) := by
  intro hinf
  obtain ⟨u, hout, hin⟩ := hasInftySubdigraph_exists_outDegree_inDegree_ge_two hinf
  rw [thetaDigraph_outDegree hb u] at hout
  rw [thetaDigraph_inDegree hb u] at hin
  split_ifs at hout hin with h0 hv <;> omega

end HasTheta

end Papers.arxiv_2112_04097
