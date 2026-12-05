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

public import Papers.arxiv_2112_04097.ThetaCasePos

import Mathlib.Data.Set.Card

/-!
# Section 4.2 (`θ`-Family Characterization): Case 2 (`a = 0 < b`) Subcases 2–5

Individual subcase analyses (Subcases 2, 3, 4, and 5) for Case 2 (`a = 0 < b`) of Theorem 4.3
from Section 4.2 of Diego Bravo, Florencia Cubría, Marcelo Fiori, and Vilmar Trevisan,
*Characterization of digraphs with three complementarity eigenvalues* (`arXiv:2112.04097v2`).

## Main declarations

- `Papers.arxiv_2112_04097.theta_zero_adj_iff`: decomposition of `thetaDigraph 0 b c` into
  `directedCycle (0 + b + c + 2)` and the chord `(0, b + 1)`.
- `Papers.arxiv_2112_04097.theta_zero_subcase2_bounds`,
  `Papers.arxiv_2112_04097.theta_zero_subcase2_disjoint`: Subcase 2 backward-chord bounds and
  pairwise interval disjointness.
- `Papers.arxiv_2112_04097.theta_zero_subcase4`,
  `Papers.arxiv_2112_04097.theta_zero_subcase5`: Subcases 4 & 5 endpoint forcing and uniqueness.

## Source correspondence

- `arxiv_Characterization_of_digraphs_with_three_complementarity_eigenvalues.tex`
  (`arXiv:2112.04097v2`, Section 4.2, Theorem 4.3 Case 2, Subcases 2–5).
-/

public section

namespace Papers.arxiv_2112_04097

open Digraph Finset Function Relation

section CaseZeroSubcases

/-- For `a = 0` and `0 < b`, `thetaDigraph 0 b c` consists of `directedCycle (0 + b + c + 2)`
together with the single forward chord `(0, b + 1)`. -/
theorem theta_zero_adj_iff {b c : ℕ} (hb : 0 < b) (u v : Fin (0 + b + c + 2)) :
    (thetaDigraph 0 b c).Adj u v ↔
      (directedCycle (0 + b + c + 2)).Adj u v ∨ (u.val = 0 ∧ v.val = b + 1) := by
  rw [thetaDigraph_adj, directedCycle_adj]
  have hu := u.isLt; have hv := v.isLt
  constructor
  · rintro ((⟨h1, _⟩ | ⟨h1, h2⟩) | (⟨h1, _, h2⟩ | ⟨_, _, h3⟩ | ⟨_, _, h2⟩) |
        (⟨_, _, h3⟩ | ⟨h1, h2⟩))
    · omega
    · exact Or.inr ⟨h1, by omega⟩
    · left; rw [h1, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · left
      have hmod : (u.val + 1) % (0 + b + c + 2) = 0 := by
        rw [h1, show 0 + b + c + 1 + 1 = 0 + b + c + 2 by omega, Nat.mod_self]
      rw [hmod, h2]
  · rintro (hcyc | ⟨h1, h2⟩)
    · by_cases hlast : u.val + 1 < 0 + b + c + 2
      · rw [Nat.mod_eq_of_lt hlast] at hcyc
        by_cases hu0 : u.val = 0
        · right; left; left; exact ⟨hu0, hb, by omega⟩
        · by_cases hub : u.val < b
          · right; left; right; left; exact ⟨by omega, by omega, hcyc.symm⟩
          · by_cases hub_eq : u.val = b
            · right; left; right; right; exact ⟨hb, by omega, by omega⟩
            · right; right; left; exact ⟨by omega, by omega, hcyc.symm⟩
      · have hu_last : u.val = 0 + b + c + 1 := by omega
        have hmod : (u.val + 1) % (0 + b + c + 2) = 0 := by
          rw [hu_last, show 0 + b + c + 1 + 1 = 0 + b + c + 2 by omega, Nat.mod_self]
        rw [hmod] at hcyc
        right; right; right; exact ⟨hu_last, hcyc.symm⟩
    · left; right; exact ⟨h1, by omega⟩

/-- Successor step `(i, i + 1)` (`i < 0 + b + c + 1`) is an arc of any `D ≥ thetaDigraph 0 b c`. -/
lemma zero_step_adj {b c : ℕ} (hb : 0 < b)
    {D : Digraph (Fin (0 + b + c + 2))} (hle : thetaDigraph 0 b c ≤ D)
    (i : ℕ) (hi : i < 0 + b + c + 1) :
    D.Adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
  apply hle; rw [theta_zero_adj_iff hb]; left
  rw [directedCycle_adj]; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]

/-- Wraparound arc `(0 + b + c + 1, 0)` is an arc of any `D ≥ thetaDigraph 0 b c`. -/
lemma zero_wrap_adj {b c : ℕ} (hb : 0 < b)
    {D : Digraph (Fin (0 + b + c + 2))} (hle : thetaDigraph 0 b c ≤ D) :
    D.Adj ⟨0 + b + c + 1, by omega⟩ ⟨0, by omega⟩ := by
  apply hle; rw [theta_zero_adj_iff hb]; left
  rw [directedCycle_adj]; dsimp only
  rw [show 0 + b + c + 1 + 1 = 0 + b + c + 2 by omega, Nat.mod_self]

/-- Forward `θ`-chord `(0, b + 1)` is an arc of any `D ≥ thetaDigraph 0 b c`. -/
lemma zero_chord_adj {b c : ℕ} (hb : 0 < b)
    {D : Digraph (Fin (0 + b + c + 2))} (hle : thetaDigraph 0 b c ≤ D) :
    D.Adj ⟨0, by omega⟩ ⟨b + 1, by omega⟩ :=
  hle ((theta_zero_adj_iff hb _ _).mpr (Or.inr ⟨rfl, rfl⟩))

/-- Directed reachability along consecutive indices `k ≤ m < N` inside `D.induce S`. -/
lemma reach_induce_zero {N : ℕ} {D : Digraph (Fin N)} {S : Set (Fin N)}
    (k m : ℕ) (hkm : k ≤ m) (hm : m < N)
    (hmem : ∀ (i : ℕ) (_ : k ≤ i) (_ : i ≤ m), (⟨i, by omega⟩ : Fin N) ∈ S)
    (hadj : ∀ (i : ℕ) (_ : k ≤ i) (_ : i < m),
      D.Adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩) :
    ReflTransGen (D.induce S).Adj
      ⟨⟨k, by omega⟩, hmem k le_rfl hkm⟩
      ⟨⟨m, hm⟩, hmem m hkm le_rfl⟩ := by
  have haux : ∀ (d : ℕ) (hd : k + d ≤ m),
      ReflTransGen (D.induce S).Adj
        ⟨⟨k, by omega⟩, hmem k le_rfl hkm⟩
        ⟨⟨k + d, by omega⟩, hmem (k + d) (by omega) hd⟩ := by
    intro d; induction d with
    | zero =>
      intro hd
      have heq : (⟨⟨k + 0, by omega⟩, hmem (k + 0) (by omega) hd⟩ : S) =
          ⟨⟨k, by omega⟩, hmem k le_rfl hkm⟩ := Subtype.ext (Fin.ext (by simp))
      rw [heq]
    | succ d ih =>
      intro hd
      exact (ih (by omega)).tail (by
        rw [induce_adj]; simpa [add_assoc] using hadj (k + d) (by omega) (by omega))
  convert haux (m - k) (by omega) using 1
  exact Subtype.ext (Fin.ext (by dsimp only; omega))

/-- Strong connectivity of `D.induce [p, q]` when `p ≤ q` and `D.Adj q p`. -/
lemma interval_isSC {b c : ℕ} (hb : 0 < b)
    {D : Digraph (Fin (0 + b + c + 2))} (hle : thetaDigraph 0 b c ≤ D)
    {p q : Fin (0 + b + c + 2)} (hpq : p.val ≤ q.val) (hadj_qp : D.Adj q p) :
    (D.induce {u : Fin (0 + b + c + 2) | p.val ≤ u.val ∧ u.val ≤ q.val}).IsStronglyConnected := by
  let S : Set (Fin (0 + b + c + 2)) := {u | p.val ≤ u.val ∧ u.val ≤ q.val}
  have hpS : p ∈ S := ⟨le_rfl, hpq⟩
  have hqS : q ∈ S := ⟨hpq, le_rfl⟩
  have hmem_S : ∀ (i : ℕ) (_ : p.val ≤ i) (_ : i ≤ q.val) (hlt : i < 0 + b + c + 2),
      (⟨i, hlt⟩ : Fin (0 + b + c + 2)) ∈ S := fun i h1 h2 _ ↦ ⟨h1, h2⟩
  have hp_to : ∀ (k : ℕ) (hk1 : p.val ≤ k) (hk2 : k ≤ q.val),
      ReflTransGen (D.induce S).Adj ⟨p, hpS⟩
        ⟨⟨k, by have := q.isLt; omega⟩, ⟨hk1, hk2⟩⟩ :=
    fun k hk1 hk2 ↦ reach_induce_zero (S := S) p.val k hk1 (by have := q.isLt; omega)
      (fun i hi1 hi2 ↦ hmem_S i hi1 (hi2.trans hk2) _)
      (fun i _ _ ↦ zero_step_adj hb hle i (by have := q.isLt; omega))
  have hto_q : ∀ (k : ℕ) (hk1 : p.val ≤ k) (hk2 : k ≤ q.val),
      ReflTransGen (D.induce S).Adj
        ⟨⟨k, by have := q.isLt; omega⟩, ⟨hk1, hk2⟩⟩ ⟨q, hqS⟩ :=
    fun k hk1 hk2 ↦ reach_induce_zero (S := S) k q.val hk2 q.isLt
      (fun i hi1 hi2 ↦ hmem_S i (hk1.trans hi1) hi2 _)
      (fun i _ _ ↦ zero_step_adj hb hle i (by have := q.isLt; omega))
  have hq_to_p : (D.induce S).Adj ⟨q, hqS⟩ ⟨p, hpS⟩ := induce_adj.mpr hadj_qp
  exact fun u v ↦ ((hto_q u.1.val u.2.1 u.2.2).tail hq_to_p).trans (hp_to v.1.val v.2.1 v.2.2)

/-- Strong connectivity of `D.induce ([0, p] ∪ [q, N - 1])` when `p < q` and `D.Adj p q`. -/
lemma skip_set_isSC {b c : ℕ} (hb : 0 < b)
    {D : Digraph (Fin (0 + b + c + 2))} (hle : thetaDigraph 0 b c ≤ D)
    {p q : Fin (0 + b + c + 2)} (hpq : p.val < q.val) (hadj_pq : D.Adj p q) :
    (D.induce {u : Fin (0 + b + c + 2) | u.val ≤ p.val ∨ q.val ≤ u.val}).IsStronglyConnected := by
  let S : Set (Fin (0 + b + c + 2)) := {u | u.val ≤ p.val ∨ q.val ≤ u.val}
  have h0S : (⟨0, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := Or.inl (Nat.zero_le _)
  have hpS : p ∈ S := Or.inl le_rfl
  have hqS : q ∈ S := Or.inr le_rfl
  have hlastS : (⟨0 + b + c + 1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S :=
    Or.inr (by have := q.isLt; dsimp only; omega)
  have h0_to_lo : ∀ (k : ℕ) (hk : k ≤ p.val),
      ReflTransGen (D.induce S).Adj ⟨⟨0, by omega⟩, h0S⟩
        ⟨⟨k, by have := p.isLt; omega⟩, Or.inl hk⟩ :=
    fun k hk ↦ reach_induce_zero (S := S) 0 k (Nat.zero_le _) (by have := p.isLt; omega)
      (fun i _ hi ↦ Or.inl (hi.trans hk))
      (fun i _ _ ↦ zero_step_adj hb hle i (by have := q.isLt; omega))
  have hlo_to_p : ∀ (k : ℕ) (hk : k ≤ p.val),
      ReflTransGen (D.induce S).Adj ⟨⟨k, by have := p.isLt; omega⟩, Or.inl hk⟩ ⟨p, hpS⟩ :=
    fun k hk ↦ reach_induce_zero (S := S) k p.val hk p.isLt
      (fun i _ hi ↦ Or.inl hi) (fun i _ _ ↦ zero_step_adj hb hle i (by have := q.isLt; omega))
  have hq_to_hi : ∀ (k : ℕ) (hk1 : q.val ≤ k) (hk2 : k < 0 + b + c + 2),
      ReflTransGen (D.induce S).Adj ⟨q, hqS⟩ ⟨⟨k, hk2⟩, Or.inr hk1⟩ :=
    fun k hk1 hk2 ↦ reach_induce_zero (S := S) q.val k hk1 hk2
      (fun i hi _ ↦ Or.inr hi) (fun i _ _ ↦ zero_step_adj hb hle i (by omega))
  have hhi_to_last : ∀ (k : ℕ) (hk1 : q.val ≤ k) (hk2 : k < 0 + b + c + 2),
      ReflTransGen (D.induce S).Adj ⟨⟨k, hk2⟩, Or.inr hk1⟩
        ⟨⟨0 + b + c + 1, by omega⟩, hlastS⟩ :=
    fun k hk1 _ ↦ reach_induce_zero (S := S) k (0 + b + c + 1) (by have := q.isLt; omega) (by omega)
      (fun i hi _ ↦ Or.inr (hk1.trans hi)) (fun i _ hi ↦ zero_step_adj hb hle i hi)
  have hp_to_q : (D.induce S).Adj ⟨p, hpS⟩ ⟨q, hqS⟩ := induce_adj.mpr hadj_pq
  have hlast_to_0 : (D.induce S).Adj ⟨⟨0 + b + c + 1, by omega⟩, hlastS⟩
      ⟨⟨0, by omega⟩, h0S⟩ := induce_adj.mpr (zero_wrap_adj hb hle)
  intro u v
  have hu0 : ReflTransGen (D.induce S).Adj u ⟨⟨0, by omega⟩, h0S⟩ := by
    rcases u.2 with hulo | huhi
    · exact (((hlo_to_p u.1.val hulo).tail hp_to_q).trans
        (hhi_to_last q.val le_rfl q.isLt)).tail hlast_to_0
    · exact (hhi_to_last u.1.val huhi u.1.isLt).tail hlast_to_0
  have h0v : ReflTransGen (D.induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ v := by
    rcases v.2 with hvlo | hvhi
    · exact h0_to_lo v.1.val hvlo
    · exact ((h0_to_lo p.val le_rfl).tail hp_to_q).trans (hq_to_hi v.1.val hvhi v.1.isLt)
  exact hu0.trans h0v

/-- Construct `HasInftySubdigraph D` from two cycles `c₁ : Fin r → V`, `c₂ : Fin s → V` sharing
only `c₁ 0 = c₂ 0`. -/
lemma hasInfty_of_two_cycles {V : Type*} {D : Digraph V} {r s : ℕ}
    (hr : 2 ≤ r) (hs : 2 ≤ s) (c₁ : Fin r → V) (c₂ : Fin s → V)
    (h0 : c₁ ⟨0, by omega⟩ = c₂ ⟨0, by omega⟩)
    (hinj₁ : Injective c₁) (hinj₂ : Injective c₂)
    (hdisj : ∀ (i : Fin r) (j : Fin s), i.val ≠ 0 → j.val ≠ 0 → c₁ i ≠ c₂ j)
    (hadj₁ : ∀ i : Fin r, D.Adj (c₁ i) (c₁ ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩))
    (hadj₂ : ∀ j : Fin s, D.Adj (c₂ j) (c₂ ⟨(j.val + 1) % s, Nat.mod_lt _ (by omega)⟩)) :
    HasInftySubdigraph D := by
  let f : Fin (r + s - 1) → V := fun k ↦
    if hkr : k.val < r then c₁ ⟨k.val, hkr⟩
    else c₂ ⟨k.val - r + 1, by have := k.isLt; omega⟩
  have hfinj : Injective f := by
    intro a b hab
    have ha := a.isLt; have hb := b.isLt
    dsimp [f] at hab
    split_ifs at hab with har hbr hbr
    · exact Fin.ext (congrArg (Fin.val : Fin r → ℕ) (hinj₁ hab))
    · by_cases ha0 : a.val = 0
      · have h0' : c₂ ⟨0, by omega⟩ = c₂ ⟨b.val - r + 1, by omega⟩ := by
          rw [← h0, ← hab]; congr 1; exact Fin.ext ha0.symm
        have := congrArg (Fin.val : Fin s → ℕ) (hinj₂ h0'); dsimp only at this; omega
      · exact False.elim (hdisj ⟨a.val, har⟩ ⟨b.val - r + 1, by omega⟩ ha0
          (by dsimp only; omega) hab)
    · by_cases hb0 : b.val = 0
      · have h0' : c₂ ⟨a.val - r + 1, by omega⟩ = c₂ ⟨0, by omega⟩ := by
          rw [hab, ← h0]; congr 1; exact Fin.ext hb0
        have := congrArg (Fin.val : Fin s → ℕ) (hinj₂ h0'); dsimp only at this; omega
      · exact False.elim (hdisj ⟨b.val, hbr⟩ ⟨a.val - r + 1, by omega⟩ hb0
          (by dsimp only; omega) hab.symm)
    · have := congrArg (Fin.val : Fin s → ℕ) (hinj₂ hab); dsimp only at this
      exact Fin.ext (by omega)
  have hf_lt : ∀ {k : Fin (r + s - 1)} (hkr : k.val < r), f k = c₁ ⟨k.val, hkr⟩ := by
    intro k hkr; dsimp [f]; split_ifs; rfl
  have hf_ge : ∀ {k : Fin (r + s - 1)} (_ : ¬ k.val < r),
      f k = c₂ ⟨k.val - r + 1, by have := k.isLt; omega⟩ := by
    intro k hkr; dsimp [f]; split_ifs; rfl
  have hfhom : ∀ {u v : Fin (r + s - 1)}, (inftyDigraph r s).Adj u v → D.Adj (f u) (f v) := by
    intro u v huv
    have hu := u.isLt; have hv := v.isLt
    rw [inftyDigraph_adj] at huv
    rcases huv with ((⟨h1, h2⟩ | ⟨_, h1, h2⟩) | (⟨h1, _, h2⟩ | ⟨h1, h2, h3⟩ | ⟨_, h1, h2⟩))
    · have hur : u.val < r := by omega
      have hvr : v.val < r := by omega
      rw [hf_lt hur, hf_lt hvr]
      have hv_eq : (⟨v.val, hvr⟩ : Fin r) = ⟨(u.val + 1) % r, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt h1, h2])
      rw [hv_eq]; exact hadj₁ ⟨u.val, hur⟩
    · have hur : u.val < r := by omega
      have hvr : v.val < r := by omega
      rw [hf_lt hur, hf_lt hvr]
      have hv_eq : (⟨v.val, hvr⟩ : Fin r) = ⟨(u.val + 1) % r, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp only; rw [h1, show r - 1 + 1 = r by omega, Nat.mod_self, h2])
      rw [hv_eq]; exact hadj₁ ⟨u.val, hur⟩
    · have hur : u.val < r := by omega
      have hvr : ¬ v.val < r := by omega
      rw [hf_lt hur, hf_ge hvr]
      have hu0 : (⟨u.val, hur⟩ : Fin r) = ⟨0, by omega⟩ := Fin.ext h1
      rw [hu0, h0]
      have hv_eq : (⟨v.val - r + 1, by omega⟩ : Fin s) = ⟨(0 + 1) % s, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by omega), h2]; omega)
      rw [hv_eq]; exact hadj₂ ⟨0, by omega⟩
    · have hur : ¬ u.val < r := by omega
      have hvr : ¬ v.val < r := by omega
      rw [hf_ge hur, hf_ge hvr]
      have hv_eq : (⟨v.val - r + 1, by omega⟩ : Fin s) =
          ⟨(u.val - r + 1 + 1) % s, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      rw [hv_eq]; exact hadj₂ ⟨u.val - r + 1, by omega⟩
    · have hur : ¬ u.val < r := by omega
      have hvr : v.val < r := by omega
      rw [hf_ge hur, hf_lt hvr]
      have hv0 : (⟨v.val, hvr⟩ : Fin r) = ⟨0, by omega⟩ := Fin.ext h2
      rw [hv0, h0]
      have h0_eq : (⟨0, by omega⟩ : Fin s) =
          ⟨(u.val - r + 1 + 1) % s, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp only; rw [show u.val - r + 1 + 1 = s by omega, Nat.mod_self])
      rw [h0_eq]; exact hadj₂ ⟨u.val - r + 1, by omega⟩
  exact hasInftySubdigraph_iff.mpr ⟨r, s, hr, hs, ⟨⟨⟨f, hfhom⟩, hfinj⟩⟩⟩

private lemma hasInfty_of_back_to_zero {b c : ℕ} (hb : 0 < b)
    {D : Digraph (Fin (0 + b + c + 2))} (hle : thetaDigraph 0 b c ≤ D)
    {x : Fin (0 + b + c + 2)} (hx1 : 1 ≤ x.val) (hxb : x.val ≤ b)
    (hadj : D.Adj x ⟨0, by omega⟩) : HasInftySubdigraph D := by
  let c₁ : Fin (x.val + 1) → Fin (0 + b + c + 2) := fun i ↦ ⟨i.val, by have := i.isLt; omega⟩
  let c₂ : Fin (c + 2) → Fin (0 + b + c + 2) := fun j ↦
    if _ : j.val = 0 then ⟨0, by omega⟩ else ⟨b + j.val, by have := j.isLt; omega⟩
  have hc₂_val : ∀ j : Fin (c + 2), (c₂ j).val = if j.val = 0 then 0 else b + j.val :=
    fun j ↦ by dsimp [c₂]; split_ifs <;> rfl
  refine hasInfty_of_two_cycles (by omega) (by omega) c₁ c₂
    (Fin.ext (by simp [c₁, hc₂_val]))
    (fun i₁ i₂ h ↦ Fin.ext (by simpa [c₁] using congrArg Fin.val h))
    (fun j₁ j₂ h ↦ by
      have hv := congrArg Fin.val h; rw [hc₂_val, hc₂_val] at hv
      apply Fin.ext; split_ifs at hv <;> omega)
    (fun i j _ hj0 h ↦ by
      have hv := congrArg Fin.val h; rw [hc₂_val] at hv
      have := i.isLt; simp only [c₁, hj0, ↓reduceIte] at hv; omega)
    (fun i ↦ by
      by_cases hlast : i.val + 1 < x.val + 1
      · have hstep := zero_step_adj hb hle i.val (by omega)
        have h2 : c₁ ⟨(i.val + 1) % (x.val + 1), Nat.mod_lt _ (by omega)⟩ =
            ⟨i.val + 1, by omega⟩ :=
          Fin.ext (by dsimp [c₁]; rw [Nat.mod_eq_of_lt hlast])
        rw [h2]; exact hstep
      · have hi : i.val = x.val := by have := i.isLt; omega
        have h1 : c₁ i = x := Fin.ext hi
        have h2 : c₁ ⟨(i.val + 1) % (x.val + 1), Nat.mod_lt _ (by omega)⟩ = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp [c₁]; rw [hi, Nat.mod_self])
        rwa [h1, h2])
    (fun j ↦ by
      have hj := j.isLt
      let j' : Fin (c + 2) := ⟨(j.val + 1) % (c + 2), Nat.mod_lt _ (by omega)⟩
      have hj'_val : j'.val = (j.val + 1) % (c + 2) := rfl
      change D.Adj (c₂ j) (c₂ j')
      by_cases hj0 : j.val = 0
      · have h1 : c₂ j = ⟨0, by omega⟩ := Fin.ext (by rw [hc₂_val]; simp [hj0])
        have hm : j'.val = 1 := by rw [hj'_val, hj0, zero_add, Nat.mod_eq_of_lt (by omega)]
        have h2 : c₂ j' = ⟨b + 1, by omega⟩ := Fin.ext (by rw [hc₂_val, hm]; simp)
        rw [h1, h2]; exact zero_chord_adj hb hle
      · by_cases hlast : j.val + 1 < c + 2
        · have h1 : c₂ j = ⟨b + j.val, by omega⟩ := Fin.ext (by rw [hc₂_val]; simp [hj0])
          have hm : j'.val = j.val + 1 := by rw [hj'_val, Nat.mod_eq_of_lt hlast]
          have h2 : c₂ j' = ⟨b + j.val + 1, by omega⟩ :=
            Fin.ext (by rw [hc₂_val, hm]; dsimp only; split_ifs <;> omega)
          rw [h1, h2]; exact zero_step_adj hb hle (b + j.val) (by omega)
        · have hj_eq : j.val = c + 1 := by omega
          have h1 : c₂ j = ⟨0 + b + c + 1, by omega⟩ :=
            Fin.ext (by rw [hc₂_val]; simp [hj0]; omega)
          have hm : j'.val = 0 := by
            rw [hj'_val, hj_eq, show c + 1 + 1 = c + 2 by omega, Nat.mod_self]
          have h2 : c₂ j' = ⟨0, by omega⟩ := Fin.ext (by rw [hc₂_val, hm]; simp)
          rw [h1, h2]; exact zero_wrap_adj hb hle)

private lemma hasInfty_of_from_v {b c : ℕ} (hb : 0 < b)
    {D : Digraph (Fin (0 + b + c + 2))} (hle : thetaDigraph 0 b c ≤ D)
    {y : Fin (0 + b + c + 2)} (hy1 : 1 ≤ y.val) (hyb : y.val ≤ b)
    (hadj : D.Adj ⟨b + 1, by omega⟩ y) : HasInftySubdigraph D := by
  let r := b + 2 - y.val
  let c₁ : Fin r → Fin (0 + b + c + 2) := fun i ↦
    if _ : i.val = 0 then ⟨b + 1, by omega⟩ else ⟨y.val + i.val - 1, by have := i.isLt; omega⟩
  let c₂ : Fin (c + 2) → Fin (0 + b + c + 2) := fun j ↦
    if _ : j.val < c + 1 then ⟨b + 1 + j.val, by omega⟩ else ⟨0, by omega⟩
  have hc₁_val : ∀ i : Fin r, (c₁ i).val = if i.val = 0 then b + 1 else y.val + i.val - 1 :=
    fun i ↦ by dsimp [c₁]; split_ifs <;> rfl
  have hc₂_val : ∀ j : Fin (c + 2), (c₂ j).val = if j.val < c + 1 then b + 1 + j.val else 0 :=
    fun j ↦ by dsimp [c₂]; split_ifs <;> rfl
  refine hasInfty_of_two_cycles (by dsimp [r]; omega) (by omega) c₁ c₂
    (Fin.ext (by rw [hc₁_val, hc₂_val]; simp))
    (fun i₁ i₂ h ↦ by
      have hv := congrArg Fin.val h; rw [hc₁_val, hc₁_val] at hv
      have := i₁.isLt; have := i₂.isLt; dsimp [r] at *
      apply Fin.ext; split_ifs at hv <;> omega)
    (fun j₁ j₂ h ↦ by
      have hv := congrArg Fin.val h; rw [hc₂_val, hc₂_val] at hv
      have := j₁.isLt; have := j₂.isLt
      apply Fin.ext; split_ifs at hv <;> omega)
    (fun i j hi0 hj0 h ↦ by
      have hv := congrArg Fin.val h; rw [hc₁_val, hc₂_val] at hv
      have := i.isLt; have := j.isLt; dsimp [r] at *
      split_ifs at hv <;> omega)
    (fun i ↦ by
      have hi := i.isLt; dsimp [r] at hi
      let i' : Fin r := ⟨(i.val + 1) % r, Nat.mod_lt _ (by dsimp [r]; omega)⟩
      have hi'_val : i'.val = (i.val + 1) % r := rfl
      change D.Adj (c₁ i) (c₁ i')
      by_cases hi0 : i.val = 0
      · have h1 : c₁ i = ⟨b + 1, by omega⟩ := Fin.ext (by rw [hc₁_val]; simp [hi0])
        have hm : i'.val = 1 := by
          rw [hi'_val]; dsimp [r]; rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
        have h2 : c₁ i' = y := Fin.ext (by rw [hc₁_val, hm]; simp)
        rwa [h1, h2]
      · by_cases hlast : i.val + 1 < r
        · have h1 : c₁ i = ⟨y.val + i.val - 1, by omega⟩ :=
            Fin.ext (by rw [hc₁_val]; simp [hi0])
          have hm : i'.val = i.val + 1 := by rw [hi'_val, Nat.mod_eq_of_lt hlast]
          have hlast' : i.val + 1 < b + 2 - y.val := hlast
          have h2 : c₁ i' = ⟨(y.val + i.val - 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp only; rw [hc₁_val, hm]; simp; omega)
          rw [h1, h2]; exact zero_step_adj hb hle _ (by omega)
        · have hi_eq : i.val = b + 1 - y.val := by dsimp [r] at hlast; omega
          have h1 : c₁ i = ⟨b, by omega⟩ := Fin.ext (by rw [hc₁_val]; simp [hi0]; omega)
          have hm : i'.val = 0 := by
            rw [hi'_val]; dsimp [r]
            rw [hi_eq, show b + 1 - y.val + 1 = b + 2 - y.val by omega, Nat.mod_self]
          have h2 : c₁ i' = ⟨b + 1, by omega⟩ := Fin.ext (by rw [hc₁_val, hm]; simp)
          rw [h1, h2]; exact zero_step_adj hb hle b (by omega))
    (fun j ↦ by
      have hj := j.isLt
      let j' : Fin (c + 2) := ⟨(j.val + 1) % (c + 2), Nat.mod_lt _ (by omega)⟩
      have hj'_val : j'.val = (j.val + 1) % (c + 2) := rfl
      change D.Adj (c₂ j) (c₂ j')
      by_cases hjc : j.val < c
      · have h1 : c₂ j = ⟨b + 1 + j.val, by omega⟩ :=
          Fin.ext (by rw [hc₂_val]; simp [show j.val < c + 1 by omega])
        have hm : j'.val = j.val + 1 := by rw [hj'_val, Nat.mod_eq_of_lt (by omega)]
        have h2 : c₂ j' = ⟨b + 1 + j.val + 1, by omega⟩ :=
          Fin.ext (by rw [hc₂_val, hm]; dsimp only; split_ifs <;> omega)
        rw [h1, h2]; exact zero_step_adj hb hle (b + 1 + j.val) (by omega)
      · by_cases hj_eq : j.val = c
        · have h1 : c₂ j = ⟨0 + b + c + 1, by omega⟩ :=
            Fin.ext (by rw [hc₂_val]; simp [hj_eq]; omega)
          have hm : j'.val = c + 1 := by rw [hj'_val, hj_eq, Nat.mod_eq_of_lt (by omega)]
          have h2 : c₂ j' = ⟨0, by omega⟩ := Fin.ext (by rw [hc₂_val, hm]; simp)
          rw [h1, h2]; exact zero_wrap_adj hb hle
        · have hj_last : j.val = c + 1 := by omega
          have h1 : c₂ j = ⟨0, by omega⟩ := Fin.ext (by rw [hc₂_val]; simp [hj_last])
          have hm : j'.val = 0 := by
            rw [hj'_val, hj_last, show c + 1 + 1 = c + 2 by omega, Nat.mod_self]
          have h2 : c₂ j' = ⟨b + 1, by omega⟩ := Fin.ext (by rw [hc₂_val, hm]; simp)
          rw [h1, h2]; exact zero_chord_adj hb hle)

/-- **Subcase 2 bounds** in Case 2 (`a = 0 < b`, lines 606–620): any extra arc `(x, y)` with
`x.val ≤ b + 1` and `y.val ≤ b + 1` is a backward chord satisfying `1 ≤ y.val < x.val ≤ b`. -/
theorem theta_zero_subcase2_bounds {b c : ℕ} (hb : 0 < b)
    {D : Digraph (Fin (0 + b + c + 2))} (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hcard : D.complSpectrum.ncard = 3) (hnotInf : ¬ HasInftySubdigraph D)
    (hle : thetaDigraph 0 b c ≤ D) {x y : Fin (0 + b + c + 2)}
    (hxb : x.val ≤ b + 1) (hyb : y.val ≤ b + 1)
    (hnot : ¬ (thetaDigraph 0 b c).Adj x y) (hadj : D.Adj x y) :
    1 ≤ y.val ∧ y.val < x.val ∧ x.val ≤ b := by
  have hxy_ne : x.val ≠ y.val := fun h ↦ hL x ((Fin.ext h : x = y) ▸ hadj)
  have hy_lt_x : y.val < x.val := by
    by_contra hle_xy
    have hx_lt_y : x.val < y.val := by omega
    have hskip : x.val + 1 < y.val := by
      by_contra h1
      apply hnot; rw [theta_zero_adj_iff hb]; left
      rw [directedCycle_adj, Nat.mod_eq_of_lt (by omega)]; omega
    have hnot_chord : ¬ (x.val = 0 ∧ y.val = b + 1) :=
      fun h ↦ hnot ((theta_zero_adj_iff hb x y).mpr (Or.inr h))
    let S : Set (Fin (0 + b + c + 2)) := {u | u.val ≤ x.val ∨ y.val ≤ u.val}
    have h0S : (⟨0, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := Or.inl (Nat.zero_le _)
    have hb1S : (⟨b + 1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := Or.inr hyb
    have hSU : S ≠ Set.univ := fun hU ↦ by
      have hm : (⟨x.val + 1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := hU ▸ Set.mem_univ _
      change x.val + 1 ≤ x.val ∨ y.val ≤ x.val + 1 at hm; omega
    have hSsc := skip_set_isSC hb hle hx_lt_y hadj
    by_cases hx0 : x.val = 0
    · have hyS : y ∈ S := Or.inr le_rfl
      have hne_out : (⟨y, hyS⟩ : S) ≠ ⟨⟨b + 1, by omega⟩, hb1S⟩ := fun h ↦ by
        have h1 : y.val = (⟨b + 1, by omega⟩ : Fin (0 + b + c + 2)).val :=
          congrArg (fun z : S ↦ z.1.val) h
        dsimp only at h1; omega
      have hx_eq0 : (⟨0, by omega⟩ : Fin (0 + b + c + 2)) = x := Fin.ext hx0.symm
      have hadj0 : D.Adj (⟨⟨0, by omega⟩, h0S⟩ : S).1 (⟨y, hyS⟩ : S).1 := by
        dsimp only; rwa [hx_eq0]
      exact not_ncard_complSpectrum_eq_three_of_induce_two_out_adj hL hD ⟨_, h0S⟩ hSU hSsc
        (u := ⟨⟨0, by omega⟩, h0S⟩) hne_out hadj0 (zero_chord_adj hb hle) hcard
    · have h1S : (⟨1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := Or.inl (by dsimp only; omega)
      have hne_out : (⟨⟨1, by omega⟩, h1S⟩ : S) ≠ ⟨⟨b + 1, by omega⟩, hb1S⟩ := fun h ↦ by
        have h1 : (⟨1, by omega⟩ : Fin (0 + b + c + 2)).val =
            (⟨b + 1, by omega⟩ : Fin (0 + b + c + 2)).val :=
          congrArg (fun z : S ↦ z.1.val) h
        dsimp only at h1; omega
      exact not_ncard_complSpectrum_eq_three_of_induce_two_out_adj hL hD ⟨_, h0S⟩ hSU hSsc
        (u := ⟨⟨0, by omega⟩, h0S⟩) hne_out
        (zero_step_adj hb hle 0 (by omega)) (zero_chord_adj hb hle) hcard
  have hnot_both : ¬ (x.val = b + 1 ∧ y.val = 0) := fun ⟨hx_eq, hy_eq⟩ ↦
    hnot (theta_no_extra_arc_in_AC (a := 0) (b := b) (c := c) hb hL hD hcard hle
      (Or.inr (by omega)) (Or.inl (by omega)) hadj)
  have hy1 : 1 ≤ y.val := by
    by_contra hy0_neg
    have hy0 : y.val = 0 := by omega
    have hxb' : x.val ≤ b := by omega
    have hy_eq : y = ⟨0, by omega⟩ := Fin.ext hy0
    have hadj_x0 : D.Adj x ⟨0, by omega⟩ := by rwa [← hy_eq]
    exact hnotInf (hasInfty_of_back_to_zero hb hle (by omega) hxb' hadj_x0)
  have hxb' : x.val ≤ b := by
    by_contra hx_gt
    have hxb1 : x.val = b + 1 := by omega
    have hx_eq : x = ⟨b + 1, by omega⟩ := Fin.ext hxb1
    have hadj_b1y : D.Adj ⟨b + 1, by omega⟩ y := by rwa [← hx_eq]
    exact hnotInf (hasInfty_of_from_v hb hle hy1 (by omega) hadj_b1y)
  exact ⟨hy1, hy_lt_x, hxb'⟩

/-- **Subcase 2 interval disjointness** in Case 2 (`a = 0 < b`, lines 622–645): any two distinct
backward chords `(x, y) ≠ (x', y')` in `{1 .. b}` with `y.val ≤ y'.val` satisfy `x.val < y'.val`.
-/
theorem theta_zero_subcase2_disjoint {b c : ℕ} (hb : 0 < b)
    {D : Digraph (Fin (0 + b + c + 2))} (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hcard : D.complSpectrum.ncard = 3) (hle : thetaDigraph 0 b c ≤ D)
    {x y x' y' : Fin (0 + b + c + 2)}
    (hne : (x, y) ≠ (x', y'))
    (hb1 : 1 ≤ y.val ∧ y.val < x.val ∧ x.val ≤ b)
    (hb2 : 1 ≤ y'.val ∧ y'.val < x'.val ∧ x'.val ≤ b)
    (hadj1 : D.Adj x y) (hadj2 : D.Adj x' y')
    (hle_y : y.val ≤ y'.val) : x.val < y'.val := by
  by_contra hnot_lt
  have hy'_le_x : y'.val ≤ x.val := by omega
  rcases le_or_gt x'.val x.val with hx'_le | hx_lt_x'
  · -- Subcase 2a (`y ≤ y' < x' ≤ x`): induce on `[y, x]`.
    let S : Set (Fin (0 + b + c + 2)) := {u | y.val ≤ u.val ∧ u.val ≤ x.val}
    have hyS : y ∈ S := ⟨le_rfl, by omega⟩
    have hxS : x ∈ S := ⟨by omega, le_rfl⟩
    have hy'S : y' ∈ S := ⟨hle_y, hy'_le_x⟩
    have hx'S : x' ∈ S := ⟨by omega, hx'_le⟩
    have hSU : S ≠ Set.univ := fun hU ↦ by
      have h0 : (⟨0, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := hU ▸ Set.mem_univ _
      change y.val ≤ 0 ∧ 0 ≤ x.val at h0; omega
    have hSsc := interval_isSC hb hle (p := y) (q := x) (by omega) hadj1
    by_cases hx'_eq : x'.val = x.val
    · have hy_ne : y ≠ y' := fun hy_eq ↦ hne (Prod.ext (Fin.ext hx'_eq.symm) hy_eq)
      have hne_out : (⟨y, hyS⟩ : S) ≠ ⟨y', hy'S⟩ := fun h ↦ hy_ne (congrArg Subtype.val h)
      have hx_eq : x' = x := Fin.ext hx'_eq
      have hadj2' : D.Adj (⟨x, hxS⟩ : S).1 (⟨y', hy'S⟩ : S).1 := by
        dsimp only; rwa [← hx_eq]
      exact not_ncard_complSpectrum_eq_three_of_induce_two_out_adj hL hD ⟨y, hyS⟩ hSU hSsc
        (u := ⟨x, hxS⟩) hne_out hadj1 hadj2' hcard
    · have hx'_succ_S : (⟨x'.val + 1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S :=
        ⟨by dsimp only; omega, by dsimp only; omega⟩
      have hne_out : (⟨y', hy'S⟩ : S) ≠ ⟨⟨x'.val + 1, by omega⟩, hx'_succ_S⟩ := fun h ↦ by
        have h1 : y'.val = (⟨x'.val + 1, by omega⟩ : Fin (0 + b + c + 2)).val :=
          congrArg (fun z : S ↦ z.1.val) h
        dsimp only at h1; omega
      exact not_ncard_complSpectrum_eq_three_of_induce_two_out_adj hL hD ⟨y, hyS⟩ hSU hSsc
        (u := ⟨x', hx'S⟩) hne_out hadj2 (zero_step_adj hb hle x'.val (by omega)) hcard
  · -- Subcase 2b (`y ≤ y' ≤ x < x'`): induce on `[y, x']`.
    let S : Set (Fin (0 + b + c + 2)) := {u | y.val ≤ u.val ∧ u.val ≤ x'.val}
    have hyS : y ∈ S := ⟨le_rfl, by omega⟩
    have hxS : x ∈ S := ⟨by omega, by omega⟩
    have hy'S : y' ∈ S := ⟨hle_y, by omega⟩
    have hx'S : x' ∈ S := ⟨by omega, le_rfl⟩
    have hSU : S ≠ Set.univ := fun hU ↦ by
      have h0 : (⟨0, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := hU ▸ Set.mem_univ _
      change y.val ≤ 0 ∧ 0 ≤ x'.val at h0; omega
    have hmem_S : ∀ (i : ℕ) (_ : y.val ≤ i) (_ : i ≤ x'.val) (hlt : i < 0 + b + c + 2),
        (⟨i, hlt⟩ : Fin (0 + b + c + 2)) ∈ S := fun i h1 h2 _ ↦ ⟨h1, h2⟩
    have hy_to : ∀ (k : ℕ) (hk1 : y.val ≤ k) (hk2 : k ≤ x'.val),
        ReflTransGen (D.induce S).Adj ⟨y, hyS⟩ ⟨⟨k, by omega⟩, ⟨hk1, hk2⟩⟩ :=
      fun k hk1 hk2 ↦ reach_induce_zero (S := S) y.val k hk1 (by omega)
        (fun i hi1 hi2 ↦ hmem_S i hi1 (hi2.trans hk2) _)
        (fun i _ _ ↦ zero_step_adj hb hle i (by omega))
    have hto_x' : ∀ (k : ℕ) (hk1 : y.val ≤ k) (hk2 : k ≤ x'.val),
        ReflTransGen (D.induce S).Adj ⟨⟨k, by omega⟩, ⟨hk1, hk2⟩⟩ ⟨x', hx'S⟩ :=
      fun k hk1 hk2 ↦ reach_induce_zero (S := S) k x'.val hk2 x'.isLt
        (fun i hi1 hi2 ↦ hmem_S i (hk1.trans hi1) hi2 _)
        (fun i _ _ ↦ zero_step_adj hb hle i (by omega))
    have hy'_to_x : ReflTransGen (D.induce S).Adj ⟨y', hy'S⟩ ⟨x, hxS⟩ :=
      reach_induce_zero (S := S) y'.val x.val hy'_le_x x.isLt
        (fun i hi1 hi2 ↦ hmem_S i (hle_y.trans hi1) (by omega) _)
        (fun i _ _ ↦ zero_step_adj hb hle i (by omega))
    have hx'_to_y' : (D.induce S).Adj ⟨x', hx'S⟩ ⟨y', hy'S⟩ := induce_adj.mpr hadj2
    have hx_to_y : (D.induce S).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := induce_adj.mpr hadj1
    have hSsc : (D.induce S).IsStronglyConnected := fun u v ↦
      ((((hto_x' u.1.val u.2.1 u.2.2).tail hx'_to_y').trans hy'_to_x).tail hx_to_y).trans
        (hy_to v.1.val v.2.1 v.2.2)
    have hx_succ_S : (⟨x.val + 1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S :=
      ⟨by dsimp only; omega, by dsimp only; omega⟩
    have hne_out : (⟨y, hyS⟩ : S) ≠ ⟨⟨x.val + 1, by omega⟩, hx_succ_S⟩ := fun h ↦ by
      have h1 : y.val = (⟨x.val + 1, by omega⟩ : Fin (0 + b + c + 2)).val :=
        congrArg (fun z : S ↦ z.1.val) h
      dsimp only at h1; omega
    exact not_ncard_complSpectrum_eq_three_of_induce_two_out_adj hL hD ⟨y, hyS⟩ hSU hSsc
      (u := ⟨x, hxS⟩) hne_out hadj1 (zero_step_adj hb hle x.val (by omega)) hcard

/-- **Subcase 4** in Case 2 (`a = 0 < b`, lines 660–687): any arc from `{1 .. b}` to
`{b + 2 .. 0 + b + c + 1}` starts at `x.val = b` and its target `y` is unique. -/
theorem theta_zero_subcase4 {b c : ℕ} (hb : 0 < b)
    {D : Digraph (Fin (0 + b + c + 2))} (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hcard : D.complSpectrum.ncard = 3) (hle : thetaDigraph 0 b c ≤ D) :
    (∀ {x y : Fin (0 + b + c + 2)}, 1 ≤ x.val → x.val ≤ b → b + 2 ≤ y.val →
      D.Adj x y → x.val = b) ∧
    (∀ {y₁ y₂ : Fin (0 + b + c + 2)}, b + 2 ≤ y₁.val → b + 2 ≤ y₂.val →
      D.Adj ⟨b, by omega⟩ y₁ → D.Adj ⟨b, by omega⟩ y₂ → y₁ = y₂) := by
  refine ⟨fun {x y} hx1 hxb hyc hadj ↦ ?_, fun {y₁ y₂} hy1 hy2 hadj1 hadj2 ↦ ?_⟩
  · by_contra hne
    have hxlt : x.val < b := by omega
    let S : Set (Fin (0 + b + c + 2)) := {u | u.val ≤ x.val ∨ b + 1 ≤ u.val}
    have h0S : (⟨0, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := Or.inl (Nat.zero_le _)
    have h1S : (⟨1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := Or.inl hx1
    have hb1S : (⟨b + 1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := Or.inr le_rfl
    have hxS : x ∈ S := Or.inl le_rfl
    have hyS : y ∈ S := Or.inr (by omega)
    have hlastS : (⟨0 + b + c + 1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S :=
      Or.inr (by have := y.isLt; dsimp only; omega)
    have hSU : S ≠ Set.univ := fun hU ↦ by
      have hbS : (⟨b, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := hU ▸ Set.mem_univ _
      change b ≤ x.val ∨ b + 1 ≤ b at hbS; omega
    have h0_to_lo : ∀ (k : ℕ) (hk : k ≤ x.val),
        ReflTransGen (D.induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ ⟨⟨k, by omega⟩, Or.inl hk⟩ :=
      fun k hk ↦ reach_induce_zero (S := S) 0 k (Nat.zero_le _) (by omega)
        (fun i _ hi ↦ Or.inl (hi.trans hk)) (fun i _ _ ↦ zero_step_adj hb hle i (by omega))
    have hlo_to_x : ∀ (k : ℕ) (hk : k ≤ x.val),
        ReflTransGen (D.induce S).Adj ⟨⟨k, by omega⟩, Or.inl hk⟩ ⟨x, hxS⟩ :=
      fun k hk ↦ reach_induce_zero (S := S) k x.val hk x.isLt
        (fun i _ hi ↦ Or.inl hi) (fun i _ _ ↦ zero_step_adj hb hle i (by omega))
    have hb1_to_hi : ∀ (k : ℕ) (hk1 : b + 1 ≤ k) (hk2 : k < 0 + b + c + 2),
        ReflTransGen (D.induce S).Adj ⟨⟨b + 1, by omega⟩, hb1S⟩ ⟨⟨k, hk2⟩, Or.inr hk1⟩ :=
      fun k hk1 hk2 ↦ reach_induce_zero (S := S) (b + 1) k hk1 hk2
        (fun i hi _ ↦ Or.inr hi) (fun i _ _ ↦ zero_step_adj hb hle i (by omega))
    have hhi_to_last : ∀ (k : ℕ) (hk1 : b + 1 ≤ k) (hk2 : k < 0 + b + c + 2),
        ReflTransGen (D.induce S).Adj ⟨⟨k, hk2⟩, Or.inr hk1⟩
          ⟨⟨0 + b + c + 1, by omega⟩, hlastS⟩ :=
      fun k hk1 _ ↦ reach_induce_zero (S := S) k (0 + b + c + 1) (by have := y.isLt; omega)
        (by omega) (fun i hi _ ↦ Or.inr (hk1.trans hi)) (fun i _ hi2 ↦ zero_step_adj hb hle i hi2)
    have hx_to_y : (D.induce S).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := induce_adj.mpr hadj
    have hlast_to_0 : (D.induce S).Adj ⟨⟨0 + b + c + 1, by omega⟩, hlastS⟩
        ⟨⟨0, by omega⟩, h0S⟩ := induce_adj.mpr (zero_wrap_adj hb hle)
    have h0_to_b1 : (D.induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ ⟨⟨b + 1, by omega⟩, hb1S⟩ :=
      induce_adj.mpr (zero_chord_adj hb hle)
    have hSsc : (D.induce S).IsStronglyConnected := by
      intro u v
      have hu0 : ReflTransGen (D.induce S).Adj u ⟨⟨0, by omega⟩, h0S⟩ := by
        rcases u.2 with hulo | huhi
        · exact (((hlo_to_x u.1.val hulo).tail hx_to_y).trans
            (hhi_to_last y.val (by omega) y.isLt)).tail hlast_to_0
        · exact (hhi_to_last u.1.val huhi u.1.isLt).tail hlast_to_0
      have h0v : ReflTransGen (D.induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ v := by
        rcases v.2 with hvlo | hvhi
        · exact h0_to_lo v.1.val hvlo
        · exact (ReflTransGen.single h0_to_b1).trans (hb1_to_hi v.1.val hvhi v.1.isLt)
      exact hu0.trans h0v
    have hne_out : (⟨⟨1, by omega⟩, h1S⟩ : S) ≠ ⟨⟨b + 1, by omega⟩, hb1S⟩ := fun h ↦ by
      have h1 : (⟨1, by omega⟩ : Fin (0 + b + c + 2)).val =
          (⟨b + 1, by omega⟩ : Fin (0 + b + c + 2)).val := congrArg (fun z : S ↦ z.1.val) h
      dsimp only at h1; omega
    exact not_ncard_complSpectrum_eq_three_of_induce_two_out_adj hL hD ⟨_, h0S⟩ hSU hSsc
      (u := ⟨⟨0, by omega⟩, h0S⟩) hne_out
      (zero_step_adj hb hle 0 (by omega)) (zero_chord_adj hb hle) hcard
  · by_contra hne
    have hwlog : ∀ {z₁ z₂ : Fin (0 + b + c + 2)}, b + 2 ≤ z₁.val → z₁.val < z₂.val →
        D.Adj ⟨b, by omega⟩ z₁ → D.Adj ⟨b, by omega⟩ z₂ → False := by
      intro z₁ z₂ hz1 hlt hadj_z1 hadj_z2
      let S : Set (Fin (0 + b + c + 2)) := {u | u.val ≤ b ∨ z₁.val ≤ u.val}
      have hbS : (⟨b, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := Or.inl le_rfl
      have hz1S : z₁ ∈ S := Or.inr le_rfl
      have hz2S : z₂ ∈ S := Or.inr (by omega)
      have hSU : S ≠ Set.univ := fun hU ↦ by
        have hb1 : (⟨b + 1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := hU ▸ Set.mem_univ _
        change b + 1 ≤ b ∨ z₁.val ≤ b + 1 at hb1; omega
      have hSsc := skip_set_isSC hb hle (p := ⟨b, by omega⟩) (q := z₁)
        (by dsimp only; omega) hadj_z1
      have hne_z : (⟨z₁, hz1S⟩ : S) ≠ ⟨z₂, hz2S⟩ :=
        fun h ↦ (ne_of_lt hlt) (congrArg (fun w : S ↦ w.1.val) h)
      exact not_ncard_complSpectrum_eq_three_of_induce_two_out_adj hL hD ⟨_, hbS⟩ hSU hSsc
        (u := ⟨⟨b, by omega⟩, hbS⟩) hne_z hadj_z1 hadj_z2 hcard
    rcases lt_trichotomy y₁.val y₂.val with hlt | heq | hgt
    · exact hwlog hy1 hlt hadj1 hadj2
    · exact hne (Fin.ext heq)
    · exact hwlog hy2 hgt hadj2 hadj1

/-- **Subcase 5** in Case 2 (`a = 0 < b`, lines 689–707): any arc from
`{b + 2 .. 0 + b + c + 1}` to `{1 .. b}` ends at `y.val = 1` and its source `x` is unique. -/
theorem theta_zero_subcase5 {b c : ℕ} (hb : 0 < b)
    {D : Digraph (Fin (0 + b + c + 2))} (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hcard : D.complSpectrum.ncard = 3) (hle : thetaDigraph 0 b c ≤ D) :
    (∀ {x y : Fin (0 + b + c + 2)}, b + 2 ≤ x.val → 1 ≤ y.val → y.val ≤ b →
      D.Adj x y → y.val = 1) ∧
    (∀ {x₁ x₂ : Fin (0 + b + c + 2)}, b + 2 ≤ x₁.val → b + 2 ≤ x₂.val →
      D.Adj x₁ ⟨1, by omega⟩ → D.Adj x₂ ⟨1, by omega⟩ → x₁ = x₂) := by
  refine ⟨fun {x y} hxc hy1 hyb hadj ↦ ?_, fun {x₁ x₂} hx1 hx2 hadj1 hadj2 ↦ ?_⟩
  · by_contra hne
    have hygt : 1 < y.val := by omega
    let S : Set (Fin (0 + b + c + 2)) := {u | u.val = 0 ∨ y.val ≤ u.val}
    have h0S : (⟨0, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := Or.inl rfl
    have hbS : (⟨b, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := Or.inr hyb
    have hb1S : (⟨b + 1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := Or.inr (by dsimp only; omega)
    have hxS : x ∈ S := Or.inr (by omega)
    have hyS : y ∈ S := Or.inr le_rfl
    have hlastS : (⟨0 + b + c + 1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S :=
      Or.inr (by have := x.isLt; dsimp only; omega)
    have hSU : S ≠ Set.univ := fun hU ↦ by
      have h1S : (⟨1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := hU ▸ Set.mem_univ _
      change 1 = 0 ∨ y.val ≤ 1 at h1S; omega
    have hy_to_hi : ∀ (k : ℕ) (hk1 : y.val ≤ k) (hk2 : k < 0 + b + c + 2),
        ReflTransGen (D.induce S).Adj ⟨y, hyS⟩ ⟨⟨k, hk2⟩, Or.inr hk1⟩ :=
      fun k hk1 hk2 ↦ reach_induce_zero (S := S) y.val k hk1 hk2
        (fun i hi _ ↦ Or.inr hi) (fun i _ _ ↦ zero_step_adj hb hle i (by omega))
    have hhi_to_last : ∀ (k : ℕ) (hk1 : y.val ≤ k) (hk2 : k < 0 + b + c + 2),
        ReflTransGen (D.induce S).Adj ⟨⟨k, hk2⟩, Or.inr hk1⟩
          ⟨⟨0 + b + c + 1, by omega⟩, hlastS⟩ :=
      fun k hk1 _ ↦ reach_induce_zero (S := S) k (0 + b + c + 1) (by have := x.isLt; omega)
        (by omega) (fun i hi _ ↦ Or.inr (hk1.trans hi)) (fun i _ hi2 ↦ zero_step_adj hb hle i hi2)
    have hb1_to_x : ReflTransGen (D.induce S).Adj ⟨⟨b + 1, by omega⟩, hb1S⟩ ⟨x, hxS⟩ :=
      reach_induce_zero (S := S) (b + 1) x.val (by omega) x.isLt
        (fun i hi _ ↦ Or.inr (hyb.trans (Nat.le_succ b |>.trans hi)))
        (fun i _ _ ↦ zero_step_adj hb hle i (by omega))
    have h0_to_b1 : (D.induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ ⟨⟨b + 1, by omega⟩, hb1S⟩ :=
      induce_adj.mpr (zero_chord_adj hb hle)
    have hx_to_y : (D.induce S).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := induce_adj.mpr hadj
    have hlast_to_0 : (D.induce S).Adj ⟨⟨0 + b + c + 1, by omega⟩, hlastS⟩
        ⟨⟨0, by omega⟩, h0S⟩ := induce_adj.mpr (zero_wrap_adj hb hle)
    have hSsc : (D.induce S).IsStronglyConnected := by
      intro u v
      have hu0 : ReflTransGen (D.induce S).Adj u ⟨⟨0, by omega⟩, h0S⟩ := by
        rcases u.2 with hu0_eq | huhi
        · have heq : u = ⟨⟨0, by omega⟩, h0S⟩ := Subtype.ext (Fin.ext hu0_eq)
          rw [heq]
        · exact (hhi_to_last u.1.val huhi u.1.isLt).tail hlast_to_0
      have h0v : ReflTransGen (D.induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ v := by
        rcases v.2 with hv0_eq | hvhi
        · have heq : v = ⟨⟨0, by omega⟩, h0S⟩ := Subtype.ext (Fin.ext hv0_eq)
          rw [heq]
        · exact (((ReflTransGen.single h0_to_b1).trans hb1_to_x).tail hx_to_y).trans
            (hy_to_hi v.1.val hvhi v.1.isLt)
      exact hu0.trans h0v
    have hne_in : (⟨⟨0, by omega⟩, h0S⟩ : S) ≠ ⟨⟨b, by omega⟩, hbS⟩ := fun h ↦ by
      have h1 : (⟨0, by omega⟩ : Fin (0 + b + c + 2)).val =
          (⟨b, by omega⟩ : Fin (0 + b + c + 2)).val := congrArg (fun z : S ↦ z.1.val) h
      dsimp only at h1; omega
    exact not_ncard_complSpectrum_eq_three_of_induce_two_in_adj hL hD ⟨_, hb1S⟩ hSU hSsc
      (u := ⟨⟨b + 1, by omega⟩, hb1S⟩) hne_in
      (zero_chord_adj hb hle) (zero_step_adj hb hle b (by omega)) hcard
  · by_contra hne
    have hwlog : ∀ {z₁ z₂ : Fin (0 + b + c + 2)}, b + 2 ≤ z₁.val → z₁.val < z₂.val →
        D.Adj z₁ ⟨1, by omega⟩ → D.Adj z₂ ⟨1, by omega⟩ → False := by
      intro z₁ z₂ hz1 hlt hadj_z1 hadj_z2
      let S : Set (Fin (0 + b + c + 2)) := {u | 1 ≤ u.val ∧ u.val ≤ z₂.val}
      have h1S : (⟨1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S :=
        ⟨le_rfl, by have := z₂.isLt; dsimp only; omega⟩
      have hz1S : z₁ ∈ S := ⟨by omega, by omega⟩
      have hz2S : z₂ ∈ S := ⟨by omega, le_rfl⟩
      have hSU : S ≠ Set.univ := fun hU ↦ by
        have h0 : (⟨0, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := hU ▸ Set.mem_univ _
        change 1 ≤ 0 ∧ 0 ≤ z₂.val at h0; omega
      have hSsc := interval_isSC hb hle (p := ⟨1, by omega⟩) (q := z₂)
        (by dsimp only; omega) hadj_z2
      have hne_z : (⟨z₁, hz1S⟩ : S) ≠ ⟨z₂, hz2S⟩ :=
        fun h ↦ (ne_of_lt hlt) (congrArg (fun w : S ↦ w.1.val) h)
      exact not_ncard_complSpectrum_eq_three_of_induce_two_in_adj hL hD ⟨_, h1S⟩ hSU hSsc
        (u := ⟨⟨1, by omega⟩, h1S⟩) hne_z hadj_z1 hadj_z2 hcard
    rcases lt_trichotomy x₁.val x₂.val with hlt | heq | hgt
    · exact hwlog hx1 hlt hadj1 hadj2
    · exact hne (Fin.ext heq)
    · exact hwlog hx2 hgt hadj2 hadj1

end CaseZeroSubcases

end Papers.arxiv_2112_04097
