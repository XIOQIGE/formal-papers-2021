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

public import Papers.arxiv_2112_04097.Preliminaries
public import Papers.arxiv_2112_04097.InftyDigraph
public import Papers.arxiv_2112_04097.ThetaDigraph
public import Papers.arxiv_2112_04097.ThetaSpectrum
public import Papers.arxiv_2112_04097.FamiliesDefs

import Mathlib.Data.Set.Card

/-!
# Section 4.2 (`θ`-Family Characterization): Vertex Count and Case 1 (`1 ≤ a ≤ b`)

Formalization of Corollary 4.4, the shared AC-cycle chord exclusion lemma, and Case 1 (`1 ≤ a ≤ b`)
of Theorem 4.3 from Section 4.2 of Diego Bravo, Florencia Cubría, Marcelo Fiori, and Vilmar
Trevisan, *Characterization of digraphs with three complementarity eigenvalues*
(`arXiv:2112.04097v2`).

## Main declarations

- `Papers.arxiv_2112_04097.cor_theta_subdigraph_card`: Corollary 4.4 (`a + b + c + 2` vertices).
- `Papers.arxiv_2112_04097.theta_no_extra_arc_in_AC`: Subcase 1 chord exclusion on
  `V(\vec{P}_{a+2}) ∪ V(\vec{P}_{c+2})` for all `0 < b` (including `a = 0`).
- `Papers.arxiv_2112_04097.thm_theta_family_case_pos`: Case 1 (`1 ≤ a ≤ b`) of Theorem 4.3,
  showing that `D` is a `θ`-digraph, a Type 3 digraph, or a Type 5 digraph.

## Source correspondence

- `arxiv_Characterization_of_digraphs_with_three_complementarity_eigenvalues.tex`
  (`arXiv:2112.04097v2`, Section 4.2, Theorem 4.3 Case 1 and Corollary 4.4).
-/

public section

namespace Papers.arxiv_2112_04097

open Digraph Finset Function Relation

section VertexCardAndSubcaseAC

/-- **Corollary 4.4** (and opening step of Theorem 4.3, lines 470–472, 760–762): if a finite
loopless strongly connected digraph `D` with three complementarity eigenvalues contains a copy of
`thetaDigraph a b c` (`0 < b`), then `D` has exactly `a + b + c + 2` vertices. -/
theorem cor_theta_subdigraph_card {V : Type*} [Fintype V] {D : Digraph V}
    (hL : D.IsLoopless) (hD : D.IsStronglyConnected) (hcard : D.complSpectrum.ncard = 3)
    {a b c : ℕ} (hb : 0 < b) (hcopy : (thetaDigraph a b c).ContainsCopy D) :
    Fintype.card V = a + b + c + 2 := by
  obtain ⟨f⟩ := hcopy
  let S : Set V := Set.range f
  have h0_mem : f ⟨0, by omega⟩ ∈ S := ⟨⟨0, by omega⟩, rfl⟩
  have hSne : S.Nonempty := ⟨f ⟨0, by omega⟩, h0_mem⟩
  have hSsc : (D.induce S).IsStronglyConnected := by
    rintro ⟨_, u, rfl⟩ ⟨_, v, rfl⟩
    have hreach := thetaDigraph_isStronglyConnected (a := a) (c := c) hb u v
    induction hreach with
    | refl => exact .refl
    | @tail p q _ hpq ih =>
      exact ih.tail (induce_adj.mpr (f.map_adj hpq))
  let w₁ : Fin (a + b + c + 2) := if a = 0 then ⟨a + b + 1, by omega⟩ else ⟨1, by omega⟩
  let w₂ : Fin (a + b + c + 2) := ⟨a + 1, by omega⟩
  have hw₁_val : w₁.val = if a = 0 then a + b + 1 else 1 := by
    dsimp [w₁]; split_ifs <;> rfl
  have hw_ne : w₁ ≠ w₂ := Fin.ne_of_val_ne (by
    rw [hw₁_val]; change (if a = 0 then a + b + 1 else 1) ≠ a + 1; split_ifs <;> omega)
  have hadj₁ : (thetaDigraph a b c).Adj ⟨0, by omega⟩ w₁ := by
    rw [thetaDigraph_adj, hw₁_val]
    by_cases ha0 : a = 0
    · left; right; simp [ha0]
    · left; left; simp [ha0]; omega
  have hadj₂ : (thetaDigraph a b c).Adj ⟨0, by omega⟩ w₂ := by
    rw [thetaDigraph_adj]; right; left; left; exact ⟨rfl, hb, rfl⟩
  have hSU : S = Set.univ := by
    by_contra hproper
    let v₁ : S := ⟨f w₁, w₁, rfl⟩
    let v₂ : S := ⟨f w₂, w₂, rfl⟩
    have hv_ne : v₁ ≠ v₂ := fun h ↦ hw_ne (f.injective (congrArg Subtype.val h))
    exact not_ncard_complSpectrum_eq_three_of_induce_two_out_adj hL hD hSne hproper hSsc
      (u := ⟨f ⟨0, by omega⟩, h0_mem⟩) hv_ne (f.map_adj hadj₁) (f.map_adj hadj₂) hcard
  have hsurj : Surjective f := Set.range_eq_univ.mp hSU
  have heq := Fintype.card_of_bijective ⟨f.injective, hsurj⟩
  rw [Fintype.card_fin] at heq
  exact heq.symm

/-- **Subcase 1** of Theorem 4.3 (lines 500–514): for any `0 < b` (including `a = 0`), no extra arc
can be added to `thetaDigraph a b c` with both endpoints in `V(\vec{P}_{a+2}) ∪ V(\vec{P}_{c+2})`.
-/
theorem theta_no_extra_arc_in_AC {a b c : ℕ} (hb : 0 < b)
    {D : Digraph (Fin (a + b + c + 2))} (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hcard : D.complSpectrum.ncard = 3) (hle : thetaDigraph a b c ≤ D)
    {x y : Fin (a + b + c + 2)}
    (hx : x.val ≤ a ∨ a + b + 1 ≤ x.val) (hy : y.val ≤ a ∨ a + b + 1 ≤ y.val)
    (hadj : D.Adj x y) : (thetaDigraph a b c).Adj x y := by
  by_contra hnot
  let S : Set (Fin (a + b + c + 2)) := {u | u.val ≤ a ∨ a + b + 1 ≤ u.val}
  have hxS : x ∈ S := hx
  have hyS : y ∈ S := hy
  have hSne : S.Nonempty := ⟨x, hxS⟩
  have hSU : S ≠ Set.univ := fun hU ↦ by
    have hmem : (⟨a + 1, by omega⟩ : Fin (a + b + c + 2)) ∈ S := hU ▸ Set.mem_univ _
    change a + 1 ≤ a ∨ a + b + 1 ≤ a + 1 at hmem
    omega
  obtain ⟨φ⟩ := thetaDigraph_cycleAC_iso a b c hb
  have hcyc : ((thetaDigraph a b c).induce S).IsCycleDigraph := ⟨a + c + 2, by omega, ⟨φ⟩⟩
  have hSsc_theta : ((thetaDigraph a b c).induce S).IsStronglyConnected :=
    hcyc.isStronglyConnected
  have hle_ind : (thetaDigraph a b c).induce S ≤ D.induce S :=
    fun u v huv ↦ induce_adj.mpr (hle (induce_adj.mp huv))
  have hSsc : (D.induce S).IsStronglyConnected := hSsc_theta.mono hle_ind
  let z_idx : Fin (a + c + 2) :=
    ⟨((φ ⟨x, hxS⟩).val + 1) % (a + c + 2), Nat.mod_lt _ (by omega)⟩
  let z : S := φ.symm z_idx
  have hadj_z_cyc : (directedCycle (a + c + 2)).Adj (φ ⟨x, hxS⟩) (φ z) := by
    have hsymm : φ z = z_idx := φ.apply_symm_apply z_idx
    rw [hsymm, directedCycle_adj]
  have hadj_z_theta : (thetaDigraph a b c).Adj x z.1 :=
    induce_adj.mp ((φ.map_rel_iff).mp hadj_z_cyc)
  have hzy : z ≠ ⟨y, hyS⟩ := fun h ↦ by
    have h1 : z.1 = y := congrArg Subtype.val h
    exact hnot (h1 ▸ hadj_z_theta)
  exact not_ncard_complSpectrum_eq_three_of_induce_two_out_adj hL hD hSne hSU hSsc
    (u := ⟨x, hxS⟩) hzy (hle hadj_z_theta) hadj hcard

end VertexCardAndSubcaseAC

section CasePosHelpers

/-- **Subcases 2 & 3** of Theorem 4.3 Case 1 (`1 ≤ a`, lines 516–535): no extra arc can be added
to `thetaDigraph a b c` with both endpoints in `V(\vec{P}_{b+2}) ∪ V(\vec{P}_{c+2})`. -/
private lemma theta_no_extra_arc_in_BC {a b c : ℕ} (ha : 1 ≤ a) (hb : 0 < b)
    {D : Digraph (Fin (a + b + c + 2))} (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hcard : D.complSpectrum.ncard = 3) (hle : thetaDigraph a b c ≤ D)
    {x y : Fin (a + b + c + 2)}
    (hx : x.val = 0 ∨ a + 1 ≤ x.val) (hy : y.val = 0 ∨ a + 1 ≤ y.val)
    (hadj : D.Adj x y) : (thetaDigraph a b c).Adj x y := by
  by_contra hnot
  let S : Set (Fin (a + b + c + 2)) := {u | u.val = 0 ∨ a + 1 ≤ u.val}
  have hxS : x ∈ S := hx
  have hyS : y ∈ S := hy
  have hSne : S.Nonempty := ⟨x, hxS⟩
  have hSU : S ≠ Set.univ := fun hU ↦ by
    have hmem : (⟨1, by omega⟩ : Fin (a + b + c + 2)) ∈ S := hU ▸ Set.mem_univ _
    change 1 = 0 ∨ a + 1 ≤ 1 at hmem
    omega
  obtain ⟨φ⟩ := thetaDigraph_cycleBC_iso a b c (by omega) hb
  have hcyc : ((thetaDigraph a b c).induce S).IsCycleDigraph := ⟨b + c + 2, by omega, ⟨φ⟩⟩
  have hle_ind : (thetaDigraph a b c).induce S ≤ D.induce S :=
    fun u v huv ↦ induce_adj.mpr (hle (induce_adj.mp huv))
  have hSsc : (D.induce S).IsStronglyConnected := hcyc.isStronglyConnected.mono hle_ind
  let z_idx : Fin (b + c + 2) :=
    ⟨((φ ⟨x, hxS⟩).val + 1) % (b + c + 2), Nat.mod_lt _ (by omega)⟩
  let z : S := φ.symm z_idx
  have hadj_z_cyc : (directedCycle (b + c + 2)).Adj (φ ⟨x, hxS⟩) (φ z) := by
    have hsymm : φ z = z_idx := φ.apply_symm_apply z_idx
    rw [hsymm, directedCycle_adj]
  have hadj_z_theta : (thetaDigraph a b c).Adj x z.1 :=
    induce_adj.mp ((φ.map_rel_iff).mp hadj_z_cyc)
  have hzy : z ≠ ⟨y, hyS⟩ := fun h ↦ by
    have h1 : z.1 = y := congrArg Subtype.val h
    exact hnot (h1 ▸ hadj_z_theta)
  exact not_ncard_complSpectrum_eq_three_of_induce_two_out_adj hL hD hSne hSU hSsc
    (u := ⟨x, hxS⟩) hzy (hle hadj_z_theta) hadj hcard

private lemma reach_induce_range {N : ℕ} {D : Digraph (Fin N)} {S : Set (Fin N)}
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
    intro d
    induction d with
    | zero =>
      intro hd
      have heq : (⟨⟨k + 0, by omega⟩, hmem (k + 0) (by omega) hd⟩ : S) =
          ⟨⟨k, by omega⟩, hmem k le_rfl hkm⟩ :=
        Subtype.ext (Fin.ext (by simp))
      rw [heq]
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hstep : (D.induce S).Adj
          ⟨⟨k + d, by omega⟩, hmem (k + d) (by omega) (by omega)⟩
          ⟨⟨k + (d + 1), by omega⟩, hmem (k + (d + 1)) (by omega) hd⟩ := by
        rw [induce_adj]
        simpa [add_assoc] using hadj (k + d) (by omega) (by omega)
      exact hprev.tail hstep
  have h := haux (m - k) (by omega)
  convert h using 1
  exact Subtype.ext (Fin.ext (by dsimp only; omega))

/-- **Subcase 4** of Theorem 4.3 Case 1 (lines 537–562): any arc from `{1 .. a}` to
`{a + 1 .. a + b}` must be `(v_a, w_b) = (a, a + 1)`. -/
private lemma theta_subcase4_pos {a b c : ℕ} (ha : 1 ≤ a) (hb : 0 < b)
    {D : Digraph (Fin (a + b + c + 2))} (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hcard : D.complSpectrum.ncard = 3) (hle : thetaDigraph a b c ≤ D)
    {x y : Fin (a + b + c + 2)} (hx1 : 1 ≤ x.val) (hxa : x.val ≤ a)
    (hya : a + 1 ≤ y.val) (hyb : y.val ≤ a + b) (hadj : D.Adj x y) :
    x.val = a ∧ y.val = a + 1 := by
  have hadj_lo : ∀ (i : ℕ) (_ : i < a),
      D.Adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := fun i hi ↦
    hle (by rw [thetaDigraph_adj]; left; left; exact ⟨hi, rfl⟩)
  have hadj_hi : ∀ (i : ℕ) (_ : a + 1 ≤ i) (_ : i < a + b + c + 1),
      D.Adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := fun i hi1 hi2 ↦
    hle (by
      rw [thetaDigraph_adj]
      by_cases h1 : i < a + b
      · right; left; right; left; exact ⟨hi1, h1, rfl⟩
      · by_cases h2 : i = a + b
        · right; left; right; right; exact ⟨hb, h2, by dsimp only; omega⟩
        · right; right; left; exact ⟨by dsimp only; omega, hi2, rfl⟩)
  have hx_eq : x.val = a := by
    by_contra hne
    have hxlt : x.val < a := by omega
    let S : Set (Fin (a + b + c + 2)) := {u | u.val ≤ x.val ∨ a + 1 ≤ u.val}
    have h0S : (⟨0, by omega⟩ : Fin (a + b + c + 2)) ∈ S := Or.inl (Nat.zero_le _)
    have h1S : (⟨1, by omega⟩ : Fin (a + b + c + 2)) ∈ S := Or.inl hx1
    have ha1S : (⟨a + 1, by omega⟩ : Fin (a + b + c + 2)) ∈ S := Or.inr le_rfl
    have hxS : x ∈ S := Or.inl le_rfl
    have hyS : y ∈ S := Or.inr hya
    have hlastS : (⟨a + b + c + 1, by omega⟩ : Fin (a + b + c + 2)) ∈ S :=
      Or.inr (by dsimp only; omega)
    have hSU : S ≠ Set.univ := fun hU ↦ by
      have haS : (⟨a, by omega⟩ : Fin (a + b + c + 2)) ∈ S := hU ▸ Set.mem_univ _
      change a ≤ x.val ∨ a + 1 ≤ a at haS
      omega
    have h0_to_lo : ∀ (k : ℕ) (hk : k ≤ x.val),
        ReflTransGen (D.induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ ⟨⟨k, by omega⟩, Or.inl hk⟩ :=
      fun k hk ↦ reach_induce_range 0 k (Nat.zero_le _) (by omega)
        (fun i _ hi ↦ Or.inl (by dsimp only; omega))
        (fun i _ hi ↦ hadj_lo i (by omega))
    have hlo_to_x : ∀ (k : ℕ) (hk : k ≤ x.val),
        ReflTransGen (D.induce S).Adj ⟨⟨k, by omega⟩, Or.inl hk⟩ ⟨x, hxS⟩ :=
      fun k hk ↦ reach_induce_range k x.val hk x.isLt
        (fun i _ hi ↦ Or.inl hi) (fun i _ hi ↦ hadj_lo i (by omega))
    have ha1_to_hi : ∀ (k : ℕ) (hk1 : a + 1 ≤ k) (hk2 : k < a + b + c + 2),
        ReflTransGen (D.induce S).Adj ⟨⟨a + 1, by omega⟩, ha1S⟩ ⟨⟨k, hk2⟩, Or.inr hk1⟩ :=
      fun k hk1 hk2 ↦ reach_induce_range (a + 1) k hk1 hk2
        (fun i hi _ ↦ Or.inr hi) (fun i hi1 hi2 ↦ hadj_hi i hi1 (by omega))
    have hhi_to_last : ∀ (k : ℕ) (hk1 : a + 1 ≤ k) (hk2 : k < a + b + c + 2),
        ReflTransGen (D.induce S).Adj ⟨⟨k, hk2⟩, Or.inr hk1⟩
          ⟨⟨a + b + c + 1, by omega⟩, hlastS⟩ :=
      fun k hk1 hk2 ↦ reach_induce_range k (a + b + c + 1) (by omega) (by omega)
        (fun i hi _ ↦ Or.inr (by dsimp only; omega))
        (fun i hi1 hi2 ↦ hadj_hi i (by omega) hi2)
    have hlast_to_0 : (D.induce S).Adj ⟨⟨a + b + c + 1, by omega⟩, hlastS⟩
        ⟨⟨0, by omega⟩, h0S⟩ :=
      induce_adj.mpr (hle (by rw [thetaDigraph_adj]; right; right; right; exact ⟨rfl, rfl⟩))
    have h0_to_a1 : (D.induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ ⟨⟨a + 1, by omega⟩, ha1S⟩ :=
      induce_adj.mpr (hle (by rw [thetaDigraph_adj]; right; left; left; exact ⟨rfl, hb, rfl⟩))
    have hx_to_y : (D.induce S).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := induce_adj.mpr hadj
    have hy_to_0 : ReflTransGen (D.induce S).Adj ⟨y, hyS⟩ ⟨⟨0, by omega⟩, h0S⟩ :=
      (hhi_to_last y.val hya y.isLt).tail hlast_to_0
    have hSsc : (D.induce S).IsStronglyConnected := by
      intro u v
      have hu0 : ReflTransGen (D.induce S).Adj u ⟨⟨0, by omega⟩, h0S⟩ := by
        rcases u.2 with hulo | huhi
        · exact ((hlo_to_x u.1.val hulo).tail hx_to_y).trans hy_to_0
        · exact (hhi_to_last u.1.val huhi u.1.isLt).tail hlast_to_0
      have h0v : ReflTransGen (D.induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ v := by
        rcases v.2 with hvlo | hvhi
        · exact h0_to_lo v.1.val hvlo
        · exact (Relation.ReflTransGen.single h0_to_a1).trans (ha1_to_hi v.1.val hvhi v.1.isLt)
      exact hu0.trans h0v
    have hne1 : (⟨⟨1, by omega⟩, h1S⟩ : S) ≠ ⟨⟨a + 1, by omega⟩, ha1S⟩ :=
      fun h ↦ by
        have h1 : (⟨1, by omega⟩ : Fin (a + b + c + 2)).val =
            (⟨a + 1, by omega⟩ : Fin (a + b + c + 2)).val := congrArg (fun z : S ↦ z.1.val) h
        dsimp only at h1
        omega
    exact not_ncard_complSpectrum_eq_three_of_induce_two_out_adj hL hD ⟨_, h0S⟩ hSU hSsc
      (u := ⟨⟨0, by omega⟩, h0S⟩) hne1
      (hle (by rw [thetaDigraph_adj]; left; left; exact ⟨by dsimp only; omega, rfl⟩))
      (hle (by rw [thetaDigraph_adj]; right; left; left; exact ⟨rfl, hb, rfl⟩)) hcard
  refine ⟨hx_eq, ?_⟩
  by_contra hy_ne
  have hygt : a + 1 < y.val := by omega
  let S : Set (Fin (a + b + c + 2)) := {u | u.val ≤ a ∨ y.val ≤ u.val}
  have h0S : (⟨0, by omega⟩ : Fin (a + b + c + 2)) ∈ S := Or.inl (Nat.zero_le _)
  have haS : (⟨a, by omega⟩ : Fin (a + b + c + 2)) ∈ S := Or.inl le_rfl
  have habS : (⟨a + b, by omega⟩ : Fin (a + b + c + 2)) ∈ S := Or.inr hyb
  have hvS : (⟨a + b + 1, by omega⟩ : Fin (a + b + c + 2)) ∈ S :=
    Or.inr (by dsimp only; omega)
  have hlastS : (⟨a + b + c + 1, by omega⟩ : Fin (a + b + c + 2)) ∈ S :=
    Or.inr (by dsimp only; omega)
  have hxS : x ∈ S := Or.inl hxa
  have hyS : y ∈ S := Or.inr le_rfl
  have hSU : S ≠ Set.univ := fun hU ↦ by
    have ha1 : (⟨a + 1, by omega⟩ : Fin (a + b + c + 2)) ∈ S := hU ▸ Set.mem_univ _
    change a + 1 ≤ a ∨ y.val ≤ a + 1 at ha1
    omega
  have h0_to_lo : ∀ (k : ℕ) (hk : k ≤ a),
      ReflTransGen (D.induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ ⟨⟨k, by omega⟩, Or.inl hk⟩ :=
    fun k hk ↦ reach_induce_range 0 k (Nat.zero_le _) (by omega)
      (fun i _ hi ↦ Or.inl (hi.trans hk)) (fun i _ hi ↦ hadj_lo i (by omega))
  have hlo_to_a : ∀ (k : ℕ) (hk : k ≤ a),
      ReflTransGen (D.induce S).Adj ⟨⟨k, by omega⟩, Or.inl hk⟩ ⟨⟨a, by omega⟩, haS⟩ :=
    fun k hk ↦ reach_induce_range k a hk (by omega)
      (fun i _ hi ↦ Or.inl hi) (fun i _ hi ↦ hadj_lo i hi)
  have hy_to_hi : ∀ (k : ℕ) (hk1 : y.val ≤ k) (hk2 : k < a + b + c + 2),
      ReflTransGen (D.induce S).Adj ⟨y, hyS⟩ ⟨⟨k, hk2⟩, Or.inr hk1⟩ :=
    fun k hk1 hk2 ↦ reach_induce_range y.val k hk1 hk2
      (fun i hi _ ↦ Or.inr hi) (fun i hi1 hi2 ↦ hadj_hi i (by omega) (by omega))
  have hhi_to_last : ∀ (k : ℕ) (hk1 : y.val ≤ k) (hk2 : k < a + b + c + 2),
      ReflTransGen (D.induce S).Adj ⟨⟨k, hk2⟩, Or.inr hk1⟩
        ⟨⟨a + b + c + 1, by omega⟩, hlastS⟩ :=
    fun k hk1 hk2 ↦ reach_induce_range k (a + b + c + 1) (by omega) (by omega)
      (fun i hi _ ↦ Or.inr (by dsimp only; omega))
      (fun i hi1 hi2 ↦ hadj_hi i (by omega) hi2)
  have hlast_to_0 : (D.induce S).Adj ⟨⟨a + b + c + 1, by omega⟩, hlastS⟩
      ⟨⟨0, by omega⟩, h0S⟩ :=
    induce_adj.mpr (hle (by rw [thetaDigraph_adj]; right; right; right; exact ⟨rfl, rfl⟩))
  have ha_eq_x : (⟨⟨a, by omega⟩, haS⟩ : S) = ⟨x, hxS⟩ :=
    Subtype.ext (Fin.ext hx_eq.symm)
  have ha_to_y : (D.induce S).Adj ⟨⟨a, by omega⟩, haS⟩ ⟨y, hyS⟩ := by
    rw [ha_eq_x]; exact induce_adj.mpr hadj
  have hSsc : (D.induce S).IsStronglyConnected := by
    intro u v
    have hu0 : ReflTransGen (D.induce S).Adj u ⟨⟨0, by omega⟩, h0S⟩ := by
      rcases u.2 with hulo | huhi
      · exact (((hlo_to_a u.1.val hulo).tail ha_to_y).trans
          (hhi_to_last y.val le_rfl y.isLt)).tail hlast_to_0
      · exact (hhi_to_last u.1.val huhi u.1.isLt).tail hlast_to_0
    have h0v : ReflTransGen (D.induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ v := by
      rcases v.2 with hvlo | hvhi
      · exact h0_to_lo v.1.val hvlo
      · exact ((h0_to_lo a le_rfl).tail ha_to_y).trans (hy_to_hi v.1.val hvhi v.1.isLt)
    exact hu0.trans h0v
  have hne_in : (⟨⟨a, by omega⟩, haS⟩ : S) ≠ ⟨⟨a + b, by omega⟩, habS⟩ :=
    fun h ↦ by
      have h1 : (⟨a, by omega⟩ : Fin (a + b + c + 2)).val =
          (⟨a + b, by omega⟩ : Fin (a + b + c + 2)).val := congrArg (fun z : S ↦ z.1.val) h
      dsimp only at h1
      omega
  exact not_ncard_complSpectrum_eq_three_of_induce_two_in_adj hL hD ⟨_, hvS⟩ hSU hSsc
    (u := ⟨⟨a + b + 1, by omega⟩, hvS⟩) hne_in
    (hle (by rw [thetaDigraph_adj]; left; right; exact ⟨rfl, rfl⟩))
    (hle (by rw [thetaDigraph_adj]; right; left; right; right; exact ⟨hb, rfl, rfl⟩)) hcard

private def swapEquiv (a b c : ℕ) : Fin (a + b + c + 2) ≃ Fin (b + a + c + 2) :=
  ⟨thetaSwapFun a b c, thetaSwapFun b a c, thetaSwapFun_invol, thetaSwapFun_invol⟩

private lemma swapFun_adj {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    {x y : Fin (a + b + c + 2)} (hxy : (thetaDigraph a b c).Adj x y) :
    (thetaDigraph b a c).Adj (thetaSwapFun a b c x) (thetaSwapFun a b c y) := by
  rw [thetaDigraph_adj] at hxy ⊢
  have hx := x.isLt
  have hy := y.isLt
  rcases hxy with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, _, h2⟩ | ⟨h1, h2, h3⟩ | ⟨_, h1, h2⟩) |
      (⟨h1, h2, h3⟩ | ⟨h1, h2⟩))
  · by_cases hx0 : x.val = 0
    · right; left; left
      rw [thetaSwapFun_val_zero hx0,
        thetaSwapFun_val_A (a := a) (b := b) (c := c) (by omega) (by omega)]
      exact ⟨rfl, ha, by omega⟩
    · right; left; right; left
      rw [thetaSwapFun_val_A (a := a) (b := b) (c := c) hx0 (by omega),
        thetaSwapFun_val_A (a := a) (b := b) (c := c) (by omega) (by omega)]
      exact ⟨by omega, by omega, by omega⟩
  · right; left; right; right
    rw [thetaSwapFun_val_A (a := a) (b := b) (c := c) (by omega) (by omega),
      thetaSwapFun_val_C (a := a) (b := b) (c := c) (by omega)]
    exact ⟨ha, by omega, by omega⟩
  · left; left
    rw [thetaSwapFun_val_zero h1,
      thetaSwapFun_val_B (a := a) (b := b) (c := c) (by omega) (by omega)]
    exact ⟨hb, by omega⟩
  · left; left
    rw [thetaSwapFun_val_B (a := a) (b := b) (c := c) (by omega) (by omega),
      thetaSwapFun_val_B (a := a) (b := b) (c := c) (by omega) (by omega)]
    exact ⟨by omega, by omega⟩
  · left; right
    rw [thetaSwapFun_val_B (a := a) (b := b) (c := c) (by omega) (by omega),
      thetaSwapFun_val_C (a := a) (b := b) (c := c) (by omega)]
    exact ⟨by omega, by omega⟩
  · right; right; left
    rw [thetaSwapFun_val_C (a := a) (b := b) (c := c) h1,
      thetaSwapFun_val_C (a := a) (b := b) (c := c) (by omega)]
    exact ⟨by omega, by omega, by omega⟩
  · right; right; right
    rw [thetaSwapFun_val_C (a := a) (b := b) (c := c) (by omega), thetaSwapFun_val_zero h2]
    exact ⟨by omega, rfl⟩

private lemma swapFun_adj_iff {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (u v : Fin (b + a + c + 2)) :
    (thetaDigraph a b c).Adj (thetaSwapFun b a c u) (thetaSwapFun b a c v) ↔
      (thetaDigraph b a c).Adj u v := by
  refine ⟨fun h ↦ ?_, swapFun_adj hb ha⟩
  have h1 := swapFun_adj ha hb h
  rwa [thetaSwapFun_invol u, thetaSwapFun_invol v] at h1

/-- **Subcase 5** of Theorem 4.3 Case 1 (lines 565–572), proved by conjugating `D` along
`swapEquiv a b c` and applying `theta_subcase4_pos`. -/
private lemma theta_subcase5_pos {a b c : ℕ} (ha : 1 ≤ a) (hb : 0 < b)
    {D : Digraph (Fin (a + b + c + 2))} (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hcard : D.complSpectrum.ncard = 3) (hle : thetaDigraph a b c ≤ D)
    {x y : Fin (a + b + c + 2)} (hxa : a + 1 ≤ x.val) (hxb : x.val ≤ a + b)
    (hy1 : 1 ≤ y.val) (hya : y.val ≤ a) (hadj : D.Adj x y) :
    x.val = a + b ∧ y.val = 1 := by
  let e := swapEquiv a b c
  let D' : Digraph (Fin (b + a + c + 2)) := D.mapEquiv e
  let φ : D.Iso D' := D.isoMapEquiv e
  have hL' : D'.IsLoopless := (φ.isLoopless_iff).mp hL
  have hD' : D'.IsStronglyConnected := (isStronglyConnected_mapEquiv_iff).mpr hD
  have hcard' : D'.complSpectrum.ncard = 3 := by rw [← φ.complSpectrum_eq]; exact hcard
  have hle' : thetaDigraph b a c ≤ D' := fun u v huv ↦ hle (swapFun_adj hb (by omega) huv)
  have hx'_val : (e x).val = x.val - a := thetaSwapFun_val_B (by omega) hxb
  have hy'_val : (e y).val = b + y.val := thetaSwapFun_val_A (by omega) hya
  have hadj' : D'.Adj (e x) (e y) := by
    rw [mapEquiv_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hadj
  have hres := theta_subcase4_pos (a := b) (b := a) (c := c) (by omega) (by omega)
    hL' hD' hcard' hle' (x := e x) (y := e y)
    (by rw [hx'_val]; omega) (by rw [hx'_val]; omega)
    (by rw [hy'_val]; omega) (by rw [hy'_val]; omega) hadj'
  rw [hx'_val, hy'_val] at hres
  omega

/-- Exhaustive extra-arc classification in Case 1 (`1 ≤ a ≤ b`): every arc of `D` not in
`thetaDigraph a b c` is either `(a, a + 1)` or `(a + b, 1)`. -/
private lemma theta_case_pos_adj_iff {a b c : ℕ} (ha : 1 ≤ a) (hb : 0 < b)
    {D : Digraph (Fin (a + b + c + 2))} (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hcard : D.complSpectrum.ncard = 3) (hle : thetaDigraph a b c ≤ D)
    (u v : Fin (a + b + c + 2)) :
    D.Adj u v ↔
      (thetaDigraph a b c).Adj u v ∨
        (D.Adj ⟨a, by omega⟩ ⟨a + 1, by omega⟩ ∧ u.val = a ∧ v.val = a + 1) ∨
        (D.Adj ⟨a + b, by omega⟩ ⟨1, by omega⟩ ∧ u.val = a + b ∧ v.val = 1) := by
  constructor
  · intro huv
    by_cases hth : (thetaDigraph a b c).Adj u v
    · exact Or.inl hth
    · by_cases huAC : u.val ≤ a ∨ a + b + 1 ≤ u.val
      · by_cases hvAC : v.val ≤ a ∨ a + b + 1 ≤ v.val
        · exact Or.inl (theta_no_extra_arc_in_AC hb hL hD hcard hle huAC hvAC huv)
        · have hvB : a + 1 ≤ v.val ∧ v.val ≤ a + b := by omega
          by_cases huBC : u.val = 0 ∨ a + 1 ≤ u.val
          · exact Or.inl (theta_no_extra_arc_in_BC ha hb hL hD hcard hle huBC (Or.inr hvB.1) huv)
          · have huA : 1 ≤ u.val ∧ u.val ≤ a := by omega
            obtain ⟨hu_eq, hv_eq⟩ :=
              theta_subcase4_pos ha hb hL hD hcard hle huA.1 huA.2 hvB.1 hvB.2 huv
            have heq_u : u = ⟨a, by omega⟩ := Fin.ext hu_eq
            have heq_v : v = ⟨a + 1, by omega⟩ := Fin.ext hv_eq
            exact Or.inr (Or.inl ⟨heq_u ▸ heq_v ▸ huv, hu_eq, hv_eq⟩)
      · have huB : a + 1 ≤ u.val ∧ u.val ≤ a + b := by omega
        by_cases hvBC : v.val = 0 ∨ a + 1 ≤ v.val
        · exact Or.inl (theta_no_extra_arc_in_BC ha hb hL hD hcard hle (Or.inr huB.1) hvBC huv)
        · have hvA : 1 ≤ v.val ∧ v.val ≤ a := by omega
          obtain ⟨hu_eq, hv_eq⟩ :=
            theta_subcase5_pos ha hb hL hD hcard hle huB.1 huB.2 hvA.1 hvA.2 huv
          have heq_u : u = ⟨a + b, by omega⟩ := Fin.ext hu_eq
          have heq_v : v = ⟨1, by omega⟩ := Fin.ext hv_eq
          exact Or.inr (Or.inr ⟨heq_u ▸ heq_v ▸ huv, hu_eq, hv_eq⟩)
  · rintro (hth | ⟨he1, hu, hv⟩ | ⟨he2, hu, hv⟩)
    · exact hle hth
    · have hu' : u = ⟨a, by omega⟩ := Fin.ext hu
      have hv' : v = ⟨a + 1, by omega⟩ := Fin.ext hv
      rwa [hu', hv']
    · have hu' : u = ⟨a + b, by omega⟩ := Fin.ext hu
      have hv' : v = ⟨1, by omega⟩ := Fin.ext hv
      rwa [hu', hv']

/-- In Case 1, adding `(a, a + 1)` alone yields `type3Digraph (a + b + c + 2) (a + 2) (a + b + 2)`.
-/
private lemma eq_type3_of_e1_only {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    {D : Digraph (Fin (a + b + c + 2))}
    (hadj : ∀ u v, D.Adj u v ↔
      (thetaDigraph a b c).Adj u v ∨ (u.val = a ∧ v.val = a + 1)) :
    D = type3Digraph (a + b + c + 2) (a + 2) (a + b + 2) := by
  ext u v
  rw [hadj u v, type3Digraph_adj, directedCycle_adj, thetaDigraph_adj]
  have hu := u.isLt
  have hv := v.isLt
  constructor
  · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, _, h2⟩ | ⟨h1, h2, h3⟩ | ⟨_, h1, h2⟩) |
        (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)) | ⟨h1, h2⟩)
    · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · right; exact ⟨by omega, by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
    · right; exact ⟨by omega, by omega, by omega, Or.inl ⟨h1, by omega⟩⟩
    · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · left
      have hmod : (u.val + 1) % (a + b + c + 2) = 0 := by
        rw [h1, show a + b + c + 1 + 1 = a + b + c + 2 by omega, Nat.mod_self]
      rw [hmod, h2]
    · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rintro (hcyc | ⟨_, _, _, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩)
    · by_cases hlast : u.val + 1 < a + b + c + 2
      · rw [Nat.mod_eq_of_lt hlast] at hcyc
        by_cases hlt_a : u.val < a
        · left; left; left; exact ⟨hlt_a, hcyc.symm⟩
        · by_cases heq_a : u.val = a
          · right; exact ⟨heq_a, by omega⟩
          · by_cases hlt_ab : u.val < a + b
            · left; right; left; right; left; exact ⟨by omega, hlt_ab, hcyc.symm⟩
            · by_cases heq_ab : u.val = a + b
              · left; right; left; right; right; exact ⟨by omega, heq_ab, by omega⟩
              · left; right; right; left; exact ⟨by omega, by omega, hcyc.symm⟩
      · have hu_last : u.val = a + b + c + 1 := by omega
        have hmod : (u.val + 1) % (a + b + c + 2) = 0 := by
          rw [hu_last, show a + b + c + 1 + 1 = a + b + c + 2 by omega, Nat.mod_self]
        rw [hmod] at hcyc
        left; right; right; right; exact ⟨hu_last, hcyc.symm⟩
    · left; right; left; left; exact ⟨h1, by omega, by omega⟩
    · left; left; right; exact ⟨by omega, by omega⟩

/-- When `a = 1`, adding both `(a, a + 1)` and `(a + b, 1)` creates an `∞(b + 1, c + 3)`
subdigraph coalesced at vertex `1`. -/
private lemma hasInfty_of_a_eq_one_both {b c : ℕ} (hb : 1 ≤ b)
    {D : Digraph (Fin (1 + b + c + 2))} (hle : thetaDigraph 1 b c ≤ D)
    (he1 : D.Adj ⟨1, by omega⟩ ⟨2, by omega⟩)
    (he2 : D.Adj ⟨1 + b, by omega⟩ ⟨1, by omega⟩) :
    HasInftySubdigraph D := by
  let r := b + 1
  let s := c + 3
  have hr : 2 ≤ r := by omega
  have hs : 2 ≤ s := by omega
  let f : Fin (r + s - 1) → Fin (1 + b + c + 2) := fun i ↦
    if hi0 : i.val = 0 then ⟨1, by omega⟩
    else if hir : i.val < r then ⟨i.val + 1, by omega⟩
    else if his : i.val < r + s - 2 then ⟨i.val + 1, by have := i.isLt; omega⟩
    else ⟨0, by omega⟩
  have hf_val : ∀ i : Fin (r + s - 1), (f i).val =
      if i.val = 0 then 1
      else if i.val < r then i.val + 1
      else if i.val < r + s - 2 then i.val + 1
      else 0 := fun i ↦ by dsimp [f]; split_ifs <;> rfl
  have hfinj : Injective f := by
    intro i j hij
    have hi := i.isLt; have hj := j.isLt
    have hval := congrArg Fin.val hij
    rw [hf_val i, hf_val j] at hval
    apply Fin.ext
    dsimp [r, s] at hi hj hval
    split_ifs at hval <;> omega
  have hfhom : ∀ {u v : Fin (r + s - 1)}, (inftyDigraph r s).Adj u v → D.Adj (f u) (f v) := by
    intro u v huv
    have hu := u.isLt; have hv := v.isLt
    rw [inftyDigraph_adj] at huv
    have hfu := hf_val u; have hfv := hf_val v
    rcases huv with ((⟨h1, h2⟩ | ⟨_, h1, h2⟩) | (⟨h1, _, h2⟩ | ⟨h1, h2, h3⟩ | ⟨_, h1, h2⟩))
    · by_cases hu0 : u.val = 0
      · have hv1 : v.val = 1 := by omega
        have heq_u : f u = ⟨1, by omega⟩ := Fin.ext (by rw [hfu]; simp [hu0])
        have heq_v : f v = ⟨2, by omega⟩ := Fin.ext (by
          rw [hfv]; simp [hv1, show 1 < r by omega])
        rwa [heq_u, heq_v]
      · apply hle; rw [thetaDigraph_adj]; right; left; right; left
        rw [hfu, hfv]
        dsimp [r, s] at hu hv h1 ⊢
        split_ifs <;> omega
    · have heq_u : f u = ⟨1 + b, by omega⟩ := Fin.ext (by
        rw [hfu]; dsimp only [r, s] at hu h1 ⊢; split_ifs <;> omega)
      have heq_v : f v = ⟨1, by omega⟩ := Fin.ext (by
        rw [hfv]; dsimp only [r, s]; simp [h2])
      rwa [heq_u, heq_v]
    · apply hle; rw [thetaDigraph_adj]; left; right
      rw [hfu, hfv]
      dsimp [r, s] at hu hv h1 h2 ⊢
      split_ifs <;> omega
    · by_cases hv_last : v.val = r + s - 2
      · apply hle; rw [thetaDigraph_adj]; right; right; right
        rw [hfu, hfv]
        dsimp [r, s] at hu hv h1 h2 h3 hv_last ⊢
        split_ifs <;> omega
      · apply hle; rw [thetaDigraph_adj]; right; right; left
        rw [hfu, hfv]
        dsimp [r, s] at hu hv h1 h2 h3 hv_last ⊢
        split_ifs <;> omega
    · apply hle; rw [thetaDigraph_adj]; left; left
      rw [hfu, hfv]
      dsimp [r, s] at hu hv h1 h2 ⊢
      split_ifs <;> omega
  rw [hasInftySubdigraph_iff]
  exact ⟨r, s, hr, hs, ⟨⟨⟨f, hfhom⟩, hfinj⟩⟩⟩

/-- When `2 ≤ a` and `2 ≤ b`, adding both `(a, a + 1)` and `(a + b, 1)` yields
`type5Digraph (a + b + c + 2) (a + 2) (a + b + 2)`. -/
private lemma eq_type5_of_both {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {D : Digraph (Fin (a + b + c + 2))}
    (hadj : ∀ u v, D.Adj u v ↔
      (thetaDigraph a b c).Adj u v ∨
        (u.val = a ∧ v.val = a + 1) ∨
        (u.val = a + b ∧ v.val = 1)) :
    D = type5Digraph (a + b + c + 2) (a + 2) (a + b + 2) := by
  ext u v
  rw [hadj u v, type5Digraph_adj, directedCycle_adj, thetaDigraph_adj]
  have hu := u.isLt
  have hv := v.isLt
  constructor
  · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, _, h2⟩ | ⟨h1, h2, h3⟩ | ⟨_, h1, h2⟩) |
        (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)) | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · right; exact ⟨by omega, by omega, by omega, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
    · right; exact ⟨by omega, by omega, by omega, Or.inl ⟨h1, by omega⟩⟩
    · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · left
      have hmod : (u.val + 1) % (a + b + c + 2) = 0 := by
        rw [h1, show a + b + c + 1 + 1 = a + b + c + 2 by omega, Nat.mod_self]
      rw [hmod, h2]
    · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · right; exact ⟨by omega, by omega, by omega, Or.inr (Or.inr ⟨by omega, h2⟩)⟩
  · rintro (hcyc | ⟨_, _, _, (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)⟩)
    · by_cases hlast : u.val + 1 < a + b + c + 2
      · rw [Nat.mod_eq_of_lt hlast] at hcyc
        by_cases hlt_a : u.val < a
        · left; left; left; exact ⟨hlt_a, hcyc.symm⟩
        · by_cases heq_a : u.val = a
          · right; left; exact ⟨heq_a, by omega⟩
          · by_cases hlt_ab : u.val < a + b
            · left; right; left; right; left; exact ⟨by omega, hlt_ab, hcyc.symm⟩
            · by_cases heq_ab : u.val = a + b
              · left; right; left; right; right; exact ⟨by omega, heq_ab, by omega⟩
              · left; right; right; left; exact ⟨by omega, by omega, hcyc.symm⟩
      · have hu_last : u.val = a + b + c + 1 := by omega
        have hmod : (u.val + 1) % (a + b + c + 2) = 0 := by
          rw [hu_last, show a + b + c + 1 + 1 = a + b + c + 2 by omega, Nat.mod_self]
        rw [hmod] at hcyc
        left; right; right; right; exact ⟨hu_last, hcyc.symm⟩
    · left; right; left; left; exact ⟨h1, by omega, by omega⟩
    · left; left; right; exact ⟨by omega, by omega⟩
    · right; right; exact ⟨by omega, h2⟩

end CasePosHelpers

section CasePosMain

/-- **Case 1 (`1 ≤ a ≤ b`) of Theorem 4.3** (`\label{principal}`, lines 489–590): if `D` is a
loopless strongly connected digraph on `Fin (a + b + c + 2)` (`1 ≤ a ≤ b`) with three
complementarity eigenvalues, no `∞`-subdigraph, and `thetaDigraph a b c ≤ D`, then `D` is a
`θ`-digraph, a Type 3 digraph, or a Type 5 digraph. -/
theorem thm_theta_family_case_pos {a b c : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    {D : Digraph (Fin (a + b + c + 2))} (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hcard : D.complSpectrum.ncard = 3) (hnotInf : ¬ HasInftySubdigraph D)
    (hle : thetaDigraph a b c ≤ D) :
    IsThetaDigraph D ∨ IsType3Digraph D ∨ IsType5Digraph D := by
  have hb : 1 ≤ b := le_trans ha hab
  have hb0 : 0 < b := by omega
  have hadj := theta_case_pos_adj_iff ha hb0 hL hD hcard hle
  by_cases he1 : D.Adj ⟨a, by omega⟩ ⟨a + 1, by omega⟩ <;>
    by_cases he2 : D.Adj ⟨a + b, by omega⟩ ⟨1, by omega⟩
  · -- Both `(a, a + 1)` and `(a + b, 1)` are present: `2 ≤ a`, `2 ≤ b`, and `D` is Type 5.
    have ha2 : 2 ≤ a := by
      by_contra hlt2
      have ha1 : a = 1 := by omega
      subst ha1
      exact hnotInf (hasInfty_of_a_eq_one_both hb hle he1 he2)
    have hb2 : 2 ≤ b := le_trans ha2 hab
    have hD5 : D = type5Digraph (a + b + c + 2) (a + 2) (a + b + 2) :=
      eq_type5_of_both ha2 hb2 fun u v ↦ by
        rw [hadj u v]
        simp only [he1, he2, true_and]
    right; right
    rw [isType5Digraph_iff]
    exact ⟨a + b + c + 2, a + 2, a + b + 2, by omega, by omega, by omega,
      ⟨hD5 ▸ RelIso.refl _⟩⟩
  · -- Only `(a, a + 1)` is present: `D` is Type 3.
    have hD3 : D = type3Digraph (a + b + c + 2) (a + 2) (a + b + 2) :=
      eq_type3_of_e1_only ha hb fun u v ↦ by
        rw [hadj u v]
        simp only [he1, he2, true_and, false_and, or_false]
    right; left
    rw [isType3Digraph_iff]
    exact ⟨a + b + c + 2, a + 2, a + b + 2, by omega, by omega, by omega,
      ⟨hD3 ▸ RelIso.refl _⟩⟩
  · -- Only `(a + b, 1)` is present: swap the two paths to reduce to the `(b, b + 1)` Type 3 case.
    let e := swapEquiv a b c
    let D' : Digraph (Fin (b + a + c + 2)) := D.mapEquiv e
    let φ : D.Iso D' := D.isoMapEquiv e
    have hD'3 : D' = type3Digraph (b + a + c + 2) (b + 2) (b + a + 2) := by
      refine eq_type3_of_e1_only (a := b) (b := a) (c := c) hb ha fun u v ↦ ?_
      rw [mapEquiv_adj, hadj (e.symm u) (e.symm v)]
      have hsymm_u : e.symm u = thetaSwapFun b a c u := rfl
      have hsymm_v : e.symm v = thetaSwapFun b a c v := rfl
      rw [hsymm_u, hsymm_v, swapFun_adj_iff (by omega) hb0 u v]
      simp only [he1, he2, false_and, true_and, false_or]
      have hu_eq : (thetaSwapFun b a c u).val = a + b ↔ u.val = b := by
        constructor
        · intro h
          have h1 := thetaSwapFun_invol (a := b) (b := a) (c := c) u
          have hval : u.val = (thetaSwapFun a b c (thetaSwapFun b a c u)).val :=
            (congrArg Fin.val h1).symm
          rw [hval, thetaSwapFun_val_B (a := a) (b := b) (c := c) (by omega) (by omega), h]
          omega
        · intro h
          rw [thetaSwapFun_val_A (a := b) (b := a) (c := c) (by omega) (by omega), h]
      have hv_eq : (thetaSwapFun b a c v).val = 1 ↔ v.val = b + 1 := by
        constructor
        · intro h
          have h1 := thetaSwapFun_invol (a := b) (b := a) (c := c) v
          have hval : v.val = (thetaSwapFun a b c (thetaSwapFun b a c v)).val :=
            (congrArg Fin.val h1).symm
          rw [hval, thetaSwapFun_val_A (a := a) (b := b) (c := c) (by omega) (by omega), h]
        · intro h
          rw [thetaSwapFun_val_B (a := b) (b := a) (c := c) (by omega) (by omega), h]
          omega
      exact Iff.rfl.or (hu_eq.and hv_eq)
    right; left
    rw [Iso_isType3Digraph_iff φ, isType3Digraph_iff]
    exact ⟨b + a + c + 2, b + 2, b + a + 2, by omega, by omega, by omega,
      ⟨hD'3 ▸ RelIso.refl _⟩⟩
  · -- Neither extra arc is present: `D = thetaDigraph a b c`.
    have hDth : D = thetaDigraph a b c := by
      ext u v
      rw [hadj u v]
      simp only [he1, he2, false_and, or_false]
    left
    rw [isThetaDigraph_iff]
    exact ⟨a, b, c, hab, hb0, ⟨hDth ▸ RelIso.refl _⟩⟩

end CasePosMain

end Papers.arxiv_2112_04097
