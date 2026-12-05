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

public import Papers.arxiv_2112_04097.ThetaCaseZeroSubcases

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card

/-!
# Section 4.2 (`θ`-Family Characterization): Case 2 (`a = 0 < b`) and Full Theorem 4.3

Cross-subcase compatibility, explicit isomorphisms to `θ`-, Type 3, Type 4, and Type 5 digraphs in
Case 2 (`a = 0 < b`), and the full Section 4.2 classification Theorem 4.3 (`\label{principal}`) of
Diego Bravo, Florencia Cubría, Marcelo Fiori, and Vilmar Trevisan, *Characterization of digraphs
with three complementarity eigenvalues* (`arXiv:2112.04097v2`).

## Main declarations

- `Papers.arxiv_2112_04097.thm_theta_family_case_zero`: Case 2 (`a = 0 < b`) of Theorem 4.3,
  showing that `D` belongs to the `θ`-Family (`IsThetaDigraph`, `IsType3Digraph`, `IsType4Digraph`,
  or `IsType5Digraph`).
- `Papers.arxiv_2112_04097.thm_theta_family_characterization`: Full Theorem 4.3
  (`\label{principal}`), classifying every finite loopless strongly connected digraph with three
  complementarity eigenvalues, a `θ`-subdigraph, and no `∞`-subdigraph as belonging to the
  `θ`-Family.

## Source correspondence

- `arxiv_Characterization_of_digraphs_with_three_complementarity_eigenvalues.tex`
  (`arXiv:2112.04097v2`, Section 4.2, Theorem 4.3).
  Note (see `README.md#formalization-notes` and `FamiliesDefs.lean`): in Case 2, Subcase (2), when
  the first backward chord on `V(\vec{P}_{b+2})` ends at `w_b = 1` (`y'_0 = 1`), the cyclic shift
  sending `0 ↦ n - 1` sends `w_b ↦ 0` (`y_1 = 1` in 1-based indexing), requiring `1 ≤ y_1`
  (`IsType4Digraph` / `IsInThetaFamily`) rather than strict `1 < y_1` (`IsStrictType4Digraph`).
-/

public section

namespace Papers.arxiv_2112_04097

open Digraph Finset Function Relation

section CaseZeroCrossSubcases

/-- Backward chords in `{1 .. b}` (Subcase 2) are incompatible with `(b, y)` (`b + 2 ≤ y`,
Subcase 4; lines 710–715). -/
private lemma theta_zero_incompat_2_4 {b c : ℕ} (hb : 0 < b)
    {D : Digraph (Fin (0 + b + c + 2))} (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hcard : D.complSpectrum.ncard = 3) (hle : thetaDigraph 0 b c ≤ D)
    {x' y' y : Fin (0 + b + c + 2)}
    (hb2 : 1 ≤ y'.val ∧ y'.val < x'.val ∧ x'.val ≤ b) (hy4 : b + 2 ≤ y.val)
    (hadj2 : D.Adj x' y') (hadj4 : D.Adj ⟨b, by omega⟩ y) : False := by
  let S : Set (Fin (0 + b + c + 2)) := {u | u.val ≤ b ∨ y.val ≤ u.val}
  have hx'S : x' ∈ S := Or.inl hb2.2.2
  have hy'S : y' ∈ S := Or.inl (by omega)
  have hyS : y ∈ S := Or.inr le_rfl
  have hSU : S ≠ Set.univ := fun hU ↦ by
    have hb1 : (⟨b + 1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := hU ▸ Set.mem_univ _
    change b + 1 ≤ b ∨ y.val ≤ b + 1 at hb1; omega
  have hSsc := skip_set_isSC hb hle (p := ⟨b, by omega⟩) (q := y) (by dsimp only; omega) hadj4
  by_cases hx'_eq : x'.val = b
  · have hne_out : (⟨y', hy'S⟩ : S) ≠ ⟨y, hyS⟩ := fun h ↦ by
      have := congrArg (fun z : S ↦ z.1.val) h; dsimp only at this; omega
    have hx_eq_b : (⟨b, by omega⟩ : Fin (0 + b + c + 2)) = x' := Fin.ext hx'_eq.symm
    have hadj4' : D.Adj (⟨x', hx'S⟩ : S).1 (⟨y, hyS⟩ : S).1 := by dsimp only; rwa [← hx_eq_b]
    exact not_ncard_complSpectrum_eq_three_of_induce_two_out_adj hL hD ⟨x', hx'S⟩ hSU hSsc
      (u := ⟨x', hx'S⟩) hne_out hadj2 hadj4' hcard
  · have hx'_succ_S : (⟨x'.val + 1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S :=
      Or.inl (by dsimp only; omega)
    have hne_out : (⟨y', hy'S⟩ : S) ≠ ⟨⟨x'.val + 1, by omega⟩, hx'_succ_S⟩ := fun h ↦ by
      have := congrArg (fun z : S ↦ z.1.val) h; dsimp only at this; omega
    exact not_ncard_complSpectrum_eq_three_of_induce_two_out_adj hL hD ⟨x', hx'S⟩ hSU hSsc
      (u := ⟨x', hx'S⟩) hne_out hadj2 (zero_step_adj hb hle x'.val (by omega)) hcard

/-- Backward chords in `{1 .. b}` (Subcase 2) are incompatible with `(x, 1)` (`b + 2 ≤ x`,
Subcase 5; lines 710–715). -/
private lemma theta_zero_incompat_2_5 {b c : ℕ} (hb : 0 < b)
    {D : Digraph (Fin (0 + b + c + 2))} (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hcard : D.complSpectrum.ncard = 3) (hle : thetaDigraph 0 b c ≤ D)
    {x' y' x : Fin (0 + b + c + 2)}
    (hb2 : 1 ≤ y'.val ∧ y'.val < x'.val ∧ x'.val ≤ b) (hx5 : b + 2 ≤ x.val)
    (hadj2 : D.Adj x' y') (hadj5 : D.Adj x ⟨1, by omega⟩) : False := by
  let S : Set (Fin (0 + b + c + 2)) := {u | 1 ≤ u.val ∧ u.val ≤ x.val}
  have hx'S : x' ∈ S := ⟨by omega, by omega⟩
  have hy'S : y' ∈ S := ⟨hb2.1, by omega⟩
  have hxS : x ∈ S := ⟨by omega, le_rfl⟩
  have hSU : S ≠ Set.univ := fun hU ↦ by
    have h0 : (⟨0, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := hU ▸ Set.mem_univ _
    change 1 ≤ 0 ∧ 0 ≤ x.val at h0; omega
  have hSsc := interval_isSC hb hle (p := ⟨1, by omega⟩) (q := x) (by dsimp only; omega) hadj5
  by_cases hy'_eq : y'.val = 1
  · have hne_in : (⟨x', hx'S⟩ : S) ≠ ⟨x, hxS⟩ := fun h ↦ by
      have := congrArg (fun z : S ↦ z.1.val) h; dsimp only at this; omega
    have hy_eq_1 : (⟨1, by omega⟩ : Fin (0 + b + c + 2)) = y' := Fin.ext hy'_eq.symm
    have hadj5' : D.Adj (⟨x, hxS⟩ : S).1 (⟨y', hy'S⟩ : S).1 := by dsimp only; rwa [← hy_eq_1]
    exact not_ncard_complSpectrum_eq_three_of_induce_two_in_adj hL hD ⟨y', hy'S⟩ hSU hSsc
      (u := ⟨y', hy'S⟩) hne_in hadj2 hadj5' hcard
  · have hy'_pred_S : (⟨y'.val - 1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S :=
      ⟨by dsimp only; omega, by dsimp only; omega⟩
    have hne_in : (⟨x', hx'S⟩ : S) ≠ ⟨⟨y'.val - 1, by omega⟩, hy'_pred_S⟩ := fun h ↦ by
      have := congrArg (fun z : S ↦ z.1.val) h; dsimp only at this; omega
    have hstep : D.Adj (⟨⟨y'.val - 1, by omega⟩, hy'_pred_S⟩ : S).1 (⟨y', hy'S⟩ : S).1 := by
      dsimp only
      have h0 := zero_step_adj hb hle (y'.val - 1) (by omega)
      have hy_eq : (⟨y'.val - 1 + 1, by omega⟩ : Fin (0 + b + c + 2)) = y' :=
        Fin.ext (by dsimp only; omega)
      exact Eq.ndrec (motive := fun z ↦ D.Adj ⟨y'.val - 1, _⟩ z) h0 hy_eq
    exact not_ncard_complSpectrum_eq_three_of_induce_two_in_adj hL hD ⟨y', hy'S⟩ hSU hSsc
      (u := ⟨y', hy'S⟩) hne_in hadj2 hstep hcard

/-- If `b = 1` and both `(1, x + 1)` and `(x, 1)` (`3 ≤ x < x + 1 < N`) are present, vertex `1`
lies on two cycles sharing only `1`, producing `HasInftySubdigraph D`. -/
private lemma hasInfty_of_b_eq_one_4_5 {c : ℕ}
    {D : Digraph (Fin (0 + 1 + c + 2))} (hle : thetaDigraph 0 1 c ≤ D)
    {x y : Fin (0 + 1 + c + 2)} (hx5 : 3 ≤ x.val) (hyx : y.val = x.val + 1)
    (hadj4 : D.Adj ⟨1, by omega⟩ y) (hadj5 : D.Adj x ⟨1, by omega⟩) :
    HasInftySubdigraph D := by
  have hy_lt := y.isLt
  let r := x.val; let s := 0 + 1 + c + 3 - x.val
  let c₁ : Fin r → Fin (0 + 1 + c + 2) :=
    fun i ↦ ⟨i.val + 1, by have := i.isLt; dsimp [r] at *; omega⟩
  let c₂ : Fin s → Fin (0 + 1 + c + 2) := fun j ↦
    if _ : j.val = 0 then ⟨1, by omega⟩
    else if _ : j.val < s - 1 then ⟨x.val + j.val, by dsimp [s] at *; omega⟩
    else ⟨0, by omega⟩
  have hc₂_val : ∀ j : Fin s, (c₂ j).val =
      if j.val = 0 then 1 else if j.val < s - 1 then x.val + j.val else 0 :=
    fun j ↦ by dsimp [c₂]; split_ifs <;> rfl
  refine hasInfty_of_two_cycles (by dsimp [r]; omega) (by dsimp [s]; omega) c₁ c₂
    (Fin.ext (by dsimp [c₁]; rw [hc₂_val]; simp))
    (fun i₁ i₂ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp [c₁] at this; omega))
    (fun j₁ j₂ h ↦ by
      have hv := congrArg Fin.val h; rw [hc₂_val, hc₂_val] at hv
      have := j₁.isLt; have := j₂.isLt; dsimp [s] at *
      apply Fin.ext; split_ifs at hv <;> omega)
    (fun i j hi0 hj0 h ↦ by
      have hv := congrArg Fin.val h; dsimp [c₁] at hv; rw [hc₂_val] at hv
      have := i.isLt; have := j.isLt; dsimp [r, s] at *
      simp only [hj0, ↓reduceIte] at hv; split_ifs at hv; omega)
    (fun i ↦ by
      have hi := i.isLt; dsimp [r] at hi
      let i' : Fin r := ⟨(i.val + 1) % r, Nat.mod_lt _ (by dsimp [r]; omega)⟩
      have hi'_val : i'.val = (i.val + 1) % r := rfl
      change D.Adj (c₁ i) (c₁ i')
      by_cases hlast : i.val + 1 < r
      · have h2 : c₁ i' = ⟨(i.val + 1) + 1, by dsimp [r] at hlast; omega⟩ :=
          Fin.ext (by dsimp [c₁]; rw [hi'_val, Nat.mod_eq_of_lt hlast])
        rw [h2]; exact zero_step_adj (by omega) hle (i.val + 1) (by dsimp [r] at hlast; omega)
      · have hi_eq : i.val = x.val - 1 := by dsimp [r] at hlast; omega
        have h1 : c₁ i = x := Fin.ext (by dsimp [c₁]; omega)
        have hm : i'.val = 0 := by
          rw [hi'_val]; dsimp [r]
          rw [hi_eq, show x.val - 1 + 1 = x.val by omega, Nat.mod_self]
        have h2 : c₁ i' = ⟨1, by omega⟩ := Fin.ext (by change i'.val + 1 = 1; rw [hm])
        rwa [h1, h2])
    (fun j ↦ by
      have hj := j.isLt; dsimp [s] at hj
      let j' : Fin s := ⟨(j.val + 1) % s, Nat.mod_lt _ (by dsimp [s]; omega)⟩
      have hj'_val : j'.val = (j.val + 1) % s := rfl
      change D.Adj (c₂ j) (c₂ j')
      by_cases hj0 : j.val = 0
      · have h1 : c₂ j = ⟨1, by omega⟩ := Fin.ext (by rw [hc₂_val]; simp [hj0])
        have hm : j'.val = 1 := by
          rw [hj'_val]; dsimp [s]; rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)]
        have h2 : c₂ j' = y := Fin.ext (by
          rw [hc₂_val, hm]; dsimp [s]; split_ifs <;> omega)
        rwa [h1, h2]
      · by_cases hmid : j.val + 1 < s - 1
        · have hmid' : j.val + 1 < 0 + 1 + c + 3 - x.val - 1 := hmid
          have h1 : c₂ j = ⟨x.val + j.val, by omega⟩ := Fin.ext (by
            dsimp only; rw [hc₂_val]; dsimp [s]; split_ifs <;> omega)
          have hm : j'.val = j.val + 1 := by
            rw [hj'_val, Nat.mod_eq_of_lt (by dsimp [s]; omega)]
          have h2 : c₂ j' = ⟨x.val + j.val + 1, by omega⟩ := Fin.ext (by
            dsimp only; rw [hc₂_val, hm]; dsimp [s]; split_ifs <;> omega)
          rw [h1, h2]; exact zero_step_adj (by omega) hle (x.val + j.val) (by omega)
        · by_cases hpen : j.val + 1 = s - 1
          · have hpen' : j.val + 1 = 0 + 1 + c + 3 - x.val - 1 := hpen
            have h1 : c₂ j = ⟨0 + 1 + c + 1, by omega⟩ := Fin.ext (by
              dsimp only; rw [hc₂_val]; dsimp [s]; split_ifs <;> omega)
            have hm : j'.val = s - 1 := by
              rw [hj'_val, Nat.mod_eq_of_lt (by dsimp [s]; omega)]; exact hpen
            have h2 : c₂ j' = ⟨0, by omega⟩ := Fin.ext (by
              dsimp only; rw [hc₂_val, hm]; dsimp [s]; split_ifs <;> omega)
            rw [h1, h2]; exact zero_wrap_adj (by omega) hle
          · have hj_eq : j.val = s - 1 := by dsimp [s] at *; omega
            have h1 : c₂ j = ⟨0, by omega⟩ := Fin.ext (by
              dsimp only; rw [hc₂_val]; dsimp [s] at *; split_ifs <;> omega)
            have hm : j'.val = 0 := by
              rw [hj'_val, hj_eq, show s - 1 + 1 = s by dsimp [s]; omega, Nat.mod_self]
            have h2 : c₂ j' = ⟨1, by omega⟩ := Fin.ext (by
              change (c₂ j').val = 1; rw [hc₂_val, hm]; simp)
            rw [h1, h2]; exact zero_step_adj (by omega) hle 0 (by omega))

/-- Combining Subcases 4 & 5 (`(b, y)` and `(x, 1)` with `b + 2 ≤ x, y`, lines 717–747) forces
`y.val = x.val + 1` and `2 ≤ b`. -/
private lemma theta_zero_combine_4_5 {b c : ℕ} (hb : 0 < b)
    {D : Digraph (Fin (0 + b + c + 2))} (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hcard : D.complSpectrum.ncard = 3) (hnotInf : ¬ HasInftySubdigraph D)
    (hle : thetaDigraph 0 b c ≤ D) {x y : Fin (0 + b + c + 2)}
    (hy4 : b + 2 ≤ y.val) (hx5 : b + 2 ≤ x.val)
    (hadj4 : D.Adj ⟨b, by omega⟩ y) (hadj5 : D.Adj x ⟨1, by omega⟩) :
    y.val = x.val + 1 ∧ 2 ≤ b := by
  have hy_gt_x : x.val < y.val := by
    by_contra hle_yx
    let S : Set (Fin (0 + b + c + 2)) := {u | u.val ≤ b ∨ y.val ≤ u.val}
    have h0S : (⟨0, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := Or.inl (Nat.zero_le _)
    have h1S : (⟨1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := Or.inl hb
    have hxS : x ∈ S := Or.inr (by omega)
    have hSU : S ≠ Set.univ := fun hU ↦ by
      have hb1 : (⟨b + 1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := hU ▸ Set.mem_univ _
      change b + 1 ≤ b ∨ y.val ≤ b + 1 at hb1; omega
    have hSsc := skip_set_isSC hb hle (p := ⟨b, by omega⟩) (q := y) (by dsimp only; omega) hadj4
    have hne_in : (⟨⟨0, by omega⟩, h0S⟩ : S) ≠ ⟨x, hxS⟩ := fun h ↦ by
      have := congrArg (fun z : S ↦ z.1.val) h; dsimp only at this; omega
    exact not_ncard_complSpectrum_eq_three_of_induce_two_in_adj hL hD ⟨_, h1S⟩ hSU hSsc
      (u := ⟨⟨1, by omega⟩, h1S⟩) hne_in (zero_step_adj hb hle 0 (by omega)) hadj5 hcard
  have hy_le_succ : y.val ≤ x.val + 1 := by
    by_contra hgt_succ
    let S : Set (Fin (0 + b + c + 2)) := {u | u.val ≤ x.val ∨ y.val ≤ u.val}
    have h0S : (⟨0, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := Or.inl (Nat.zero_le _)
    have h1S : (⟨1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := Or.inl (by dsimp only; omega)
    have hbS : (⟨b, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := Or.inl (by dsimp only; omega)
    have hb1S : (⟨b + 1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := Or.inl (by dsimp only; omega)
    have hxS : x ∈ S := Or.inl le_rfl
    have hyS : y ∈ S := Or.inr le_rfl
    have hlastS : (⟨0 + b + c + 1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S :=
      Or.inr (by have := y.isLt; dsimp only; omega)
    have hSU : S ≠ Set.univ := fun hU ↦ by
      have hm : (⟨x.val + 1, by omega⟩ : Fin (0 + b + c + 2)) ∈ S := hU ▸ Set.mem_univ _
      change x.val + 1 ≤ x.val ∨ y.val ≤ x.val + 1 at hm; omega
    have h0_to_lo : ∀ (k : ℕ) (hk : k ≤ x.val),
        ReflTransGen (D.induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ ⟨⟨k, by omega⟩, Or.inl hk⟩ :=
      fun k hk ↦ reach_induce_zero (S := S) 0 k (Nat.zero_le _) (by omega)
        (fun i _ hi ↦ Or.inl (hi.trans hk)) (fun i _ _ ↦ zero_step_adj hb hle i (by omega))
    have h1_to_b : ReflTransGen (D.induce S).Adj ⟨⟨1, by omega⟩, h1S⟩ ⟨⟨b, by omega⟩, hbS⟩ :=
      reach_induce_zero (S := S) 1 b hb (by omega)
        (fun i _ hi ↦ Or.inl (by dsimp only; omega)) (fun i _ _ ↦ zero_step_adj hb hle i (by omega))
    have hlo_to_x : ∀ (k : ℕ) (hk : k ≤ x.val),
        ReflTransGen (D.induce S).Adj ⟨⟨k, by omega⟩, Or.inl hk⟩ ⟨x, hxS⟩ :=
      fun k hk ↦ reach_induce_zero (S := S) k x.val hk x.isLt
        (fun i _ hi ↦ Or.inl hi) (fun i _ _ ↦ zero_step_adj hb hle i (by omega))
    have hy_to_hi : ∀ (k : ℕ) (hk1 : y.val ≤ k) (hk2 : k < 0 + b + c + 2),
        ReflTransGen (D.induce S).Adj ⟨y, hyS⟩ ⟨⟨k, hk2⟩, Or.inr hk1⟩ :=
      fun k hk1 hk2 ↦ reach_induce_zero (S := S) y.val k hk1 hk2
        (fun i hi _ ↦ Or.inr hi) (fun i _ _ ↦ zero_step_adj hb hle i (by omega))
    have hhi_to_last : ∀ (k : ℕ) (hk1 : y.val ≤ k) (hk2 : k < 0 + b + c + 2),
        ReflTransGen (D.induce S).Adj ⟨⟨k, hk2⟩, Or.inr hk1⟩
          ⟨⟨0 + b + c + 1, by omega⟩, hlastS⟩ :=
      fun k hk1 _ ↦ reach_induce_zero (S := S) k (0 + b + c + 1) (by have := y.isLt; omega)
        (by omega) (fun i hi _ ↦ Or.inr (hk1.trans hi)) (fun i _ hi2 ↦ zero_step_adj hb hle i hi2)
    have hx_to_1 : (D.induce S).Adj ⟨x, hxS⟩ ⟨⟨1, by omega⟩, h1S⟩ := induce_adj.mpr hadj5
    have hb_to_y : (D.induce S).Adj ⟨⟨b, by omega⟩, hbS⟩ ⟨y, hyS⟩ := induce_adj.mpr hadj4
    have hlast_to_0 : (D.induce S).Adj ⟨⟨0 + b + c + 1, by omega⟩, hlastS⟩
        ⟨⟨0, by omega⟩, h0S⟩ := induce_adj.mpr (zero_wrap_adj hb hle)
    have hSsc : (D.induce S).IsStronglyConnected := by
      intro u v
      have hu0 : ReflTransGen (D.induce S).Adj u ⟨⟨0, by omega⟩, h0S⟩ := by
        rcases u.2 with hulo | huhi
        · exact (((((hlo_to_x u.1.val hulo).tail hx_to_1).trans h1_to_b).tail hb_to_y).trans
            (hhi_to_last y.val le_rfl y.isLt)).tail hlast_to_0
        · exact (hhi_to_last u.1.val huhi u.1.isLt).tail hlast_to_0
      have h0v : ReflTransGen (D.induce S).Adj ⟨⟨0, by omega⟩, h0S⟩ v := by
        rcases v.2 with hvlo | hvhi
        · exact h0_to_lo v.1.val hvlo
        · exact ((h0_to_lo b (by omega)).tail hb_to_y).trans (hy_to_hi v.1.val hvhi v.1.isLt)
      exact hu0.trans h0v
    have hne_out : (⟨⟨1, by omega⟩, h1S⟩ : S) ≠ ⟨⟨b + 1, by omega⟩, hb1S⟩ := fun h ↦ by
      have := congrArg (fun z : S ↦ z.1.val) h; dsimp only at this; omega
    exact not_ncard_complSpectrum_eq_three_of_induce_two_out_adj hL hD ⟨_, h0S⟩ hSU hSsc
      (u := ⟨⟨0, by omega⟩, h0S⟩) hne_out
      (zero_step_adj hb hle 0 (by omega)) (zero_chord_adj hb hle) hcard
  have hy_eq : y.val = x.val + 1 := by omega
  have hb2 : 2 ≤ b := by
    by_contra hlt2
    have hb1 : b = 1 := by omega
    subst hb1
    exact hnotInf (hasInfty_of_b_eq_one_4_5 hle (by omega) hy_eq hadj4 hadj5)
  exact ⟨hy_eq, hb2⟩

end CaseZeroCrossSubcases

section CaseZeroConversions

private lemma add_mod_two_range {N a s : ℕ} (ha : a < N) (hs : s < N) :
    (a + s) % N = if a + s < N then a + s else a + s - N := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · conv_lhs => rw [show a + s = (a + s - N) + N by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma add_mod_eq_iff {N a x r : ℕ} (ha : a < N) (_hx : 0 < x) (hxN : x < N) (hr : r < N) :
    (a + x) % N = r ↔ a = if r < x then N - x + r else r - x := by
  rw [add_mod_two_range ha hxN]
  split_ifs <;> omega

/-- Cyclic shift permutation `u ↦ (u + s) % N` on `Fin N` (`0 < N`, `s < N`). -/
private def cycShiftEquiv (N s : ℕ) (hN : 0 < N) (hs : s < N) : Equiv.Perm (Fin N) where
  toFun u := ⟨(u.val + s) % N, Nat.mod_lt _ hN⟩
  invFun u := ⟨(u.val + (N - s)) % N, Nat.mod_lt _ hN⟩
  left_inv u := Fin.ext (by
    dsimp only
    rw [Nat.mod_add_mod, show u.val + s + (N - s) = u.val + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt])
  right_inv u := Fin.ext (by
    dsimp only
    rw [Nat.mod_add_mod, show u.val + (N - s) + s = u.val + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt])

/-- `directedCycle N` is invariant under `cycShiftEquiv N s`. -/
private lemma directedCycle_adj_cycShift_symm {N s : ℕ} (hN : 0 < N) (hs : s < N) (u v : Fin N) :
    (directedCycle N).Adj ((cycShiftEquiv N s hN hs).symm u) ((cycShiftEquiv N s hN hs).symm v) ↔
      (directedCycle N).Adj u v := by
  let e := cycShiftEquiv N s hN hs
  rw [directedCycle_adj, directedCycle_adj]
  have h1 : ((e.symm u).val + 1) % N = (u.val + 1 + (N - s)) % N := by
    change ((u.val + (N - s)) % N + 1) % N = (u.val + 1 + (N - s)) % N
    rw [Nat.mod_add_mod, show u.val + (N - s) + 1 = u.val + 1 + (N - s) by omega]
  let w : Fin N := ⟨(u.val + 1) % N, Nat.mod_lt _ hN⟩
  have hw : (e.symm w).val = (u.val + 1 + (N - s)) % N := by
    change ((u.val + 1) % N + (N - s)) % N = (u.val + 1 + (N - s)) % N
    rw [Nat.mod_add_mod]
  rw [h1, ← hw]
  exact ⟨fun h ↦ by have hv := e.symm.injective (Fin.ext h.symm); subst hv; rfl,
    fun h ↦ by have hv : v = w := Fin.ext h.symm; subst hv; rfl⟩

/-- Subcase 2 conversion: when all extra arcs of `D` (`m ≥ 1`) are pairwise disjoint backward
chords in `{1 .. b}`, `D` is a Type 4 digraph. -/
private lemma isType4_of_subcase2_only {b c : ℕ} (hb : 0 < b)
    {D : Digraph (Fin (0 + b + c + 2))} (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hcard : D.complSpectrum.ncard = 3) (hle : thetaDigraph 0 b c ≤ D)
    (hsub2 : ∀ u v : Fin (0 + b + c + 2), D.Adj u v → ¬ (thetaDigraph 0 b c).Adj u v →
      1 ≤ v.val ∧ v.val < u.val ∧ u.val ≤ b)
    (hne_chords : ∃ u₀ v₀ : Fin (0 + b + c + 2), D.Adj u₀ v₀ ∧ ¬ (thetaDigraph 0 b c).Adj u₀ v₀) :
    IsType4Digraph D := by
  classical
  let N := 0 + b + c + 2
  let P : Fin N → Fin N → Prop := fun u v ↦ D.Adj u v ∧ ¬ (thetaDigraph 0 b c).Adj u v
  have hP_bounds : ∀ {u v}, P u v → 1 ≤ v.val ∧ v.val < u.val ∧ u.val ≤ b :=
    fun h ↦ hsub2 _ _ h.1 h.2
  have hP_uniq_src : ∀ {u₁ u₂ v}, P u₁ v → P u₂ v → u₁ = u₂ := by
    intro u₁ u₂ v h1 h2
    by_contra hne
    have hlt := theta_zero_subcase2_disjoint hb hL hD hcard hle
      (fun hp ↦ hne (congrArg Prod.fst hp)) (hP_bounds h1) (hP_bounds h2) h1.1 h2.1 le_rfl
    have hb1 := hP_bounds h1; omega
  let Y : Finset (Fin N) := Finset.univ.filter (fun v ↦ ∃ u, P u v)
  have hY_mem : ∀ v : Fin N, v ∈ Y ↔ ∃ u, P u v := fun v ↦ by simp [Y]
  obtain ⟨u₀, v₀, hu₀v₀, hnot₀⟩ := hne_chords
  let m := Y.card
  let emb : Fin m ↪o Fin N := Y.orderEmbOfFin rfl
  have hemb_mem : ∀ i : Fin m, ∃ u, P u (emb i) :=
    fun i ↦ (hY_mem (emb i)).mp (Y.orderEmbOfFin_mem rfl i)
  let xPre : Fin m → Fin N := fun i ↦ Classical.choose (hemb_mem i)
  have hxPre_P : ∀ i : Fin m, P (xPre i) (emb i) := fun i ↦ Classical.choose_spec (hemb_mem i)
  have hm_pos : 0 < m := Finset.card_pos.mpr ⟨v₀, (hY_mem v₀).mpr ⟨u₀, hu₀v₀, hnot₀⟩⟩
  let k := m + 1
  let x : Fin k → Fin N := fun r ↦
    if hr : r.val < m then ⟨(xPre ⟨r.val, hr⟩).val - 1, by
      have := (hP_bounds (hxPre_P ⟨r.val, hr⟩)).2.2; dsimp [N]; omega⟩
    else ⟨N - 1, by dsimp [N]; omega⟩
  let y : Fin k → Fin N := fun r ↦
    if hr : r.val < m then ⟨(emb ⟨r.val, hr⟩).val - 1, by
      have := (hP_bounds (hxPre_P ⟨r.val, hr⟩)).1; have := (emb ⟨r.val, hr⟩).isLt; omega⟩
    else ⟨b, by dsimp [N]; omega⟩
  have hx_lt : ∀ (i : ℕ) (hi : i < m) (hik : i < k), (x ⟨i, hik⟩).val = (xPre ⟨i, hi⟩).val - 1 := by
    intro i hi hik; dsimp [x]; split_ifs; rfl
  have hx_ge : ∀ {r : Fin k} (_ : ¬ r.val < m), (x r).val = N - 1 := by
    intro r hr; dsimp [x]; split_ifs; rfl
  have hy_lt : ∀ (i : ℕ) (hi : i < m) (hik : i < k), (y ⟨i, hik⟩).val = (emb ⟨i, hi⟩).val - 1 := by
    intro i hi hik; dsimp [y]; split_ifs; rfl
  have hy_ge : ∀ {r : Fin k} (_ : ¬ r.val < m), (y r).val = b := by
    intro r hr; dsimp [y]; split_ifs; rfl
  have hvalid : IsValidType4Chords x y := by
    rw [isValidType4Chords_iff_succ]
    refine ⟨by dsimp [k]; omega, fun r ↦ ?_, fun i hi ↦ ?_⟩
    · by_cases hr : r.val < m
      · rw [Fin.lt_def, hy_lt r.val hr r.isLt, hx_lt r.val hr r.isLt]
        have hb_r := hP_bounds (hxPre_P ⟨r.val, hr⟩); omega
      · rw [Fin.lt_def, hy_ge hr, hx_ge hr]; dsimp [N]; omega
    · have hi_lt : i < m := by dsimp [k] at hi; omega
      by_cases hi1 : i + 1 < m
      · rw [Fin.lt_def, hx_lt i hi_lt (by omega), hy_lt (i + 1) hi1 hi]
        have hlt_emb : emb ⟨i, hi_lt⟩ < emb ⟨i + 1, hi1⟩ :=
          emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
        have hne_pair : (xPre ⟨i, hi_lt⟩, emb ⟨i, hi_lt⟩) ≠
            (xPre ⟨i + 1, hi1⟩, emb ⟨i + 1, hi1⟩) :=
          fun hp ↦ (ne_of_lt hlt_emb) (congrArg Prod.snd hp)
        have hb_i := hP_bounds (hxPre_P ⟨i, hi_lt⟩)
        have hb_next := hP_bounds (hxPre_P ⟨i + 1, hi1⟩)
        have hdisj := theta_zero_subcase2_disjoint hb hL hD hcard hle hne_pair hb_i hb_next
          (hxPre_P ⟨i, hi_lt⟩).1 (hxPre_P ⟨i + 1, hi1⟩).1 (le_of_lt (Fin.lt_def.mp hlt_emb))
        omega
      · rw [Fin.lt_def, hx_lt i hi_lt (by omega), hy_ge hi1]
        have hb_i := hP_bounds (hxPre_P ⟨i, hi_lt⟩); omega
  let e := cycShiftEquiv N (N - 1) (by dsimp [N]; omega) (by dsimp [N]; omega)
  have he_symm_val : ∀ w : Fin N, (e.symm w).val = (w.val + 1) % N := by
    intro w; change (w.val + (N - (N - 1))) % N = (w.val + 1) % N
    rw [show N - (N - 1) = 1 by dsimp [N]; omega]
  have hmap_eq : D.mapEquiv e = type4Digraph N x y := by
    ext u v
    rw [mapEquiv_adj, type4Digraph_adj]
    have hadj_D : D.Adj (e.symm u) (e.symm v) ↔
        (thetaDigraph 0 b c).Adj (e.symm u) (e.symm v) ∨ P (e.symm u) (e.symm v) :=
      ⟨fun h ↦ if ht : (thetaDigraph 0 b c).Adj (e.symm u) (e.symm v) then Or.inl ht
        else Or.inr ⟨h, ht⟩, fun h ↦ h.elim (fun ht ↦ hle ht) (fun hp ↦ hp.1)⟩
    rw [hadj_D, theta_zero_adj_iff hb,
      directedCycle_adj_cycShift_symm (N := N) (s := N - 1) (by dsimp [N]; omega)
        (by dsimp [N]; omega) u v]
    constructor
    · rintro ((hcyc | ⟨hu0, hvb1⟩) | hp)
      · exact Or.inl hcyc
      · right; refine ⟨⟨m, by dsimp [k]; omega⟩, Fin.ext ?_, Fin.ext ?_⟩
        · rw [hx_ge (by simp)]
          have hm0 := (add_mod_eq_iff u.isLt (by omega) (by dsimp [N]; omega)
            (by dsimp [N]; omega)).mp (he_symm_val u ▸ hu0)
          split_ifs at hm0 <;> omega
        · rw [hy_ge (by simp)]
          have hm1 := (add_mod_eq_iff v.isLt (by omega) (by dsimp [N]; omega)
            (by dsimp [N]; omega)).mp (he_symm_val v ▸ hvb1)
          split_ifs at hm1 <;> omega
      · right
        have hmem_Y : e.symm v ∈ Y := (hY_mem _).mpr ⟨e.symm u, hp⟩
        obtain ⟨i, hi_eq⟩ : ∃ i : Fin m, emb i = e.symm v := by
          have hsub : Finset.univ.image emb = Y :=
            Finset.eq_of_subset_of_card_le
              (fun z hz ↦ by
                obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz; exact Y.orderEmbOfFin_mem rfl j)
              (by rw [Finset.card_image_of_injective _ emb.injective, Finset.card_fin])
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hsub.symm ▸ hmem_Y)
          exact ⟨j, hj⟩
        have hu_eq : e.symm u = xPre i := hP_uniq_src hp (hi_eq ▸ hxPre_P i)
        have hb_i := hP_bounds (hxPre_P i)
        refine ⟨⟨i.val, by dsimp [k]; omega⟩, Fin.ext ?_, Fin.ext ?_⟩
        · rw [hx_lt i.val i.isLt (by dsimp [k]; omega)]
          have hm0 := (add_mod_eq_iff u.isLt (by omega) (by dsimp [N]; omega)
            (xPre i).isLt).mp (he_symm_val u ▸ congrArg Fin.val hu_eq)
          split_ifs at hm0 <;> omega
        · rw [hy_lt i.val i.isLt (by dsimp [k]; omega)]
          have hm1 := (add_mod_eq_iff v.isLt (by omega) (by dsimp [N]; omega)
            (emb i).isLt).mp (he_symm_val v ▸ (congrArg Fin.val hi_eq).symm)
          split_ifs at hm1 <;> omega
    · rintro (hcyc | ⟨r, rfl, rfl⟩)
      · exact Or.inl (Or.inl hcyc)
      · by_cases hr : r.val < m
        · right
          have hb_r := hP_bounds (hxPre_P ⟨r.val, hr⟩)
          have hu_symm : e.symm (x r) = xPre ⟨r.val, hr⟩ := Fin.ext (by
            rw [he_symm_val, show x r = x ⟨r.val, r.isLt⟩ from rfl, hx_lt r.val hr r.isLt,
              show (xPre ⟨r.val, hr⟩).val - 1 + 1 = (xPre ⟨r.val, hr⟩).val by omega,
              Nat.mod_eq_of_lt (xPre ⟨r.val, hr⟩).isLt])
          have hv_symm : e.symm (y r) = emb ⟨r.val, hr⟩ := Fin.ext (by
            rw [he_symm_val, show y r = y ⟨r.val, r.isLt⟩ from rfl, hy_lt r.val hr r.isLt,
              show (emb ⟨r.val, hr⟩).val - 1 + 1 = (emb ⟨r.val, hr⟩).val by omega,
              Nat.mod_eq_of_lt (emb ⟨r.val, hr⟩).isLt])
          rw [hu_symm, hv_symm]; exact hxPre_P ⟨r.val, hr⟩
        · left; right; refine ⟨?_, ?_⟩
          · rw [he_symm_val, hx_ge hr, show N - 1 + 1 = N by omega, Nat.mod_self]
          · rw [he_symm_val, hy_ge hr]; exact Nat.mod_eq_of_lt (by dsimp [N]; omega)
  rw [Iso_isType4Digraph_iff (D.isoMapEquiv e), isType4Digraph_iff]
  exact ⟨N, k, x, y, hvalid, ⟨hmap_eq ▸ RelIso.refl _⟩⟩

/-- Subcase 4 only: `thetaDigraph 0 b c ∪ {(b, y)}` (`b + 2 ≤ y`) equals
`type3Digraph N (b + 2) (y.val + 1)`. -/
private lemma isType3_of_subcase4_only {b c : ℕ} (hb : 0 < b)
    {D : Digraph (Fin (0 + b + c + 2))} {y : Fin (0 + b + c + 2)} (hy4 : b + 2 ≤ y.val)
    (hadj : ∀ u v, D.Adj u v ↔ (thetaDigraph 0 b c).Adj u v ∨ (u.val = b ∧ v = y)) :
    IsType3Digraph D := by
  let N := 0 + b + c + 2
  have hD3 : D = type3Digraph N (b + 2) (y.val + 1) := by
    ext u v; rw [hadj u v, theta_zero_adj_iff hb, type3Digraph_adj]
    have hy_lt := y.isLt; constructor
    · rintro ((hcyc | ⟨h1, h2⟩) | ⟨h1, rfl⟩)
      · exact Or.inl hcyc
      · right; exact ⟨by omega, by omega, by dsimp [N]; omega, Or.inl ⟨h1, by omega⟩⟩
      · right; exact ⟨by omega, by omega, by dsimp [N]; omega, Or.inr ⟨by omega, by omega⟩⟩
    · rintro (hcyc | ⟨_, _, _, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩)
      · exact Or.inl (Or.inl hcyc)
      · left; right; exact ⟨h1, by omega⟩
      · right; exact ⟨by omega, Fin.ext (by omega)⟩
  rw [isType3Digraph_iff]
  exact ⟨N, b + 2, y.val + 1, by omega, by omega, by have := y.isLt; dsimp [N]; omega,
    ⟨hD3 ▸ RelIso.refl _⟩⟩

/-- Subcase 5 only: `thetaDigraph 0 b c ∪ {(x, 1)}` (`b + 2 ≤ x`) maps via cyclic shift
`u ↦ (u + (N - x)) % N` to `type3Digraph N (N - x.val + 2) (N - x.val + b + 2)`. -/
private lemma isType3_of_subcase5_only {b c : ℕ} (hb : 0 < b)
    {D : Digraph (Fin (0 + b + c + 2))} {x : Fin (0 + b + c + 2)} (hx5 : b + 2 ≤ x.val)
    (hadj : ∀ u v, D.Adj u v ↔ (thetaDigraph 0 b c).Adj u v ∨ (u = x ∧ v.val = 1)) :
    IsType3Digraph D := by
  let N := 0 + b + c + 2; have hx_lt : x.val < N := x.isLt
  let e := cycShiftEquiv N (N - x.val) (by dsimp [N]; omega) (by dsimp [N]; omega)
  have he_symm_val : ∀ w : Fin N, (e.symm w).val = (w.val + x.val) % N := by
    intro w; change (w.val + (N - (N - x.val))) % N = (w.val + x.val) % N
    rw [show N - (N - x.val) = x.val by omega]
  have hmap : D.mapEquiv e = type3Digraph N (N - x.val + 2) (N - x.val + b + 2) := by
    ext u v
    rw [mapEquiv_adj, hadj (e.symm u) (e.symm v), theta_zero_adj_iff hb,
      directedCycle_adj_cycShift_symm (N := N) (s := N - x.val) (by dsimp [N]; omega)
        (by dsimp [N]; omega) u v, type3Digraph_adj]
    have hu0 : (e.symm u).val = 0 ↔ u.val = N - x.val := by
      rw [he_symm_val, add_mod_eq_iff u.isLt (by omega) hx_lt (by dsimp [N]; omega)]
      split_ifs <;> omega
    have hvb1 : (e.symm v).val = b + 1 ↔ v.val = N - x.val + b + 1 := by
      rw [he_symm_val, add_mod_eq_iff v.isLt (by omega) hx_lt (by dsimp [N]; omega)]
      split_ifs <;> omega
    have hux : e.symm u = x ↔ u.val = 0 := by
      rw [Fin.ext_iff, he_symm_val, add_mod_eq_iff u.isLt (by omega) hx_lt hx_lt]
      split_ifs <;> omega
    have hv1 : (e.symm v).val = 1 ↔ v.val = N - x.val + 1 := by
      rw [he_symm_val, add_mod_eq_iff v.isLt (by omega) hx_lt (by dsimp [N]; omega)]
      split_ifs <;> omega
    rw [hu0, hvb1, hux, hv1]; constructor
    · rintro ((hcyc | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact Or.inl hcyc
      · right; exact ⟨by omega, by omega, by omega, Or.inr ⟨by omega, by omega⟩⟩
      · right; exact ⟨by omega, by omega, by omega, Or.inl ⟨h1, by omega⟩⟩
    · rintro (hcyc | ⟨_, _, _, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩)
      · exact Or.inl (Or.inl hcyc)
      · right; exact ⟨h1, by omega⟩
      · left; right; exact ⟨by omega, by omega⟩
  rw [Iso_isType3Digraph_iff (D.isoMapEquiv e), isType3Digraph_iff]
  exact ⟨N, N - x.val + 2, N - x.val + b + 2, by omega, by omega, by omega,
    ⟨hmap ▸ RelIso.refl _⟩⟩

private def blockFwd (b xv n : ℕ) : ℕ :=
  if n = 0 then 0 else if n ≤ b then xv - b + n else if n ≤ xv then n - b else n

private def blockInv (b xv n : ℕ) : ℕ :=
  if n = 0 then 0 else if n ≤ xv - b then n + b else if n ≤ xv then n - (xv - b) else n

/-- Block swap permutation on `Fin N` sending `[1 .. b]` and `[b + 1 .. xv]` past each other so
`0 → b + 1 → ... → xv → 1 → ... → b → xv + 1 → ... → N - 1 → 0` becomes `directedCycle N`. -/
private def type5BlockEquiv (N b xv : ℕ) (hb : 2 ≤ b) (hxv : b + 2 ≤ xv) (hxvN : xv + 1 < N) :
    Equiv.Perm (Fin N) where
  toFun u := ⟨blockFwd b xv u.val, by have := u.isLt; dsimp [blockFwd]; split_ifs <;> omega⟩
  invFun w := ⟨blockInv b xv w.val, by have := w.isLt; dsimp [blockInv]; split_ifs <;> omega⟩
  left_inv u := Fin.ext (by have := u.isLt; dsimp [blockFwd, blockInv]; split_ifs <;> omega)
  right_inv w := Fin.ext (by have := w.isLt; dsimp [blockFwd, blockInv]; split_ifs <;> omega)

private lemma blockInv_type5_iff {N b xv ua va : ℕ}
    (hb2 : 2 ≤ b) (hx5 : b + 2 ≤ xv) (hxvN : xv + 1 < N) (hu : ua < N) (hv : va < N) :
    (((if blockInv b xv ua + 1 < N then blockInv b xv ua + 1 else 0) = blockInv b xv va) ∨
        blockInv b xv ua = 0 ∧ blockInv b xv va = b + 1) ∨
      blockInv b xv ua = b ∧ blockInv b xv va = xv + 1 ∨
      blockInv b xv ua = xv ∧ blockInv b xv va = 1 ↔
    (if ua + 1 < N then ua + 1 else 0) = va ∨
      3 < xv - b + 2 ∧ xv - b + 2 + 1 < xv + 2 ∧ xv + 2 ≤ N ∧
        (ua = 0 ∧ va = xv - b + 1 ∨ ua = xv - b + 2 - 2 ∧ va = xv + 1 ∨
          ua = xv + 2 - 2 ∧ va = 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, xv = m + b := ⟨xv - b, by omega⟩
  have hm2 : 2 ≤ m := by omega
  have hb_and : 3 < m + b - b + 2 ∧ m + b - b + 2 + 1 < m + b + 2 ∧ m + b + 2 ≤ N :=
    ⟨by omega, by omega, by omega⟩
  rw [and_iff_right hb_and.1, and_iff_right hb_and.2.1, and_iff_right hb_and.2.2,
    show m + b - b + 2 - 2 = m by omega, show m + b + 2 - 2 = m + b by omega,
    show m + b - b + 1 = m + 1 by omega]; clear hb_and hx5
  have hinv : ∀ z : ℕ, (z = 0 ∧ blockInv b (m + b) z = 0) ∨
      (1 ≤ z ∧ z ≤ m ∧ blockInv b (m + b) z = z + b) ∨
      (m < z ∧ z ≤ m + b ∧ blockInv b (m + b) z = z - m) ∨
      (m + b < z ∧ blockInv b (m + b) z = z) := fun z ↦ by
    dsimp [blockInv]; rw [Nat.add_sub_cancel]; split_ifs <;> omega
  by_cases hlast : ua + 1 < N
  · have hlast_inv : blockInv b (m + b) ua + 1 < N := by
      rcases hinv ua with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega
    rw [ite_eq_left hlast_inv, ite_eq_left hlast]; clear hlast_inv
    rcases hinv ua with ⟨_, hiu⟩ | ⟨_, _, hiu⟩ | ⟨_, _, hiu⟩ | ⟨_, hiu⟩ <;>
      rcases hinv va with ⟨_, hiv⟩ | ⟨_, _, hiv⟩ | ⟨_, _, hiv⟩ | ⟨_, hiv⟩ <;>
      rw [hiu, hiv] <;> omega
  · have hlast_inv : ¬ blockInv b (m + b) ua + 1 < N := by
      rcases hinv ua with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h] <;> omega
    rw [ite_eq_right hlast_inv, ite_eq_right hlast]; clear hlast_inv
    rcases hinv ua with ⟨_, hiu⟩ | ⟨_, _, hiu⟩ | ⟨_, _, hiu⟩ | ⟨_, hiu⟩ <;>
      rcases hinv va with ⟨_, hiv⟩ | ⟨_, _, hiv⟩ | ⟨_, _, hiv⟩ | ⟨_, hiv⟩ <;>
      rw [hiu, hiv] <;> omega

/-- Subcases 4 + 5 combined (`(b, x + 1)` and `(x, 1)` with `b + 2 ≤ x`, `x + 1 < N`, `2 ≤ b`):
`D` maps under `type5BlockEquiv` to `type5Digraph N (x.val - b + 2) (x.val + 2)`. -/
private lemma isType5_of_subcases_4_5 {b c : ℕ} (hb2 : 2 ≤ b)
    {D : Digraph (Fin (0 + b + c + 2))} {x y : Fin (0 + b + c + 2)}
    (hx5 : b + 2 ≤ x.val) (hyx : y.val = x.val + 1)
    (hadj : ∀ u v, D.Adj u v ↔
      (thetaDigraph 0 b c).Adj u v ∨ (u.val = b ∧ v = y) ∨ (u = x ∧ v.val = 1)) :
    IsType5Digraph D := by
  let N := 0 + b + c + 2; have hxvN : x.val + 1 < N := by have := y.isLt; dsimp [N]; omega
  let e := type5BlockEquiv N b x.val hb2 hx5 hxvN
  have hmap : D.mapEquiv e = type5Digraph N (x.val - b + 2) (x.val + 2) := by
    ext u v
    rw [mapEquiv_adj, hadj (e.symm u) (e.symm v), theta_zero_adj_iff (by omega),
      type5Digraph_adj, directedCycle_adj, directedCycle_adj, Fin.ext_iff, Fin.ext_iff, hyx]
    have hmod : ∀ z < N, (z + 1) % N = if z + 1 < N then z + 1 else 0 := fun z _ ↦ by
      split_ifs with hlt; · exact Nat.mod_eq_of_lt hlt
      · rw [show z + 1 = N by omega, Nat.mod_self]
    rw [hmod _ (e.symm u).isLt, hmod _ u.isLt]
    exact blockInv_type5_iff hb2 hx5 hxvN u.isLt v.isLt
  rw [Iso_isType5Digraph_iff (D.isoMapEquiv e), isType5Digraph_iff]
  exact ⟨N, x.val - b + 2, x.val + 2, by omega, by omega, by omega, ⟨hmap ▸ RelIso.refl _⟩⟩

end CaseZeroConversions

section MainThetaCharacterization

/-- **Case 2 (`a = 0 < b`) of Theorem 4.3** (`\label{principal}`, lines 592–758): if `D` is a
loopless strongly connected digraph on `Fin (0 + b + c + 2)` (`0 < b`) with three complementarity
eigenvalues, no `∞`-subdigraph, and `thetaDigraph 0 b c ≤ D`, then `D` belongs to the `θ`-Family. -/
theorem thm_theta_family_case_zero {b c : ℕ} (hb : 0 < b)
    {D : Digraph (Fin (0 + b + c + 2))} (hL : D.IsLoopless) (hD : D.IsStronglyConnected)
    (hcard : D.complSpectrum.ncard = 3) (hnotInf : ¬ HasInftySubdigraph D)
    (hle : thetaDigraph 0 b c ≤ D) : IsInThetaFamily D := by
  classical
  have hextra : ∀ u v : Fin (0 + b + c + 2), D.Adj u v → ¬ (thetaDigraph 0 b c).Adj u v →
      (1 ≤ v.val ∧ v.val < u.val ∧ u.val ≤ b) ∨ (u.val = b ∧ b + 2 ≤ v.val) ∨
      (b + 2 ≤ u.val ∧ v.val = 1) := by
    intro u v hadj hnot
    by_cases hu_ac : u.val = 0 ∨ b + 1 ≤ u.val
    · by_cases hv_ac : v.val = 0 ∨ b + 1 ≤ v.val
      · exact absurd (theta_no_extra_arc_in_AC (a := 0) (b := b) (c := c) hb hL hD hcard hle
          (hu_ac.imp (by omega) (by omega)) (hv_ac.imp (by omega) (by omega)) hadj) hnot
      · by_cases hu_le : u.val ≤ b + 1
        · exact Or.inl (theta_zero_subcase2_bounds hb hL hD hcard hnotInf hle hu_le
            (by omega) hnot hadj)
        · exact Or.inr (Or.inr ⟨by omega, (theta_zero_subcase5 hb hL hD hcard hle).1
            (by omega) (by omega) (by omega) hadj⟩)
    · by_cases hv_le : v.val ≤ b + 1
      · exact Or.inl (theta_zero_subcase2_bounds hb hL hD hcard hnotInf hle (by omega) hv_le
          hnot hadj)
      · exact Or.inr (Or.inl ⟨(theta_zero_subcase4 hb hL hD hcard hle).1
          (by omega) (by omega) (by omega) hadj, by omega⟩)
  by_cases hhas2 : ∃ u₀ v₀ : Fin (0 + b + c + 2),
      D.Adj u₀ v₀ ∧ ¬ (thetaDigraph 0 b c).Adj u₀ v₀ ∧
      1 ≤ v₀.val ∧ v₀.val < u₀.val ∧ u₀.val ≤ b
  · obtain ⟨u₀, v₀, hadj₀, hnot₀, hb₀⟩ := hhas2
    have hsub2_all : ∀ u v : Fin (0 + b + c + 2), D.Adj u v → ¬ (thetaDigraph 0 b c).Adj u v →
        1 ≤ v.val ∧ v.val < u.val ∧ u.val ≤ b := by
      intro u v hadj hnot
      rcases hextra u v hadj hnot with h2 | ⟨hu_b, hv4⟩ | ⟨hu5, hv_1⟩
      · exact h2
      · have : u = ⟨b, by omega⟩ := Fin.ext hu_b
        exact False.elim (theta_zero_incompat_2_4 hb hL hD hcard hle hb₀ hv4 hadj₀ (this ▸ hadj))
      · have : v = ⟨1, by omega⟩ := Fin.ext hv_1
        exact False.elim (theta_zero_incompat_2_5 hb hL hD hcard hle hb₀ hu5 hadj₀ (this ▸ hadj))
    exact isInThetaFamily_iff.mpr (Or.inr (Or.inr (Or.inl
      (isType4_of_subcase2_only hb hL hD hcard hle hsub2_all ⟨u₀, v₀, hadj₀, hnot₀⟩))))
  · by_cases hhas4 : ∃ y : Fin (0 + b + c + 2), b + 2 ≤ y.val ∧ D.Adj ⟨b, by omega⟩ y <;>
      by_cases hhas5 : ∃ x : Fin (0 + b + c + 2), b + 2 ≤ x.val ∧ D.Adj x ⟨1, by omega⟩
    · obtain ⟨y, hy4, hadj4⟩ := hhas4; obtain ⟨x, hx5, hadj5⟩ := hhas5
      obtain ⟨hyx, hb2⟩ := theta_zero_combine_4_5 hb hL hD hcard hnotInf hle hy4 hx5 hadj4 hadj5
      have hadj_iff : ∀ u v, D.Adj u v ↔
          (thetaDigraph 0 b c).Adj u v ∨ (u.val = b ∧ v = y) ∨ (u = x ∧ v.val = 1) := by
        intro u v; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · by_cases ht : (thetaDigraph 0 b c).Adj u v; · exact Or.inl ht
          rcases hextra u v h ht with h2 | ⟨hu_b, hv4⟩ | ⟨hu5, hv_1⟩
          · exact absurd ⟨u, v, h, ht, h2⟩ hhas2
          · have hu_eq : u = ⟨b, by omega⟩ := Fin.ext hu_b
            exact Or.inr (Or.inl ⟨hu_b,
              (theta_zero_subcase4 hb hL hD hcard hle).2 hv4 hy4 (hu_eq ▸ h) hadj4⟩)
          · have hv_eq : v = ⟨1, by omega⟩ := Fin.ext hv_1
            exact Or.inr (Or.inr ⟨
              (theta_zero_subcase5 hb hL hD hcard hle).2 hu5 hx5 (hv_eq ▸ h) hadj5, hv_1⟩)
        · rcases h with ht | ⟨hu_b, rfl⟩ | ⟨rfl, hv_1⟩
          · exact hle ht
          · exact (Fin.ext hu_b : u = ⟨b, by omega⟩).symm ▸ hadj4
          · exact (Fin.ext hv_1 : v = ⟨1, by omega⟩).symm ▸ hadj5
      exact isInThetaFamily_iff.mpr (Or.inr (Or.inr (Or.inr
        (isType5_of_subcases_4_5 hb2 hx5 hyx hadj_iff))))
    · obtain ⟨y, hy4, hadj4⟩ := hhas4
      have hadj_iff : ∀ u v, D.Adj u v ↔ (thetaDigraph 0 b c).Adj u v ∨ (u.val = b ∧ v = y) := by
        intro u v; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · by_cases ht : (thetaDigraph 0 b c).Adj u v; · exact Or.inl ht
          rcases hextra u v h ht with h2 | ⟨hu_b, hv4⟩ | ⟨hu5, hv_1⟩
          · exact absurd ⟨u, v, h, ht, h2⟩ hhas2
          · have hu_eq : u = ⟨b, by omega⟩ := Fin.ext hu_b
            exact Or.inr ⟨hu_b,
              (theta_zero_subcase4 hb hL hD hcard hle).2 hv4 hy4 (hu_eq ▸ h) hadj4⟩
          · exact absurd ⟨u, hu5, (Fin.ext hv_1 : v = ⟨1, by omega⟩) ▸ h⟩ hhas5
        · rcases h with ht | ⟨hu_b, rfl⟩
          · exact hle ht
          · exact (Fin.ext hu_b : u = ⟨b, by omega⟩).symm ▸ hadj4
      exact isInThetaFamily_iff.mpr (Or.inr (Or.inl (isType3_of_subcase4_only hb hy4 hadj_iff)))
    · obtain ⟨x, hx5, hadj5⟩ := hhas5
      have hadj_iff : ∀ u v, D.Adj u v ↔ (thetaDigraph 0 b c).Adj u v ∨ (u = x ∧ v.val = 1) := by
        intro u v; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · by_cases ht : (thetaDigraph 0 b c).Adj u v; · exact Or.inl ht
          rcases hextra u v h ht with h2 | ⟨hu_b, hv4⟩ | ⟨hu5, hv_1⟩
          · exact absurd ⟨u, v, h, ht, h2⟩ hhas2
          · exact absurd ⟨v, hv4, (Fin.ext hu_b : u = ⟨b, by omega⟩) ▸ h⟩ hhas4
          · have hv_eq : v = ⟨1, by omega⟩ := Fin.ext hv_1
            exact Or.inr ⟨(theta_zero_subcase5 hb hL hD hcard hle).2 hu5 hx5 (hv_eq ▸ h) hadj5,
              hv_1⟩
        · rcases h with ht | ⟨rfl, hv_1⟩
          · exact hle ht
          · exact (Fin.ext hv_1 : v = ⟨1, by omega⟩).symm ▸ hadj5
      exact isInThetaFamily_iff.mpr (Or.inr (Or.inl (isType3_of_subcase5_only hb hx5 hadj_iff)))
    · have hD_eq : D = thetaDigraph 0 b c := by
        ext u v; refine ⟨fun h ↦ ?_, fun h ↦ hle h⟩
        by_contra ht
        rcases hextra u v h ht with h2 | ⟨hu_b, hv4⟩ | ⟨hu5, hv_1⟩
        · exact hhas2 ⟨u, v, h, ht, h2⟩
        · exact hhas4 ⟨v, hv4, (Fin.ext hu_b : u = ⟨b, by omega⟩) ▸ h⟩
        · exact hhas5 ⟨u, hu5, (Fin.ext hv_1 : v = ⟨1, by omega⟩) ▸ h⟩
      rw [isInThetaFamily_iff]; left; rw [isThetaDigraph_iff]
      exact ⟨0, b, c, Nat.zero_le b, hb, ⟨hD_eq ▸ RelIso.refl _⟩⟩

/-- **Theorem 4.3** (`\label{principal}`, Section 4.2, lines 465–758): if a finite loopless strongly
connected digraph `D` has three complementarity eigenvalues, contains a `θ`-subdigraph, and has no
`∞`-subdigraph, then `D` belongs to the `θ`-Family (`θ`, Type 3, Type 4, or Type 5). -/
theorem thm_theta_family_characterization {V : Type*} [Fintype V] {D : Digraph V}
    (hL : D.IsLoopless) (hD : D.IsStronglyConnected) (hcard : D.complSpectrum.ncard = 3)
    (htheta : HasThetaSubdigraph D) (hnotInf : ¬ HasInftySubdigraph D) :
    IsInThetaFamily D := by
  rw [hasThetaSubdigraph_iff] at htheta
  obtain ⟨a, b, c, hab, hb, hcopy⟩ := htheta
  have hVcard := cor_theta_subdigraph_card hL hD hcard hb hcopy
  obtain ⟨f⟩ := hcopy
  have hbij : Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective, by rw [Fintype.card_fin, hVcard]⟩
  let e : Fin (a + b + c + 2) ≃ V := Equiv.ofBijective f hbij
  let D' : Digraph (Fin (a + b + c + 2)) := D.mapEquiv e.symm
  let φ : D.Iso D' := D.isoMapEquiv e.symm
  have hL' : D'.IsLoopless := φ.isLoopless_iff.mp hL
  have hD' : D'.IsStronglyConnected := isStronglyConnected_mapEquiv_iff.mpr hD
  have hcard' : D'.complSpectrum.ncard = 3 := by rw [← φ.complSpectrum_eq]; exact hcard
  have hnotInf' : ¬ HasInftySubdigraph D' :=
    fun h ↦ hnotInf ((Iso_hasInftySubdigraph_iff φ).mpr h)
  have hle' : thetaDigraph a b c ≤ D' := fun u v huv ↦ by
    rw [mapEquiv_adj]; exact f.map_adj huv
  rw [Iso_isInThetaFamily_iff φ]
  by_cases ha0 : a = 0
  · subst ha0; exact thm_theta_family_case_zero hb hL' hD' hcard' hnotInf' hle'
  · rcases thm_theta_family_case_pos (by omega) hab hL' hD' hcard' hnotInf' hle' with
      hth | ht3 | ht5
    · exact isInThetaFamily_iff.mpr (Or.inl hth)
    · exact isInThetaFamily_iff.mpr (Or.inr (Or.inl ht3))
    · exact isInThetaFamily_iff.mpr (Or.inr (Or.inr (Or.inr ht5)))

end MainThetaCharacterization

end Papers.arxiv_2112_04097
