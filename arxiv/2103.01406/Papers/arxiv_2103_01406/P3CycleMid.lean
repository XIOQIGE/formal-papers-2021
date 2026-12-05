module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Alex Newcombe, "The
   Secure Domination Number of Cartesian Products of Small Graphs with Paths and Cycles",
   arXiv:2103.01406, https://arxiv.org/abs/2103.01406. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01406.P3CycleTen

/-!
# Exact Values of $\gamma_s(P_3 \mathbin{\square} C_n)$ for $13 \le n \le 26$ and Gap Bounds

Sharp empty-column count for $k \ge 13$ (`two_le_typeCount_zero_of_thirteen_le`), the universal
excess-`2` gap length bound $d \le 12$ (`gap_len_le_twelve`), direct verification of
$\gamma_s(P_3 \mathbin{\square} C_k) = k + 2$ at $k \in \{13, 16, 19, 22, 25\}$, and the unified
base theorem `gamma_p3_cycle_le_twenty_six` for $3 \le n \le 26$, formalized in Lean with standard
Lean axioms.

## Main declarations

- **Gap and empty-column bounds**: `two_le_typeCount_zero_of_thirteen_le`, `gap_len_le_twelve`.
- **Mid-range exact values**: `gamma_p3_cycle_thirteen`, `gamma_p3_cycle_sixteen`,
  `gamma_p3_cycle_nineteen`, `gamma_p3_cycle_twenty_two`, `gamma_p3_cycle_twenty_five`,
  `gamma_p3_cycle_le_twenty_six`.

## Source correspondence

- Section 7 (`P_3 \Box C_n`): verification of `\label{thm-P3Cn}` for $11 \le n \le 26$ and
  excess-`2` gap length bound used in `\label{thm-P3Cn}` (`sdresultsels.tex`, lines 614–627).

## Formalization notes

None (the source invokes `\cite{burdett}` for $n \le 26$; here every case $n \le 26$ is proved
directly, with $n \in \{22, 25\}$ requiring no search).
-/

public section

namespace Papers.arxiv_2103_01406

open SimpleGraph

/-! ### 1. Sharp $k \ge 13$ Empty-Column Lower Bound and Excess-`2` Gap Bound -/

section MidGapBounds

/-- Sharp $m_0 \ge 2$ bound for all $k \ge 13$ with $k \equiv 1 \pmod{3}$, extending
`two_le_typeCount_zero_of_fourteen_le` by resolving $(k, c_1, c_2) = (13, 2, 11)$ via
`not_pattern_t1_zero_t1_t2`. -/
theorem two_le_typeCount_zero_of_thirteen_le {k : ℕ} (hk : 13 ≤ k) (hmod : k % 3 = 1)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1)
    (hprev : secureDominationNumber (pathGraph 3 □ cycleGraph (k - 3)) = k - 1) :
    2 ≤ typeCount S 0 := by
  by_cases hk14 : 14 ≤ k
  · exact two_le_typeCount_zero_of_fourteen_le hk14 hmod hS hcard hprev
  · have hk13 : k = 13 := by omega
    subst hk13
    have hm3 := typeCount_three_eq_zero_of_card_eq_succ (by omega) hmod hS hcard hprev
    have hbal := balance_fin3 S
    by_contra hm0_lt2
    rcases (show typeCount S 0 = 0 ∨ typeCount S 0 = 1 by omega) with hm0_0 | hm0_1
    · have hm2_1 : typeCount S 2 = 1 := by omega
      rw [typeCount_def] at hm2_1
      obtain ⟨c₂, hc₂⟩ := Finset.card_eq_one.mp hm2_1
      refine not_pattern_nine_type_one (by omega) hmod (c₂.val + 1) hS hcard hprev fun j ↦ ?_
      let c : Fin 13 := ⟨(c₂.val + 1 + j.val) % 13, Nat.mod_lt _ (by omega)⟩
      have hc_ne0 : colType S c ≠ 0 := fun h0 ↦ by have := le_typeCount_of_mem h0; omega
      have hc_ne3 : colType S c ≠ 3 := fun h3 ↦ by have := le_typeCount_of_mem h3; omega
      have hc_ne2 : colType S c ≠ 2 := fun h2 ↦ by
        have hmem : c ∈ ({c₂} : Finset (Fin 13)) := by
          rw [← hc₂]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
        rw [Finset.mem_singleton, Fin.ext_iff] at hmem
        have := c₂.isLt; have := j.isLt; dsimp [c] at hmem
        by_cases hlt : c₂.val + 1 + j.val < 13
        · rw [Nat.mod_eq_of_lt hlt] at hmem; omega
        · rw [show c₂.val + 1 + j.val = (c₂.val + 1 + j.val - 13) + 1 * 13 by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmem
          omega
      have hle3 : colType S c ≤ 3 := by simpa using colType_le_card S c
      change colType S c = 1; omega
    · have hm2_2 : typeCount S 2 = 2 := by omega
      rw [typeCount_def] at hm0_1
      obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hm0_1
      have hz₀_mem : z₀ ∈ Finset.univ.filter (fun i : Fin 13 ↦ colType S i = 0) := by
        rw [hz₀]; exact Finset.mem_singleton_self z₀
      have hz₀_0 : colType S z₀ = 0 := (Finset.mem_filter.mp hz₀_mem).2
      let S₀ := S.map (cylColRot 13 z₀.val).toEquiv.toEmbedding
      have hS₀ := isSecure_map_cylColRot (s := z₀.val) hS
      have hcard₀ : S₀.card = 14 := (Finset.card_map _).trans hcard
      have hm3₀ : typeCount S₀ 3 = 0 := (typeCount_map_cylColRot (by omega) z₀.val S 3).trans hm3
      have hm2₀ : typeCount S₀ 2 = 2 :=
        (typeCount_map_cylColRot (by omega) z₀.val S 2).trans hm2_2
      have h0_S₀ : colType S₀ ⟨0, by omega⟩ = 0 := by
        rw [colType_map_cylColRot (by omega)]
        exact (congrArg (colType S) (Fin.ext (by simp [Nat.mod_eq_of_lt z₀.isLt]))).trans hz₀_0
      have hne0_S₀ : ∀ i : Fin 13, i.val ≠ 0 → colType S₀ i ≠ 0 := fun i hi0 hi_eq0 ↦ by
        rw [colType_map_cylColRot (by omega)] at hi_eq0
        have hi_mem : (⟨(z₀.val + i.val) % 13, Nat.mod_lt _ (by omega)⟩ : Fin 13) ∈
            ({z₀} : Finset (Fin 13)) := by
          rw [← hz₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_eq0⟩
        rw [Finset.mem_singleton, Fin.ext_iff] at hi_mem
        dsimp only at hi_mem; have := z₀.isLt; have := i.isLt
        by_cases hlt : z₀.val + i.val < 13
        · rw [Nat.mod_eq_of_lt hlt] at hi_mem; omega
        · rw [show z₀.val + i.val = (z₀.val + i.val - 13) + 1 * 13 by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hi_mem
          omega
      have hne3_S₀ : ∀ i : Fin 13, colType S₀ i ≠ 3 := fun i h3 ↦ by
        have := le_typeCount_of_mem h3; omega
      have hor12 : colType S₀ ⟨1, by omega⟩ = 2 ∨ colType S₀ ⟨2, by omega⟩ = 2 := by
        have h1_le : colType S₀ ⟨1, by omega⟩ ≤ 3 := by simpa using colType_le_card S₀ ⟨1, by omega⟩
        have h2_le : colType S₀ ⟨2, by omega⟩ ≤ 3 := by simpa using colType_le_card S₀ ⟨2, by omega⟩
        have h1_ne0 := hne0_S₀ ⟨1, by omega⟩ (by dsimp; omega)
        have h2_ne0 := hne0_S₀ ⟨2, by omega⟩ (by dsimp; omega)
        have h1_ne3 := hne3_S₀ ⟨1, by omega⟩; have h2_ne3 := hne3_S₀ ⟨2, by omega⟩
        by_contra hnone
        have h1_eq : colType S₀ ⟨1, by omega⟩ = 1 := by omega
        have h2_eq : colType S₀ ⟨2, by omega⟩ = 1 := by omega
        refine not_pattern_zero_one_one (by omega) hmod 0 hS₀ hcard₀ hprev ?_ ?_ ?_
        · exact (congrArg (colType S₀) (Fin.ext rfl)).trans h0_S₀
        · exact (congrArg (colType S₀) (Fin.ext rfl)).trans h1_eq
        · exact (congrArg (colType S₀) (Fin.ext rfl)).trans h2_eq
      let S₁ := (S₀.map (cylColRev 13).toEquiv.toEmbedding).map
        (cylColRot 13 (13 - 1 - 0)).toEquiv.toEmbedding
      have hS₁ := isSecure_map_cylColRot (s := 13 - 1 - 0) (isSecure_map_cylColRev hS₀)
      have hcard₁ : S₁.card = 14 := (Finset.card_map _).trans ((Finset.card_map _).trans hcard₀)
      have hor_last : colType S₀ ⟨12, by omega⟩ = 2 ∨ colType S₀ ⟨11, by omega⟩ = 2 := by
        have hm1_le : colType S₀ ⟨12, by omega⟩ ≤ 3 := by
          simpa using colType_le_card S₀ ⟨12, by omega⟩
        have hm2_le : colType S₀ ⟨11, by omega⟩ ≤ 3 := by
          simpa using colType_le_card S₀ ⟨11, by omega⟩
        have hm1_ne0 := hne0_S₀ ⟨12, by omega⟩ (by dsimp; omega)
        have hm2_ne0 := hne0_S₀ ⟨11, by omega⟩ (by dsimp; omega)
        have hm1_ne3 := hne3_S₀ ⟨12, by omega⟩; have hm2_ne3 := hne3_S₀ ⟨11, by omega⟩
        by_contra hnone
        have hm1_eq : colType S₀ ⟨12, by omega⟩ = 1 := by omega
        have hm2_eq : colType S₀ ⟨11, by omega⟩ = 1 := by omega
        refine not_pattern_zero_one_one (by omega) hmod 0 hS₁ hcard₁ hprev ?_ ?_ ?_
        · rw [colType_cylColRevRot (by omega) 0 (by omega)]
          exact (congrArg (colType S₀) (Fin.ext (by simp))).trans h0_S₀
        · rw [colType_cylColRevRot (by omega) 0 (by omega)]
          exact (congrArg (colType S₀) (Fin.ext rfl)).trans hm1_eq
        · rw [colType_cylColRevRot (by omega) 0 (by omega)]
          exact (congrArg (colType S₀) (Fin.ext rfl)).trans hm2_eq
      obtain ⟨c₁, hc1_bnd, hc1_2⟩ :
          ∃ c₁ : Fin 13, (c₁.val = 1 ∨ c₁.val = 2) ∧ colType S₀ c₁ = 2 := by
        rcases hor12 with h | h
        · exact ⟨⟨1, by omega⟩, Or.inl rfl, h⟩
        · exact ⟨⟨2, by omega⟩, Or.inr rfl, h⟩
      obtain ⟨c₂, hc2_bnd, hc2_2⟩ :
          ∃ c₂ : Fin 13, (c₂.val = 12 ∨ c₂.val = 11) ∧ colType S₀ c₂ = 2 := by
        rcases hor_last with h | h
        · exact ⟨⟨12, by omega⟩, Or.inl rfl, h⟩
        · exact ⟨⟨11, by omega⟩, Or.inr rfl, h⟩
      have hc12_ne : c₁ ≠ c₂ := fun h ↦ by have := congrArg Fin.val h; omega
      have htype2_pair : Finset.univ.filter (fun i : Fin 13 ↦ colType S₀ i = 2) = {c₁, c₂} := by
        refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
          (by rw [Finset.card_pair hc12_ne, ← typeCount_def]; exact hm2₀.ge)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnotx
        have hx_ne1 : x ≠ c₁ := fun h ↦ hnotx (Or.inl h)
        have hx_ne2 : x ≠ c₂ := fun h ↦ hnotx (Or.inr h)
        have hx_2 : colType S₀ x = 2 := (Finset.mem_filter.mp hx).2
        have hsub3 : {x, c₁, c₂} ⊆ Finset.univ.filter (fun i : Fin 13 ↦ colType S₀ i = 2) := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hx
          · rcases Finset.mem_insert.mp hy with rfl | hy
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1_2⟩
            · rw [Finset.mem_singleton.mp hy]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2_2⟩
        have hcard3 : ({x, c₁, c₂} : Finset (Fin 13)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hx_ne1, hx_ne2]), Finset.card_pair hc12_ne]
        have hle := Finset.card_le_card hsub3
        rw [hcard3, ← typeCount_def] at hle; omega
      have hcol_one : ∀ c : Fin 13, c.val ≠ 0 → c ≠ c₁ → c ≠ c₂ → colType S₀ c = 1 := by
        intro c hc0 hc1 hc2
        have hne0 := hne0_S₀ c hc0
        have hne3 := hne3_S₀ c
        have hne2 : colType S₀ c ≠ 2 := fun h2 ↦ by
          have hmem : c ∈ ({c₁, c₂} : Finset (Fin 13)) := by
            rw [← htype2_pair]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
          rcases Finset.mem_insert.mp hmem with h | h
          · exact hc1 h
          · exact hc2 (Finset.mem_singleton.mp h)
        have hle3 : colType S₀ c ≤ 3 := by simpa using colType_le_card S₀ c
        omega
      by_cases hgap9 : c₁.val = 1 ∨ c₂.val = 12
      · refine not_pattern_nine_type_one (by omega) hmod (c₁.val + 1) hS₀ hcard₀ hprev fun j ↦ ?_
        let c : Fin 13 := ⟨(c₁.val + 1 + j.val) % 13, Nat.mod_lt _ (by omega)⟩
        have hc_val : c.val = c₁.val + 1 + j.val := Nat.mod_eq_of_lt (by have := j.isLt; omega)
        exact hcol_one c (by omega)
          (fun h ↦ by have := congrArg Fin.val h; omega)
          (fun h ↦ by have := congrArg Fin.val h; have := j.isLt; omega)
      · have hc1_2' : c₁.val = 2 := by omega
        have hc2_11 : c₂.val = 11 := by omega
        refine not_pattern_t1_zero_t1_t2 (by omega) 11 hS₀ ?_ ?_ ?_ ?_
        · exact (congrArg (colType S₀) (Fin.ext (by simp))).trans
            (hcol_one ⟨12, by omega⟩ (by dsimp; omega)
              (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
              (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega))
        · exact (congrArg (colType S₀) (Fin.ext (by simp))).trans h0_S₀
        · exact (congrArg (colType S₀) (Fin.ext (by simp))).trans
            (hcol_one ⟨1, by omega⟩ (by dsimp; omega)
              (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
              (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega))
        · exact (congrArg (colType S₀) (Fin.ext (by simp [hc1_2']))).trans hc1_2

/-- Universal excess-`2` gap length bound: under $m_3 = 0$, forbidden `011`/`110`, and forbidden
`1^9`, any positive-column gap of total excess `2` between two empty columns has length at most
`12` (`≤ 1` leading `1`, `2` type-`2` columns, `≤ 8` middle `1`s, `≤ 1` trailing `1`). -/
theorem gap_len_le_twelve {k d : ℕ} (hk : 10 ≤ k) (hmod : k % 3 = 1) (hd1 : 1 ≤ d)
    (hdk : d + 3 ≤ k) {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1)
    (hprev : secureDominationNumber (pathGraph 3 □ cycleGraph (k - 3)) = k - 1)
    (h0 : colType S ⟨0, by omega⟩ = 0)
    (hd0 : colType S ⟨d + 1, by omega⟩ = 0)
    (hnz : ∀ j : Fin d, 1 ≤ colType S ⟨j.val + 1, by omega⟩)
    (hex : (∑ j : Fin d, (colType S ⟨j.val + 1, by omega⟩ - 1)) = 2) :
    d ≤ 12 := by
  have hm3 := typeCount_three_eq_zero_of_card_eq_succ (by omega) hmod hS hcard hprev
  let e : Fin d → ℕ := fun j ↦ colType S ⟨j.val + 1, by omega⟩ - 1
  have he_le : ∀ j : Fin d, e j ≤ 1 := fun j ↦ by
    have hc_le : colType S ⟨j.val + 1, by omega⟩ ≤ 3 := by
      simpa only [Fintype.card_fin] using colType_le_card S _
    have hc_ne3 : colType S ⟨j.val + 1, by omega⟩ ≠ 3 := fun h3 ↦ by
      have := le_typeCount_of_mem h3; omega
    dsimp only [e]; omega
  have hex_pos : ∃ a : Fin d, e a = 1 := by
    by_contra hnone; push Not at hnone
    have h0' : ∀ j : Fin d, e j = 0 := fun j ↦ by have := he_le j; have := hnone j; omega
    have hsum0 : ∑ j : Fin d, e j = 0 := Finset.sum_eq_zero fun j _ ↦ h0' j
    change ∑ j : Fin d, e j = 2 at hex
    omega
  obtain ⟨a₀, ha₀⟩ := hex_pos
  have hsum_er : ∑ j ∈ Finset.univ.erase a₀, e j = 1 := by
    have hs := Finset.add_sum_erase Finset.univ e (Finset.mem_univ a₀)
    change ∑ j : Fin d, e j = 2 at hex
    omega
  have hex_pos2 : ∃ b ∈ Finset.univ.erase a₀, e b = 1 := by
    by_contra hnone; push Not at hnone
    have h0' : ∀ j ∈ Finset.univ.erase a₀, e j = 0 := fun j hj ↦ by
      have := he_le j; have := hnone j hj; omega
    have hsum0 : ∑ j ∈ Finset.univ.erase a₀, e j = 0 := Finset.sum_eq_zero h0'
    omega
  obtain ⟨b₀, hb₀_mem, hb₀⟩ := hex_pos2
  have hab_ne₀ : a₀ ≠ b₀ := (Finset.mem_erase.mp hb₀_mem).1.symm
  obtain ⟨a, b, hab_lt, he_one⟩ : ∃ a b : Fin d, a.val < b.val ∧
      (∀ j : Fin d, j ≠ a → j ≠ b → colType S ⟨j.val + 1, by omega⟩ = 1) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne₀) with hlt | hgt
    · refine ⟨a₀, b₀, hlt, fun j hja hjb ↦ ?_⟩
      have hj_er : j ∈ (Finset.univ.erase a₀).erase b₀ :=
        Finset.mem_erase.mpr ⟨hjb, Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩⟩
      have hsum_er2 : ∑ i ∈ (Finset.univ.erase a₀).erase b₀, e i = 0 := by
        have hs := Finset.add_sum_erase (Finset.univ.erase a₀) e hb₀_mem
        omega
      have he0 : e j = 0 := (Finset.sum_eq_zero_iff.mp hsum_er2) j hj_er
      have hj1 := hnz j
      dsimp only [e] at he0; omega
    · refine ⟨b₀, a₀, hgt, fun j hjb hja ↦ ?_⟩
      have hj_er : j ∈ (Finset.univ.erase a₀).erase b₀ :=
        Finset.mem_erase.mpr ⟨hjb, Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩⟩
      have hsum_er2 : ∑ i ∈ (Finset.univ.erase a₀).erase b₀, e i = 0 := by
        have hs := Finset.add_sum_erase (Finset.univ.erase a₀) e hb₀_mem
        omega
      have he0 : e j = 0 := (Finset.sum_eq_zero_iff.mp hsum_er2) j hj_er
      have hj1 := hnz j
      dsimp only [e] at he0; omega
  have ha_le1 : a.val ≤ 1 := by
    by_contra hgt
    have hc1 := he_one ⟨0, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    have hc2 := he_one ⟨1, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    refine not_pattern_zero_one_one (by omega) hmod 0 hS hcard hprev ?_ ?_ ?_
    · exact (congrArg (colType S) (Fin.ext (by simp))).trans h0
    · exact (congrArg (colType S) (Fin.ext (by
        dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by omega)]))).trans hc1
    · exact (congrArg (colType S) (Fin.ext (by
        dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by omega)]))).trans hc2
  have hb_ge : d ≤ b.val + 2 := by
    by_contra hlt
    have hc_d := he_one ⟨d - 1, by omega⟩
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    have hc_dm1 := he_one ⟨d - 2, by omega⟩
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    let S₁ := (S.map (cylColRev k).toEquiv.toEmbedding).map
      (cylColRot k (k - 1 - (d + 1))).toEquiv.toEmbedding
    have hS₁ := isSecure_map_cylColRot (s := k - 1 - (d + 1)) (isSecure_map_cylColRev hS)
    have hcard₁ : S₁.card = k + 1 := (Finset.card_map _).trans ((Finset.card_map _).trans hcard)
    refine not_pattern_zero_one_one (by omega) hmod 0 hS₁ hcard₁ hprev ?_ ?_ ?_
    · rw [colType_cylColRevRot (by omega) (d + 1) (by omega)]
      refine (congrArg (colType S) (Fin.ext ?_)).trans hd0
      dsimp only
      rw [Nat.zero_mod, Nat.sub_zero, show d + 1 + k = d + 1 + 1 * k by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    · rw [colType_cylColRevRot (by omega) (d + 1) (by omega)]
      refine (congrArg (colType S) (Fin.ext ?_)).trans hc_d
      dsimp only
      rw [zero_add, Nat.mod_eq_of_lt (by omega : 1 < k),
        show d + 1 + (k - 1) = d + 1 * k by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
        show d - 1 + 1 = d by omega]
    · rw [colType_cylColRevRot (by omega) (d + 1) (by omega)]
      refine (congrArg (colType S) (Fin.ext ?_)).trans hc_dm1
      dsimp only
      rw [zero_add, Nat.mod_eq_of_lt (by omega : 2 < k),
        show d + 1 + (k - 2) = (d - 1) + 1 * k by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
        show d - 2 + 1 = d - 1 by omega]
  have hmid_le8 : b.val - a.val - 1 ≤ 8 := by
    by_contra hgt
    refine not_pattern_nine_type_one (by omega) hmod (a.val + 2) hS hcard hprev fun j ↦ ?_
    have hj9 := j.isLt
    have hj_d : a.val + 1 + j.val < d := by have := b.isLt; omega
    have hj_k : a.val + 2 + j.val < k := by omega
    have hc := he_one ⟨a.val + 1 + j.val, hj_d⟩
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    refine (congrArg (colType S) (Fin.ext ?_)).trans hc
    dsimp only; rw [Nat.mod_eq_of_lt hj_k]; omega
  omega

end MidGapBounds

/-! ### 2. Direct Elimination at $k \in \{13, 16, 19, 22, 25\}$ and Summary for $3 \le n \le 26$ -/

section MidExact

private def checkGapSlice (k m a b : ℕ) : Bool :=
  (((validPathCols m).drop a).take b).all fun T ↦
    if T.headD 0 == 0 || T.getLastD 0 == 0 then true else runCheckGap T (k - m - 2) 0

private lemma runCheckGap_of_two_slices {k m : ℕ}
    (h1 : checkGapSlice k m 0 11 = true)
    (h2 : checkGapSlice k m 11 10 = true)
    (hlen : (validPathCols m).length ≤ 21)
    {T : List (Fin 8)} (hT : T ∈ validPathCols m)
    (hhead : T.headD 0 ≠ 0) (hlast : T.getLastD 0 ≠ 0) :
    runCheckGap T (k - m - 2) 0 = true := by
  have hnl : (T.headD 0 == 0 || T.getLastD 0 == 0) = false := by
    rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
    exact ⟨hhead, hlast⟩
  obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hT
  by_cases hi11 : i < 11
  · have hmem : T ∈ ((validPathCols m).drop 0).take 11 :=
      List.mem_iff_getElem.mpr ⟨i, by simp [hi, hi11], by simp [hi_eq]⟩
    have ha := List.all_eq_true.mp h1 T hmem
    rwa [hnl, ite_eq_right Bool.false_ne_true] at ha
  · have hmem : T ∈ ((validPathCols m).drop 11).take 10 :=
      List.mem_iff_getElem.mpr ⟨i - 11, by simp; omega, by
        simp only [List.getElem_take, List.getElem_drop]
        have hidx : 11 + (i - 11) = i := by omega
        simp [hidx, hi_eq]⟩
    have ha := List.all_eq_true.mp h2 T hmem
    rwa [hnl, ite_eq_right Bool.false_ne_true] at ha

private lemma validPathCols_len_le :
    ∀ m ∈ ([1, 2, 3, 4, 5, 6, 7, 9] : List ℕ), (validPathCols m).length ≤ 21 := by
  decide

private lemma checkGapSlice_13_small :
    ([1, 7, 9] : List ℕ).all (fun m ↦ checkGapSlice 13 m 0 11) = true := by decide
private lemma checkGapSlice_13_2a : checkGapSlice 13 2 0 11 = true := by decide
private lemma checkGapSlice_13_2b : checkGapSlice 13 2 11 10 = true := by decide
private lemma checkGapSlice_13_3a : checkGapSlice 13 3 0 11 = true := by decide
private lemma checkGapSlice_13_3b : checkGapSlice 13 3 11 10 = true := by decide
private lemma checkGapSlice_13_4a : checkGapSlice 13 4 0 11 = true := by decide
private lemma checkGapSlice_13_4b : checkGapSlice 13 4 11 10 = true := by decide
private lemma checkGapSlice_13_5a : checkGapSlice 13 5 0 11 = true := by decide
private lemma checkGapSlice_13_5b : checkGapSlice 13 5 11 10 = true := by decide
private lemma checkGapSlice_13_6a : checkGapSlice 13 6 0 11 = true := by decide
private lemma checkGapSlice_13_6b : checkGapSlice 13 6 11 10 = true := by decide

private lemma checkGapSlice_16_small :
    ([7, 9] : List ℕ).all (fun m ↦ checkGapSlice 16 m 0 11) = true := by decide
private lemma checkGapSlice_16_2a : checkGapSlice 16 2 0 11 = true := by decide
private lemma checkGapSlice_16_2b : checkGapSlice 16 2 11 10 = true := by decide
private lemma checkGapSlice_16_3a : checkGapSlice 16 3 0 11 = true := by decide
private lemma checkGapSlice_16_3b : checkGapSlice 16 3 11 10 = true := by decide
private lemma checkGapSlice_16_4a : checkGapSlice 16 4 0 11 = true := by decide
private lemma checkGapSlice_16_4b : checkGapSlice 16 4 11 10 = true := by decide
private lemma checkGapSlice_16_5a : checkGapSlice 16 5 0 11 = true := by decide
private lemma checkGapSlice_16_5b : checkGapSlice 16 5 11 10 = true := by decide
private lemma checkGapSlice_16_6a : checkGapSlice 16 6 0 11 = true := by decide
private lemma checkGapSlice_16_6b : checkGapSlice 16 6 11 10 = true := by decide

private lemma checkGapSlice_19_small :
    ([7, 9] : List ℕ).all (fun m ↦ checkGapSlice 19 m 0 11) = true := by decide
private lemma checkGapSlice_19_5a : checkGapSlice 19 5 0 11 = true := by decide
private lemma checkGapSlice_19_5b : checkGapSlice 19 5 11 10 = true := by decide
private lemma checkGapSlice_19_6a : checkGapSlice 19 6 0 11 = true := by decide
private lemma checkGapSlice_19_6b : checkGapSlice 19 6 11 10 = true := by decide

private lemma checkGapSlice_empty_11 :
    ([1, 7, 9] : List ℕ).all (fun m ↦ checkGapSlice 13 m 11 10) = true := by decide
private lemma checkGapSlice_empty_16 :
    ([7, 9] : List ℕ).all (fun m ↦ checkGapSlice 16 m 11 10) = true := by decide
private lemma checkGapSlice_empty_19 :
    ([7, 9] : List ℕ).all (fun m ↦ checkGapSlice 19 m 11 10) = true := by decide

private lemma contradiction_of_mid_cycle {k : ℕ} (hk : 13 ≤ k) (hmod : k % 3 = 1)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1)
    (hprev : secureDominationNumber (pathGraph 3 □ cycleGraph (k - 3)) = k - 1)
    (hgap : ∀ (S' : Finset (Fin 3 × Fin k)) (d m : ℕ) (_hd1 : 1 ≤ d) (_hd12 : d ≤ 12)
        (_hm1 : 1 ≤ m) (_hk_eq : k = d + m + 2) (_hm_valid : m ≤ 7 ∨ m = 9),
        IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S' : Set (Fin 3 × Fin k)) →
        S'.card = k + 1 →
        colType S' ⟨0, by omega⟩ = 0 →
        colType S' ⟨d + 1, by omega⟩ = 0 →
        (∀ j : Fin d, 1 ≤ colType S' ⟨j.val + 1, by omega⟩) →
        (∑ j : Fin d, (colType S' ⟨j.val + 1, by omega⟩ - 1)) = 2 →
        ∀ (T : Finset (Fin 3 × Fin m)),
          IsSecureDominatingSet (pathGraph 3 □ pathGraph m) (T : Set (Fin 3 × Fin m)) →
          T.card = m + 1 →
          (∀ j : Fin m, colMask T j = colMask S' ⟨d + 2 + j.val, by omega⟩) →
          False) :
    False := by
  have hm0_ge2 := two_le_typeCount_zero_of_thirteen_le hk hmod hS hcard hprev
  have hm3 := typeCount_three_eq_zero_of_card_eq_succ (by omega) hmod hS hcard hprev
  have hno00 := not_pattern_zero_zero_of_typeCount_three_eq_zero (by omega) hS hm3
  obtain ⟨s, d, hd1, hdk, h0', hd0', hnz', hex'⟩ :=
    exists_excess_two_gap (by omega) hS hcard hm0_ge2 hno00
  let S' := S.map (cylColRot k s).toEquiv.toEmbedding
  have hS' := isSecure_map_cylColRot (s := s) hS
  have hcard' : S'.card = k + 1 := (Finset.card_map _).trans hcard
  have hd12 := gap_len_le_twelve (by omega) hmod hd1 hdk hS' hcard' hprev h0' hd0' hnz' hex'
  let l := d + 2
  let m := k - l
  have hm1 : 1 ≤ m := by omega
  have hlk : l < k := by omega
  obtain ⟨T, hTsec, hTcard, hTmask⟩ :=
    cycle_trim_to_path (by omega) (l := l) (by omega) hlk hS' h0' hd0'
  have hsum_l : (∑ j : Fin l, colType S' ⟨j.val, by omega⟩) = d + 2 := by
    change (∑ j : Fin (d + 2), colType S' ⟨j.val, by omega⟩) = d + 2
    rw [Fin.sum_univ_succ]
    have h0_eq : colType S' ⟨(0 : Fin (d + 2)).val, by omega⟩ = 0 := h0'
    rw [h0_eq, zero_add, Fin.sum_univ_castSucc]
    have hlast_eq : colType S' ⟨(Fin.last d).succ.val, by omega⟩ = 0 := by
      simpa [S', Fin.val_last] using hd0'
    rw [hlast_eq, add_zero]
    have hpos_sum : (∑ j : Fin d, colType S' ⟨j.val + 1, by omega⟩) = d + 2 := by
      have h1 : ∀ j : Fin d, (colType S' ⟨j.val + 1, by omega⟩ - 1) + 1 =
          colType S' ⟨j.val + 1, by omega⟩ := fun j ↦ by
        have := hnz' j; dsimp only [S']; omega
      calc (∑ j : Fin d, colType S' ⟨j.val + 1, by omega⟩)
          = ∑ j : Fin d, ((colType S' ⟨j.val + 1, by omega⟩ - 1) + 1) :=
            Finset.sum_congr rfl fun j _ ↦ (h1 j).symm
        _ = (∑ j : Fin d, (colType S' ⟨j.val + 1, by omega⟩ - 1)) + ∑ _j : Fin d, 1 :=
            Finset.sum_add_distrib
        _ = d + 2 := by rw [hex']; simp [add_comm]
    simpa using hpos_sum
  dsimp only [S', l] at hTcard hsum_l hcard'
  have hTcard' : T.card = m + 1 := by omega
  have hm_valid : m ≤ 7 ∨ m = 9 := by
    by_cases hm_eq1 : m = 1
    · exact Or.inl (by omega)
    · have hpath := secureDominationNumber_pathGraph_three_boxProd_pathGraph (n := m) (by omega)
      have hTle := secureDominationNumber_le_of_isSecureDominatingSet hTsec
      split_ifs at hpath with hsmall
      · exact hsmall
      · rw [hpath, hTcard'] at hTle; omega
  exact hgap S' d m hd1 hd12 hm1 (by omega) hm_valid hS' hcard' h0' hd0' hnz' hex' T
    hTsec hTcard' hTmask

private lemma ends_ne_zero_of_gap {k d m : ℕ} (hk : 10 ≤ k) (hm1 : 1 ≤ m) (hk_eq : k = d + m + 2)
    {S' : Finset (Fin 3 × Fin k)}
    (hS' : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S' : Set (Fin 3 × Fin k)))
    (hm3' : typeCount S' 3 = 0)
    (h0' : colType S' ⟨0, by omega⟩ = 0)
    (hd0' : colType S' ⟨d + 1, by omega⟩ = 0)
    {T : Finset (Fin 3 × Fin m)}
    (hTmask : ∀ j : Fin m, colMask T j = colMask S' ⟨d + 2 + j.val, by omega⟩) :
    (List.ofFn (colMask T)).headD 0 ≠ 0 ∧ (List.ofFn (colMask T)).getLastD 0 ≠ 0 := by
  have hno00 := not_pattern_zero_zero_of_typeCount_three_eq_zero (by omega) hS' hm3'
  refine ⟨?_, ?_⟩
  · rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_ofFn,
      dite_eq_left_of_eq_true (eq_true (by omega : 0 < m)), Option.getD_some,
      hTmask ⟨0, by omega⟩]
    intro hzero
    have hc0 := colMask_eq_zero_iff.mp hzero
    refine hno00 ⟨d + 1, by omega⟩ ⟨hd0', ?_⟩
    convert hc0 using 2; ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
  · rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.length_ofFn,
      List.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true (by omega : m - 1 < m)),
      Option.getD_some, hTmask ⟨m - 1, by omega⟩]
    intro hzero
    have hc0 := colMask_eq_zero_iff.mp hzero
    refine hno00 ⟨d + 2 + (m - 1), by omega⟩ ⟨hc0, ?_⟩
    convert h0' using 2; ext; dsimp
    rw [show d + 2 + (m - 1) + 1 = k by omega, Nat.mod_self]

/-- Exact secure domination number at $n = 13$: $\gamma_s(P_3 \mathbin{\square} C_{13}) = 15$. -/
theorem gamma_p3_cycle_thirteen :
    secureDominationNumber (pathGraph 3 □ cycleGraph 13) = 15 := by
  refine le_antisymm ?_ ?_
  · have hle := secureDominationNumber_pathGraph_three_boxProd_cycleGraph_le (n := 13) (by omega)
    rw [ceil_div_three] at hle; omega
  · by_contra hlt
    obtain ⟨S, hS, hcard⟩ :=
      exists_isSecureDominatingSet_card_eq_of_le (G := pathGraph 3 □ cycleGraph 13) (m := 14)
        (by omega) (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    refine contradiction_of_mid_cycle (by omega) rfl hS hcard gamma_p3_cycle_ten
      fun S' d m hd1 hd12 hm1 hk_eq hm_valid hS' hcard' h0' hd0' hnz' hex' T hTsec
        hTcard' hTmask ↦ ?_
    have hm_mem_list : m ∈ ([1, 2, 3, 4, 5, 6, 7, 9] : List ℕ) := by
      rcases hm_valid with hm7 | hm9
      · rcases (show m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 by omega) with
          h | h | h | h | h | h | h <;> simp [h]
      · simp [hm9]
    have hT_mem := mem_validPathCols_of_card_eq_succ hm1 (by omega) hTsec hTcard'
    have hm3' := typeCount_three_eq_zero_of_card_eq_succ (by omega) rfl hS' hcard'
      gamma_p3_cycle_ten
    obtain ⟨hhead, hlast⟩ := ends_ne_zero_of_gap (by omega) hm1 hk_eq hS' hm3' h0' hd0' hTmask
    have hlen := validPathCols_len_le m hm_mem_list
    have hrun : runCheckGap (List.ofFn (colMask T)) (13 - m - 2) 0 = true := by
      rcases (show m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 9 by
          rcases hm_valid with _ | _ <;> omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact runCheckGap_of_two_slices (List.all_eq_true.mp checkGapSlice_13_small 1 (by simp))
          (List.all_eq_true.mp checkGapSlice_empty_11 1 (by simp)) hlen hT_mem hhead hlast
      · exact runCheckGap_of_two_slices checkGapSlice_13_2a checkGapSlice_13_2b
          hlen hT_mem hhead hlast
      · exact runCheckGap_of_two_slices checkGapSlice_13_3a checkGapSlice_13_3b
          hlen hT_mem hhead hlast
      · exact runCheckGap_of_two_slices checkGapSlice_13_4a checkGapSlice_13_4b
          hlen hT_mem hhead hlast
      · exact runCheckGap_of_two_slices checkGapSlice_13_5a checkGapSlice_13_5b
          hlen hT_mem hhead hlast
      · exact runCheckGap_of_two_slices checkGapSlice_13_6a checkGapSlice_13_6b
          hlen hT_mem hhead hlast
      · exact runCheckGap_of_two_slices (List.all_eq_true.mp checkGapSlice_13_small 7 (by simp))
          (List.all_eq_true.mp checkGapSlice_empty_11 7 (by simp)) hlen hT_mem hhead hlast
      · exact runCheckGap_of_two_slices (List.all_eq_true.mp checkGapSlice_13_small 9 (by simp))
          (List.all_eq_true.mp checkGapSlice_empty_11 9 (by simp)) hlen hT_mem hhead hlast
    have hofFn_eq : List.ofFn (colMask T) =
        List.ofFn fun i : Fin m ↦ colMask S' ⟨d + 2 + i.val, by omega⟩ := by
      congr 1; funext i; exact hTmask i
    rw [hofFn_eq, show 13 - m - 2 = d by omega] at hrun
    exact checkGapDFS_spec (k := 13) (d := d) (m := m) (m3ok := 0) (Or.inr (by omega))
      hd1 hm1 hk_eq (Or.inl rfl) hS' hcard' h0' hd0' hnz' hex'
      (fun _ ↦ rfl) (fun _ ↦ gamma_p3_cycle_ten) hrun

/-- Exact secure domination number at $n = 16$: $\gamma_s(P_3 \mathbin{\square} C_{16}) = 18$. -/
theorem gamma_p3_cycle_sixteen :
    secureDominationNumber (pathGraph 3 □ cycleGraph 16) = 18 := by
  refine le_antisymm ?_ ?_
  · have hle := secureDominationNumber_pathGraph_three_boxProd_cycleGraph_le (n := 16) (by omega)
    rw [ceil_div_three] at hle; omega
  · by_contra hlt
    obtain ⟨S, hS, hcard⟩ :=
      exists_isSecureDominatingSet_card_eq_of_le (G := pathGraph 3 □ cycleGraph 16) (m := 17)
        (by omega) (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    refine contradiction_of_mid_cycle (by omega) rfl hS hcard gamma_p3_cycle_thirteen
      fun S' d m hd1 hd12 hm1 hk_eq hm_valid hS' hcard' h0' hd0' hnz' hex' T hTsec
        hTcard' hTmask ↦ ?_
    have hm_ge2 : 2 ≤ m := by omega
    have hm_mem_list : m ∈ ([2, 3, 4, 5, 6, 7, 9] : List ℕ) := by
      rcases hm_valid with hm7 | hm9
      · rcases (show m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 by omega) with
          h | h | h | h | h | h <;> simp [h]
      · simp [hm9]
    have hT_mem := mem_validPathCols_of_card_eq_succ hm1 (by omega) hTsec hTcard'
    have hm3' := typeCount_three_eq_zero_of_card_eq_succ (by omega) rfl hS' hcard'
      gamma_p3_cycle_thirteen
    obtain ⟨hhead, hlast⟩ := ends_ne_zero_of_gap (by omega) hm1 hk_eq hS' hm3' h0' hd0' hTmask
    have hlen := validPathCols_len_le m (by simp at hm_mem_list ⊢; tauto)
    have hrun : runCheckGap (List.ofFn (colMask T)) (16 - m - 2) 0 = true := by
      rcases (show m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 9 by
          rcases hm_valid with _ | _ <;> omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact runCheckGap_of_two_slices checkGapSlice_16_2a checkGapSlice_16_2b
          hlen hT_mem hhead hlast
      · exact runCheckGap_of_two_slices checkGapSlice_16_3a checkGapSlice_16_3b
          hlen hT_mem hhead hlast
      · exact runCheckGap_of_two_slices checkGapSlice_16_4a checkGapSlice_16_4b
          hlen hT_mem hhead hlast
      · exact runCheckGap_of_two_slices checkGapSlice_16_5a checkGapSlice_16_5b
          hlen hT_mem hhead hlast
      · exact runCheckGap_of_two_slices checkGapSlice_16_6a checkGapSlice_16_6b
          hlen hT_mem hhead hlast
      · exact runCheckGap_of_two_slices (List.all_eq_true.mp checkGapSlice_16_small 7 (by simp))
          (List.all_eq_true.mp checkGapSlice_empty_16 7 (by simp)) hlen hT_mem hhead hlast
      · exact runCheckGap_of_two_slices (List.all_eq_true.mp checkGapSlice_16_small 9 (by simp))
          (List.all_eq_true.mp checkGapSlice_empty_16 9 (by simp)) hlen hT_mem hhead hlast
    have hofFn_eq : List.ofFn (colMask T) =
        List.ofFn fun i : Fin m ↦ colMask S' ⟨d + 2 + i.val, by omega⟩ := by
      congr 1; funext i; exact hTmask i
    rw [hofFn_eq, show 16 - m - 2 = d by omega] at hrun
    exact checkGapDFS_spec (k := 16) (d := d) (m := m) (m3ok := 0) (Or.inr (by omega))
      hd1 hm1 hk_eq (Or.inl rfl) hS' hcard' h0' hd0' hnz' hex'
      (fun _ ↦ rfl) (fun _ ↦ gamma_p3_cycle_thirteen) hrun

/-- Exact secure domination number at $n = 19$: $\gamma_s(P_3 \mathbin{\square} C_{19}) = 21$. -/
theorem gamma_p3_cycle_nineteen :
    secureDominationNumber (pathGraph 3 □ cycleGraph 19) = 21 := by
  refine le_antisymm ?_ ?_
  · have hle := secureDominationNumber_pathGraph_three_boxProd_cycleGraph_le (n := 19) (by omega)
    rw [ceil_div_three] at hle; omega
  · by_contra hlt
    obtain ⟨S, hS, hcard⟩ :=
      exists_isSecureDominatingSet_card_eq_of_le (G := pathGraph 3 □ cycleGraph 19) (m := 20)
        (by omega) (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    refine contradiction_of_mid_cycle (by omega) rfl hS hcard gamma_p3_cycle_sixteen
      fun S' d m hd1 hd12 hm1 hk_eq hm_valid hS' hcard' h0' hd0' hnz' hex' T hTsec
        hTcard' hTmask ↦ ?_
    have hm_ge5 : 5 ≤ m := by omega
    have hm_mem_list : m ∈ ([5, 6, 7, 9] : List ℕ) := by
      rcases hm_valid with hm7 | hm9
      · rcases (show m = 5 ∨ m = 6 ∨ m = 7 by omega) with h | h | h <;> simp [h]
      · simp [hm9]
    have hT_mem := mem_validPathCols_of_card_eq_succ hm1 (by omega) hTsec hTcard'
    have hm3' := typeCount_three_eq_zero_of_card_eq_succ (by omega) rfl hS' hcard'
      gamma_p3_cycle_sixteen
    obtain ⟨hhead, hlast⟩ := ends_ne_zero_of_gap (by omega) hm1 hk_eq hS' hm3' h0' hd0' hTmask
    have hlen := validPathCols_len_le m (by simp at hm_mem_list ⊢; tauto)
    have hrun : runCheckGap (List.ofFn (colMask T)) (19 - m - 2) 0 = true := by
      rcases (show m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 9 by rcases hm_valid with _ | _ <;> omega) with
        rfl | rfl | rfl | rfl
      · exact runCheckGap_of_two_slices checkGapSlice_19_5a checkGapSlice_19_5b
          hlen hT_mem hhead hlast
      · exact runCheckGap_of_two_slices checkGapSlice_19_6a checkGapSlice_19_6b
          hlen hT_mem hhead hlast
      · exact runCheckGap_of_two_slices (List.all_eq_true.mp checkGapSlice_19_small 7 (by simp))
          (List.all_eq_true.mp checkGapSlice_empty_19 7 (by simp)) hlen hT_mem hhead hlast
      · exact runCheckGap_of_two_slices (List.all_eq_true.mp checkGapSlice_19_small 9 (by simp))
          (List.all_eq_true.mp checkGapSlice_empty_19 9 (by simp)) hlen hT_mem hhead hlast
    have hofFn_eq : List.ofFn (colMask T) =
        List.ofFn fun i : Fin m ↦ colMask S' ⟨d + 2 + i.val, by omega⟩ := by
      congr 1; funext i; exact hTmask i
    rw [hofFn_eq, show 19 - m - 2 = d by omega] at hrun
    exact checkGapDFS_spec (k := 19) (d := d) (m := m) (m3ok := 0) (Or.inr (by omega))
      hd1 hm1 hk_eq (Or.inl rfl) hS' hcard' h0' hd0' hnz' hex'
      (fun _ ↦ rfl) (fun _ ↦ gamma_p3_cycle_sixteen) hrun

/-- Exact secure domination number at $n = 22$: $\gamma_s(P_3 \mathbin{\square} C_{22}) = 24$
(purely structural via `gap_len_le_twelve`, `colFinset_ends_of_card_eq_succ_seven_or_nine`, and
`not_pattern_nine_type_one`, without search). -/
theorem gamma_p3_cycle_twenty_two :
    secureDominationNumber (pathGraph 3 □ cycleGraph 22) = 24 := by
  refine le_antisymm ?_ ?_
  · have hle := secureDominationNumber_pathGraph_three_boxProd_cycleGraph_le (n := 22) (by omega)
    rw [ceil_div_three] at hle; omega
  · by_contra hlt
    obtain ⟨S, hS, hcard⟩ :=
      exists_isSecureDominatingSet_card_eq_of_le (G := pathGraph 3 □ cycleGraph 22) (m := 23)
        (by omega) (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    refine contradiction_of_mid_cycle (by omega) rfl hS hcard gamma_p3_cycle_nineteen
      fun S' d m _hd1 hd12 _hm1 hk_eq hm_valid hS' hcard' h0' hd0' hnz' hex' T hTsec
        hTcard' hTmask ↦ ?_
    have hm9 : m = 9 := by rcases hm_valid with _ | _ <;> omega
    have hd11 : d = 11 := by omega
    subst hm9; subst hd11
    obtain ⟨hT0, hT8⟩ := colFinset_ends_of_card_eq_succ_seven_or_nine (Or.inr rfl) hTsec hTcard'
    have hT0_1 : colType T ⟨0, by omega⟩ = 1 := by
      rw [colType_def, hT0, Finset.card_singleton]
    have hT8_1 : colType T ⟨8, by omega⟩ = 1 := by
      rw [colType_def, hT8, Finset.card_singleton]
    have h13_1 : colType S' ⟨13, by omega⟩ = 1 := by
      have hm : colMask T ⟨0, by omega⟩ = colMask S' ⟨13, by omega⟩ := hTmask ⟨0, by omega⟩
      rw [colType_eq_maskCard_colMask, ← hm, ← colType_eq_maskCard_colMask]; exact hT0_1
    have h21_1 : colType S' ⟨21, by omega⟩ = 1 := by
      have hm : colMask T ⟨8, by omega⟩ = colMask S' ⟨21, by omega⟩ := hTmask ⟨8, by omega⟩
      rw [colType_eq_maskCard_colMask, ← hm, ← colType_eq_maskCard_colMask]; exact hT8_1
    have hm3' := typeCount_three_eq_zero_of_card_eq_succ (by omega) rfl hS' hcard'
      gamma_p3_cycle_nineteen
    have hc_le2 : ∀ i : Fin 22, colType S' i ≤ 2 := fun i ↦ by
      have h3 : colType S' i ≤ 3 := by simpa using colType_le_card S' i
      have hne3 : colType S' i ≠ 3 := fun h ↦ by have := le_typeCount_of_mem h; omega
      omega
    have hca0 := card_around_zero_ge_three (k := 22) (by omega) 20 hS' h0'
    have hca12 := card_around_zero_ge_three (k := 22) (by omega) 10 hS' hd0'
    have h1_le2 := hc_le2 ⟨1, by omega⟩
    have h11_le2 := hc_le2 ⟨11, by omega⟩
    have h1_2 : colType S' ⟨1, by omega⟩ = 2 := by
      change 3 ≤ colType S' ⟨21, by omega⟩ + colType S' ⟨1, by omega⟩ at hca0; omega
    have h11_2 : colType S' ⟨11, by omega⟩ = 2 := by
      change 3 ≤ colType S' ⟨11, by omega⟩ + colType S' ⟨13, by omega⟩ at hca12; omega
    let g : Fin 11 → ℕ := fun j ↦ colType S' ⟨j.val + 1, by omega⟩ - 1
    have hg0 : g ⟨0, by omega⟩ = 1 := by change colType S' ⟨1, by omega⟩ - 1 = 1; rw [h1_2]
    have hg10 : g ⟨10, by omega⟩ = 1 := by change colType S' ⟨11, by omega⟩ - 1 = 1; rw [h11_2]
    have hsum_mid : ∑ j ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨10, by omega⟩, g j = 0 := by
      have hs1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ ⟨0, by omega⟩)
      have hmem10 : (⟨10, by omega⟩ : Fin 11) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
        Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩
      have hs2 := Finset.add_sum_erase (Finset.univ.erase ⟨0, by omega⟩) g hmem10
      change ∑ j : Fin 11, g j = 2 at hex'
      omega
    refine not_pattern_nine_type_one (by omega) rfl 2 hS' hcard' gamma_p3_cycle_nineteen fun j ↦ ?_
    have hj9 := j.isLt
    have hj_mem : (⟨j.val + 1, by omega⟩ : Fin 11) ∈
        (Finset.univ.erase ⟨0, by omega⟩).erase ⟨10, by omega⟩ :=
      Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega),
        Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by dsimp; omega), Finset.mem_univ _⟩⟩
    have hgj : colType S' ⟨j.val + 2, by omega⟩ - 1 = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum_mid) _ hj_mem
    have hj_ge1 : 1 ≤ colType S' ⟨j.val + 2, by omega⟩ := hnz' ⟨j.val + 1, by omega⟩
    refine (congrArg (colType S') (Fin.ext ?_)).trans (show colType S' ⟨j.val + 2, by omega⟩ = 1
      by omega)
    dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Exact secure domination number at $n = 25$: $\gamma_s(P_3 \mathbin{\square} C_{25}) = 27$
(purely structural via `gap_len_le_twelve`, without search). -/
theorem gamma_p3_cycle_twenty_five :
    secureDominationNumber (pathGraph 3 □ cycleGraph 25) = 27 := by
  refine le_antisymm ?_ ?_
  · have hle := secureDominationNumber_pathGraph_three_boxProd_cycleGraph_le (n := 25) (by omega)
    rw [ceil_div_three] at hle; omega
  · by_contra hlt
    obtain ⟨S, hS, hcard⟩ :=
      exists_isSecureDominatingSet_card_eq_of_le (G := pathGraph 3 □ cycleGraph 25) (m := 26)
        (by omega) (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    refine contradiction_of_mid_cycle (by omega) rfl hS hcard gamma_p3_cycle_twenty_two
      fun _ d m _hd1 hd12 _hm1 hk_eq hm_valid _ _ _ _ _ _ _ _ _ _ ↦ ?_
    rcases hm_valid with _ | _ <;> omega

/-- Exact formula for $\gamma_s(P_3 \mathbin{\square} C_n)$ across all small and mid-range cycles
`3 ≤ n ≤ 26`: $n + 1$ for $n \in \{4, 7\}$, and $3 \lceil n / 3 \rceil$ otherwise. -/
theorem gamma_p3_cycle_le_twenty_six {n : ℕ} (hn3 : 3 ≤ n) (hn26 : n ≤ 26) :
    secureDominationNumber (pathGraph 3 □ cycleGraph n) =
      if n = 4 ∨ n = 7 then n + 1 else 3 * ((n + 2) / 3) := by
  by_cases h47 : n = 4 ∨ n = 7
  · rw [ite_eq_left h47]
    exact gamma_p3_cycle_four_five_seven_eight
      (h47.elim Or.inl (fun h ↦ Or.inr (Or.inr (Or.inl h))))
  · rw [ite_eq_right h47]
    rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h0 | h1 | h2
    · have := gamma_p3_cycle_mod_zero hn3 h0; omega
    · rcases (show n = 10 ∨ n = 13 ∨ n = 16 ∨ n = 19 ∨ n = 22 ∨ n = 25 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact gamma_p3_cycle_ten
      · exact gamma_p3_cycle_thirteen
      · exact gamma_p3_cycle_sixteen
      · exact gamma_p3_cycle_nineteen
      · exact gamma_p3_cycle_twenty_two
      · exact gamma_p3_cycle_twenty_five
    · by_cases h58 : n = 5 ∨ n = 8
      · rcases h58 with rfl | rfl
        · exact gamma_p3_cycle_four_five_seven_eight (Or.inr (Or.inl rfl))
        · exact gamma_p3_cycle_four_five_seven_eight (Or.inr (Or.inr (Or.inr rfl)))
      · have := gamma_p3_cycle_mod_two (by omega) h2; omega

end MidExact

end Papers.arxiv_2103_01406
