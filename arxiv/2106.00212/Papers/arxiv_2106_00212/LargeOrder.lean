module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenhua Lyu, "A note on extremal digraphs
   containing at most $t$ walks of length $k$ with the same endpoints", arXiv:2106.00212,
   https://arxiv.org/abs/2106.00212, DOI: https://doi.org/10.1007/s00373-021-02449-9. Original
   paper copyright (c) 2022 Zhenhua Lyu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00212.LargeOrderAcyclic

/-!
# Inductive Large-Order Extremal Characterization (`arXiv:2106.00212`)

This module completes the inductive step on `n ≥ k + 5 + Nat.log 2 t` from the base-order
characterization to prove Theorem `\ref{th3}`, its sharpened `max (2t + 1) (2 * aHalf t + 3)`
version, and the `t = 1`, `k ≥ 5` large-order extremal characterization.

## Main declarations

- `isBalancedBlowupTT_of_isWalkFamilyFree_large`: any `\mathscr{F}_{k, t+1}`-free digraph of
  order `n ≥ k + 5 + Nat.log 2 t` (`1 ≤ t`, `5 ≤ k`,
  `max (2t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1`) with at least `SimpleGraph.turanNumber n k` arcs
  is a balanced blow-up of `TT_k`
- `walkExtremalNumber_eq_turanNumber_large`: exact large-order extremal size
  `ex(n, \mathscr{F}_{k, t+1}) = T(n, k)`
- `isWalkExtremal_iff_isBalancedBlowupTT_large`: unified large-order extremal characterization
- `isWalkExtremal_iff_isBalancedBlowupTT_of_max`: sharpened Theorem `\ref{th3}` for
  `k ≥ max (2t + 1) (2 * aHalf t + 3)` and `n ≥ k + 5 + Nat.log 2 t`
- `isWalkExtremal_iff_isBalancedBlowupTT_of_six_mul_add_one`: Theorem `\ref{th3}` for
  `k ≥ 6t + 1` and `n ≥ k + 5 + Nat.log 2 t`
- `exists_fin_fifteen_extremal_large_t_two`: intended-domain non-vacuity witness at `t = 2`,
  `k = 9`, `n = 15`

## Source correspondence

- `main.tex`:
  - Section 1 (``, lines 84–99): `walkExtremalNumber_eq_turanNumber_large`,
    `isWalkExtremal_iff_isBalancedBlowupTT_of_max`,
    `isWalkExtremal_iff_isBalancedBlowupTT_of_six_mul_add_one`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_00212

open Finset Function Digraph

section TuranAndBalancedHelpers

private lemma two_mul_turanNumber_add_one_lt (n : ℕ) {k : ℕ} (hk : 0 < k) :
    2 * SimpleGraph.turanNumber (n + 1) k < (n + 1) * (n - n / k + 1) := by
  let T := SimpleGraph.turanGraph (n + 1) k
  have hsum : ∑ x : Fin (n + 1), T.degree x = 2 * SimpleGraph.turanNumber (n + 1) k := by
    simpa [T, SimpleGraph.turanNumber] using T.sum_degrees_eq_twice_card_edges
  have hpart_ge : ∀ x : Fin (n + 1),
      n / k ≤ #{v : Fin (n + 1) | v.val % k = x.val % k} := by
    intro x
    let f : Fin (n / k) → Fin (n + 1) := fun i ↦
      ⟨k * i.val + x.val % k, by
        have hi : i.val + 1 ≤ n / k := i.isLt
        have hmul : k * (i.val + 1) ≤ k * (n / k) := Nat.mul_le_mul_left k hi
        have hdiv : k * (n / k) ≤ n := Nat.mul_div_le n k
        have hmod : x.val % k < k := Nat.mod_lt _ hk
        nlinarith⟩
    have hf_mem : ∀ i : Fin (n / k), f i ∈ Finset.univ.filter
        (fun v : Fin (n + 1) ↦ v.val % k = x.val % k) := fun i ↦ by
      simp only [mem_filter, mem_univ, true_and, f]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hk)]
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
      have hv : k * i₁.val + x.val % k = k * i₂.val + x.val % k := congrArg Fin.val h
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hk (by omega))
    calc
      n / k = #(Finset.univ : Finset (Fin (n / k))) := by simp
      _ = #((Finset.univ : Finset (Fin (n / k))).image f) :=
        (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ #{v : Fin (n + 1) | v.val % k = x.val % k} :=
        Finset.card_le_card fun v hv ↦ by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hv
          exact hf_mem i
  have hpart_last : n / k + 1 ≤ #{v : Fin (n + 1) | v.val % k = (Fin.last n).val % k} := by
    let g : Fin (n / k + 1) → Fin (n + 1) := fun i ↦
      ⟨k * i.val + n % k, by
        have hi : i.val ≤ n / k := Nat.lt_succ_iff.mp i.isLt
        have hmul : k * i.val ≤ k * (n / k) := Nat.mul_le_mul_left k hi
        have hdiv := Nat.div_add_mod n k
        omega⟩
    have hg_mem : ∀ i : Fin (n / k + 1), g i ∈ Finset.univ.filter
        (fun v : Fin (n + 1) ↦ v.val % k = (Fin.last n).val % k) := fun i ↦ by
      simp only [mem_filter, mem_univ, true_and, Fin.val_last, g]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hk)]
    have hg_inj : Function.Injective g := fun i₁ i₂ h ↦ by
      have hv : k * i₁.val + n % k = k * i₂.val + n % k := congrArg Fin.val h
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hk (by omega))
    calc
      n / k + 1 = #(Finset.univ : Finset (Fin (n / k + 1))) := by simp
      _ = #((Finset.univ : Finset (Fin (n / k + 1))).image g) :=
        (Finset.card_image_of_injective _ hg_inj).symm
      _ ≤ #{v : Fin (n + 1) | v.val % k = (Fin.last n).val % k} :=
        Finset.card_le_card fun v hv ↦ by
          obtain ⟨i, _, rfl⟩ := mem_image.mp hv
          exact hg_mem i
  have hdeg_add : ∀ x : Fin (n + 1),
      T.degree x + #{v : Fin (n + 1) | v.val % k = x.val % k} = n + 1 := by
    intro x
    rw [← T.card_neighborFinset_eq_degree]
    have hnb : T.neighborFinset x =
        Finset.univ.filter (fun v : Fin (n + 1) ↦ ¬ v.val % k = x.val % k) := by
      ext v
      simp [T, SimpleGraph.turanGraph_adj, ne_comm]
    rw [hnb]
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (n + 1))))
      (p := fun v : Fin (n + 1) ↦ v.val % k = x.val % k)
    simp only [Finset.card_univ, Fintype.card_fin] at hadd
    omega
  have hdiv_le : n / k ≤ n := Nat.div_le_self n k
  have hle_all : ∀ x : Fin (n + 1), T.degree x ≤ n - n / k + 1 := fun x ↦ by
    have := hdeg_add x; have := hpart_ge x; omega
  have hlt_last : T.degree (Fin.last n) < n - n / k + 1 := by
    have := hdeg_add (Fin.last n); omega
  rw [← hsum]
  calc
    ∑ x : Fin (n + 1), T.degree x < ∑ _x : Fin (n + 1), (n - n / k + 1) :=
      Finset.sum_lt_sum (fun x _ ↦ hle_all x) ⟨Fin.last n, mem_univ _, hlt_last⟩
    _ = (n + 1) * (n - n / k + 1) := by simp

private lemma exists_vertex_incidentDegree_le {n k : ℕ} (hk : 0 < k)
    {D : Digraph (Fin (n + 1))} (harc : D.arcCount = SimpleGraph.turanNumber (n + 1) k) :
    ∃ u : Fin (n + 1), incidentDegree D u ≤ n - n / k := by
  by_contra hnot
  push Not at hnot
  have hsum_ge : (n + 1) * (n - n / k + 1) ≤ ∑ u : Fin (n + 1), incidentDegree D u := by
    calc
      (n + 1) * (n - n / k + 1) = ∑ _u : Fin (n + 1), (n - n / k + 1) := by simp
      _ ≤ ∑ u : Fin (n + 1), incidentDegree D u := Finset.sum_le_sum fun u _ ↦ hnot u
  have hhand := two_mul_arcCount_eq_sum_incidentDegree_add_loopCount D
  have hlt := two_mul_turanNumber_add_one_lt n hk
  omega

private lemma balanced_fiber_props {W : Type*} [Fintype W] {D : Digraph W} {k : ℕ} (hk : 0 < k)
    (hD : IsBalancedBlowupTT D k) :
    ∃ c : W → Fin k,
      (∀ u v : W, D.Adj u v ↔ c u < c v) ∧
      (∀ i : Fin k, #{w : W | c w = i} = Fintype.card W / k ∨
        #{w : W | c w = i} = Fintype.card W / k + 1) ∧
      #{i : Fin k | #{w : W | c w = i} = Fintype.card W / k + 1} = Fintype.card W % k := by
  classical
  obtain ⟨c, -, hbal, hadj⟩ := hD
  let m := Fintype.card W
  let q := m / k
  let r := m % k
  let s : Fin k → ℕ := fun i ↦ #{w : W | c w = i}
  have hs_eq (i : Fin k) : s i = ({w : W | c w = i}).ncard := by
    dsimp only [s]
    rw [← Set.ncard_coe_finset]
    congr 1; ext; simp
  have hs_bal : ∀ i j : Fin k, s i ≤ s j + 1 := fun i j ↦ by
    rw [hs_eq i, hs_eq j]; exact hbal i j
  have hs_sum : ∑ i : Fin k, s i = m := by
    dsimp only [s, m]
    exact (Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ)
      (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm
  have hdiv : k * q + r = m := Nat.div_add_mod m k
  have hrk : r < k := Nat.mod_lt m hk
  have hs_range : ∀ i : Fin k, s i = q ∨ s i = q + 1 := by
    intro i
    by_contra hnot
    rcases lt_or_gt_of_ne (by tauto : s i ≠ q) with hlt | hgt
    · have hall : ∀ j : Fin k, s j ≤ q := fun j ↦ by have := hs_bal j i; omega
      have hsum_lt : ∑ j : Fin k, s j < k * q := by
        simpa using Finset.sum_lt_sum (fun j _ ↦ hall j) ⟨i, mem_univ i, hlt⟩
      omega
    · have hall : ∀ j : Fin k, q + 1 ≤ s j := fun j ↦ by have := hs_bal i j; omega
      have hsum_gt : k * (q + 1) ≤ ∑ j : Fin k, s j := by
        simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hall j
      nlinarith
  let R : Finset (Fin k) := Finset.univ.filter fun i ↦ s i = q + 1
  have hR_card : #R = r := by
    have hsum_R : ∑ i : Fin k, s i = ∑ _i ∈ R, (q + 1) + ∑ _i ∈ Rᶜ, q := by
      rw [← Finset.sum_add_sum_compl R]
      congr 1
      · exact Finset.sum_congr rfl fun i hi ↦ (mem_filter.mp hi).2
      · exact Finset.sum_congr rfl fun i hi ↦
          (hs_range i).resolve_right fun heq ↦ (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _, heq⟩)
    simp only [Finset.sum_const, smul_eq_mul, Finset.card_compl, Fintype.card_fin] at hsum_R
    have hR_le : #R ≤ k := by simpa using Finset.card_le_univ R
    have hk_mul : #R * (q + 1) + (k - #R) * q = #R + k * q := by
      zify [hR_le]; ring
    omega
  exact ⟨c, hadj, hs_range, hR_card⟩

private lemma part_product_ge {W : Type*} [Fintype W] {k t : ℕ} (ht : 1 ≤ t) (hk5 : 5 ≤ k)
    (hk : max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1)
    (hm : k + 5 + Nat.log 2 t ≤ Fintype.card W) (c : W → Fin k)
    (hs_range : ∀ i : Fin k, #{w : W | c w = i} = Fintype.card W / k ∨
      #{w : W | c w = i} = Fintype.card W / k + 1)
    (hR_card : #{i : Fin k | #{w : W | c w = i} = Fintype.card W / k + 1} = Fintype.card W % k)
    (F : Finset (Fin k)) (hF : #F ≤ 4) :
    t + 1 ≤ ∏ i ∈ Fᶜ, #{w : W | c w = i} := by
  classical
  let m := Fintype.card W
  let q := m / k
  let r := m % k
  have hq1 : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  by_cases hq_eq : q = 1
  · have hdiv : k * 1 + r = m := hq_eq ▸ Nat.div_add_mod m k
    have hr_ge : 5 + Nat.log 2 t ≤ r := by omega
    let R : Finset (Fin k) := Finset.univ.filter fun i ↦ #{w : W | c w = i} = q + 1
    have hRF_sub : R \ F ⊆ Fᶜ := fun i hi ↦ mem_compl.mpr (mem_sdiff.mp hi).2
    have hRF_card : Nat.log 2 t + 1 ≤ #(R \ F) := by
      have h1 : #R - #F ≤ #(R \ F) := Finset.le_card_sdiff F R
      have hR : #R = r := hR_card
      omega
    have hprod_ge : ∏ i ∈ R \ F, #{w : W | c w = i} ≤ ∏ i ∈ Fᶜ, #{w : W | c w = i} :=
      Finset.prod_le_prod_of_subset_of_one_le hRF_sub fun i _ _ ↦ by
        rcases hs_range i with h | h
        · rw [h]; exact hq1
        · rw [h]; change 1 ≤ q + 1; omega
    have hprod_eq : ∏ i ∈ R \ F, #{w : W | c w = i} = 2 ^ #(R \ F) := by
      calc
        ∏ i ∈ R \ F, #{w : W | c w = i} = ∏ _i ∈ R \ F, 2 :=
          Finset.prod_congr rfl fun i hi ↦ by
            have := (mem_filter.mp (mem_sdiff.mp hi).1).2; omega
        _ = 2 ^ #(R \ F) := by simp
    have hpow_lt : t < 2 ^ (Nat.log 2 t + 1) := Nat.lt_pow_succ_log_self (by decide) t
    have hpow_le : 2 ^ (Nat.log 2 t + 1) ≤ 2 ^ #(R \ F) := Nat.pow_le_pow_right (by decide) hRF_card
    omega
  · have hq2 : 2 ≤ q := by omega
    have hFc_card : k - 4 ≤ #Fᶜ := by
      rw [Finset.card_compl, Fintype.card_fin]; omega
    have hprod_ge : 2 ^ #Fᶜ ≤ ∏ i ∈ Fᶜ, #{w : W | c w = i} := by
      calc
        2 ^ #Fᶜ = ∏ _i ∈ Fᶜ, 2 := by simp
        _ ≤ ∏ i ∈ Fᶜ, #{w : W | c w = i} :=
          Finset.prod_le_prod fun i _ ↦ by
            rcases hs_range i with h | h
            · rw [h]; exact hq2
            · rw [h]; change 2 ≤ q + 1; omega
    have h2_le : t + 1 ≤ 2 ^ (k - 4) := by
      rcases hk with hmax | rfl
      · have ha3 := three_le_aHalf ht
        have h1 := le_max_left (2 * t + 1) (2 * aHalf t + 3)
        have h2 := le_max_right (2 * t + 1) (2 * aHalf t + 3)
        by_cases ht3 : t ≤ 3
        · have h5 : 2 ^ 5 ≤ 2 ^ (k - 4) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        · have hlt : t < 2 ^ t := Nat.lt_two_pow_self
          have hpow : 2 ^ t ≤ 2 ^ (k - 4) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
      · have h1 : 2 ^ 1 ≤ 2 ^ (k - 4) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    have hpow_mono : 2 ^ (k - 4) ≤ 2 ^ #Fᶜ := Nat.pow_le_pow_right (by decide) hFc_card
    omega

private lemma not_isWalkFamilyFree_of_pi_inj {V W : Type*} [Fintype W] {D : Digraph V}
    {k t : ℕ} (ht : 1 ≤ t) (hk5 : 5 ≤ k)
    (hk : max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1)
    (hm : k + 5 + Nat.log 2 t ≤ Fintype.card W) (c : W → Fin k)
    (hs_range : ∀ i : Fin k, #{w : W | c w = i} = Fintype.card W / k ∨
      #{w : W | c w = i} = Fintype.card W / k + 1)
    (hR_card : #{i : Fin k | #{w : W | c w = i} = Fintype.card W / k + 1} = Fintype.card W % k)
    (F : Finset (Fin k)) (hF : #F ≤ 4) (u₀ v₀ : V)
    (mkW : ((r : ↥Fᶜ) → {w : W // c w = r.1}) → Fin (k + 1) → V)
    (hinj : Function.Injective mkW)
    (hspec : ∀ f, mkW f 0 = u₀ ∧ mkW f (Fin.last k) = v₀ ∧
      ∀ idx : Fin k, D.Adj (mkW f idx.castSucc) (mkW f idx.succ)) :
    ¬ IsWalkFamilyFree D k (t + 1) := by
  classical
  have hcard : t + 1 ≤ Fintype.card ((r : ↥Fᶜ) → {w : W // c w = r.1}) := by
    rw [Fintype.card_pi, Finset.prod_coe_sort Fᶜ (fun r ↦ Fintype.card {w : W // c w = r})]
    simp_rw [Fintype.card_subtype]
    exact part_product_ge ht hk5 hk hm c hs_range hR_card F hF
  let e := (Fintype.equivFin ((r : ↥Fᶜ) → {w : W // c w = r.1})).symm
  let w : Fin (t + 1) → Fin (k + 1) → V := fun j ↦ mkW (e ⟨j.val, j.isLt.trans_le hcard⟩)
  rw [isWalkFamilyFree_iff_not_exists_fin_seq]
  push Not
  refine ⟨u₀, v₀, w, fun j₁ j₂ h ↦ ?_, fun j ↦ hspec _⟩
  have hfeq := e.injective (hinj h)
  exact Fin.ext (by simpa using congrArg Fin.val hfeq)

private lemma exists_subdigraph_arcCount_eq {V : Type*} [Fintype V] :
    ∀ d : ℕ, ∀ {D : Digraph V} {m : ℕ}, D.arcCount = m + d → 1 ≤ d →
      ∃ (D' : Digraph V) (x₀ y₀ : V),
        D' ≤ D ∧ D'.arcCount = m ∧ D.Adj x₀ y₀ ∧ ¬ D'.Adj x₀ y₀
  | 0, _, _, _, hd => by omega
  | d + 1, D, m, harc, _ => by
    classical
    have hpos : 0 < #(Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2) := by
      rw [← D.arcCount_eq_card_filter]; omega
    obtain ⟨⟨x, y⟩, hxy_mem⟩ := Finset.card_pos.mp hpos
    have hxy : D.Adj x y := (mem_filter.mp hxy_mem).2
    let D₁ : Digraph V := ⟨fun a b ↦ D.Adj a b ∧ ¬ (a = x ∧ b = y)⟩
    have hD₁_le : D₁ ≤ D := fun _ _ h ↦ h.1
    have hD₁_not : ¬ D₁.Adj x y := fun h ↦ h.2 ⟨rfl, rfl⟩
    have hD₁_arc : D₁.arcCount = m + d := by
      have heq : (Finset.univ.filter fun p : V × V ↦ D₁.Adj p.1 p.2) =
          (Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2).erase (x, y) := by
        ext ⟨a, b⟩
        simp only [D₁, mem_filter, mem_univ, true_and, mem_erase, ne_eq, Prod.mk.injEq]
        tauto
      rw [D₁.arcCount_eq_card_filter, heq, Finset.card_erase_of_mem hxy_mem,
        ← D.arcCount_eq_card_filter]
      omega
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · exact ⟨D₁, x, y, hD₁_le, hD₁_arc, hxy, hD₁_not⟩
    · obtain ⟨D', x₀, y₀, hle', harc', hadj', hnot'⟩ :=
        exists_subdigraph_arcCount_eq d hD₁_arc hd_pos
      exact ⟨D', x₀, y₀, hle'.trans hD₁_le, harc', hD₁_le hadj', hnot'⟩

end TuranAndBalancedHelpers

section InductiveStep

private lemma two_mul_clog_le_of_hyp {k t : ℕ} (ht : 1 ≤ t) (hk5 : 5 ≤ k)
    (hk : max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1) :
    2 * Nat.clog 2 (t + 1) ≤ k := by
  rcases hk with hmax | rfl
  · have h3 := (three_mul_clog_le_max ht).trans hmax
    omega
  · have : Nat.clog 2 (1 + 1) = 1 := by decide
    omega

private lemma isTournament_transversal {V : Type*} {D : Digraph V} {k : ℕ}
    (T : Finset V) (c : ∀ x : V, x ∈ T → Fin k)
    (hc_inj : ∀ x hx y hy, c x hx = c y hy → x = y)
    (hadj : ∀ x hx y hy, D.Adj x y ↔ c x hx < c y hy) :
    (D.induce (T : Set V)).IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne]
  refine ⟨fun x hx ↦ lt_irrefl _ ((hadj x.1 x.2 x.1 x.2).mp (induce_adj.mp hx)),
    fun x y hne ↦ ?_⟩
  have hxy_ne : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
  have hcne : c x.1 x.2 ≠ c y.1 y.2 := fun h ↦ hxy_ne (hc_inj x.1 x.2 y.1 y.2 h)
  rw [induce_adj, induce_adj, hadj x.1 x.2 y.1 y.2, hadj y.1 y.2 x.1 x.2]
  exact ⟨lt_asymm, fun h ↦ lt_of_le_of_ne (not_lt.mp h) hcne⟩

private lemma not_adj_self_of_exact_step {n k t : ℕ} (ht : 1 ≤ t) (hk5 : 5 ≤ k)
    (hk : max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1)
    (hn : k + 5 + Nat.log 2 t ≤ n) {D : Digraph (Fin (n + 1))}
    (hfree : IsWalkFamilyFree D k (t + 1)) (u : Fin (n + 1))
    (hdeg : incidentDegree D u = n - n / k)
    (c : {x : Fin (n + 1) // x ≠ u} → Fin k)
    (hadj_c : ∀ x y : {x : Fin (n + 1) // x ≠ u}, D.Adj x.1 y.1 ↔ c x < c y)
    (hs_range : ∀ i : Fin k, #{w : {x : Fin (n + 1) // x ≠ u} | c w = i} = n / k ∨
      #{w : {x : Fin (n + 1) // x ≠ u} | c w = i} = n / k + 1) :
    ¬ D.Adj u u := by
  classical
  intro hloop
  have hno2 : ∀ w : {x : Fin (n + 1) // x ≠ u}, ¬ (D.Adj u w.1 ∧ D.Adj w.1 u) := by
    rintro w ⟨huw, hwu⟩
    let C₁ : D.IndexedCycle 1 := ⟨fun _ ↦ u, fun a b _ ↦ Subsingleton.elim a b, fun _ ↦ hloop⟩
    let C₂ : D.IndexedCycle 2 :=
      ⟨fun r ↦ if r = 0 then u else w.1,
        fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [w.2, w.2.symm],
        fun r ↦ by fin_cases r <;> [exact huw; exact hwu]⟩
    have hne : IndexedCycle.toDigraph C₁ ≠ IndexedCycle.toDigraph C₂ := by
      intro heq
      have ha : (IndexedCycle.toDigraph C₂).Adj u w.1 := ⟨0, rfl, rfl⟩
      rw [← heq] at ha
      obtain ⟨i, -, h2⟩ := ha
      exact w.2 h2.symm
    have h2c := two_mul_clog_le_of_hyp ht hk5 hk
    exact not_isWalkFamilyFree_of_joint_indexedCycle le_rfl (by decide) C₁ C₂ hne ⟨0, 0, rfl⟩
      (by simpa [show Nat.lcm 1 2 = 2 by decide] using h2c) hfree
  let W := {x : Fin (n + 1) // x ≠ u}
  have hcardW : Fintype.card W = n := by
    rw [Fintype.card_of_subtype (Finset.univ.erase u) (fun x ↦ by simp),
      Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, Fintype.card_fin]
    omega
  let N_out : Finset W := Finset.univ.filter fun w ↦ D.Adj u w.1
  let N_in : Finset W := Finset.univ.filter fun w ↦ D.Adj w.1 u
  have hout_eq : D.outDegree u = #N_out + 1 := by
    rw [outDegree_eq_card_filter]
    have hu_mem : u ∈ Finset.univ.filter (fun v ↦ D.Adj u v) := mem_filter.mpr ⟨mem_univ _, hloop⟩
    rw [← Finset.insert_erase hu_mem, Finset.card_insert_of_notMem (Finset.notMem_erase _ _)]
    congr 1
    refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_erase.mp hv).1⟩)
      (fun v hv ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (Finset.mem_erase.mp hv).2).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun w hw ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, mem_filter.mpr ⟨mem_univ _,
        (mem_filter.mp hw).2⟩⟩, rfl⟩)
  have hin_eq : D.inDegree u = #N_in + 1 := by
    rw [inDegree_eq_card_filter]
    have hu_mem : u ∈ Finset.univ.filter (fun v ↦ D.Adj v u) := mem_filter.mpr ⟨mem_univ _, hloop⟩
    rw [← Finset.insert_erase hu_mem, Finset.card_insert_of_notMem (Finset.notMem_erase _ _)]
    congr 1
    refine Finset.card_bij (fun v hv ↦ ⟨v, (Finset.mem_erase.mp hv).1⟩)
      (fun v hv ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (Finset.mem_erase.mp hv).2).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun w hw ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2, mem_filter.mpr ⟨mem_univ _,
        (mem_filter.mp hw).2⟩⟩, rfl⟩)
  have hdisjN : Disjoint N_out N_in :=
    Finset.disjoint_filter.mpr fun w _ h1 h2 ↦ hno2 w ⟨h1, h2⟩
  have hdeg_eq : incidentDegree D u = #(N_out ∪ N_in) + 1 := by
    rw [incidentDegree_def]
    simp only [hloop, ↓reduceIte, hout_eq, hin_eq, Finset.card_union_of_disjoint hdisjN]
    omega
  let M : Finset W := Finset.univ.filter fun w ↦ ¬ D.Adj u w.1 ∧ ¬ D.Adj w.1 u
  have hM_compl : M = (N_out ∪ N_in)ᶜ := by
    ext w; simp [M, N_out, N_in]
  have hM_card : #M = n / k + 1 := by
    have hsum : #(N_out ∪ N_in) + #M = n := by
      rw [hM_compl, Finset.card_add_card_compl, hcardW]
    have hdiv_le : n / k ≤ n := Nat.div_le_self n k
    omega
  let B : Finset (Fin k) := Finset.univ.filter fun i ↦
    ∀ w : W, c w = i → ¬ D.Adj u w.1 ∧ ¬ D.Adj w.1 u
  have hB_le : #B ≤ 2 := by
    have hq1 : 1 ≤ n / k := Nat.div_pos (by omega) (by omega)
    have hsub : B.biUnion (fun i ↦ Finset.univ.filter fun w : W ↦ c w = i) ⊆ M := by
      intro w hw
      obtain ⟨i, hiB, hwi⟩ := mem_biUnion.mp hw
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hiB).2 w (mem_filter.mp hwi).2⟩
    have hdisj : Set.PairwiseDisjoint (B : Set (Fin k))
        (fun i ↦ Finset.univ.filter fun w : W ↦ c w = i) := fun i _ j _ hij ↦
      Finset.disjoint_filter.mpr fun w _ h1 h2 ↦ hij (h1.symm.trans h2)
    have hcard_le : #B * (n / k) ≤ #M := by
      calc
        #B * (n / k) = ∑ _i ∈ B, (n / k) := by simp
        _ ≤ ∑ i ∈ B, #{w : W | c w = i} := Finset.sum_le_sum fun i _ ↦ by
          dsimp only [W]
          rcases hs_range i with h | h
          · rw [h]
          · rw [h]; omega
        _ = #(B.biUnion fun i ↦ Finset.univ.filter fun w : W ↦ c w = i) :=
          (Finset.card_biUnion hdisj).symm
        _ ≤ #M := Finset.card_le_card hsub
    nlinarith
  let G : Finset (Fin k) := Bᶜ
  have hG_card : k - 2 ≤ #G := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  have hG_ex : ∀ i ∈ G, ∃ w : W, c w = i ∧ (D.Adj u w.1 ∨ D.Adj w.1 u) := by
    intro i hi
    have hnotB : ¬ ∀ w : W, c w = i → ¬ D.Adj u w.1 ∧ ¬ D.Adj w.1 u := by
      intro h; exact (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ _, h⟩)
    push Not at hnotB
    obtain ⟨w, hcw, hor⟩ := hnotB
    exact ⟨w, hcw, by tauto⟩
  let pick (i : ↥G) : W := (hG_ex i.1 i.2).choose
  have hpick_c (i : ↥G) : c (pick i) = i.1 := (hG_ex i.1 i.2).choose_spec.1
  have hpick_adj (i : ↥G) : D.Adj u (pick i).1 ∨ D.Adj (pick i).1 u := (hG_ex i.1 i.2).choose_spec.2
  let T : Finset (Fin (n + 1)) := G.attach.image fun i ↦ (pick i).1
  have huT : u ∉ T := by
    intro hu
    obtain ⟨i, _, hi⟩ := mem_image.mp hu
    exact (pick i).2 hi
  have hT_card : #T = #G := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro i₁ i₂ h
    have heq : pick i₁ = pick i₂ := Subtype.ext h
    exact Subtype.ext ((hpick_c i₁).symm.trans ((congrArg c heq).trans (hpick_c i₂)))
  have hT_tourn : (D.induce (T : Set (Fin (n + 1)))).IsTournament := by
    have hmem_c : ∀ x ∈ T, ∃ i : ↥G, (pick i).1 = x := fun x hx ↦ by
      obtain ⟨i, _, hi⟩ := mem_image.mp hx; exact ⟨i, hi⟩
    refine isTournament_transversal T (fun x hx ↦ c ⟨x, fun h ↦ huT (h ▸ hx)⟩)
      (fun x hx y hy hc_eq ↦ ?_) (fun x hx y hy ↦ hadj_c ⟨x, fun h ↦ huT (h ▸ hx)⟩
        ⟨y, fun h ↦ huT (h ▸ hy)⟩)
    obtain ⟨ix, hix⟩ := hmem_c x hx
    obtain ⟨iy, hiy⟩ := hmem_c y hy
    have hx_sub : (⟨x, fun h ↦ huT (h ▸ hx)⟩ : W) = pick ix := Subtype.ext hix.symm
    have hy_sub : (⟨y, fun h ↦ huT (h ▸ hy)⟩ : W) = pick iy := Subtype.ext hiy.symm
    rw [hx_sub, hy_sub, hpick_c ix, hpick_c iy] at hc_eq
    have hieq : ix = iy := Subtype.ext hc_eq
    rw [← hix, ← hiy, hieq]
  have hjoin : ∀ x ∈ T, D.Adj u x ∨ D.Adj x u := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact hpick_adj i
  rcases hk with hmax | rfl
  · let C₁ : D.IndexedCycle 1 := ⟨fun _ ↦ u, fun a b _ ↦ Subsingleton.elim a b, fun _ ↦ hloop⟩
    have h1 := le_max_left (2 * t + 1) (2 * aHalf t + 3)
    have h2 := le_max_right (2 * t + 1) (2 * aHalf t + 3)
    have h3 := (three_mul_clog_le_max ht).trans hmax
    exact not_isWalkFamilyFree_of_indexedCycle_joined_tournament le_rfl ht C₁ T
      (fun _ ↦ huT) hT_tourn (fun _ x hx ↦ hjoin x hx) (by omega : 2 * aHalf t ≤ #T)
      (by omega : max (t + 1) (3 * Nat.clog 2 (t + 1)) ≤ k) hfree
  · exact not_isWalkFamilyFree_two_of_loop_joined_tournament hloop T huT hT_tourn hjoin
      (by omega : 3 ≤ #T) (by omega : 2 ≤ k) hfree

private lemma card_subtype_ne_fin {n : ℕ} (u : Fin (n + 1)) :
    Fintype.card {x : Fin (n + 1) // x ≠ u} = n := by
  classical
  rw [Fintype.card_of_subtype (Finset.univ.erase u) (fun x ↦ by simp),
    Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, Fintype.card_fin]
  omega

private lemma exists_fiber_of_balanced {W : Type*} [Fintype W] {n k : ℕ} (hk0 : 0 < k)
    (hkn : k ≤ n) (c : W → Fin k)
    (hs_range : ∀ i : Fin k, #{w : W | c w = i} = n / k ∨ #{w : W | c w = i} = n / k + 1)
    (i : Fin k) : ∃ w : W, c w = i := by
  classical
  have hq1 : 1 ≤ n / k := Nat.div_pos hkn hk0
  have hpos : 0 < #{w : W | c w = i} := by
    rcases hs_range i with h | h <;> rw [h] <;> omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  exact ⟨w, (mem_filter.mp hw).2⟩

private lemma not_adj_out_zero_of_exact_step {n k t : ℕ} (ht : 1 ≤ t) (hk5 : 5 ≤ k)
    (hk : max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1)
    (hn : k + 5 + Nat.log 2 t ≤ n) {D : Digraph (Fin (n + 1))}
    (hfree : IsWalkFamilyFree D k (t + 1)) (u : Fin (n + 1))
    (c : {x : Fin (n + 1) // x ≠ u} → Fin k)
    (hadj_c : ∀ x y : {x : Fin (n + 1) // x ≠ u}, D.Adj x.1 y.1 ↔ c x < c y)
    (hs_range : ∀ i : Fin k, #{w : {x : Fin (n + 1) // x ≠ u} | c w = i} = n / k ∨
      #{w : {x : Fin (n + 1) // x ≠ u} | c w = i} = n / k + 1)
    (hR_card : #{i : Fin k | #{w : {x : Fin (n + 1) // x ≠ u} | c w = i} = n / k + 1} = n % k)
    (w₀ : {x : Fin (n + 1) // x ≠ u}) (hc0 : (c w₀).val = 0) (huw₀ : D.Adj u w₀.1) : False := by
  classical
  let W := {x : Fin (n + 1) // x ≠ u}
  have hcardW : Fintype.card W = n := card_subtype_ne_fin u
  have hne := exists_fiber_of_balanced (by omega) (by omega) c hs_range
  let rep (i : Fin k) : {w : W // c w = i} := ⟨(hne i).choose, (hne i).choose_spec⟩
  let iLast : Fin k := ⟨k - 1, by omega⟩
  let F : Finset (Fin k) := {⟨0, by omega⟩, iLast}
  have hF : #F ≤ 4 := (Finset.card_le_two).trans (by decide)
  let pickV (f : (r : ↥Fᶜ) → {w : W // c w = r.1}) (r : Fin k) : {w : W // c w = r} :=
    if hr : r ∈ Fᶜ then f ⟨r, hr⟩ else rep r
  let mkW (f : (r : ↥Fᶜ) → {w : W // c w = r.1}) : Fin (k + 1) → Fin (n + 1) := fun idx ↦
    if h0 : idx.val = 0 then u
    else if h1 : idx.val = 1 then w₀.1
    else (pickV f ⟨idx.val - 1, by omega⟩).1.1
  refine not_isWalkFamilyFree_of_pi_inj ht hk5 hk (by omega : k + 5 + Nat.log 2 t ≤ Fintype.card W)
    c (by simpa [hcardW] using hs_range) (by simpa [hcardW] using hR_card) F hF
    u (rep iLast).1.1 mkW (fun f₁ f₂ heq ↦ ?_) (fun f ↦ ⟨?_, ?_, fun idx ↦ ?_⟩) hfree
  · funext ⟨r, hr⟩
    have hr0 : r.val ≠ 0 := fun h0 ↦ (mem_compl.mp hr) (by
      simp [F, Fin.ext_iff, h0])
    have hrLast : r.val ≠ k - 1 := fun hL ↦ (mem_compl.mp hr) (by
      simp [F, iLast, Fin.ext_iff, hL])
    have hval := congrFun heq ⟨r.val + 1, by omega⟩
    simp only [mkW, show r.val + 1 ≠ 0 by omega, show r.val + 1 ≠ 1 by omega, ↓reduceDIte] at hval
    have hreq : (⟨r.val + 1 - 1, by omega⟩ : Fin k) = r := Fin.ext (by simp)
    rw [hreq] at hval
    simp only [pickV, hr, ↓reduceDIte] at hval
    exact Subtype.ext (Subtype.ext hval)
  · simp [mkW]
  · simp only [mkW, Fin.val_last, show k ≠ 0 by omega, show k ≠ 1 by omega, ↓reduceDIte]
    have hiL : (⟨k - 1, by omega⟩ : Fin k) = iLast := rfl
    rw [hiL]
    have hnot : iLast ∉ Fᶜ := by simp [F]
    simp only [pickV, hnot, ↓reduceDIte]
  · change D.Adj (mkW f ⟨idx.val, by omega⟩) (mkW f ⟨idx.val + 1, by omega⟩)
    by_cases h0 : idx.val = 0
    · simp only [mkW, h0, ↓reduceDIte, show (0 : ℕ) + 1 ≠ 0 by decide]
      exact huw₀
    · by_cases h1 : idx.val = 1
      · simp only [mkW, h1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) + 1 ≠ 0 by decide,
          show (1 : ℕ) + 1 ≠ 1 by decide, ↓reduceDIte]
        rw [hadj_c w₀ (pickV f ⟨1 + 1 - 1, by omega⟩).1, (pickV f _).2]
        change (c w₀).val < 1
        omega
      · simp only [mkW, h0, h1, show idx.val + 1 ≠ 0 by omega, show idx.val + 1 ≠ 1 by omega,
          ↓reduceDIte]
        rw [hadj_c _ _, (pickV f _).2, (pickV f _).2]
        change idx.val - 1 < idx.val + 1 - 1
        omega

private lemma not_adj_in_last_of_exact_step {n k t : ℕ} (ht : 1 ≤ t) (hk5 : 5 ≤ k)
    (hk : max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1)
    (hn : k + 5 + Nat.log 2 t ≤ n) {D : Digraph (Fin (n + 1))}
    (hfree : IsWalkFamilyFree D k (t + 1)) (u : Fin (n + 1))
    (c : {x : Fin (n + 1) // x ≠ u} → Fin k)
    (hadj_c : ∀ x y : {x : Fin (n + 1) // x ≠ u}, D.Adj x.1 y.1 ↔ c x < c y)
    (hs_range : ∀ i : Fin k, #{w : {x : Fin (n + 1) // x ≠ u} | c w = i} = n / k ∨
      #{w : {x : Fin (n + 1) // x ≠ u} | c w = i} = n / k + 1)
    (hR_card : #{i : Fin k | #{w : {x : Fin (n + 1) // x ≠ u} | c w = i} = n / k + 1} = n % k)
    (w₁ : {x : Fin (n + 1) // x ≠ u}) (hcL : (c w₁).val = k - 1) (hw₁u : D.Adj w₁.1 u) : False := by
  classical
  let W := {x : Fin (n + 1) // x ≠ u}
  have hcardW : Fintype.card W = n := card_subtype_ne_fin u
  have hne := exists_fiber_of_balanced (by omega) (by omega) c hs_range
  let rep (i : Fin k) : {w : W // c w = i} := ⟨(hne i).choose, (hne i).choose_spec⟩
  let iZero : Fin k := ⟨0, by omega⟩
  let iLast : Fin k := ⟨k - 1, by omega⟩
  let F : Finset (Fin k) := {iZero, iLast}
  have hF : #F ≤ 4 := (Finset.card_le_two).trans (by decide)
  let pickV (f : (r : ↥Fᶜ) → {w : W // c w = r.1}) (r : Fin k) : {w : W // c w = r} :=
    if hr : r ∈ Fᶜ then f ⟨r, hr⟩ else rep r
  let mkW (f : (r : ↥Fᶜ) → {w : W // c w = r.1}) : Fin (k + 1) → Fin (n + 1) := fun idx ↦
    if hlt : idx.val < k - 1 then (pickV f ⟨idx.val, by omega⟩).1.1
    else if idx.val = k - 1 then w₁.1
    else u
  refine not_isWalkFamilyFree_of_pi_inj ht hk5 hk (by omega : k + 5 + Nat.log 2 t ≤ Fintype.card W)
    c (by simpa [hcardW] using hs_range) (by simpa [hcardW] using hR_card) F hF
    (rep iZero).1.1 u mkW (fun f₁ f₂ heq ↦ ?_) (fun f ↦ ⟨?_, ?_, fun idx ↦ ?_⟩) hfree
  · funext ⟨r, hr⟩
    have hr0 : r.val ≠ 0 := fun h0 ↦ (mem_compl.mp hr) (by simp [F, iZero, Fin.ext_iff, h0])
    have hrL : r.val < k - 1 := by
      have hneL : r.val ≠ k - 1 := fun hL ↦ (mem_compl.mp hr) (by simp [F, iLast, Fin.ext_iff, hL])
      have := r.isLt; omega
    have hval := congrFun heq ⟨r.val, by omega⟩
    simp only [mkW, hrL, ↓reduceDIte] at hval
    have hreq : (⟨r.val, by omega⟩ : Fin k) = r := Fin.ext rfl
    rw [hreq] at hval
    simp only [pickV, hr, ↓reduceDIte] at hval
    exact Subtype.ext (Subtype.ext hval)
  · simp only [mkW, Fin.val_zero, show 0 < k - 1 by omega, ↓reduceDIte]
    have hiZ : (⟨0, by omega⟩ : Fin k) = iZero := rfl
    rw [hiZ]
    have hnot : iZero ∉ Fᶜ := by simp [F]
    simp only [pickV, hnot, ↓reduceDIte]
  · simp [mkW, show ¬ k < k - 1 by omega, show k ≠ k - 1 by omega]
  · change D.Adj (mkW f ⟨idx.val, by omega⟩) (mkW f ⟨idx.val + 1, by omega⟩)
    by_cases h1 : idx.val + 1 < k - 1
    · simp only [mkW, show idx.val < k - 1 by omega, h1, ↓reduceDIte]
      rw [hadj_c _ _, (pickV f _).2, (pickV f _).2]
      change idx.val < idx.val + 1
      omega
    · by_cases h0 : idx.val < k - 1
      · have heq : idx.val + 1 = k - 1 := by omega
        simp only [mkW, h0, heq, lt_irrefl, ↓reduceDIte, ↓reduceIte]
        rw [hadj_c _ w₁, (pickV f _).2]
        change idx.val < (c w₁).val
        omega
      · have heq : idx.val = k - 1 := by omega
        simp only [mkW, heq, lt_irrefl, show ¬ k - 1 + 1 < k - 1 by omega,
          show k - 1 + 1 ≠ k - 1 by omega, ↓reduceDIte, ↓reduceIte]
        exact hw₁u

private lemma lt_sub_one_of_in_out_of_exact_step {n k t : ℕ} (ht : 1 ≤ t) (hk5 : 5 ≤ k)
    (hk : max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1)
    (hn : k + 5 + Nat.log 2 t ≤ n) {D : Digraph (Fin (n + 1))}
    (hfree : IsWalkFamilyFree D k (t + 1)) (u : Fin (n + 1))
    (c : {x : Fin (n + 1) // x ≠ u} → Fin k)
    (hadj_c : ∀ x y : {x : Fin (n + 1) // x ≠ u}, D.Adj x.1 y.1 ↔ c x < c y)
    (hs_range : ∀ i : Fin k, #{w : {x : Fin (n + 1) // x ≠ u} | c w = i} = n / k ∨
      #{w : {x : Fin (n + 1) // x ≠ u} | c w = i} = n / k + 1)
    (hR_card : #{i : Fin k | #{w : {x : Fin (n + 1) // x ≠ u} | c w = i} = n / k + 1} = n % k)
    (w₁ w₂ : {x : Fin (n + 1) // x ≠ u}) (hi : (c w₁).val ≤ k - 2)
    (hw₁u : D.Adj w₁.1 u) (huw₂ : D.Adj u w₂.1) : (c w₁).val + 2 ≤ (c w₂).val := by
  classical
  by_contra hlt
  have hj_le : (c w₂).val ≤ (c w₁).val + 1 := by omega
  let W := {x : Fin (n + 1) // x ≠ u}
  have hcardW : Fintype.card W = n := card_subtype_ne_fin u
  have hne := exists_fiber_of_balanced (by omega) (by omega) c hs_range
  let rep (i : Fin k) : {w : W // c w = i} := ⟨(hne i).choose, (hne i).choose_spec⟩
  let iZero : Fin k := ⟨0, by omega⟩
  let iLast : Fin k := ⟨k - 1, by omega⟩
  let p : ℕ := (c w₁).val
  let iP : Fin k := c w₁
  let iP1 : Fin k := ⟨p + 1, by omega⟩
  let F : Finset (Fin k) := {iZero, iLast, iP, iP1}
  have hF : #F ≤ 4 := by
    have h1 := Finset.card_insert_le iZero ({iLast, iP, iP1} : Finset (Fin k))
    have h2 := Finset.card_insert_le iLast ({iP, iP1} : Finset (Fin k))
    have h3 : #({iP, iP1} : Finset (Fin k)) ≤ 2 := Finset.card_le_two
    dsimp only [F]
    omega
  let pickV (f : (r : ↥Fᶜ) → {w : W // c w = r.1}) (r : Fin k) : {w : W // c w = r} :=
    if hr : r ∈ Fᶜ then f ⟨r, hr⟩ else rep r
  let mkW (f : (r : ↥Fᶜ) → {w : W // c w = r.1}) : Fin (k + 1) → Fin (n + 1) := fun idx ↦
    if h1 : idx.val < p then (pickV f ⟨idx.val, by omega⟩).1.1
    else if idx.val = p then w₁.1
    else if idx.val = p + 1 then u
    else if idx.val = p + 2 then w₂.1
    else (pickV f ⟨idx.val - 1, by omega⟩).1.1
  let u₀ : Fin (n + 1) := if 0 < p then (rep iZero).1.1 else w₁.1
  let v₀ : Fin (n + 1) := if p + 2 = k then w₂.1 else (rep iLast).1.1
  refine not_isWalkFamilyFree_of_pi_inj ht hk5 hk (by omega : k + 5 + Nat.log 2 t ≤ Fintype.card W)
    c (by simpa [hcardW] using hs_range) (by simpa [hcardW] using hR_card) F hF
    u₀ v₀ mkW (fun f₁ f₂ heq ↦ ?_) (fun f ↦ ⟨?_, ?_, fun idx ↦ ?_⟩) hfree
  · funext ⟨r, hr⟩
    have hr0 : r.val ≠ 0 := fun h0 ↦ (mem_compl.mp hr) (by simp [F, iZero, Fin.ext_iff, h0])
    have hrL : r.val ≠ k - 1 := fun hL ↦ (mem_compl.mp hr) (by simp [F, iLast, Fin.ext_iff, hL])
    have hrP : r.val ≠ p := fun hP ↦ (mem_compl.mp hr) (by simp [F, iP, p, Fin.ext_iff, hP])
    have hrP1 : r.val ≠ p + 1 := fun hP1 ↦ (mem_compl.mp hr) (by simp [F, iP1, Fin.ext_iff, hP1])
    by_cases hltP : r.val < p
    · have hval := congrFun heq ⟨r.val, by omega⟩
      simp only [mkW, hltP, ↓reduceDIte] at hval
      have hreq : (⟨r.val, by omega⟩ : Fin k) = r := Fin.ext rfl
      rw [hreq] at hval
      simp only [pickV, hr, ↓reduceDIte] at hval
      exact Subtype.ext (Subtype.ext hval)
    · have hgtP1 : p + 2 ≤ r.val := by omega
      have hval := congrFun heq ⟨r.val + 1, by omega⟩
      simp only [mkW, show ¬ r.val + 1 < p by omega, show r.val + 1 ≠ p by omega,
        show r.val + 1 ≠ p + 1 by omega, show r.val + 1 ≠ p + 2 by omega, ↓reduceDIte,
        ↓reduceIte] at hval
      have hreq : (⟨r.val + 1 - 1, by omega⟩ : Fin k) = r := Fin.ext (by simp)
      rw [hreq] at hval
      simp only [pickV, hr, ↓reduceDIte] at hval
      exact Subtype.ext (Subtype.ext hval)
  · by_cases hp0 : 0 < p
    · simp only [mkW, u₀, Fin.val_zero, hp0, ↓reduceDIte, ↓reduceIte]
      have hiZ : (⟨0, by omega⟩ : Fin k) = iZero := rfl
      rw [hiZ]
      have hnot : iZero ∉ Fᶜ := by simp [F]
      simp only [pickV, hnot, ↓reduceDIte]
    · have hpeq : p = 0 := by omega
      simp [mkW, u₀, hpeq]
  · by_cases hpk : p + 2 = k
    · simp only [mkW, v₀, Fin.val_last, show ¬ k < p by omega, show k ≠ p by omega,
        show k ≠ p + 1 by omega, ↓reduceDIte, ↓reduceIte]
      simp [hpk]
    · simp only [mkW, v₀, Fin.val_last, hpk, ↓reduceIte, show ¬ k < p by omega,
        show k ≠ p by omega, show k ≠ p + 1 by omega, show k ≠ p + 2 by omega, ↓reduceDIte]
      have hiL : (⟨k - 1, by omega⟩ : Fin k) = iLast := rfl
      rw [hiL]
      have hnot : iLast ∉ Fᶜ := by simp [F]
      simp only [pickV, hnot, ↓reduceDIte]
  · change D.Adj (mkW f ⟨idx.val, by omega⟩) (mkW f ⟨idx.val + 1, by omega⟩)
    by_cases h1 : idx.val + 1 < p
    · simp only [mkW, show idx.val < p by omega, h1, ↓reduceDIte]
      rw [hadj_c _ _, (pickV f _).2, (pickV f _).2]
      change idx.val < idx.val + 1
      omega
    · by_cases h0 : idx.val < p
      · have heq : idx.val + 1 = p := by omega
        simp only [mkW, h0, heq, lt_irrefl, ↓reduceDIte, ↓reduceIte]
        rw [hadj_c _ w₁, (pickV f _).2]
        change idx.val < p
        omega
      · by_cases heq0 : idx.val = p
        · simp only [mkW, heq0, lt_irrefl, show ¬ p + 1 < p by omega, show p + 1 ≠ p by omega,
            ↓reduceDIte, ↓reduceIte]
          exact hw₁u
        · by_cases heq1 : idx.val = p + 1
          · simp only [mkW, heq1, show ¬ p + 1 < p by omega, show p + 1 ≠ p by omega,
              show ¬ p + 1 + 1 < p by omega, show p + 1 + 1 ≠ p by omega,
              show p + 1 + 1 ≠ p + 1 by omega, show p + 1 + 1 = p + 2 by omega,
              ↓reduceDIte, ↓reduceIte]
            exact huw₂
          · by_cases heq2 : idx.val = p + 2
            · simp only [mkW, heq2, show ¬ p + 2 < p by omega, show p + 2 ≠ p by omega,
                show p + 2 ≠ p + 1 by omega, show ¬ p + 2 + 1 < p by omega,
                show p + 2 + 1 ≠ p by omega, show p + 2 + 1 ≠ p + 1 by omega,
                show p + 2 + 1 ≠ p + 2 by omega, ↓reduceDIte, ↓reduceIte]
              rw [hadj_c w₂ _, (pickV f _).2]
              change (c w₂).val < p + 2 + 1 - 1
              omega
            · have hge3 : p + 3 ≤ idx.val := by omega
              simp only [mkW, h0, h1, show idx.val ≠ p by omega, show idx.val ≠ p + 1 by omega,
                show idx.val ≠ p + 2 by omega, show idx.val + 1 ≠ p by omega,
                show idx.val + 1 ≠ p + 1 by omega, show idx.val + 1 ≠ p + 2 by omega,
                ↓reduceDIte, ↓reduceIte]
              rw [hadj_c _ _, (pickV f _).2, (pickV f _).2]
              change idx.val - 1 < idx.val + 1 - 1
              omega

private lemma isBalancedBlowupTT_of_exact_arcCount_step {n k t : ℕ} (ht : 1 ≤ t) (hk5 : 5 ≤ k)
    (hk : max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1)
    (hn : k + 5 + Nat.log 2 t ≤ n)
    (ih : ∀ D : Digraph (Fin n), IsWalkFamilyFree D k (t + 1) →
      SimpleGraph.turanNumber n k ≤ D.arcCount → IsBalancedBlowupTT D k)
    {D : Digraph (Fin (n + 1))} (hfree : IsWalkFamilyFree D k (t + 1))
    (harc : D.arcCount = SimpleGraph.turanNumber (n + 1) k) :
    IsBalancedBlowupTT D k := by
  classical
  obtain ⟨u, hu_deg_le⟩ := exists_vertex_incidentDegree_le (by omega : 0 < k) harc
  let W := {x : Fin (n + 1) // x ≠ u}
  let D' : Digraph W := D.induce {x : Fin (n + 1) | x ≠ u}
  have hcardW : Fintype.card W = n := by
    rw [Fintype.card_of_subtype (Finset.univ.erase u) (fun x ↦ by simp),
      Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, Fintype.card_fin]
    omega
  have hdel := incidentDegree_add_arcCount_induce_ne D u
  have hturan_step := turanNumber_add_one n (by omega : 0 < k)
  have hD'_arc_ge : SimpleGraph.turanNumber n k ≤ D'.arcCount := by
    change SimpleGraph.turanNumber n k ≤ (D.induce {x : Fin (n + 1) | x ≠ u}).arcCount
    omega
  have hD'_free : IsWalkFamilyFree D' k (t + 1) := hfree.induce _
  have hD'_bal : IsBalancedBlowupTT D' k := by
    let e : W ≃ Fin n := Fintype.equivFinOfCardEq hcardW
    let E : Digraph (Fin n) := ⟨fun a b ↦ D'.Adj (e.symm a) (e.symm b)⟩
    let φ : D'.Iso E := ⟨e, fun {a b} ↦ by simp [E]⟩
    have hE_free : IsWalkFamilyFree E k (t + 1) := (Iso.isWalkFamilyFree_iff φ).mp hD'_free
    have hE_arc : SimpleGraph.turanNumber n k ≤ E.arcCount := by rwa [φ.arcCount_eq]
    exact (Iso.isBalancedBlowupTT_iff φ).mpr (ih E hE_free hE_arc)
  have hD'_arc_eq : D'.arcCount = SimpleGraph.turanNumber n k := by
    simpa [hcardW] using hD'_bal.arcCount_eq_turanNumber
  have hu_deg_eq : incidentDegree D u = n - n / k := by
    change incidentDegree D u + D'.arcCount = D.arcCount at hdel
    omega
  obtain ⟨c, hadj_D', hs_range', hR_card'⟩ := balanced_fiber_props (by omega : 0 < k) hD'_bal
  have hadj_c : ∀ x y : W, D.Adj x.1 y.1 ↔ c x < c y := fun x y ↦ by
    simpa [D', induce_adj] using hadj_D' x y
  have hs_range : ∀ i : Fin k, #{w : W | c w = i} = n / k ∨ #{w : W | c w = i} = n / k + 1 := by
    simpa [hcardW] using hs_range'
  have hR_card : #{i : Fin k | #{w : W | c w = i} = n / k + 1} = n % k := by
    simpa [hcardW] using hR_card'
  have hnoloop : ¬ D.Adj u u :=
    not_adj_self_of_exact_step ht hk5 hk hn hfree u hu_deg_eq c hadj_c hs_range
  have hno_out0 : ∀ w : W, (c w).val = 0 → ¬ D.Adj u w.1 := fun w hc0 h ↦
    not_adj_out_zero_of_exact_step ht hk5 hk hn hfree u c hadj_c hs_range hR_card w hc0 h
  have hno_inL : ∀ w : W, (c w).val = k - 1 → ¬ D.Adj w.1 u := fun w hcL h ↦
    not_adj_in_last_of_exact_step ht hk5 hk hn hfree u c hadj_c hs_range hR_card w hcL h
  let I_in : Finset (Fin k) := Finset.univ.filter fun i ↦ ∃ w : W, c w = i ∧ D.Adj w.1 u
  have hp_ex : ∃ p : Fin k,
      (∀ w : W, D.Adj w.1 u → c w < p) ∧ (∀ w : W, D.Adj u w.1 → p < c w) := by
    by_cases hne : I_in.Nonempty
    · let m : Fin k := I_in.max' hne
      have hm_mem : m ∈ I_in := Finset.max'_mem I_in hne
      obtain ⟨w₁, hcw₁, hw₁u⟩ := (mem_filter.mp hm_mem).2
      have hm_lt : m.val < k - 1 := by
        have hneL : m.val ≠ k - 1 := fun hL ↦ hno_inL w₁ (by rw [hcw₁]; exact hL) hw₁u
        have := m.isLt; omega
      refine ⟨⟨m.val + 1, by omega⟩, fun w hwu ↦ ?_, fun w huw ↦ ?_⟩
      · have hw_mem : c w ∈ I_in := mem_filter.mpr ⟨mem_univ _, w, rfl, hwu⟩
        have hle : c w ≤ m := Finset.le_max' I_in (c w) hw_mem
        change (c w).val < m.val + 1
        exact Nat.lt_succ_of_le hle
      · have hgap := lt_sub_one_of_in_out_of_exact_step ht hk5 hk hn hfree u c hadj_c hs_range
          hR_card w₁ w (by rw [hcw₁]; omega) hw₁u huw
        rw [hcw₁] at hgap
        change m.val + 1 < (c w).val
        omega
    · refine ⟨⟨0, by omega⟩, fun w hwu ↦ ?_, fun w huw ↦ ?_⟩
      · exfalso
        exact hne ⟨c w, mem_filter.mpr ⟨mem_univ _, w, rfl, hwu⟩⟩
      · have hne0 : (c w).val ≠ 0 := fun h0 ↦ hno_out0 w h0 huw
        change 0 < (c w).val
        omega
  obtain ⟨p, hp_in, hp_out⟩ := hp_ex
  let c' : Fin (n + 1) → Fin k := fun x ↦ if hx : x = u then p else c ⟨x, hx⟩
  have hstrict : ∀ x y : Fin (n + 1), D.Adj x y → c' x < c' y := by
    intro x y hxy
    by_cases hx : x = u <;> by_cases hy : y = u
    · subst hx hy; exact absurd hxy hnoloop
    · subst hx
      simp only [c', ↓reduceDIte, hy]
      exact hp_out ⟨y, hy⟩ hxy
    · subst hy
      simp only [c', hx, ↓reduceDIte]
      exact hp_in ⟨x, hx⟩ hxy
    · simp only [c', hx, hy, ↓reduceDIte]
      exact (hadj_c ⟨x, hx⟩ ⟨y, hy⟩).mp hxy
  exact isBalancedBlowupTT_of_strictOrder_of_turanNumber_le (by omega) c' hstrict
    (by simpa [Fintype.card_fin] using harc.ge)

private lemma not_strict_arcCount_step {n k t : ℕ} (ht : 1 ≤ t) (hk5 : 5 ≤ k)
    (hk : max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1)
    (hn : k + 5 + Nat.log 2 t ≤ n)
    (ih : ∀ D : Digraph (Fin n), IsWalkFamilyFree D k (t + 1) →
      SimpleGraph.turanNumber n k ≤ D.arcCount → IsBalancedBlowupTT D k)
    {D : Digraph (Fin (n + 1))} (hfree : IsWalkFamilyFree D k (t + 1))
    (hgt : SimpleGraph.turanNumber (n + 1) k < D.arcCount) : False := by
  classical
  let d := D.arcCount - SimpleGraph.turanNumber (n + 1) k
  obtain ⟨D', x₀, y₀, hD'_le, hD'_arc, hxy, hnot'⟩ :=
    exists_subdigraph_arcCount_eq d (D := D) (m := SimpleGraph.turanNumber (n + 1) k)
      (by omega) (by omega)
  have hD'_bal : IsBalancedBlowupTT D' k :=
    isBalancedBlowupTT_of_exact_arcCount_step ht hk5 hk hn ih (hfree.anti hD'_le) hD'_arc
  obtain ⟨c, hadj', hs_range, hR_card⟩ := balanced_fiber_props (by omega : 0 < k) hD'_bal
  have hnot_lt : ¬ c x₀ < c y₀ := fun h ↦ hnot' ((hadj' x₀ y₀).mpr h)
  rcases eq_or_lt_of_le (not_lt.mp hnot_lt) with hc_eq | hc_lt
  · have hq1 : 1 ≤ Fintype.card (Fin (n + 1)) / k := Nat.div_pos (by simp; omega) (by omega)
    have hne : ∀ i : Fin k, ∃ w : Fin (n + 1), c w = i := fun i ↦ by
      have hpos : 0 < #{w : Fin (n + 1) | c w = i} := by rcases hs_range i with h | h <;> omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      exact ⟨w, (mem_filter.mp hw).2⟩
    let rep (i : Fin k) : {w : Fin (n + 1) // c w = i} := ⟨(hne i).choose, (hne i).choose_spec⟩
    let iZero : Fin k := ⟨0, by omega⟩
    let iLast : Fin k := ⟨k - 1, by omega⟩
    let p : ℕ := (c x₀).val
    let F : Finset (Fin k) := {iZero, iLast, c x₀}
    have hF : #F ≤ 4 := by
      have h1 := Finset.card_insert_le iZero ({iLast, c x₀} : Finset (Fin k))
      have h2 : #({iLast, c x₀} : Finset (Fin k)) ≤ 2 := Finset.card_le_two
      dsimp only [F]; omega
    let pickV (f : (r : ↥Fᶜ) → {w : Fin (n + 1) // c w = r.1}) (r : Fin k) :
        {w : Fin (n + 1) // c w = r} :=
      if hr : r ∈ Fᶜ then f ⟨r, hr⟩ else rep r
    let mkW (f : (r : ↥Fᶜ) → {w : Fin (n + 1) // c w = r.1}) : Fin (k + 1) → Fin (n + 1) :=
      fun idx ↦
        if h1 : idx.val < p then (pickV f ⟨idx.val, by omega⟩).1
        else if idx.val = p then x₀
        else if idx.val = p + 1 then y₀
        else (pickV f ⟨idx.val - 1, by omega⟩).1
    let u₀ : Fin (n + 1) := if 0 < p then (rep iZero).1 else x₀
    let v₀ : Fin (n + 1) := if p + 1 = k then y₀ else (rep iLast).1
    refine not_isWalkFamilyFree_of_pi_inj ht hk5 hk
      (by rw [Fintype.card_fin]; omega : k + 5 + Nat.log 2 t ≤ Fintype.card (Fin (n + 1)))
      c hs_range hR_card F hF u₀ v₀ mkW (fun f₁ f₂ heq ↦ ?_) (fun f ↦ ⟨?_, ?_, fun idx ↦ ?_⟩) hfree
    · funext ⟨r, hr⟩
      have hr0 : r.val ≠ 0 := fun h0 ↦ (mem_compl.mp hr) (by simp [F, iZero, Fin.ext_iff, h0])
      have hrL : r.val ≠ k - 1 := fun hL ↦ (mem_compl.mp hr) (by simp [F, iLast, Fin.ext_iff, hL])
      have hrP : r.val ≠ p := fun hP ↦ (mem_compl.mp hr) (by simp [F, p, Fin.ext_iff, hP])
      by_cases hltP : r.val < p
      · have hval := congrFun heq ⟨r.val, by omega⟩
        simp only [mkW, hltP, ↓reduceDIte] at hval
        have hreq : (⟨r.val, by omega⟩ : Fin k) = r := Fin.ext rfl
        rw [hreq] at hval
        simp only [pickV, hr, ↓reduceDIte] at hval
        exact Subtype.ext hval
      · have hgtP : p + 1 ≤ r.val := by omega
        have hval := congrFun heq ⟨r.val + 1, by omega⟩
        simp only [mkW, show ¬ r.val + 1 < p by omega, show r.val + 1 ≠ p by omega,
          show r.val + 1 ≠ p + 1 by omega, ↓reduceDIte, ↓reduceIte] at hval
        have hreq : (⟨r.val + 1 - 1, by omega⟩ : Fin k) = r := Fin.ext (by simp)
        rw [hreq] at hval
        simp only [pickV, hr, ↓reduceDIte] at hval
        exact Subtype.ext hval
    · by_cases hp0 : 0 < p
      · simp only [mkW, u₀, Fin.val_zero, hp0, ↓reduceDIte, ↓reduceIte]
        have hiZ : (⟨0, by omega⟩ : Fin k) = iZero := rfl
        rw [hiZ]
        have hnot : iZero ∉ Fᶜ := by simp [F]
        simp only [pickV, hnot, ↓reduceDIte]
      · have hpeq : p = 0 := by omega
        simp [mkW, u₀, hpeq]
    · by_cases hpk : p + 1 = k
      · simp only [mkW, v₀, Fin.val_last, show ¬ k < p by omega, show k ≠ p by omega,
          ↓reduceDIte, ↓reduceIte]
        simp [hpk]
      · have hplt : p < k := (c x₀).isLt
        simp only [mkW, v₀, Fin.val_last, hpk, ↓reduceIte, show ¬ k < p by omega,
          show k ≠ p by omega, show k ≠ p + 1 by omega, ↓reduceDIte]
        have hiL : (⟨k - 1, by omega⟩ : Fin k) = iLast := rfl
        rw [hiL]
        have hnot : iLast ∉ Fᶜ := by simp [F]
        simp only [pickV, hnot, ↓reduceDIte]
    · change D.Adj (mkW f ⟨idx.val, by omega⟩) (mkW f ⟨idx.val + 1, by omega⟩)
      by_cases h1 : idx.val + 1 < p
      · simp only [mkW, show idx.val < p by omega, h1, ↓reduceDIte]
        refine hD'_le ((hadj' _ _).mpr ?_)
        rw [(pickV f _).2, (pickV f _).2]
        change idx.val < idx.val + 1
        omega
      · by_cases h0 : idx.val < p
        · have heq : idx.val + 1 = p := by omega
          simp only [mkW, h0, heq, lt_irrefl, ↓reduceDIte, ↓reduceIte]
          refine hD'_le ((hadj' _ x₀).mpr ?_)
          rw [(pickV f _).2]
          change idx.val < p
          omega
        · by_cases heq0 : idx.val = p
          · simp only [mkW, heq0, lt_irrefl, show ¬ p + 1 < p by omega, show p + 1 ≠ p by omega,
              ↓reduceDIte, ↓reduceIte]
            exact hxy
          · by_cases heq1 : idx.val = p + 1
            · simp only [mkW, heq1, show ¬ p + 1 < p by omega, show p + 1 ≠ p by omega,
                show ¬ p + 1 + 1 < p by omega, show p + 1 + 1 ≠ p by omega,
                show p + 1 + 1 ≠ p + 1 by omega, ↓reduceDIte, ↓reduceIte]
              refine hD'_le ((hadj' y₀ _).mpr ?_)
              rw [(pickV f _).2, hc_eq]
              change p < p + 1 + 1 - 1
              omega
            · simp only [mkW, h0, h1, heq0, heq1, show idx.val + 1 ≠ p by omega,
                show idx.val + 1 ≠ p + 1 by omega, ↓reduceDIte, ↓reduceIte]
              refine hD'_le ((hadj' _ _).mpr ?_)
              rw [(pickV f _).2, (pickV f _).2]
              change idx.val - 1 < idx.val + 1 - 1
              omega
  · let D'' : Digraph (Fin (n + 1)) := ⟨fun a b ↦ D'.Adj a b ∨ (a = x₀ ∧ b = y₀)⟩
    have hD''_le : D'' ≤ D := fun a b h ↦ h.elim (fun h' ↦ hD'_le h') fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ hxy
    have hD''_free : IsWalkFamilyFree D'' k (t + 1) := hfree.anti hD''_le
    have hxy'' : D''.Adj x₀ y₀ := .inr ⟨rfl, rfl⟩
    have hyx'' : D''.Adj y₀ x₀ := .inl ((hadj' y₀ x₀).mpr hc_lt)
    have hxy_ne : x₀ ≠ y₀ := fun h ↦ hc_lt.ne (congrArg c h.symm)
    have hq1 : 1 ≤ Fintype.card (Fin (n + 1)) / k := Nat.div_pos (by simp; omega) (by omega)
    have hne : ∀ i : Fin k, ∃ w : Fin (n + 1), c w = i := fun i ↦ by
      have hpos : 0 < #{w : Fin (n + 1) | c w = i} := by rcases hs_range i with h | h <;> omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      exact ⟨w, (mem_filter.mp hw).2⟩
    let rep (i : Fin k) : Fin (n + 1) := (hne i).choose
    have hrep_c (i : Fin k) : c (rep i) = i := (hne i).choose_spec
    let S : Finset (Fin k) := Finset.univ.filter fun i ↦ i ≠ c x₀ ∧ i ≠ c y₀
    have hS_card : #S = k - 2 := by
      have hcomp : Sᶜ = {c x₀, c y₀} := by
        ext i; simp [S]; tauto
      have hpair : #({c x₀, c y₀} : Finset (Fin k)) = 2 := Finset.card_pair hc_lt.ne'
      have hsum := Finset.card_add_card_compl S
      rw [hcomp, hpair, Fintype.card_fin] at hsum
      omega
    let T : Finset (Fin (n + 1)) := S.image rep
    have hrep_inj : Function.Injective rep := fun i j h ↦ by
      rw [← hrep_c i, ← hrep_c j, h]
    have hT_card : #T = k - 2 := by
      rw [Finset.card_image_of_injective _ hrep_inj, hS_card]
    have hx₀T : x₀ ∉ T := by
      intro hx
      obtain ⟨i, hiS, hi⟩ := mem_image.mp hx
      exact (mem_filter.mp hiS).2.1 ((hrep_c i).symm.trans (congrArg c hi))
    have hy₀T : y₀ ∉ T := by
      intro hy
      obtain ⟨i, hiS, hi⟩ := mem_image.mp hy
      exact (mem_filter.mp hiS).2.2 ((hrep_c i).symm.trans (congrArg c hi))
    have hT_tourn : (D''.induce (T : Set (Fin (n + 1)))).IsTournament := by
      refine isTournament_transversal T (fun x _ ↦ c x) (fun x hx y hy hceq ↦ ?_)
        (fun x hx y hy ↦ ?_)
      · obtain ⟨ix, _, rfl⟩ := mem_image.mp hx
        obtain ⟨iy, _, rfl⟩ := mem_image.mp hy
        rw [hrep_c ix, hrep_c iy] at hceq
        rw [hceq]
      · have hxne : x ≠ x₀ := fun h ↦ hx₀T (h ▸ hx)
        simp only [D'', hxne, false_and, or_false, hadj']
    have hjoin : ∀ w ∈ T, (D''.Adj x₀ w ∨ D''.Adj w x₀) ∧ (D''.Adj y₀ w ∨ D''.Adj w y₀) := by
      intro w hw
      obtain ⟨i, hiS, rfl⟩ := mem_image.mp hw
      have hi1 : i ≠ c x₀ := (mem_filter.mp hiS).2.1
      have hi2 : i ≠ c y₀ := (mem_filter.mp hiS).2.2
      refine ⟨?_, ?_⟩
      · rcases lt_or_gt_of_ne hi1.symm with h | h
        · exact .inl (.inl ((hadj' _ _).mpr (by rw [hrep_c]; exact h)))
        · exact .inr (.inl ((hadj' _ _).mpr (by rw [hrep_c]; exact h)))
      · rcases lt_or_gt_of_ne hi2.symm with h | h
        · exact .inl (.inl ((hadj' _ _).mpr (by rw [hrep_c]; exact h)))
        · exact .inr (.inl ((hadj' _ _).mpr (by rw [hrep_c]; exact h)))
    rcases hk with hmax | rfl
    · let C₂ : D''.IndexedCycle 2 :=
        ⟨fun r ↦ if r = 0 then x₀ else y₀,
          fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [hxy_ne.symm],
          fun r ↦ by fin_cases r <;> [exact hxy''; exact hyx'']⟩
      have h1 := le_max_left (2 * t + 1) (2 * aHalf t + 3)
      have h2 := le_max_right (2 * t + 1) (2 * aHalf t + 3)
      have h3 := (three_mul_clog_le_max ht).trans hmax
      exact not_isWalkFamilyFree_of_indexedCycle_joined_tournament (by decide) ht C₂ T
        (fun i ↦ by fin_cases i <;> [exact hx₀T; exact hy₀T]) hT_tourn
        (fun i w hw ↦ by fin_cases i <;> [exact (hjoin w hw).1; exact (hjoin w hw).2])
        (by omega : 2 * aHalf t ≤ #T)
        (by omega : max (t + 1) (3 * Nat.clog 2 (t + 1)) ≤ k) hD''_free
    · exact not_isWalkFamilyFree_two_of_twoCycle_joined_tournament hxy_ne hxy'' hyx'' T
        hx₀T hy₀T hT_tourn hjoin (by omega : 2 ≤ #T) (by omega : 4 ≤ k) hD''_free

private lemma isBalancedBlowupTT_fin_large {k t : ℕ} (ht : 1 ≤ t) (hk5 : 5 ≤ k)
    (hk : max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1) :
    ∀ n : ℕ, k + 5 + Nat.log 2 t ≤ n →
      ∀ D : Digraph (Fin n), IsWalkFamilyFree D k (t + 1) →
        SimpleGraph.turanNumber n k ≤ D.arcCount → IsBalancedBlowupTT D k := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro D hfree harc
    exact isBalancedBlowupTT_base_of_isWalkFamilyFree ht hk5 hk (Fintype.card_fin _) hfree
      (by simpa [Fintype.card_fin] using harc)
  | succ n hn ih =>
    intro D hfree harc
    rcases eq_or_lt_of_le harc with heq | hgt
    · exact isBalancedBlowupTT_of_exact_arcCount_step ht hk5 hk hn ih hfree heq.symm
    · exact (not_strict_arcCount_step ht hk5 hk hn ih hfree hgt).elim

end InductiveStep

section MainLargeOrderTheorems

/-- Any `\mathscr{F}_{k, t+1}`-free digraph of order `n ≥ k + 5 + Nat.log 2 t` (`1 ≤ t`, `5 ≤ k`,
`max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1`) with at least `SimpleGraph.turanNumber n k` arcs
is a balanced blow-up of the transitive tournament of order `k`. -/
theorem isBalancedBlowupTT_of_isWalkFamilyFree_large {V : Type*} [Fintype V] {D : Digraph V}
    {k t : ℕ} (ht : 1 ≤ t) (hk5 : 5 ≤ k)
    (hk : max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1)
    (hn : k + 5 + Nat.log 2 t ≤ Fintype.card V)
    (hfree : IsWalkFamilyFree D k (t + 1))
    (harc : SimpleGraph.turanNumber (Fintype.card V) k ≤ D.arcCount) :
    IsBalancedBlowupTT D k := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let E : Digraph (Fin (Fintype.card V)) := ⟨fun a b ↦ D.Adj (e.symm a) (e.symm b)⟩
  let φ : D.Iso E := ⟨e, fun {u v} ↦ by simp [E]⟩
  have hE_free : IsWalkFamilyFree E k (t + 1) := (Iso.isWalkFamilyFree_iff φ).mp hfree
  have hE_arc : SimpleGraph.turanNumber (Fintype.card V) k ≤ E.arcCount := by
    rwa [φ.arcCount_eq]
  exact (Iso.isBalancedBlowupTT_iff φ).mpr
    (isBalancedBlowupTT_fin_large ht hk5 hk (Fintype.card V) hn E hE_free hE_arc)

/-- Exact large-order extremal number: for `1 ≤ t`, `5 ≤ k`,
`max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1`, and `n ≥ k + 5 + Nat.log 2 t`,
`walkExtremalNumber n k (t + 1) = SimpleGraph.turanNumber n k`. -/
theorem walkExtremalNumber_eq_turanNumber_large {n k t : ℕ} (ht : 1 ≤ t) (hk5 : 5 ≤ k)
    (hk : max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1)
    (hn : k + 5 + Nat.log 2 t ≤ n) :
    walkExtremalNumber n k (t + 1) = SimpleGraph.turanNumber n k := by
  refine le_antisymm ((walkExtremalNumber_le_iff (.inl (by omega))).mpr fun D hfree ↦ ?_)
    (turanNumber_le_walkExtremalNumber n (by omega) (by omega))
  by_cases harc : SimpleGraph.turanNumber n k ≤ D.arcCount
  · have hbal := isBalancedBlowupTT_of_isWalkFamilyFree_large ht hk5 hk
      (by simpa [Fintype.card_fin] using hn) hfree (by simpa [Fintype.card_fin] using harc)
    simpa [Fintype.card_fin] using hbal.arcCount_eq_turanNumber.le
  · omega

/-- Unified large-order extremal characterization: for `1 ≤ t`, `5 ≤ k`,
`max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1`, and `n ≥ k + 5 + Nat.log 2 t`,
`D ∈ EX(n, \mathscr{F}_{k, t+1})` if and only if `D` is a balanced blow-up of `TT_k`. -/
theorem isWalkExtremal_iff_isBalancedBlowupTT_large {V : Type*} [Fintype V] {D : Digraph V}
    {k t : ℕ} (ht : 1 ≤ t) (hk5 : 5 ≤ k)
    (hk : max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1)
    (hn : k + 5 + Nat.log 2 t ≤ Fintype.card V) :
    IsWalkExtremal D k (t + 1) ↔ IsBalancedBlowupTT D k := by
  have hex := walkExtremalNumber_eq_turanNumber_large ht hk5 hk hn
  constructor
  · rintro ⟨hfree, harc⟩
    have hge : SimpleGraph.turanNumber (Fintype.card V) k ≤ D.arcCount := by
      rw [harc, hex]
    exact isBalancedBlowupTT_of_isWalkFamilyFree_large ht hk5 hk hn hfree hge
  · intro hbal
    exact hbal.isWalkExtremal_of_le (by omega) hex.le

/-- Large-order extremal characterization under the improved threshold: for `1 ≤ t`,
`max (2 * t + 1) (2 * aHalf t + 3) ≤ k`, and `k + 5 + Nat.log 2 t ≤ Fintype.card V`, a finite
digraph `D` belongs to `EX(n, \mathscr{F}_{k, t+1})` if and only if `D` is a balanced blow-up of
`TT_k`. -/
theorem isWalkExtremal_iff_isBalancedBlowupTT_of_max {V : Type*} [Fintype V] {D : Digraph V}
    {k t : ℕ} (ht : 1 ≤ t) (hk : max (2 * t + 1) (2 * aHalf t + 3) ≤ k)
    (hn : k + 5 + Nat.log 2 t ≤ Fintype.card V) :
    IsWalkExtremal D k (t + 1) ↔ IsBalancedBlowupTT D k := by
  have ha3 := three_le_aHalf ht
  have hk5 : 5 ≤ k := by
    have := le_max_right (2 * t + 1) (2 * aHalf t + 3)
    omega
  exact isWalkExtremal_iff_isBalancedBlowupTT_large ht hk5 (.inl hk) hn

/-- Large-order extremal characterization under the linear threshold: for `1 ≤ t`, `6 * t + 1 ≤ k`,
and `k + 5 + Nat.log 2 t ≤ Fintype.card V`, a finite digraph `D` belongs to
`EX(n, \mathscr{F}_{k, t+1})` if and only if `D` is a balanced blow-up of `TT_k`. -/
theorem isWalkExtremal_iff_isBalancedBlowupTT_of_six_mul_add_one {V : Type*} [Fintype V]
    {D : Digraph V} {k t : ℕ} (ht : 1 ≤ t) (hk : 6 * t + 1 ≤ k)
    (hn : k + 5 + Nat.log 2 t ≤ Fintype.card V) :
    IsWalkExtremal D k (t + 1) ↔ IsBalancedBlowupTT D k := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · exact isWalkExtremal_iff_isBalancedBlowupTT_large le_rfl (by omega) (.inr rfl) hn
  · have hmax : max (2 * t + 1) (2 * aHalf t + 3) ≤ k :=
      (max_le (by omega) (two_mul_aHalf_add_three_le_six_mul_add_one ht2)).trans hk
    exact isWalkExtremal_iff_isBalancedBlowupTT_of_max ht hmax hn

end MainLargeOrderTheorems

section NonVacuity

/-- Intended-domain witness for `isWalkExtremal_iff_isBalancedBlowupTT_of_max` at `t = 2`, `k = 9`,
`n = 15`: `turanDigraph 15 9` satisfies all hypotheses and is both `\mathscr{F}_{9, 3}`-extremal
and a balanced blow-up of `TT_9`. -/
theorem exists_fin_fifteen_extremal_large_t_two :
    ∃ D : Digraph (Fin 15),
      max (2 * 2 + 1) (2 * aHalf 2 + 3) ≤ 9 ∧ 9 + 5 + Nat.log 2 2 ≤ Fintype.card (Fin 15) ∧
      IsWalkExtremal D 9 (2 + 1) ∧ IsBalancedBlowupTT D 9 := by
  have ha2 : aHalf 2 = 3 := by
    refine le_antisymm ?_ (three_le_aHalf (by decide))
    exact (aHalf_le_iff (by decide : 1 ≤ 3)).mpr (by decide)
  have hmax : max (2 * 2 + 1) (2 * aHalf 2 + 3) ≤ 9 := by omega
  have hlog : Nat.log 2 2 = 1 := by decide
  have hn : 9 + 5 + Nat.log 2 2 ≤ Fintype.card (Fin 15) := by
    rw [Fintype.card_fin, hlog]
  let D : Digraph (Fin 15) := turanDigraph 15 9
  have hbal : IsBalancedBlowupTT D 9 := isBalancedBlowupTT_turanDigraph 15 (by decide)
  have hExt : IsWalkExtremal D 9 (2 + 1) :=
    (isWalkExtremal_iff_isBalancedBlowupTT_of_max (by decide : 1 ≤ 2) hmax hn).mpr hbal
  exact ⟨D, hmax, hn, hExt, hbal⟩

end NonVacuity

end Papers.arxiv_2106_00212
