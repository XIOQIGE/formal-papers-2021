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

public import Papers.arxiv_2106_00212.MainBound

/-!
# Large-Order Base Case and Turán Counting (`arXiv:2106.00212`)

This module develops the exact Turán increment and base-order identities, the unordered-pair
missing-arc accounting identity, and the cyclic and acyclic base-case characterizations at order
`n₀ = k + 5 + Nat.log 2 t` needed for Theorem `\ref{th3}`, its sharpened form, and `k = 5, 6` at
`t = 1`.

## Main declarations

- `turanNumber_add_one`, `turanNumber_add_le_eq`: exact Turán increment
  `T(n + 1, k) = T(n, k) + (n - n / k)` and base formula `T(k + r, k) = (k + r).choose 2 - r`
  for `r ≤ k`
- `isBalancedBlowupTT_of_strictOrder_of_turanNumber_le`: algebraic convexity
  characterization showing that any digraph with strictly `Fin k`-increasing adjacency and at least
  `turanNumber n k` arcs is a balanced blow-up of `TT_k`
- `isAcyclic_base_of_isWalkFamilyFree`: cyclic elimination at the base order
  `n₀ = k + 5 + Nat.log 2 t` showing that `\mathscr{F}_{k, t+1}`-free digraphs with at least
  `SimpleGraph.turanNumber n₀ k` arcs are acyclic

## Source correspondence

- `main.tex`:
  - Section 1 (``, lines 84–99): `turanNumber_add_one`,
    `turanNumber_add_le_eq`, `isAcyclic_base_of_isWalkFamilyFree`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_00212

open Finset Function Digraph

section TuranArithmetic

/-- Exact one-step Turán increment: for `0 < k`,
`SimpleGraph.turanNumber (n + 1) k = SimpleGraph.turanNumber n k + (n - n / k)`. -/
theorem turanNumber_add_one (n : ℕ) {k : ℕ} (hk : 0 < k) :
    SimpleGraph.turanNumber (n + 1) k = SimpleGraph.turanNumber n k + (n - n / k) := by
  let T := SimpleGraph.turanGraph (n + 1) k
  let x : Fin (n + 1) := Fin.last n
  have hiso : T.induce {x}ᶜ ≃g SimpleGraph.turanGraph n k :=
    { toFun := fun v ↦ ⟨v.1.1, by
        have hlt := v.1.2
        have hne : v.1.1 ≠ n := fun h ↦ v.2 (Fin.ext h)
        omega⟩
      invFun := fun v ↦ ⟨v.castSucc, fun h ↦ by
        have hv := congrArg Fin.val h
        simp [x] at hv
        omega⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Fin.ext rfl
      map_rel_iff' := by
        intro a b
        simp [T, SimpleGraph.turanGraph_adj] }
  have hsub_eq : SimpleGraph.turanNumber n k = T.edgeFinset.card - T.degree x := by
    change (SimpleGraph.turanGraph n k).edgeFinset.card = _
    rw [← hiso.card_edgeFinset_eq, T.card_edgeFinset_induce_compl_singleton x,
      T.card_edgeFinset_deleteIncidenceSet x]
  have hdeg_eq : T.degree x = n - n / k := by
    rw [← T.card_neighborFinset_eq_degree]
    have hcomp : (T.neighborFinset x).card +
        (Finset.univ.filter (fun v : Fin (n + 1) ↦ v.1 % k = n % k)).card = n + 1 := by
      have h1 : T.neighborFinset x =
          Finset.univ.filter (fun v : Fin (n + 1) ↦ ¬ v.1 % k = n % k) := by
        ext v
        simp [T, SimpleGraph.turanGraph_adj, x, ne_comm]
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (n + 1))))
        (p := fun v : Fin (n + 1) ↦ v.1 % k = n % k)
      simp only [Finset.card_univ, Fintype.card_fin] at hadd
      rw [h1]
      omega
    have hnon :
        (Finset.univ.filter (fun v : Fin (n + 1) ↦ v.1 % k = n % k)).card = n / k + 1 := by
      have hx_mem : x ∈ Finset.univ.filter (fun v : Fin (n + 1) ↦ v.1 % k = n % k) := by
        simp [x]
      rw [← Finset.insert_erase hx_mem, Finset.card_insert_of_notMem (Finset.notMem_erase _ _)]
      congr 1
      rw [← Fintype.card_fin (n / k), ← Finset.card_univ]
      refine Finset.card_bij (fun (v : Fin (n + 1)) hv ↦ ⟨v.1 / k, by
        have hv_ne : v.1 ≠ n := fun h ↦ (Finset.mem_erase.mp hv).1 (Fin.ext h)
        have hv_mod := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
        have hv_lt : v.1 < n := by omega
        have h1 := Nat.div_add_mod v.1 k
        have h2 := Nat.div_add_mod n k
        nlinarith⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro v₁ hv₁ v₂ hv₂ hEq
        have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hv₁).2).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hv₂).2).2
        have hdiv : v₁.1 / k = v₂.1 / k := congrArg Fin.val hEq
        exact Fin.ext (calc
          v₁.1 = k * (v₁.1 / k) + v₁.1 % k := (Nat.div_add_mod _ _).symm
          _ = k * (v₂.1 / k) + v₂.1 % k := by rw [hdiv, h1, h2]
          _ = v₂.1 := Nat.div_add_mod _ _)
      · intro q _
        let val := q.1 * k + n % k
        have hmod : n % k < k := Nat.mod_lt n hk
        have hval_lt : val < n := by
          have h1 := Nat.mul_le_mul_right k q.2
          have h2 := Nat.div_add_mod n k
          dsimp only [val]
          nlinarith
        refine ⟨⟨val, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ by
          have hv := congrArg Fin.val h
          simp [x] at hv
          omega, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [val]⟩⟩, Fin.ext (by
            dsimp only [val]
            rw [mul_comm q.1 k, Nat.mul_add_div hk, Nat.div_eq_of_lt hmod, add_zero])⟩
    omega
  have hdeg_le : T.degree x ≤ T.edgeFinset.card := by
    rw [← T.card_incidenceFinset_eq_degree]
    exact Finset.card_le_card (T.incidenceFinset_subset x)
  dsimp only [SimpleGraph.turanNumber] at hsub_eq ⊢
  dsimp only [T] at hsub_eq hdeg_eq hdeg_le
  omega

/-- Exact Turán number when `r ≤ k` and `0 < k`:
`SimpleGraph.turanNumber (k + r) k = (k + r).choose 2 - r`. -/
theorem turanNumber_add_le_eq {r k : ℕ} (hk : 0 < k) (hr : r ≤ k) :
    SimpleGraph.turanNumber (k + r) k = (k + r).choose 2 - r := by
  induction r with
  | zero =>
    rw [add_zero, Nat.sub_zero, SimpleGraph.turanNumber_eq, Nat.mod_self]
    simp only [Nat.zero_pow (by decide : 0 < 2), Nat.sub_zero]
    have hdvd : 2 * k ∣ k ^ 2 * (k - 1) := by
      obtain ⟨m, hm⟩ := Nat.even_mul_pred_self k
      refine ⟨m, ?_⟩
      calc
        k ^ 2 * (k - 1) = k * (k * (k - 1)) := by ring
        _ = k * (m + m) := by rw [hm]
        _ = 2 * k * m := by ring
    have hmul : 2 * ((k ^ 2 * (k - 1)) / (2 * k)) = k * (k - 1) := by
      have hc := Nat.div_mul_cancel hdvd
      nlinarith
    have hch : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    have h0 : (0 : ℕ).choose 2 = 0 := rfl
    omega
  | succ r ih =>
    have hih := ih (by omega)
    rw [← add_assoc, turanNumber_add_one (k + r) hk, hih]
    have hdiv : (k + r) / k = 1 := by
      rw [add_comm, Nat.add_div_right _ hk, Nat.div_eq_of_lt (by omega)]
    have hchoose : (k + r + 1).choose 2 = (k + r).choose 2 + (k + r) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hle : r ≤ (k + r).choose 2 := by
      have hle_sum : r * 2 ≤ (k + r) * (k + r - 1) := by
        rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hrpos
        · simp
        · have h1 : 2 ≤ k + r - 1 := by omega
          have h2 : r ≤ k + r := by omega
          nlinarith
      rw [Nat.choose_two_right]
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hle_sum
    omega

/-- Any integer-valued balance test shows that a strict `Fin k`-layered digraph with at least
`turanNumber n k` arcs is a balanced blow-up of `TT_k`. -/
theorem isBalancedBlowupTT_of_strictOrder_of_turanNumber_le {V : Type*} [Fintype V]
    {D : Digraph V} {k : ℕ} (hk : 0 < k) (c : V → Fin k)
    (hstrict : ∀ u v : V, D.Adj u v → c u < c v)
    (harc : SimpleGraph.turanNumber (Fintype.card V) k ≤ D.arcCount) :
    IsBalancedBlowupTT D k := by
  classical
  let n := Fintype.card V
  let s : Fin k → ℕ := fun i ↦ #{v : V | c v = i}
  have hs_sum : ∑ i : Fin k, s i = n := by
    dsimp only [s, n]
    exact (Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ)
      (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm
  let A_all : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ c p.1 < c p.2
  have harc_sub : (Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2) ⊆ A_all := fun p hp ↦
    mem_filter.mpr ⟨mem_univ p, hstrict p.1 p.2 (mem_filter.mp hp).2⟩
  have hA_card : #A_all = ∑ i : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j),
      s i * s j := by
    have hbij : A_all = (Finset.univ : Finset (Fin k)).biUnion fun i ↦
        (Finset.univ.filter (fun j : Fin k ↦ i < j)).biUnion fun j ↦
          (Finset.univ.filter fun u : V ↦ c u = i) ×ˢ
            (Finset.univ.filter fun v : V ↦ c v = j) := by
      ext ⟨u, v⟩
      simp only [A_all, mem_biUnion, mem_filter, mem_univ, true_and, mem_product]
      exact ⟨fun h ↦ ⟨c u, c v, h, rfl, rfl⟩, fun ⟨i, j, hij, hu, hv⟩ ↦ hu ▸ hv ▸ hij⟩
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.card_product]
      · intro j₁ _ j₂ _ hne
        exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
          hne ((mem_filter.mp (mem_product.mp hp₁).2).2.symm.trans
            (mem_filter.mp (mem_product.mp hp₂).2).2)
    · intro i₁ _ i₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
        rcases mem_biUnion.mp hp₁ with ⟨_, _, h1⟩
        rcases mem_biUnion.mp hp₂ with ⟨_, _, h2⟩
        exact hne ((mem_filter.mp (mem_product.mp h1).1).2.symm.trans
          (mem_filter.mp (mem_product.mp h2).1).2)
  have hsq_id : 2 * #A_all + ∑ i : Fin k, s i ^ 2 = n ^ 2 := by
    let U : Finset (V × V) := Finset.univ ×ˢ Finset.univ
    let B_all := Finset.univ.filter fun p : V × V ↦ c p.2 < c p.1
    let C_all := Finset.univ.filter fun p : V × V ↦ c p.1 = c p.2
    have hAB : #A_all = #B_all :=
      Finset.card_bij (fun p _ ↦ p.swap)
        (fun p hp ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h ↦ Prod.swap_injective h)
        (fun p hp ↦ ⟨p.swap, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩, rfl⟩)
    have hC : ∑ i : Fin k, s i ^ 2 = #C_all := by
      have hC_eq : C_all = (Finset.univ : Finset (Fin k)).biUnion fun i ↦
          (Finset.univ.filter fun u : V ↦ c u = i) ×ˢ
            (Finset.univ.filter fun v : V ↦ c v = i) := by
        ext ⟨u, v⟩
        simp only [C_all, mem_biUnion, mem_filter, mem_univ, true_and, mem_product]
        exact ⟨fun h ↦ ⟨c u, rfl, h.symm⟩, fun ⟨i, h1, h2⟩ ↦ h1.trans h2.symm⟩
      rw [hC_eq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_product, sq]
      · intro i₁ _ i₂ _ hne
        exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
          hne ((mem_filter.mp (mem_product.mp hp₁).1).2.symm.trans
            (mem_filter.mp (mem_product.mp hp₂).1).2)
    have hdisjAB : Disjoint A_all B_all :=
      Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ lt_asymm h1 h2
    have hdisjABC : Disjoint (A_all ∪ B_all) C_all :=
      Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        rcases mem_union.mp h1 with h | h
        · exact (mem_filter.mp h).2.ne (mem_filter.mp h2).2
        · exact (mem_filter.mp h).2.ne' (mem_filter.mp h2).2
    have hunion : (A_all ∪ B_all) ∪ C_all = U := by
      ext p
      simp only [A_all, B_all, C_all, U, mem_union, mem_filter, mem_univ, mem_product, true_and]
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      rcases lt_trichotomy (c p.1) (c p.2) with h | h | h <;> tauto
    have hU : #U = n ^ 2 := by rw [Finset.card_product, Finset.card_univ, sq]
    rw [hC, two_mul]
    have hsum_all : #A_all + #B_all + #C_all = #U := by
      rw [← Finset.card_union_of_disjoint hdisjAB, ← Finset.card_union_of_disjoint hdisjABC, hunion]
    omega
  let T_d := turanDigraph n k
  have hT_bal := isBalancedBlowupTT_turanDigraph n hk
  have hT_arc : T_d.arcCount = SimpleGraph.turanNumber n k := by
    simpa [T_d, Fintype.card_fin] using hT_bal.arcCount_eq_turanNumber
  let t_sz : Fin k → ℕ := fun i ↦ #{x : Fin n | x.val % k = i.val}
  have ht_sum : ∑ i : Fin k, t_sz i = n := by
    let c₀ : Fin n → Fin k := fun x ↦ ⟨x.val % k, Nat.mod_lt _ hk⟩
    have := (Finset.card_eq_sum_card_fiberwise (f := c₀) (s := Finset.univ)
      (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm
    simpa [t_sz, c₀, Fin.ext_iff, Fintype.card_fin] using this
  have ht_range : ∀ i : Fin k, t_sz i = n / k ∨ t_sz i = n / k + 1 := by
    intro i
    by_contra hnot
    have hne1 : t_sz i ≠ n / k := fun h ↦ hnot (.inl h)
    have hne2 : t_sz i ≠ n / k + 1 := fun h ↦ hnot (.inr h)
    have hbal : ∀ a b : Fin k, t_sz a ≤ t_sz b + 1 := by
      have h1 : ∀ j : Fin k, #{x : Fin n | x.val % k = j.val} =
          if j.val < n % k then n / k + 1 else n / k := by
        intro j
        let q := n / k; let r := n % k
        have hdiv : k * q + r = n := Nat.div_add_mod n k
        let m := if j.val < r then q + 1 else q
        change #{x : Fin n | x.val % k = j.val} = m
        refine (Finset.card_bij (t := (Finset.univ : Finset (Fin m)))
          (fun (x : Fin n) hx ↦ (⟨x.val / k, by
            have hm : x.val % k = j.val := (mem_filter.mp hx).2
            have hdivx : k * (x.val / k) + j.val = x.val := hm ▸ Nat.div_add_mod x.val k
            have hxlt : x.val < k * q + r := hdiv.symm ▸ x.isLt
            have hrk : r < k := Nat.mod_lt n hk
            dsimp only [m]
            split_ifs with hjr
            · by_contra hge
              have hmul : k * (q + 1) ≤ k * (x.val / k) := Nat.mul_le_mul_left k (by omega)
              nlinarith
            · by_contra hge
              have hmul : k * q ≤ k * (x.val / k) := Nat.mul_le_mul_left k (by omega)
              nlinarith⟩ : Fin m))
          (fun _ _ ↦ mem_univ _)
          (fun x₁ hx₁ x₂ hx₂ h ↦ Fin.ext (by
            have hm₁ : x₁.val % k = j.val := (mem_filter.mp hx₁).2
            have hm₂ : x₂.val % k = j.val := (mem_filter.mp hx₂).2
            have hd := congrArg Fin.val h
            nlinarith [Nat.div_add_mod x₁.val k, Nat.div_add_mod x₂.val k]))
          (fun (t : Fin m) _ ↦ by
            have hlt : k * t.val + j.val < n := by
              have htlt := t.isLt
              dsimp only [m] at htlt
              split_ifs at htlt with hjr
              · nlinarith [Nat.div_add_mod n k, j.isLt]
              · have := Nat.le_of_not_lt hjr; nlinarith [Nat.div_add_mod n k, j.isLt]
            refine ⟨⟨k * t.val + j.val, hlt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.ext ?_⟩
            · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
            · simp only [Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, add_zero])).trans
          (Finset.card_fin m)
      intro a b
      have hi_eq := h1 a
      have hj_eq := h1 b
      dsimp only [t_sz] at *; split_ifs at hi_eq hj_eq <;> omega
    rcases lt_or_gt_of_ne hne1 with hlt | hgt
    · have : ∀ j, t_sz j ≤ n / k := fun j ↦ by have := hbal j i; omega
      have hsum_lt : ∑ j : Fin k, t_sz j < k * (n / k) := by
        calc
          ∑ j : Fin k, t_sz j < ∑ _j : Fin k, (n / k) :=
            Finset.sum_lt_sum (fun j _ ↦ this j) ⟨i, mem_univ i, hlt⟩
          _ = k * (n / k) := by simp
      have := Nat.div_add_mod n k
      omega
    · have : n / k + 2 ≤ t_sz i := by omega
      have hall : ∀ j, n / k + 1 ≤ t_sz j := fun j ↦ by have := hbal i j; omega
      have hsum_gt : k * (n / k + 1) ≤ ∑ j : Fin k, t_sz j := by
        calc
          k * (n / k + 1) = ∑ _j : Fin k, (n / k + 1) := by simp
          _ ≤ ∑ j : Fin k, t_sz j := Finset.sum_le_sum fun j _ ↦ hall j
      have := Nat.div_add_mod n k
      have := Nat.mod_lt n hk
      nlinarith
  have hT_sq : 2 * SimpleGraph.turanNumber n k + ∑ i : Fin k, t_sz i ^ 2 = n ^ 2 := by
    let B_all := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.val % k < p.2.val % k
    have hB_eq : #B_all = SimpleGraph.turanNumber n k := by
      rw [← hT_arc, T_d.arcCount_eq_card_filter]; rfl
    let C_all := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.val % k = p.2.val % k
    let R_all := Finset.univ.filter fun p : Fin n × Fin n ↦ p.2.val % k < p.1.val % k
    have hBR : #B_all = #R_all :=
      Finset.card_bij (fun p _ ↦ p.swap)
        (fun p hp ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h ↦ Prod.swap_injective h)
        (fun p hp ↦ ⟨p.swap, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩, rfl⟩)
    have hC : ∑ i : Fin k, t_sz i ^ 2 = #C_all := by
      have hC_eq : C_all = (Finset.univ : Finset (Fin k)).biUnion fun i ↦
          (Finset.univ.filter fun x : Fin n ↦ x.val % k = i.val) ×ˢ
            (Finset.univ.filter fun y : Fin n ↦ y.val % k = i.val) := by
        ext ⟨x, y⟩
        simp only [C_all, mem_biUnion, mem_filter, mem_univ, true_and, mem_product]
        refine ⟨fun h ↦ ⟨⟨x.val % k, Nat.mod_lt _ hk⟩, rfl, h.symm⟩, ?_⟩
        rintro ⟨i, hx, hy⟩
        exact hx.trans hy.symm
      rw [hC_eq, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_product, sq]
      · intro i₁ _ i₂ _ hne
        exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
          hne (Fin.ext ((mem_filter.mp (mem_product.mp hp₁).1).2.symm.trans
            (mem_filter.mp (mem_product.mp hp₂).1).2))
    have hdisjBR : Disjoint B_all R_all :=
      Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ lt_asymm h1 h2
    have hdisjBRC : Disjoint (B_all ∪ R_all) C_all :=
      Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        rcases mem_union.mp h1 with h | h
        · exact (mem_filter.mp h).2.ne (mem_filter.mp h2).2
        · exact (mem_filter.mp h).2.ne' (mem_filter.mp h2).2
    have hunion : (B_all ∪ R_all) ∪ C_all = Finset.univ ×ˢ Finset.univ := by
      ext p
      simp only [B_all, R_all, C_all, mem_union, mem_filter, mem_univ, mem_product, true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ by
        rcases lt_trichotomy (p.1.val % k) (p.2.val % k) with h | h | h <;> tauto⟩
    have hU : #(Finset.univ ×ˢ Finset.univ : Finset (Fin n × Fin n)) = n ^ 2 := by
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, sq]
    rw [← hB_eq, hC]
    have hsum_all : #B_all + #R_all + #C_all = n ^ 2 := by
      rw [← Finset.card_union_of_disjoint hdisjBR, ← Finset.card_union_of_disjoint hdisjBRC,
        hunion, hU]
    omega
  have hD_le_A : D.arcCount ≤ #A_all := by
    rw [D.arcCount_eq_card_filter]
    exact Finset.card_le_card harc_sub
  have hsq_le : ∑ i : Fin k, t_sz i ^ 2 ≤ ∑ i : Fin k, s i ^ 2 := by
    let q : ℤ := ↑(n / k)
    have hquad_nonneg (m : ℕ) : (0 : ℤ) ≤ (↑m - q) * (↑m - (q + 1)) := by
      rcases le_or_gt (↑m : ℤ) q with hm | hm
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by omega)
    have hsum_z : (∑ i : Fin k, (↑(t_sz i) : ℤ) ^ 2) ≤ ∑ i : Fin k, (↑(s i) : ℤ) ^ 2 := by
      have hid (f : Fin k → ℕ) (hf : ∑ i : Fin k, f i = n) :
          ∑ i : Fin k, (↑(f i) - q) * (↑(f i) - (q + 1)) =
            (∑ i : Fin k, (↑(f i) : ℤ) ^ 2) - (2 * q + 1) * ↑n + ↑k * (q * (q + 1)) := by
        have hf' : (∑ i : Fin k, (↑(f i) : ℤ)) = ↑n := by exact_mod_cast hf
        calc
          ∑ i : Fin k, (↑(f i) - q) * (↑(f i) - (q + 1))
              = ∑ i : Fin k, ((↑(f i) : ℤ) ^ 2 - (2 * q + 1) * ↑(f i) + q * (q + 1)) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
          _ = (∑ i : Fin k, (↑(f i) : ℤ) ^ 2) - (2 * q + 1) * ∑ i : Fin k, (↑(f i) : ℤ) +
                ∑ _i : Fin k, q * (q + 1) := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = (∑ i : Fin k, (↑(f i) : ℤ) ^ 2) - (2 * q + 1) * ↑n + ↑k * (q * (q + 1)) := by
                rw [hf', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hnonneg_sum : (0 : ℤ) ≤ ∑ i : Fin k, (↑(s i) - q) * (↑(s i) - (q + 1)) :=
        Finset.sum_nonneg fun i _ ↦ hquad_nonneg (s i)
      have hzero_sum : ∑ i : Fin k, (↑(t_sz i) - q) * (↑(t_sz i) - (q + 1)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rcases ht_range i with h | h <;> simp [h, q]
      rw [hid s hs_sum] at hnonneg_sum
      rw [hid t_sz ht_sum] at hzero_sum
      linarith
    exact_mod_cast hsum_z
  have harc' : SimpleGraph.turanNumber n k ≤ D.arcCount := harc
  have hsq_eq : ∑ i : Fin k, s i ^ 2 = ∑ i : Fin k, t_sz i ^ 2 := by omega
  have hA_eq : D.arcCount = #A_all := by omega
  have hs_range : ∀ i : Fin k, s i = n / k ∨ s i = n / k + 1 := by
    let q : ℤ := ↑(n / k)
    have hquad_nonneg (m : ℕ) : (0 : ℤ) ≤ (↑m - q) * (↑m - (q + 1)) := by
      rcases le_or_gt (↑m : ℤ) q with hm | hm
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by omega)
    have hsum_zero : ∑ i : Fin k, (↑(s i) - q) * (↑(s i) - (q + 1)) = 0 := by
      have hid (f : Fin k → ℕ) (hf : ∑ i : Fin k, f i = n) :
          ∑ i : Fin k, (↑(f i) - q) * (↑(f i) - (q + 1)) =
            (∑ i : Fin k, (↑(f i) : ℤ) ^ 2) - (2 * q + 1) * ↑n + ↑k * (q * (q + 1)) := by
        have hf' : (∑ i : Fin k, (↑(f i) : ℤ)) = ↑n := by exact_mod_cast hf
        calc
          ∑ i : Fin k, (↑(f i) - q) * (↑(f i) - (q + 1))
              = ∑ i : Fin k, ((↑(f i) : ℤ) ^ 2 - (2 * q + 1) * ↑(f i) + q * (q + 1)) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
          _ = (∑ i : Fin k, (↑(f i) : ℤ) ^ 2) - (2 * q + 1) * ∑ i : Fin k, (↑(f i) : ℤ) +
                ∑ _i : Fin k, q * (q + 1) := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = (∑ i : Fin k, (↑(f i) : ℤ) ^ 2) - (2 * q + 1) * ↑n + ↑k * (q * (q + 1)) := by
                rw [hf', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h0 : ∑ i : Fin k, (↑(t_sz i) - q) * (↑(t_sz i) - (q + 1)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rcases ht_range i with h | h <;> simp [h, q]
      have hsq_z : (∑ i : Fin k, (↑(s i) : ℤ) ^ 2) = ∑ i : Fin k, (↑(t_sz i) : ℤ) ^ 2 := by
        exact_mod_cast hsq_eq
      rw [hid s hs_sum, hid t_sz ht_sum, hsq_z] at *
      linarith
    have heach := Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hquad_nonneg (s i)) |>.mp hsum_zero
    intro i
    have hmul0 := mul_eq_zero.mp (heach i (mem_univ i))
    rcases hmul0 with h1 | h2
    · left; exact_mod_cast (by linarith : (↑(s i) : ℤ) = ↑(n / k))
    · right; exact_mod_cast (by linarith : (↑(s i) : ℤ) = ↑(n / k) + 1)
  have harc_eq : Finset.univ.filter (fun p : V × V ↦ D.Adj p.1 p.2) = A_all := by
    refine Finset.eq_of_subset_of_card_le harc_sub ?_
    rw [← D.arcCount_eq_card_filter, hA_eq]
  refine ⟨c, fun _ ↦ Set.toFinite _, fun i j ↦ ?_, fun u v ↦ ⟨hstrict u v, fun hlt ↦ ?_⟩⟩
  · have hncard (a : Fin k) : ({v : V | c v = a}).ncard = s a := by
      have heq : (↑(Finset.univ.filter fun v : V ↦ c v = a) : Set V) = {v : V | c v = a} := by
        ext; simp
      rw [← heq, Set.ncard_coe_finset]
    rw [hncard i, hncard j]
    rcases hs_range i with hi | hi <;> rcases hs_range j with hj | hj <;> omega
  · have hp : (u, v) ∈ A_all := mem_filter.mpr ⟨mem_univ _, hlt⟩
    rw [← harc_eq] at hp
    exact (mem_filter.mp hp).2

end TuranArithmetic

section PairCounting

private def isMissingPair {V : Type*} (D : Digraph V) (P : Finset V) : Prop :=
  #P = 2 ∧ ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ¬ D.Adj a b

private def isTwoCyclePair {V : Type*} (D : Digraph V) (P : Finset V) : Prop :=
  #P = 2 ∧ ∀ a ∈ P, ∀ b ∈ P, a ≠ b → D.Adj a b

private noncomputable def missPairs {V : Type*} [Fintype V] (D : Digraph V) : Finset (Finset V) :=
  by classical exact (Finset.univ : Finset V).powersetCard 2 |>.filter (isMissingPair D)

private noncomputable def twoCyclePairs {V : Type*} [Fintype V] (D : Digraph V) :
    Finset (Finset V) :=
  by classical exact (Finset.univ : Finset V).powersetCard 2 |>.filter (isTwoCyclePair D)

private lemma mem_missPairs {V : Type*} [Fintype V] {D : Digraph V} {P : Finset V} :
    P ∈ missPairs D ↔ #P = 2 ∧ ∀ a ∈ P, ∀ b ∈ P, a ≠ b → ¬ D.Adj a b := by
  classical
  rw [missPairs, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨Finset.subset_univ P, h.1⟩, h⟩⟩

private lemma mem_twoCyclePairs {V : Type*} [Fintype V] {D : Digraph V} {P : Finset V} :
    P ∈ twoCyclePairs D ↔ #P = 2 ∧ ∀ a ∈ P, ∀ b ∈ P, a ≠ b → D.Adj a b := by
  classical
  rw [twoCyclePairs, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨Finset.subset_univ P, h.1⟩, h⟩⟩

private lemma pair_adj_decomp {V : Type*} [Fintype V] (D : Digraph V) :
    D.arcCount + #(missPairs D) =
      (Fintype.card V).choose 2 + loopCount D + #(twoCyclePairs D) := by
  classical
  let pairs := (Finset.univ : Finset V).powersetCard 2
  let pairArcs (P : Finset V) : ℕ :=
    #{p : V × V | p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset V) = P ∧ D.Adj p.1 p.2}
  have hsum_arcs : ∑ P ∈ pairs, pairArcs P = D.arcCount - loopCount D := by
    let E := (Finset.univ : Finset (V × V)).filter fun p : V × V ↦ p.1 ≠ p.2 ∧ D.Adj p.1 p.2
    have hE_eq : #E = D.arcCount - loopCount D := by
      let L := (Finset.univ : Finset (V × V)).filter fun p : V × V ↦ p.1 = p.2 ∧ D.Adj p.1 p.2
      have hdisj : Disjoint E L := Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ h1.1 h2.1
      have hunion : E ∪ L = Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2 := by
        ext p
        simp only [E, L, mem_union, mem_filter, mem_univ, true_and]
        tauto
      have hL_card : #L = loopCount D := by
        have heq_set : (↑(Finset.univ.filter fun u : V ↦ D.Adj u u) : Set V) =
            {u : V | D.Adj u u} := by ext; simp
        rw [loopCount_def D, ← heq_set, Set.ncard_coe_finset]
        exact Finset.card_bij (fun p _ ↦ p.1)
          (fun p hp ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2.1 ▸
            (mem_filter.mp hp).2.2⟩)
          (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h
            (((mem_filter.mp hp₁).2.1.symm.trans h).trans (mem_filter.mp hp₂).2.1))
          (fun u hu ↦ ⟨(u, u), mem_filter.mpr ⟨mem_univ _, rfl, (mem_filter.mp hu).2⟩, rfl⟩)
      have hU := D.arcCount_eq_card_filter
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hL_card] at hU
      omega
    have hfiber : E = pairs.biUnion fun P ↦
        Finset.univ.filter fun p : V × V ↦
          p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset V) = P ∧ D.Adj p.1 p.2 := by
      ext p
      simp only [E, pairs, mem_biUnion, mem_powersetCard, subset_univ, true_and, mem_filter,
        mem_univ]
      refine ⟨fun ⟨hne, hadj⟩ ↦ ⟨{p.1, p.2}, Finset.card_pair hne, hne, rfl, hadj⟩, ?_⟩
      rintro ⟨_, _, hne, _, hadj⟩
      exact ⟨hne, hadj⟩
    rw [← hE_eq, hfiber, Finset.card_biUnion]
    intro P₁ _ P₂ _ hne
    exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      hne ((mem_filter.mp hp₁).2.2.1.symm.trans (mem_filter.mp hp₂).2.2.1)
  have hpt (P : Finset V) (hP : P ∈ pairs) :
      pairArcs P + (if isMissingPair D P then 1 else 0) =
        1 + (if isTwoCyclePair D P then 1 else 0) := by
    obtain ⟨a, b, hab, hP_eq⟩ := Finset.card_eq_two.mp (mem_powersetCard.mp hP).2
    have hpairs : Finset.univ.filter
        (fun p : V × V ↦ p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset V) = P) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.ext_iff, hP_eq]
      constructor
      · rintro ⟨hxy, heq⟩
        have hx : x ∈ ({a, b} : Finset V) := heq ▸ mem_insert_self x {y}
        have hy : y ∈ ({a, b} : Finset V) := heq ▸ mem_insert_of_mem (mem_singleton_self y)
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
        · exact absurd rfl hxy
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · rw [h1, h2]; exact ⟨hab, rfl⟩
        · rw [h1, h2]; exact ⟨hab.symm, Finset.pair_comm b a⟩
    have hcount : pairArcs P = (if D.Adj a b then 1 else 0) + (if D.Adj b a then 1 else 0) := by
      have hsub : (Finset.univ.filter fun p : V × V ↦
          p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset V) = P ∧ D.Adj p.1 p.2) =
          ({(a, b), (b, a)} : Finset (V × V)).filter fun p ↦ D.Adj p.1 p.2 := by
        rw [← hpairs]
        ext p
        simp only [mem_filter, mem_univ, true_and]
        tauto
      dsimp only [pairArcs]
      rw [hsub]
      have hne_pair : (a, b) ≠ (b, a) := fun h ↦ hab (congrArg Prod.fst h)
      by_cases h1 : D.Adj a b <;> by_cases h2 : D.Adj b a
      · have heq : ({(a, b), (b, a)} : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2) =
            {(a, b), (b, a)} := Finset.filter_true_of_mem fun p hp ↦ by
          rcases mem_insert.mp hp with rfl | hp'
          · exact h1
          · rw [mem_singleton.mp hp']; exact h2
        rw [heq, Finset.card_pair hne_pair, ite_eq_left h1, ite_eq_left h2]
      · have heq : ({(a, b), (b, a)} : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2) =
            {(a, b)} := by
          ext p; simp only [mem_filter, mem_insert, mem_singleton]
          exact ⟨fun ⟨hp, ha⟩ ↦ hp.elim id fun h ↦ absurd (by rw [h] at ha; exact ha) h2,
            fun h ↦ ⟨.inl h, by rw [h]; exact h1⟩⟩
        rw [heq, card_singleton, ite_eq_left h1, ite_eq_right h2]
      · have heq : ({(a, b), (b, a)} : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2) =
            {(b, a)} := by
          ext p; simp only [mem_filter, mem_insert, mem_singleton]
          exact ⟨fun ⟨hp, ha⟩ ↦ hp.elim (fun h ↦ absurd (by rw [h] at ha; exact ha) h1) id,
            fun h ↦ ⟨.inr h, by rw [h]; exact h2⟩⟩
        rw [heq, card_singleton, ite_eq_right h1, ite_eq_left h2]
      · have heq : ({(a, b), (b, a)} : Finset (V × V)).filter (fun p ↦ D.Adj p.1 p.2) = ∅ := by
          ext p; simp only [mem_filter, mem_insert, mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨h, ha⟩
          rcases h with h | h <;> rw [h] at ha <;> [exact h1 ha; exact h2 ha]
        rw [heq, Finset.card_empty, ite_eq_right h1, ite_eq_right h2]
    have hmiss_iff : isMissingPair D P ↔ ¬ D.Adj a b ∧ ¬ D.Adj b a := by
      refine ⟨fun ⟨_, hall⟩ ↦ ⟨hall a (hP_eq ▸ mem_insert_self a {b}) b
          (hP_eq ▸ mem_insert_of_mem (mem_singleton_self b)) hab,
          hall b (hP_eq ▸ mem_insert_of_mem (mem_singleton_self b)) a
            (hP_eq ▸ mem_insert_self a {b}) hab.symm⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(mem_powersetCard.mp hP).2, fun x hx y hy hxy ↦ ?_⟩⟩
      rw [hP_eq] at hx hy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> tauto
    have htwo_iff : isTwoCyclePair D P ↔ D.Adj a b ∧ D.Adj b a := by
      refine ⟨fun ⟨_, hall⟩ ↦ ⟨hall a (hP_eq ▸ mem_insert_self a {b}) b
          (hP_eq ▸ mem_insert_of_mem (mem_singleton_self b)) hab,
          hall b (hP_eq ▸ mem_insert_of_mem (mem_singleton_self b)) a
            (hP_eq ▸ mem_insert_self a {b}) hab.symm⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(mem_powersetCard.mp hP).2, fun x hx y hy hxy ↦ ?_⟩⟩
      rw [hP_eq] at hx hy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> tauto
    rw [hcount]
    by_cases h1 : D.Adj a b <;> by_cases h2 : D.Adj b a <;>
      simp [hmiss_iff, htwo_iff, h1, h2]
  have hsum := Finset.sum_congr rfl hpt
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hpairs_card : #pairs = (Fintype.card V).choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ]
  have hmiss_eq : ∑ x ∈ pairs, (if isMissingPair D x then 1 else 0) = #(missPairs D) := by
    rw [missPairs, Finset.card_filter]
  have htwo_eq : ∑ x ∈ pairs, (if isTwoCyclePair D x then 1 else 0) = #(twoCyclePairs D) := by
    rw [twoCyclePairs, Finset.card_filter]
  rw [hsum_arcs, hpairs_card, hmiss_eq, htwo_eq] at hsum
  have hloop_le : loopCount D ≤ D.arcCount := by
    have heq_set : (↑(Finset.univ.filter fun u : V ↦ D.Adj u u) : Set V) =
        {u : V | D.Adj u u} := by ext; simp
    rw [loopCount_def D, ← heq_set, Set.ncard_coe_finset, D.arcCount_eq_card_filter]
    exact Finset.card_le_card_of_injOn (fun u ↦ (u, u))
      (fun u hu ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩)
      (fun _ _ _ _ h ↦ congrArg Prod.fst h)
  omega

end PairCounting

section CyclicBase

private lemma two_mul_choose_two_base (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]

private lemma two_mul_le_choose_two_add_three (m : ℕ) (hm : 1 ≤ m) :
    2 * m ≤ m.choose 2 + 3 := by
  rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | hm3
  · decide
  · decide
  · have h2 := two_mul_choose_two_base m
    zify [hm] at h2 ⊢
    nlinarith

private lemma two_mul_le_choose_two_add_two (p : ℕ) (hp : 4 ≤ p) :
    2 * p ≤ p.choose 2 + 2 := by
  have h2 := two_mul_choose_two_base p
  zify [show 1 ≤ p by omega] at h2 ⊢
  nlinarith

private def baseLoopCycle {V : Type*} {D : Digraph V} {u : V} (hu : D.Adj u u) :
    D.IndexedCycle 1 where
  vertex _ := u
  injective _ _ _ := Subsingleton.elim _ _
  adj_step _ := hu

private def baseTwoCycle {V : Type*} {D : Digraph V} {u v : V} (hne : u ≠ v)
    (huv : D.Adj u v) (hvu : D.Adj v u) : D.IndexedCycle 2 where
  vertex i := if i = 0 then u else v
  injective a b h := by fin_cases a <;> fin_cases b <;> simp_all [hne.symm]
  adj_step i := by fin_cases i <;> [exact huv; exact hvu]

private lemma base_no_twoCycle_at_loop {V : Type*} {D : Digraph V} {k t : ℕ}
    (hfree : IsWalkFamilyFree D k (t + 1)) (hk : 2 * Nat.clog 2 (t + 1) ≤ k)
    {u v : V} (hu : D.Adj u u) (hne : v ≠ u) : ¬ (D.Adj u v ∧ D.Adj v u) := by
  rintro ⟨huv, hvu⟩
  let C₁ := baseLoopCycle hu
  let C₂ := baseTwoCycle hne.symm huv hvu
  have hneC : IndexedCycle.toDigraph C₁ ≠ IndexedCycle.toDigraph C₂ := by
    intro heq
    have ha : (IndexedCycle.toDigraph C₂).Adj u v := ⟨0, rfl, rfl⟩
    rw [← heq] at ha
    obtain ⟨_, _, hi2⟩ := ha
    exact hne hi2.symm
  exact absurd hfree (not_isWalkFamilyFree_of_joint_indexedCycle le_rfl (by decide) C₁ C₂
    hneC ⟨0, 0, rfl⟩ (by simpa [show Nat.lcm 1 2 = 2 by decide] using hk))

private lemma base_no_arc_between_loops {V : Type*} {D : Digraph V} {k t : ℕ}
    (hfree : IsWalkFamilyFree D k (t + 1)) (hk : t + 1 ≤ k)
    {u v : V} (hne : u ≠ v) (hu : D.Adj u u) (hv : D.Adj v v) :
    ¬ (D.Adj u v ∨ D.Adj v u) := by
  intro hadj
  let C₁ := baseLoopCycle hu
  let C₂ := baseLoopCycle hv
  have hdisj : Disjoint (Set.range C₁.vertex) (Set.range C₂.vertex) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨_, h⟩
    exact hne h.symm
  exact absurd hfree (not_isWalkFamilyFree_of_arc_connected_indexedCycle le_rfl le_rfl C₁ C₂
    (IndexedCycle.toDigraph_ne_of_disjoint le_rfl C₁ C₂ hdisj) ⟨0, 0, hadj⟩
    (by simpa [show Nat.lcm 1 1 = 1 by decide] using hk))

private lemma base_no_twoCycle_other {V : Type*} {D : Digraph V} {k t : ℕ}
    (hfree : IsWalkFamilyFree D k (t + 1)) (hk : 2 * Nat.clog 2 (t + 1) ≤ k)
    {u v₁ v₂ : V} (hne₁ : u ≠ v₁) (hne₂ : u ≠ v₂) (h12 : v₁ ≠ v₂)
    (h1a : D.Adj u v₁) (h1b : D.Adj v₁ u) (h2a : D.Adj u v₂) (h2b : D.Adj v₂ u) : False := by
  let C₁ := baseTwoCycle hne₁ h1a h1b
  let C₂ := baseTwoCycle hne₂ h2a h2b
  have hneC : IndexedCycle.toDigraph C₁ ≠ IndexedCycle.toDigraph C₂ := by
    intro heq
    have ha : (IndexedCycle.toDigraph C₁).Adj u v₁ := ⟨0, rfl, rfl⟩
    rw [heq] at ha
    obtain ⟨i, hi1, hi2⟩ := ha
    fin_cases i
    · exact h12 hi2.symm
    · exact hne₂ hi1.symm
  exact absurd hfree (not_isWalkFamilyFree_of_joint_indexedCycle (by decide) (by decide) C₁ C₂
    hneC ⟨0, 0, rfl⟩ (by simpa [show Nat.lcm 2 2 = 2 by decide] using hk))

private lemma base_no_arc_loop_twoCycle {V : Type*} {D : Digraph V} {k t : ℕ}
    (hfree : IsWalkFamilyFree D k (t + 1)) (hk : 2 * t + 1 ≤ k)
    {u x y : V} (hu : D.Adj u u) (hxy_ne : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u)
    (hxy : D.Adj x y) (hyx : D.Adj y x) : ¬ (D.Adj u x ∨ D.Adj x u) := by
  intro hadj
  let C₁ := baseLoopCycle hu
  let C₂ := baseTwoCycle hxy_ne hxy hyx
  have hdisj : Disjoint (Set.range C₁.vertex) (Set.range C₂.vertex) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨j, hj⟩
    fin_cases j
    · exact hxu hj
    · exact hyu hj
  exact absurd hfree (not_isWalkFamilyFree_of_arc_connected_indexedCycle le_rfl (by decide) C₁ C₂
    (IndexedCycle.toDigraph_ne_of_disjoint le_rfl C₁ C₂ hdisj) ⟨0, 0, hadj⟩
    (by rw [show Nat.lcm 1 2 = 2 by decide]; omega))

private lemma base_no_arc_twoCycle_twoCycle {V : Type*} {D : Digraph V} {k t : ℕ}
    (hfree : IsWalkFamilyFree D k (t + 1)) (hk : 2 * t + 1 ≤ k)
    {u v x y : V} (huv_ne : u ≠ v) (huv : D.Adj u v) (hvu : D.Adj v u)
    (hxy_ne : x ≠ y) (hxy : D.Adj x y) (hyx : D.Adj y x)
    (hdisj_uv : ∀ z : V, (z = u ∨ z = v) → z ≠ x ∧ z ≠ y) : ¬ (D.Adj u x ∨ D.Adj x u) := by
  intro hadj
  let C₁ := baseTwoCycle huv_ne huv hvu
  let C₂ := baseTwoCycle hxy_ne hxy hyx
  have hdisj : Disjoint (Set.range C₁.vertex) (Set.range C₂.vertex) := by
    rw [Set.disjoint_left]
    rintro z ⟨i, rfl⟩ ⟨j, hj⟩
    have hi : C₁.vertex i = u ∨ C₁.vertex i = v := by fin_cases i <;> simp [C₁, baseTwoCycle]
    have hj' : C₁.vertex i = x ∨ C₁.vertex i = y := by
      rw [← hj]; fin_cases j <;> simp [C₂, baseTwoCycle]
    rcases hj' with h | h
    · exact (hdisj_uv _ hi).1 h
    · exact (hdisj_uv _ hi).2 h
  exact absurd hfree (not_isWalkFamilyFree_of_arc_connected_indexedCycle (by decide) (by decide)
    C₁ C₂ (IndexedCycle.toDigraph_ne_of_disjoint (by decide) C₁ C₂ hdisj) ⟨0, 0, hadj⟩
    (by rw [show Nat.lcm 2 2 = 2 by decide]; omega))

private lemma exists_tournament_compl_of_missPairs {V : Type*} [Fintype V] (D : Digraph V)
    (U : Finset V) (M_in : Finset (Finset V))
    (hM_miss : M_in ⊆ missPairs D) (hM_sub : ∀ P ∈ M_in, P ⊆ U)
    (hL_sub : ∀ u : V, D.Adj u u → u ∈ U)
    (h2_sub : ∀ P ∈ twoCyclePairs D, P ⊆ U) :
    ∃ T : Finset V,
      (∀ u ∈ U, u ∉ T) ∧
      Fintype.card V + #M_in ≤ #T + #U + #(missPairs D) ∧
      (D.induce (T : Set V)).IsTournament ∧
      (∀ u ∈ U, ∀ x ∈ T, D.Adj u x ∨ D.Adj x u) := by
  classical
  let M_ext : Finset (Finset V) := (missPairs D).filter fun P ↦ ¬ P ⊆ U
  let pick (P : Finset V) (hP : P ∈ M_ext) : V :=
    (Finset.sdiff_nonempty.mpr (mem_filter.mp hP).2).choose
  have hpick_mem (P : Finset V) (hP : P ∈ M_ext) : pick P hP ∈ P \ U :=
    (Finset.sdiff_nonempty.mpr (mem_filter.mp hP).2).choose_spec
  let bad : Finset V := M_ext.attach.image fun P ↦ pick P.1 P.2
  have hbad_sub : bad ⊆ Uᶜ := fun x hx ↦ by
    obtain ⟨P, -, rfl⟩ := mem_image.mp hx
    exact mem_compl.mpr (mem_sdiff.mp (hpick_mem P.1 P.2)).2
  let T : Finset V := Uᶜ \ bad
  have hT_disj : ∀ u ∈ U, u ∉ T := fun u hu hT ↦ (mem_compl.mp (mem_sdiff.mp hT).1) hu
  have hT_bad : #T + #bad = Fintype.card V - #U := by
    have h1 := Finset.card_sdiff_add_card_eq_card hbad_sub
    have h2 : #Uᶜ = Fintype.card V - #U := Finset.card_compl U
    change #T + #bad = #Uᶜ at h1
    omega
  have hbad_le : #bad ≤ #M_ext := by
    simpa [Finset.card_attach] using (Finset.card_image_le : #bad ≤ #M_ext.attach)
  have hM_split : #M_in + #M_ext ≤ #(missPairs D) := by
    have hsub_in : M_in ⊆ (missPairs D).filter fun P ↦ P ⊆ U :=
      fun P hP ↦ mem_filter.mpr ⟨hM_miss hP, hM_sub P hP⟩
    have hle := Finset.card_le_card hsub_in
    have hsum := Finset.card_filter_add_card_filter_not (s := missPairs D) (p := fun P ↦ P ⊆ U)
    dsimp only [M_ext]
    omega
  have hU_le : #U ≤ Fintype.card V := by simpa using Finset.card_le_univ U
  have hnot_miss_T :
      ∀ a ∈ T, ∀ b : V, b ≠ a → b ∈ U ∨ b ∈ T → ({a, b} : Finset V) ∉ missPairs D := by
    intro a haT b hba hb hmiss
    have ha_notU : a ∉ U := mem_compl.mp (mem_sdiff.mp haT).1
    have ha_notBad : a ∉ bad := (mem_sdiff.mp haT).2
    have hnot_sub : ¬ ({a, b} : Finset V) ⊆ U := fun hsub ↦ ha_notU (hsub (mem_insert_self a {b}))
    have hmem_ext : ({a, b} : Finset V) ∈ M_ext := mem_filter.mpr ⟨hmiss, hnot_sub⟩
    let w := pick {a, b} hmem_ext
    have hw_bad : w ∈ bad := mem_image.mpr ⟨⟨{a, b}, hmem_ext⟩, mem_univ _, rfl⟩
    have hw_diff : w ∈ ({a, b} : Finset V) \ U := hpick_mem {a, b} hmem_ext
    have hw_ab : w = a ∨ w = b := by
      simpa [mem_insert, mem_singleton] using (mem_sdiff.mp hw_diff).1
    rcases hb with hbU | hbT
    · rcases hw_ab with heq | heq
      · exact ha_notBad (heq ▸ hw_bad)
      · exact (mem_sdiff.mp hw_diff).2 (heq.symm ▸ hbU)
    · have hb_notBad : b ∉ bad := (mem_sdiff.mp hbT).2
      rcases hw_ab with heq | heq
      · exact ha_notBad (heq ▸ hw_bad)
      · exact hb_notBad (heq ▸ hw_bad)
  have hT_tourn : (D.induce (T : Set V)).IsTournament := by
    rw [isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨fun x hx ↦ hT_disj x.1 (hL_sub x.1 (induce_adj.mp hx)) x.2, fun x y hne ↦ ?_⟩
    have hxy_ne : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
    have hno2 : ¬ (D.Adj x.1 y.1 ∧ D.Adj y.1 x.1) := by
      rintro ⟨hxy, hyx⟩
      have hP : ({x.1, y.1} : Finset V) ∈ twoCyclePairs D := by
        rw [mem_twoCyclePairs]
        refine ⟨Finset.card_pair hxy_ne, fun a ha b hb hab ↦ ?_⟩
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> tauto
      exact hT_disj x.1 (h2_sub _ hP (mem_insert_self x.1 {y.1})) x.2
    have hor : D.Adj x.1 y.1 ∨ D.Adj y.1 x.1 := by
      by_contra hnone
      push Not at hnone
      refine hnot_miss_T x.1 x.2 y.1 hxy_ne.symm (.inr y.2) ?_
      rw [mem_missPairs]
      refine ⟨Finset.card_pair hxy_ne, fun a ha b hb hab ↦ ?_⟩
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> tauto
    rw [induce_adj, induce_adj]
    exact ⟨fun huv hvu ↦ hno2 ⟨huv, hvu⟩, fun hnot ↦ hor.resolve_right hnot⟩
  refine ⟨T, hT_disj, by omega, hT_tourn, fun u hu x hx ↦ ?_⟩
  by_contra hnone
  push Not at hnone
  have hux_ne : u ≠ x := fun h ↦ hT_disj u hu (h ▸ hx)
  refine hnot_miss_T x hx u hux_ne (.inl hu) ?_
  rw [mem_missPairs]
  refine ⟨Finset.card_pair hux_ne.symm, fun a ha b hb hab ↦ ?_⟩
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> tauto

private lemma edist_walkVertex_le {V : Type*} {D : Digraph V} {p : ℕ}
    (C : D.IndexedCycle p) (j : Fin p) (d : ℕ) :
    D.edist (C.vertex j) (IndexedCycle.walkVertex C j d) ≤ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      D.edist (C.vertex j) (IndexedCycle.walkVertex C j (d + 1))
          ≤ D.edist (C.vertex j) (IndexedCycle.walkVertex C j d) +
              D.edist (IndexedCycle.walkVertex C j d) (IndexedCycle.walkVertex C j (d + 1)) :=
            D.edist_triangle _ _ _
      _ ≤ (d : ℕ∞) + 1 := add_le_add ih (D.edist_le_of_adj (IndexedCycle.adj_walkVertex C j d))

private lemma no_chord_of_shortest_cycle {V : Type*} {D : Digraph V} {p : ℕ}
    (hmin : (p : ℕ∞) ≤ D.egirth) (C : D.IndexedCycle p) {i j : Fin p} (hne : i ≠ j)
    (hstep1 : j.val ≠ (i.val + 1) % p) (hstep2 : i.val ≠ (j.val + 1) % p) :
    ¬ D.Adj (C.vertex i) (C.vertex j) ∧ ¬ D.Adj (C.vertex j) (C.vertex i) := by
  have no_dir : ∀ {a b : Fin p}, a ≠ b → b.val ≠ (a.val + 1) % p →
      ¬ D.Adj (C.vertex a) (C.vertex b) := by
    intro a b hab hstep hadj
    let d := (a.val + p - b.val) % p
    have hd_lt : d < p := Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)
    have hwalk_eq : IndexedCycle.walkVertex C b d = C.vertex a := by
      apply congrArg C.vertex; apply Fin.ext
      have ha := a.isLt; have hb := b.isLt
      change (b.val + (a.val + p - b.val) % p) % p = a.val
      rw [Nat.add_mod_mod, show b.val + (a.val + p - b.val) = a.val + p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    have hle : (p : ℕ∞) ≤ 1 + (d : ℕ∞) :=
      hmin.trans ((D.egirth_le_one_add_edist_of_adj hadj).trans
        (add_le_add le_rfl (hwalk_eq ▸ edist_walkVertex_le C b d)))
    have hpd : p ≤ 1 + d := by exact_mod_cast hle
    have hd_eq : d = p - 1 := by omega
    have ha := a.isLt; have hb := b.isLt
    rcases le_or_gt b.val a.val with hba | hab_lt
    · have hmod : d = a.val - b.val := by
        dsimp only [d]
        rw [show a.val + p - b.val = (a.val - b.val) + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have ha_eq : a.val = p - 1 := by omega
      have hb_eq : b.val = 0 := by omega
      exact hstep (by rw [ha_eq, hb_eq, show p - 1 + 1 = p by omega, Nat.mod_self])
    · have hmod : d = a.val + p - b.val := Nat.mod_eq_of_lt (by omega)
      have hb_eq : b.val = a.val + 1 := by omega
      exact hstep (by rw [hb_eq, Nat.mod_eq_of_lt (by omega)])
  exact ⟨no_dir hne hstep1, no_dir hne.symm hstep2⟩

private lemma twoCyclePair_other_mem {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    {P : Finset V} {w : V} (hP : P ∈ twoCyclePairs D) (hwP : w ∈ P) :
    ∃ v : V, v ≠ w ∧ P = {w, v} ∧ D.Adj w v ∧ D.Adj v w := by
  classical
  have hP' := mem_twoCyclePairs.mp hP
  obtain ⟨a, b, hab, hP_eq⟩ := Finset.card_eq_two.mp hP'.1
  rw [hP_eq] at hwP
  simp only [mem_insert, mem_singleton] at hwP
  rcases hwP with rfl | rfl
  · exact ⟨b, hab.symm, hP_eq,
      hP'.2 w (hP_eq ▸ mem_insert_self w {b}) b
        (hP_eq ▸ mem_insert_of_mem (mem_singleton_self b)) hab,
      hP'.2 b (hP_eq ▸ mem_insert_of_mem (mem_singleton_self b)) w
        (hP_eq ▸ mem_insert_self w {b}) hab.symm⟩
  · exact ⟨a, hab, hP_eq.trans (Finset.pair_comm a w),
      hP'.2 w (hP_eq ▸ mem_insert_of_mem (mem_singleton_self w)) a
        (hP_eq ▸ mem_insert_self a {w}) hab.symm,
      hP'.2 a (hP_eq ▸ mem_insert_self a {w}) w
        (hP_eq ▸ mem_insert_of_mem (mem_singleton_self w)) hab⟩

private lemma pair_eq_of_two_mem {V : Type*} [DecidableEq V] {P : Finset V} {x y : V}
    (hcard : #P = 2) (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) : P = {x, y} := by
  refine (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩) ?_).symm
  rw [Finset.card_pair hxy, hcard]

private lemma isAcyclic_base_not_girth_le_two {V : Type*} [Fintype V] {D : Digraph V}
    {k t r₀ : ℕ} (ht : 1 ≤ t) (hk5 : 5 ≤ k)
    (hk : max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1)
    (hk5_clog : 2 * Nat.clog 2 (t + 1) ≤ k) (hk1 : 2 * t + 1 ≤ k)
    (hn : Fintype.card V = k + r₀) (hfree : IsWalkFamilyFree D k (t + 1))
    (hmiss_bound : #(missPairs D) ≤ r₀ + loopCount D + #(twoCyclePairs D))
    {v₀ : V} {c : TauCeti.ArrowWalk D.AdjHom v₀ v₀} (hc_cyc : c.IsCycle)
    (hp2 : c.length ≤ 2) : False := by
  classical
  let L : Finset V := Finset.univ.filter fun u : V ↦ D.Adj u u
  let M₂ : Finset (Finset V) := twoCyclePairs D
  have hL_card : #L = loopCount D := by
    have heq : (↑L : Set V) = {u : V | D.Adj u u} := by ext; simp [L]
    rw [loopCount_def D, ← heq, Set.ncard_coe_finset]
  have hM_disj : Pairwise fun P₁ P₂ ↦ P₁ ∈ M₂ → P₂ ∈ M₂ → Disjoint P₁ P₂ := by
    intro P₁ P₂ hne hP₁ hP₂
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    obtain ⟨v₁, hv₁w, hP1_w, hwv₁, hv₁w_adj⟩ := twoCyclePair_other_mem hP₁ hw₁
    obtain ⟨v₂, hv₂w, hP2_w, hwv₂, hv₂w_adj⟩ := twoCyclePair_other_mem hP₂ hw₂
    have hv₁₂ : v₁ ≠ v₂ := fun heq ↦ hne (hP1_w.trans (heq ▸ hP2_w.symm))
    exact base_no_twoCycle_other hfree hk5_clog hv₁w.symm hv₂w.symm hv₁₂
      hwv₁ hv₁w_adj hwv₂ hv₂w_adj
  have hL_disj_M : Disjoint L (M₂.biUnion fun P ↦ P) := by
    rw [Finset.disjoint_left]
    intro u huL huM
    obtain ⟨P, hP, huP⟩ := mem_biUnion.mp huM
    obtain ⟨v, hvu, -, huv, hvu_adj⟩ := twoCyclePair_other_mem hP huP
    exact base_no_twoCycle_at_loop hfree hk5_clog (mem_filter.mp huL).2 hvu ⟨huv, hvu_adj⟩
  let U₀ : Finset V := L ∪ M₂.biUnion fun P ↦ P
  have hU₀_card : #U₀ = #L + 2 * #M₂ := by
    rw [Finset.card_union_of_disjoint hL_disj_M, Finset.card_biUnion]
    · have hsum : ∑ P ∈ M₂, #P = ∑ _P ∈ M₂, 2 :=
        Finset.sum_congr rfl fun P hP ↦ (mem_twoCyclePairs.mp hP).1
      rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
    · exact fun P₁ hP₁ P₂ hP₂ hne ↦ hM_disj hne hP₁ hP₂
  let M_in : Finset (Finset V) := U₀.powersetCard 2 \ M₂
  have hM_in_miss : M_in ⊆ missPairs D := by
    intro P hP
    obtain ⟨hPU, hPM⟩ := mem_sdiff.mp hP
    have hP' := mem_powersetCard.mp hPU
    rw [mem_missPairs]
    refine ⟨hP'.2, fun x hx y hy hxy hxy_adj ↦ ?_⟩
    have hxU : x ∈ U₀ := hP'.1 hx
    have hyU : y ∈ U₀ := hP'.1 hy
    have hnot_rev : ¬ D.Adj y x := by
      intro hyx_adj
      apply hPM
      rw [pair_eq_of_two_mem hP'.2 hx hy hxy, mem_twoCyclePairs]
      refine ⟨Finset.card_pair hxy, fun a ha b hb hab ↦ ?_⟩
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> tauto
    rcases mem_union.mp hxU with hxL | hxM <;> rcases mem_union.mp hyU with hyL | hyM
    · exact base_no_arc_between_loops hfree (by omega) hxy
        (mem_filter.mp hxL).2 (mem_filter.mp hyL).2 (.inl hxy_adj)
    · obtain ⟨Q, hQ, hyQ⟩ := mem_biUnion.mp hyM
      obtain ⟨z, hzy, hQ_eq, hyz, hzy_adj⟩ := twoCyclePair_other_mem hQ hyQ
      have hx_notQ : x ∉ Q := fun hxQ ↦ Finset.disjoint_left.mp hL_disj_M hxL
        (mem_biUnion.mpr ⟨Q, hQ, hxQ⟩)
      have hzQ : z ∈ Q := hQ_eq ▸ mem_insert_of_mem (mem_singleton_self z)
      exact base_no_arc_loop_twoCycle hfree hk1 (mem_filter.mp hxL).2 hzy.symm
        (fun h ↦ hx_notQ (h ▸ hyQ)) (fun h ↦ hx_notQ (h ▸ hzQ)) hyz hzy_adj (.inl hxy_adj)
    · obtain ⟨Q, hQ, hxQ⟩ := mem_biUnion.mp hxM
      obtain ⟨z, hzx, hQ_eq, hxz, hzx_adj⟩ := twoCyclePair_other_mem hQ hxQ
      have hy_notQ : y ∉ Q := fun hyQ ↦ Finset.disjoint_left.mp hL_disj_M hyL
        (mem_biUnion.mpr ⟨Q, hQ, hyQ⟩)
      have hzQ : z ∈ Q := hQ_eq ▸ mem_insert_of_mem (mem_singleton_self z)
      exact base_no_arc_loop_twoCycle hfree hk1 (mem_filter.mp hyL).2 hzx.symm
        (fun h ↦ hy_notQ (h ▸ hxQ)) (fun h ↦ hy_notQ (h ▸ hzQ)) hxz hzx_adj (.inr hxy_adj)
    · obtain ⟨Q₁, hQ₁, hxQ₁⟩ := mem_biUnion.mp hxM
      obtain ⟨Q₂, hQ₂, hyQ₂⟩ := mem_biUnion.mp hyM
      have hQ12 : Q₁ ≠ Q₂ := by
        intro heq; subst heq
        have hP_eq := pair_eq_of_two_mem hP'.2 hx hy hxy
        have hQ_eq := pair_eq_of_two_mem (mem_twoCyclePairs.mp hQ₁).1 hxQ₁ hyQ₂ hxy
        exact hPM (hP_eq.trans hQ_eq.symm ▸ hQ₁)
      obtain ⟨a, hax, hQ1_eq, hxa, hax_adj⟩ := twoCyclePair_other_mem hQ₁ hxQ₁
      obtain ⟨b, hby, hQ2_eq, hyb, hby_adj⟩ := twoCyclePair_other_mem hQ₂ hyQ₂
      have hdisjQ : ∀ z : V, (z = x ∨ z = a) → z ≠ y ∧ z ≠ b := by
        intro z hz
        have hzQ₁ : z ∈ Q₁ := by rw [hQ1_eq]; simpa [mem_insert, mem_singleton] using hz
        have hdisj := hM_disj hQ12 hQ₁ hQ₂
        refine ⟨fun h ↦ Finset.disjoint_left.mp hdisj hzQ₁ (h ▸ hyQ₂), fun h ↦ ?_⟩
        exact Finset.disjoint_left.mp hdisj hzQ₁
          (h ▸ hQ2_eq ▸ mem_insert_of_mem (mem_singleton_self b))
      exact base_no_arc_twoCycle_twoCycle hfree hk1 hax.symm hxa hax_adj hby.symm hyb hby_adj
        hdisjQ (.inl hxy_adj)
  have hM_in_sub : ∀ P ∈ M_in, P ⊆ U₀ := fun P hP ↦ (mem_powersetCard.mp (mem_sdiff.mp hP).1).1
  have hchoose_U₀ : (#U₀).choose 2 ≤ #M_in + #M₂ := by
    have h1 : #(U₀.powersetCard 2) ≤ #M_in + #M₂ := Finset.card_le_card_sdiff_add_card
    rwa [Finset.card_powersetCard] at h1
  obtain ⟨T, hT_disj, hT_ineq, hT_tourn, hT_join⟩ :=
    exists_tournament_compl_of_missPairs D U₀ M_in hM_in_miss hM_in_sub
      (fun u hu ↦ mem_union_left _ (mem_filter.mpr ⟨mem_univ u, hu⟩))
      (fun P hP x hx ↦ mem_union_right _ (mem_biUnion.mpr ⟨P, hP, hx⟩))
  have hk_T : k + (#U₀).choose 2 ≤ #T + 2 * #U₀ := by
    have h2 : #(missPairs D) ≤ r₀ + #L + #M₂ := by rw [hL_card]; exact hmiss_bound
    omega
  have hclen_pos : 1 ≤ c.length := ((TauCeti.ArrowWalk.isCycle_def c).mp hc_cyc).1
  have hU₀_ge : 1 ≤ #U₀ := by
    rcases (by omega : c.length = 1 ∨ c.length = 2) with hp1 | hp2'
    · obtain ⟨C₁⟩ := (exists_isCycle_length_eq_iff_nonempty_indexedCycle le_rfl).mp
        ⟨v₀, c, hc_cyc, hp1⟩
      have hpos : 0 < #L := Finset.card_pos.mpr
        ⟨C₁.vertex 0, mem_filter.mpr ⟨mem_univ _, C₁.adj_step 0⟩⟩
      omega
    · obtain ⟨C₂⟩ := (exists_isCycle_length_eq_iff_nonempty_indexedCycle (by decide : 1 ≤ 2)).mp
        ⟨v₀, c, hc_cyc, hp2'⟩
      have h01 : C₂.vertex 0 ≠ C₂.vertex 1 := C₂.injective.ne (by decide)
      have hmem : ({C₂.vertex 0, C₂.vertex 1} : Finset V) ∈ M₂ := by
        rw [mem_twoCyclePairs]
        refine ⟨Finset.card_pair h01, fun a ha b hb hab ↦ ?_⟩
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          first | exact absurd rfl hab | exact C₂.adj_step 0 | exact C₂.adj_step 1
      have hpos : 0 < #M₂ := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
  have hT_ge3 : k ≤ #T + 3 := by
    have hquad := two_mul_le_choose_two_add_three #U₀ hU₀_ge
    omega
  rcases hk with hk_max | rfl
  · have hk13 : max (t + 1) (3 * Nat.clog 2 (t + 1)) ≤ k := by
      have := three_mul_clog_le_max ht
      have := le_max_left (2 * t + 1) (2 * aHalf t + 3)
      omega
    have h2a : 2 * aHalf t ≤ #T := by
      have := le_max_right (2 * t + 1) (2 * aHalf t + 3)
      omega
    rcases (by omega : c.length = 1 ∨ c.length = 2) with hp1 | hp2'
    · obtain ⟨C₁⟩ := (exists_isCycle_length_eq_iff_nonempty_indexedCycle le_rfl).mp
        ⟨v₀, c, hc_cyc, hp1⟩
      have huU : C₁.vertex 0 ∈ U₀ := mem_union_left _ (mem_filter.mpr ⟨mem_univ _, C₁.adj_step 0⟩)
      exact not_isWalkFamilyFree_of_indexedCycle_joined_tournament le_rfl ht C₁ T
        (fun i ↦ by fin_cases i; exact hT_disj _ huU) hT_tourn
        (fun i x hx ↦ by fin_cases i; exact hT_join _ huU x hx) h2a hk13 hfree
    · obtain ⟨C₂⟩ := (exists_isCycle_length_eq_iff_nonempty_indexedCycle (by decide : 1 ≤ 2)).mp
        ⟨v₀, c, hc_cyc, hp2'⟩
      have h01 : C₂.vertex 0 ≠ C₂.vertex 1 := C₂.injective.ne (by decide)
      have hP : ({C₂.vertex 0, C₂.vertex 1} : Finset V) ∈ M₂ := by
        rw [mem_twoCyclePairs]
        refine ⟨Finset.card_pair h01, fun a ha b hb hab ↦ ?_⟩
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          first | exact absurd rfl hab | exact C₂.adj_step 0 | exact C₂.adj_step 1
      have hU0 : C₂.vertex 0 ∈ U₀ := mem_union_right _
        (mem_biUnion.mpr ⟨_, hP, mem_insert_self _ _⟩)
      have hU1 : C₂.vertex 1 ∈ U₀ := mem_union_right _
        (mem_biUnion.mpr ⟨_, hP, mem_insert_of_mem (mem_singleton_self _)⟩)
      exact not_isWalkFamilyFree_of_indexedCycle_joined_tournament (by decide) ht C₂ T
        (fun i ↦ by fin_cases i <;> exact hT_disj _ ‹_›) hT_tourn
        (fun i x hx ↦ by fin_cases i <;> [exact hT_join _ hU0 x hx; exact hT_join _ hU1 x hx])
        h2a hk13 hfree
  · by_cases hM_ne : M₂.Nonempty
    · obtain ⟨P, hP⟩ := hM_ne
      have hP' := mem_twoCyclePairs.mp hP
      obtain ⟨u, v, huv_ne, hP_eq⟩ := Finset.card_eq_two.mp hP'.1
      have huU : u ∈ U₀ := mem_union_right _
        (mem_biUnion.mpr ⟨P, hP, hP_eq ▸ mem_insert_self u {v}⟩)
      have hvU : v ∈ U₀ := mem_union_right _
        (mem_biUnion.mpr ⟨P, hP, hP_eq ▸ mem_insert_of_mem (mem_singleton_self v)⟩)
      have huv : D.Adj u v := hP'.2 u (hP_eq ▸ mem_insert_self u {v}) v
        (hP_eq ▸ mem_insert_of_mem (mem_singleton_self v)) huv_ne
      have hvu : D.Adj v u := hP'.2 v (hP_eq ▸ mem_insert_of_mem (mem_singleton_self v)) u
        (hP_eq ▸ mem_insert_self u {v}) huv_ne.symm
      exact not_isWalkFamilyFree_two_of_twoCycle_joined_tournament huv_ne huv hvu T
        (hT_disj u huU) (hT_disj v hvU) hT_tourn
        (fun w hw ↦ ⟨hT_join u huU w hw, hT_join v hvU w hw⟩) (by omega) (by omega) hfree
    · have hM0 : #M₂ = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hM_ne)
      have hU_eq_L : #U₀ = #L := by omega
      by_cases hL1 : #L = 1
      · obtain ⟨u, huL⟩ := Finset.card_eq_one.mp hL1
        have hu_mem : u ∈ L := huL ▸ Finset.mem_singleton_self u
        have hu_loop : D.Adj u u := (mem_filter.mp hu_mem).2
        have huU : u ∈ U₀ := mem_union_left _ hu_mem
        have hT_ge2 : k ≤ #T + 2 := by
          have hN1 : #U₀ = 1 := by omega
          have hch : (#U₀).choose 2 = 0 := by rw [hN1]; decide
          omega
        exact not_isWalkFamilyFree_two_of_loop_joined_tournament hu_loop T (hT_disj u huU)
          hT_tourn (fun x hx ↦ hT_join u huU x hx) (by omega) (by omega) hfree
      · obtain ⟨v₁, hv₁, v₂, hv₂, hvne⟩ := Finset.one_lt_card.mp (by omega : 1 < #L)
        have hv₁_loop : D.Adj v₁ v₁ := (mem_filter.mp hv₁).2
        have hv₂_loop : D.Adj v₂ v₂ := (mem_filter.mp hv₂).2
        have hv₁U : v₁ ∈ U₀ := mem_union_left _ hv₁
        have hv₂U : v₂ ∈ U₀ := mem_union_left _ hv₂
        obtain ⟨x, hxT, y, hyT, hxy_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < #T)
        have hne_sub : (⟨x, hxT⟩ : ↥(T : Set V)) ≠ ⟨y, hyT⟩ :=
          fun h ↦ hxy_ne (congrArg Subtype.val h)
        rcases hT_tourn.adj_or_adj hne_sub with hxy | hyx
        · exact not_isWalkFamilyFree_two_of_two_loops_joined_pair hvne hxy_ne
            (fun h ↦ hT_disj v₁ hv₁U (h ▸ hxT)) (fun h ↦ hT_disj v₂ hv₂U (h ▸ hxT))
            (fun h ↦ hT_disj v₁ hv₁U (h ▸ hyT)) (fun h ↦ hT_disj v₂ hv₂U (h ▸ hyT))
            hv₁_loop hv₂_loop (induce_adj.mp hxy) (hT_join v₁ hv₁U x hxT)
            (hT_join v₁ hv₁U y hyT) (hT_join v₂ hv₂U x hxT) (hT_join v₂ hv₂U y hyT)
            (by omega) hfree
        · exact not_isWalkFamilyFree_two_of_two_loops_joined_pair hvne hxy_ne.symm
            (fun h ↦ hT_disj v₁ hv₁U (h ▸ hyT)) (fun h ↦ hT_disj v₂ hv₂U (h ▸ hyT))
            (fun h ↦ hT_disj v₁ hv₁U (h ▸ hxT)) (fun h ↦ hT_disj v₂ hv₂U (h ▸ hxT))
            hv₁_loop hv₂_loop (induce_adj.mp hyx) (hT_join v₁ hv₁U y hyT)
            (hT_join v₁ hv₁U x hxT) (hT_join v₂ hv₂U y hyT) (hT_join v₂ hv₂U x hxT)
            (by omega) hfree

private lemma isAcyclic_base_not_girth_ge_three {V : Type*} [Fintype V] {D : Digraph V}
    {k t r₀ : ℕ} (ht : 1 ≤ t) (hk5 : 5 ≤ k)
    (hk : max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1)
    (hn : Fintype.card V = k + r₀) (hfree : IsWalkFamilyFree D k (t + 1))
    (hmiss_bound : #(missPairs D) ≤ r₀ + loopCount D + #(twoCyclePairs D))
    {v₀ : V} {c : TauCeti.ArrowWalk D.AdjHom v₀ v₀} (hc_cyc : c.IsCycle)
    (hlen : (c.length : ℕ∞) = D.egirth) (hp3 : 3 ≤ c.length) : False := by
  classical
  let p := c.length
  have hp_pos : 1 ≤ p := by omega
  have heg3 : (3 : ℕ∞) ≤ D.egirth := by
    have : (3 : ℕ∞) ≤ (p : ℕ∞) := by exact_mod_cast hp3
    exact this.trans hlen.le
  have hno_loop : ∀ u : V, ¬ D.Adj u u := by
    intro u hu
    have heg1 : D.egirth ≤ (1 : ℕ) :=
      egirth_le_natCast_iff_hasDirectedCycleOfLengthLe.mpr
        ⟨1, le_rfl, le_rfl, ⟨baseLoopCycle hu⟩⟩
    exact absurd (heg3.trans heg1) (by decide)
  have hno_2cyc : ∀ P ∈ twoCyclePairs D, False := by
    intro P hP
    have hP' := mem_twoCyclePairs.mp hP
    obtain ⟨a, b, hab, hP_eq⟩ := Finset.card_eq_two.mp hP'.1
    have haP : a ∈ P := hP_eq ▸ mem_insert_self a {b}
    have hbP : b ∈ P := hP_eq ▸ mem_insert_of_mem (mem_singleton_self b)
    let C₂ := baseTwoCycle hab (hP'.2 a haP b hbP hab) (hP'.2 b hbP a haP hab.symm)
    have heg2 : D.egirth ≤ (2 : ℕ) :=
      egirth_le_natCast_iff_hasDirectedCycleOfLengthLe.mpr
        ⟨2, by decide, le_rfl, ⟨C₂⟩⟩
    exact absurd (heg3.trans heg2) (by decide)
  have hloop0 : loopCount D = 0 := by
    have hemp : {u : V | D.Adj u u} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; exact hno_loop u
    rw [loopCount_def D, hemp, Set.ncard_empty]
  have h2cyc0 : #(twoCyclePairs D) = 0 := Finset.card_eq_zero.mpr
    (Finset.eq_empty_of_forall_notMem fun P hP ↦ hno_2cyc P hP)
  have hmiss_r₀ : #(missPairs D) ≤ r₀ := by omega
  obtain ⟨C⟩ := (exists_isCycle_length_eq_iff_nonempty_indexedCycle hp_pos).mp
    ⟨v₀, c, hc_cyc, rfl⟩
  let U : Finset V := Finset.univ.image C.vertex
  have hU_card : #U = p := by
    rw [Finset.card_image_of_injective _ C.injective, Finset.card_univ, Fintype.card_fin]
  rcases eq_or_lt_of_le hp3 with hp_eq3 | hp4
  · obtain ⟨T, hT_disj, hT_ineq, hT_tourn, hT_join⟩ :=
      exists_tournament_compl_of_missPairs D U ∅ (Finset.empty_subset _)
        (fun _ h ↦ absurd h (Finset.notMem_empty _))
        (fun u hu ↦ (hno_loop u hu).elim) (fun P hP ↦ (hno_2cyc P hP).elim)
    have hT_ge3 : k ≤ #T + 3 := by
      have : #U = 3 := by rw [hU_card, hp_eq3]
      omega
    let C₃ : D.IndexedCycle 3 :=
      { vertex := fun i ↦ C.vertex ⟨i.val, by omega⟩
        injective := fun a b h ↦ Fin.ext (congrArg (@Fin.val p) (C.injective h))
        adj_step := fun i ↦ by
          have hstep := C.adj_step ⟨i.val, by omega⟩
          have heq : (⟨(i.val + 1) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) =
              ⟨(i.val + 1) % 3, by omega⟩ := Fin.ext (by dsimp only [p]; simp [← hp_eq3])
          simpa [heq] using hstep }
    have hmem3 : ∀ i : Fin 3, C₃.vertex i ∈ U :=
      fun i ↦ mem_image_of_mem C.vertex (mem_univ (⟨i.val, by omega⟩ : Fin p))
    rcases hk with hk_max | rfl
    · have hk13 : max (t + 1) (3 * Nat.clog 2 (t + 1)) ≤ k := by
        have := three_mul_clog_le_max ht
        have := le_max_left (2 * t + 1) (2 * aHalf t + 3)
        omega
      have h2a : 2 * aHalf t ≤ #T := by
        have := le_max_right (2 * t + 1) (2 * aHalf t + 3)
        omega
      exact not_isWalkFamilyFree_of_indexedCycle_joined_tournament (by decide) ht C₃ T
        (fun i ↦ hT_disj _ (hmem3 i)) hT_tourn (fun i x hx ↦ hT_join _ (hmem3 i) x hx)
        h2a hk13 hfree
    · exact not_isWalkFamilyFree_two_of_threeCycle_joined_tournament C₃ T
        (fun i ↦ hT_disj _ (hmem3 i)) hT_tourn (fun i x hx ↦ hT_join _ (hmem3 i) x hx)
        (by omega) (by omega) hfree
  · have hmin : (p : ℕ∞) ≤ D.egirth := hlen.le
    let stepPairs : Finset (Finset V) := Finset.univ.image fun i : Fin p ↦
      ({C.vertex i, C.vertex ⟨(i.val + 1) % p, Nat.mod_lt _ (by omega)⟩} : Finset V)
    have hstep_card : #stepPairs ≤ p := Finset.card_image_le.trans (by simp)
    let M_in : Finset (Finset V) := U.powersetCard 2 \ stepPairs
    have hM_in_miss : M_in ⊆ missPairs D := by
      intro P hP
      obtain ⟨hPU, hPs⟩ := mem_sdiff.mp hP
      rw [mem_missPairs]
      have hP' := mem_powersetCard.mp hPU
      obtain ⟨a, b, hab, hP_eq⟩ := Finset.card_eq_two.mp hP'.2
      obtain ⟨i, -, rfl⟩ := mem_image.mp (hP'.1 (hP_eq ▸ mem_insert_self a {b}))
      obtain ⟨j, -, rfl⟩ := mem_image.mp
        (hP'.1 (hP_eq ▸ mem_insert_of_mem (mem_singleton_self b)))
      have hij : i ≠ j := fun h ↦ hab (congrArg C.vertex h)
      have hstep1 : j.val ≠ (i.val + 1) % p := by
        intro h
        apply hPs
        rw [hP_eq]
        refine mem_image.mpr ⟨i, mem_univ i, Finset.ext fun x ↦ ?_⟩
        have hj_eq : (⟨(i.val + 1) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) = j := Fin.ext h.symm
        rw [hj_eq]
      have hstep2 : i.val ≠ (j.val + 1) % p := by
        intro h
        apply hPs
        rw [hP_eq]
        refine mem_image.mpr ⟨j, mem_univ j, ?_⟩
        have hi_eq : (⟨(j.val + 1) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) = i := Fin.ext h.symm
        rw [hi_eq, Finset.pair_comm]
      obtain ⟨hn1, hn2⟩ := no_chord_of_shortest_cycle hmin C hij hstep1 hstep2
      refine ⟨hP'.2, fun x hx y hy hxy ↦ ?_⟩
      rw [hP_eq] at hx hy
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> tauto
    have hchoose_U : p.choose 2 ≤ #M_in + p := by
      have h1 : #(U.powersetCard 2) ≤ #M_in + #stepPairs := Finset.card_le_card_sdiff_add_card
      rw [Finset.card_powersetCard, hU_card] at h1
      omega
    obtain ⟨T, hT_disj, hT_ineq, hT_tourn, hT_join⟩ :=
      exists_tournament_compl_of_missPairs D U M_in hM_in_miss
        (fun P hP ↦ (mem_powersetCard.mp (mem_sdiff.mp hP).1).1)
        (fun u hu ↦ (hno_loop u hu).elim) (fun P hP ↦ (hno_2cyc P hP).elim)
    have hquad := two_mul_le_choose_two_add_two p hp4
    have hT_ge2 : k ≤ #T + 2 := by omega
    rcases hk with hk_max | rfl
    · have hk13 : max (t + 1) (3 * Nat.clog 2 (t + 1)) ≤ k := by
        have := three_mul_clog_le_max ht
        have := le_max_left (2 * t + 1) (2 * aHalf t + 3)
        omega
      have h2a : 2 * aHalf t ≤ #T := by
        have := le_max_right (2 * t + 1) (2 * aHalf t + 3)
        omega
      exact not_isWalkFamilyFree_of_indexedCycle_joined_tournament hp_pos ht C T
        (fun i ↦ hT_disj _ (mem_image_of_mem C.vertex (mem_univ i))) hT_tourn
        (fun i x hx ↦ hT_join _ (mem_image_of_mem C.vertex (mem_univ i)) x hx)
        h2a hk13 hfree
    · exact not_isWalkFamilyFree_two_of_shortest_cycle_joined_tournament hp4 hmin C T
        (fun i ↦ hT_disj _ (mem_image_of_mem C.vertex (mem_univ i))) hT_tourn
        (fun i x hx ↦ hT_join _ (mem_image_of_mem C.vertex (mem_univ i)) x hx)
        (by omega) (by omega) hfree

/-- **Cyclic elimination at base order `n₀ = k + 5 + Nat.log 2 t`**: if `D` is
`\mathscr{F}_{k, t+1}`-free (`1 ≤ t`, `5 ≤ k`, `max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1`)
on `n₀` vertices with `SimpleGraph.turanNumber n₀ k ≤ D.arcCount`, then `D` is acyclic. -/
theorem isAcyclic_base_of_isWalkFamilyFree {V : Type*} [Fintype V] {D : Digraph V}
    {k t : ℕ} (ht : 1 ≤ t) (hk5 : 5 ≤ k)
    (hk : max (2 * t + 1) (2 * aHalf t + 3) ≤ k ∨ t = 1)
    (hn : Fintype.card V = k + 5 + Nat.log 2 t)
    (hfree : IsWalkFamilyFree D k (t + 1))
    (harc : SimpleGraph.turanNumber (Fintype.card V) k ≤ D.arcCount) :
    D.IsAcyclic := by
  classical
  have hk5_clog : 2 * Nat.clog 2 (t + 1) ≤ k := by
    rcases hk with h | rfl
    · have := three_mul_clog_le_max ht; omega
    · have hclog : Nat.clog 2 (1 + 1) = 1 := by decide
      omega
  have hk1 : 2 * t + 1 ≤ k := by
    rcases hk with h | rfl
    · exact le_trans (le_max_left _ _) h
    · omega
  have hr₀_le_k : 5 + Nat.log 2 t ≤ k := by
    rcases hk with h | rfl
    · by_cases ht3 : t ≤ 3
      · have hlog : Nat.log 2 t ≤ 1 := by
          have hlog3 : Nat.log 2 3 = 1 := by decide
          exact (Nat.log_mono_right ht3).trans_eq hlog3
        have ha3 := three_le_aHalf ht
        omega
      · have h2le : 2 ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by decide) (by omega)
        have hq_bound : ∀ m : ℕ, 2 ≤ m → m + 4 ≤ 2 * 2 ^ m := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ m hm ih => rw [pow_succ]; omega
        have hpow : 2 ^ Nat.log 2 t ≤ t := Nat.pow_log_le_self 2 (by omega)
        have hlog_le : Nat.log 2 t + 4 ≤ 2 * t :=
          (hq_bound (Nat.log 2 t) h2le).trans (by omega)
        omega
    · have hlog1 : Nat.log 2 1 = 0 := by decide
      omega
  let r₀ := 5 + Nat.log 2 t
  have hn_eq : Fintype.card V = k + r₀ := by simpa [r₀, add_assoc] using hn
  have hturan_eq : SimpleGraph.turanNumber (Fintype.card V) k = (Fintype.card V).choose 2 - r₀ := by
    rw [hn_eq]
    exact turanNumber_add_le_eq (by omega) hr₀_le_k
  have hdecomp := pair_adj_decomp D
  have hmiss_bound : #(missPairs D) ≤ r₀ + loopCount D + #(twoCyclePairs D) := by
    rw [hturan_eq] at harc
    omega
  by_contra hnot
  have heg_ne : D.egirth ≠ ⊤ := D.egirth_ne_top_iff_not_isAcyclic.mpr hnot
  obtain ⟨v₀, c, hc_cyc, hlen⟩ := D.exists_isCycle_length_eq_egirth_of_ne_top heg_ne
  by_cases hp2 : c.length ≤ 2
  · exact isAcyclic_base_not_girth_le_two ht hk5 hk hk5_clog hk1 hn_eq hfree hmiss_bound hc_cyc
      hp2
  · exact isAcyclic_base_not_girth_ge_three ht hk5 hk hn_eq hfree hmiss_bound hc_cyc hlen
      (by omega)

end CyclicBase

end Papers.arxiv_2106_00212
