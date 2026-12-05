module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Ismael Quispe Urure, Tatiana
   Aparecida Gouveia, "Superidentities for the algebras $UT_2$ and $UT_3$ on a finite field",
   arXiv:2105.03359 (v1), https://arxiv.org/abs/2105.03359. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03359.CommutatorReduction

/-!
# Exponent Reduction of Single-$Z$ Iterated Commutators Modulo $M$

This module formalizes Equation (4) (`equation m=1`) and Lemma 3.3 (`lemma z variable q commutator`)
from Section 3 of Quispe Urure and Gouveia (2021), reducing arbitrary positive-exponent iterated
commutators $[z_j, y_{j_1}^{(r_1)}, \ldots, y_{j_n}^{(r_n)}]$ modulo the $T_2$-ideal
$M = \mathrm{idealM}\ F$ over a finite field `F` of cardinality $q = |F|$, in Lean with standard
axioms:

1. **Single-variable reduction modulo $M$ (Equation (4))**:
   `iterCommutator_z_y_mod_idealM` reduces `[z, y^(r)]` ($r \ge 1$, $z \in \mathcal{F}^{(1)}$,
   $y \in \mathcal{F}^{(0)}$) modulo `idealM F` to `[z, y^(s)] + ∑_{i < q} β_i [z, y^(i)] (y^q - y)`
   with $1 \le s < q$.
2. **Multi-variable reduction modulo $M$ (Lemma 3.3)**:
   `zYIterComm_mod_idealM` reduces `zYIterComm F j (is.zip rs)` ($1 \le r_k$) modulo `idealM F` to
   `zYIterComm F j (is.zip ss)` ($1 \le s_k < q$) plus a linear combination of products
   `zYIterComm F j (is.zip ts) * embedY F p` ($0 \le t_k < q$) where `p` is an ordered
   $q$-commutator (`IsOrderedQCommutator F p`).
3. **Strict-monotonicity invariance of `IsOrderedQCommutator` and sorted-indices reduction**:
   `IsOrderedQCommutator.rename_of_strictMono`, `zYIterComm_sorted_mod_idealM`, and
   `zYIterComm_mod_idealM_nat`.

## Main declarations

- `Papers.arxiv_2105_03359.iterCommutator_z_y_mod_idealM`
- `Papers.arxiv_2105_03359.zYIterComm_mod_idealM`
- `Papers.arxiv_2105_03359.IsOrderedQCommutator.rename_of_strictMono`
- `Papers.arxiv_2105_03359.zYIterComm_sorted_mod_idealM`
- `Papers.arxiv_2105_03359.zYIterComm_mod_idealM_nat`

## Source correspondence

- Section 3 (`Superidentities of UT_3 with the grading (A^(0), A^(1))`, lines 461–514 of
  `artigoversaofinalarkiv.tex`): Equation (4) `\label{equation m=1}` (lines 475–483) and
  Lemma 3.3 `\label{lemma z variable q commutator}` (lines 461–514).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_03359

section ExponentReduction

private theorem lieBracket_mem_idealM_left' {F : Type*} [Field F] [Fintype F]
    {u : NonUnitalFreeAlgebra F SuperVar} (hu : u ∈ idealM F)
    (w : NonUnitalFreeAlgebra F SuperVar) :
    lieBracket u w ∈ idealM F := by
  rw [lieBracket_def]
  exact (idealM F).sub_mem ((isT2Ideal_idealM F).2.1 u hu w) ((isT2Ideal_idealM F).1 w u hu)

private theorem iterCommutator_mem_idealM_left' {F : Type*} [Field F] [Fintype F]
    {u : NonUnitalFreeAlgebra F SuperVar} (hu : u ∈ idealM F)
    (w : NonUnitalFreeAlgebra F SuperVar) (r : ℕ) :
    iterCommutator u w r ∈ idealM F := by
  induction r with
  | zero => exact hu
  | succ r ih => rw [iterCommutator_succ]; exact lieBracket_mem_idealM_left' ih w

private theorem iterCommutator_card_super {F : Type*} [Field F] [Fintype F]
    (u y : NonUnitalFreeAlgebra F SuperVar) :
    iterCommutator u y (Fintype.card F) - lieBracket u y = lieBracket u (frobDiff F y) := by
  rw [iterCommutator_card_nonUnital u y, frobDiff_def, lieBracket_sub_right]

private theorem frobDiff_mul_comm (F : Type*) [Fintype F] {A : Type*} [NonUnitalRing A]
    (y : A) :
    frobDiff F y * y = y * frobDiff F y := by
  rw [frobDiff_def, sub_mul, mul_sub]
  have hnu : nuPow y (Fintype.card F) * y = y * nuPow y (Fintype.card F) := by
    have hcomm : ∀ n : ℕ, 1 ≤ n → nuPow y n * y = y * nuPow y n := by
      intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      induction m with
      | zero => simp
      | succ m ih =>
        calc nuPow y (m + 1 + 1) * y = (nuPow y (m + 1) * y) * y := rfl
          _ = (y * nuPow y (m + 1)) * y := by rw [ih (by omega)]
          _ = y * (nuPow y (m + 1) * y) := mul_assoc _ _ _
          _ = y * nuPow y (m + 1 + 1) := rfl
    rcases Nat.eq_zero_or_pos (Fintype.card F) with h0 | hp
    · simp [h0]
    · exact hcomm _ hp
  rw [hnu]

private theorem iterCommutator_mul_frobDiff_eq {F : Type*} [Fintype F] {A : Type*}
    [NonUnitalRing A] (z y : A) (t : ℕ) :
    iterCommutator (z * frobDiff F y) y t = iterCommutator z y t * frobDiff F y := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterCommutator_succ, ih, iterCommutator_succ, lieBracket_mul_left]
    have hlie : lieBracket (frobDiff F y) y = 0 := by
      rw [lieBracket_def, frobDiff_mul_comm, sub_self]
    rw [hlie, mul_zero, zero_add]

private theorem iterCommutator_add_mul_frobDiff {F : Type*} [Field F] [Fintype F]
    {z y : NonUnitalFreeAlgebra F SuperVar}
    (hz : z ∈ freeSuperGrading F 1) (hy : y ∈ freeSuperGrading F 0) (t : ℕ) :
    iterCommutator z y (Fintype.card F + t) -
        (iterCommutator z y (1 + t) + iterCommutator z y t * frobDiff F y) ∈ idealM F := by
  have hq : Fintype.card F + t = t + Fintype.card F := Nat.add_comm _ _
  have h1 : 1 + t = t + 1 := Nat.add_comm _ _
  have hbase : iterCommutator z y (Fintype.card F) -
      (iterCommutator z y 1 + z * frobDiff F y) ∈ idealM F := by
    have hid : iterCommutator z y (Fintype.card F) -
        (iterCommutator z y 1 + z * frobDiff F y) =
        -(frobDiff F y * z) := by
      rw [iterCommutator_card_nonUnital, iterCommutator_one, frobDiff_def,
        lieBracket_def, lieBracket_def]
      simp only [mul_sub, sub_mul]
      abel
    rw [hid]
    exact neg_mem (frobDiff_mul_odd_mem_idealM hy hz)
  have hfold := iterCommutator_mem_idealM_left' hbase y t
  rw [iterCommutator_sub_left, iterCommutator_add_left, ← iterCommutator_add, ← iterCommutator_add,
    iterCommutator_mul_frobDiff_eq] at hfold
  simpa [hq, h1] using hfold

/-- **Equation (4) (`equation m=1`)**: for any odd element `z ∈ freeSuperGrading F 1`, any even
element `y ∈ freeSuperGrading F 0`, and any `r ≥ 1`, there exist `1 ≤ s < q` (`q = Fintype.card F`)
and coefficients `β : Fin q → F` such that
`[z, y^(r)] - ([z, y^(s)] + ∑ i : Fin q, β i • ([z, y^(i.1)] * (y^q - y))) ∈ idealM F`. -/
theorem iterCommutator_z_y_mod_idealM {F : Type*} [Field F] [Fintype F]
    {z y : NonUnitalFreeAlgebra F SuperVar}
    (hz : z ∈ freeSuperGrading F 1) (hy : y ∈ freeSuperGrading F 0)
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ (s : ℕ) (β : Fin (Fintype.card F) → F),
      1 ≤ s ∧ s < Fintype.card F ∧
      iterCommutator z y r -
        (iterCommutator z y s +
          ∑ i : Fin (Fintype.card F), β i • (iterCommutator z y i.1 * frobDiff F y)) ∈
        idealM F := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hind : ∀ k : ℕ, 1 ≤ k →
      ∃ (s : ℕ) (β : Fin q → F),
        1 ≤ s ∧ s < q ∧
        iterCommutator z y k -
          (iterCommutator z y s +
            ∑ i : Fin q, β i • (iterCommutator z y i.1 * frobDiff F y)) ∈ idealM F := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk1
      by_cases hlt : k < q
      · refine ⟨k, 0, hk1, hlt, ?_⟩
        simp
      · obtain ⟨t, rfl⟩ : ∃ t, k = q + t := ⟨k - q, by omega⟩
        have hstep := iterCommutator_add_mul_frobDiff hz hy t
        obtain ⟨s₁, β₁, hs₁1, hs₁q, hih1⟩ := ih (1 + t) (by omega) (by omega)
        rcases Nat.eq_zero_or_pos t with rfl | ht0
        · refine ⟨1, fun i ↦ if i.1 = 0 then 1 else 0, le_rfl, hq, ?_⟩
          have hsum : ∑ i : Fin q,
              (if i.1 = 0 then (1 : F) else 0) • (iterCommutator z y i.1 * frobDiff F y) =
              z * frobDiff F y := by
            rw [Finset.sum_eq_single ⟨0, by omega⟩]
            · simp
            · intro j _ hj
              have hj' : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
              simp [hj']
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum]
          simpa using hstep
        · by_cases htq : t < q
          · have heq : iterCommutator z y (q + t) -
                (iterCommutator z y s₁ +
                  (∑ i : Fin q, β₁ i • (iterCommutator z y i.1 * frobDiff F y) +
                    iterCommutator z y t * frobDiff F y)) =
                (iterCommutator z y (q + t) -
                  (iterCommutator z y (1 + t) + iterCommutator z y t * frobDiff F y)) +
                (iterCommutator z y (1 + t) -
                  (iterCommutator z y s₁ +
                    ∑ i : Fin q, β₁ i • (iterCommutator z y i.1 * frobDiff F y))) := by abel
            let β : Fin q → F := fun i ↦ β₁ i + if i.1 = t then 1 else 0
            refine ⟨s₁, β, hs₁1, hs₁q, ?_⟩
            have hsum : ∑ i : Fin q, β i • (iterCommutator z y i.1 * frobDiff F y) =
                (∑ i : Fin q, β₁ i • (iterCommutator z y i.1 * frobDiff F y)) +
                  iterCommutator z y t * frobDiff F y := by
              simp only [β, add_smul, Finset.sum_add_distrib]
              congr 1
              rw [Finset.sum_eq_single ⟨t, htq⟩]
              · simp
              · intro j _ hj
                have hj' : j.1 ≠ t := fun h ↦ hj (Fin.ext h)
                simp [hj']
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsum, heq]
            exact (idealM F).add_mem hstep hih1
          · obtain ⟨s₂, β₂, hs₂1, hs₂q, hih2⟩ := ih t (by omega) ht0
            have hsq_mem : ∀ i : ℕ,
                (iterCommutator z y i * frobDiff F y) * frobDiff F y ∈ idealM F := by
              intro i
              rw [mul_assoc]
              exact (isT2Ideal_idealM F).1 _ _ (frobDiff_mul_frobDiff_mem_idealM hy hy)
            have hprod_sum :
                (∑ i : Fin q, β₂ i • (iterCommutator z y i.1 * frobDiff F y)) * frobDiff F y ∈
                  idealM F := by
              rw [Finset.sum_mul]
              refine (idealM F).sum_mem fun i _ ↦ ?_
              rw [smul_mul_assoc]
              exact (idealM F).smul_mem _ (hsq_mem i.1)
            have hmul_ih2 :
                (iterCommutator z y t -
                    (iterCommutator z y s₂ +
                      ∑ i : Fin q, β₂ i • (iterCommutator z y i.1 * frobDiff F y))) *
                  frobDiff F y ∈ idealM F :=
              (isT2Ideal_idealM F).2.1 _ hih2 _
            have ht_frob : iterCommutator z y t * frobDiff F y -
                iterCommutator z y s₂ * frobDiff F y ∈ idealM F := by
              have heq : iterCommutator z y t * frobDiff F y -
                  iterCommutator z y s₂ * frobDiff F y =
                  (iterCommutator z y t -
                      (iterCommutator z y s₂ +
                        ∑ i : Fin q, β₂ i • (iterCommutator z y i.1 * frobDiff F y))) *
                    frobDiff F y +
                  (∑ i : Fin q, β₂ i • (iterCommutator z y i.1 * frobDiff F y)) * frobDiff F y := by
                rw [sub_mul, add_mul]; abel
              rw [heq]
              exact (idealM F).add_mem hmul_ih2 hprod_sum
            let β : Fin q → F := fun i ↦ β₁ i + if i.1 = s₂ then 1 else 0
            refine ⟨s₁, β, hs₁1, hs₁q, ?_⟩
            have hsum : ∑ i : Fin q, β i • (iterCommutator z y i.1 * frobDiff F y) =
                (∑ i : Fin q, β₁ i • (iterCommutator z y i.1 * frobDiff F y)) +
                  iterCommutator z y s₂ * frobDiff F y := by
              simp only [β, add_smul, Finset.sum_add_distrib]
              congr 1
              rw [Finset.sum_eq_single ⟨s₂, hs₂q⟩]
              · simp
              · intro j _ hj
                have hj' : j.1 ≠ s₂ := fun h ↦ hj (Fin.ext h)
                simp [hj']
              · intro h; exact absurd (Finset.mem_univ _) h
            have heq : iterCommutator z y (q + t) -
                (iterCommutator z y s₁ +
                  ((∑ i : Fin q, β₁ i • (iterCommutator z y i.1 * frobDiff F y)) +
                    iterCommutator z y s₂ * frobDiff F y)) =
                (iterCommutator z y (q + t) -
                  (iterCommutator z y (1 + t) + iterCommutator z y t * frobDiff F y)) +
                (iterCommutator z y (1 + t) -
                  (iterCommutator z y s₁ +
                    ∑ i : Fin q, β₁ i • (iterCommutator z y i.1 * frobDiff F y))) +
                (iterCommutator z y t * frobDiff F y -
                  iterCommutator z y s₂ * frobDiff F y) := by abel
            rw [hsum, heq]
            exact (idealM F).add_mem ((idealM F).add_mem hstep hih1) ht_frob
  exact hind r hr

private theorem qCommTypeII_append_one {F : Type*} [CommRing F] [Fintype F]
    (l₁ : ℕ) (lt : List (ℕ × ℕ)) (i m : ℕ) :
    qCommTypeII F l₁ (lt ++ [(i, m)]) =
      iterCommutator (qCommTypeII F l₁ lt) (NonUnitalFreeAlgebra.of i) m := by
  simp [qCommTypeII_def]

private def IsOrderedQCommutatorLt (F : Type*) [Field F] [Fintype F] (bound : ℕ)
    (p : NonUnitalFreeAlgebra F ℕ) : Prop :=
  (∃ (j₁ j₂ : ℕ) (js : List ℕ) (s₁ s₂ : ℕ) (ss : List ℕ),
    js.length = ss.length ∧ (j₁ :: j₂ :: js).Nodup ∧ j₂ < j₁ ∧ (j₂ :: js).SortedLT ∧
    (∀ x ∈ j₁ :: j₂ :: js, x < bound) ∧
    1 ≤ s₁ ∧ s₁ < Fintype.card F ∧ 1 ≤ s₂ ∧ s₂ < Fintype.card F ∧
    (∀ s ∈ ss, 1 ≤ s ∧ s < Fintype.card F) ∧ p = qCommTypeI F j₁ j₂ js s₁ s₂ ss) ∨
  (∃ (l₁ : ℕ) (lt : List (ℕ × ℕ)),
    (l₁ :: lt.map Prod.fst).Nodup ∧ (lt.map Prod.fst).SortedLT ∧
    (∀ x ∈ l₁ :: lt.map Prod.fst, x < bound) ∧
    (∀ t ∈ lt.map Prod.snd, t < Fintype.card F) ∧ p = qCommTypeII F l₁ lt)

private theorem IsOrderedQCommutatorLt.isOrderedQCommutator {F : Type*} [Field F] [Fintype F]
    {bound : ℕ} {p : NonUnitalFreeAlgebra F ℕ} (hp : IsOrderedQCommutatorLt F bound p) :
    IsOrderedQCommutator F p := by
  rcases hp with ⟨j₁, j₂, js, s₁, s₂, ss, hlen, hnd, hj, hs, _, hs₁, hs₁q, hs₂, hs₂q, hss, hp⟩ |
      ⟨l₁, lt, hnd, hs, _, hlt, hp⟩
  · exact Or.inl ⟨j₁, j₂, js, s₁, s₂, ss, hlen, hnd, hj, hs, hs₁, hs₁q, hs₂, hs₂q, hss, hp⟩
  · exact Or.inr ⟨l₁, lt, hnd, hs, hlt, hp⟩

private theorem IsOrderedQCommutatorLt.mono {F : Type*} [Field F] [Fintype F]
    {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) {p : NonUnitalFreeAlgebra F ℕ}
    (hp : IsOrderedQCommutatorLt F b₁ p) : IsOrderedQCommutatorLt F b₂ p := by
  rcases hp with ⟨j₁, j₂, js, s₁, s₂, ss, hlen, hnd, hj, hs, hlt, hs₁, hs₁q, hs₂, hs₂q, hss, hp⟩ |
      ⟨l₁, lt, hnd, hs, hlt, hlt_s, hp⟩
  · exact Or.inl ⟨j₁, j₂, js, s₁, s₂, ss, hlen, hnd, hj, hs,
      fun x hx ↦ lt_of_lt_of_le (hlt x hx) hb, hs₁, hs₁q, hs₂, hs₂q, hss, hp⟩
  · exact Or.inr ⟨l₁, lt, hnd, hs, fun x hx ↦ lt_of_lt_of_le (hlt x hx) hb, hlt_s, hp⟩

private theorem frobDiff_isOrderedQCommutatorLt (F : Type*) [Field F] [Fintype F] (i : ℕ) :
    IsOrderedQCommutatorLt F (i + 1) (frobDiff F (NonUnitalFreeAlgebra.of i)) :=
  Or.inr ⟨i, [], by simp, List.sortedLT_nil, by simp, by simp, rfl⟩

private theorem IsOrderedQCommutatorLt.iterCommutator_of {F : Type*} [Field F] [Fintype F]
    {bound i k : ℕ} (hi : bound ≤ i) (hk : k < Fintype.card F)
    {p : NonUnitalFreeAlgebra F ℕ} (hp : IsOrderedQCommutatorLt F bound p) :
    IsOrderedQCommutatorLt F (i + 1) (iterCommutator p (NonUnitalFreeAlgebra.of i) k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simpa using hp.mono (by omega : bound ≤ i + 1)
  · have hnodup_snoc : ∀ (a : ℕ) (xs : List ℕ), a ∉ xs → xs.Nodup → (xs ++ [a]).Nodup := by
      intro a xs hna hnd
      rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton a, fun x hx y hy ↦ by
        rw [List.mem_singleton.mp hy]; exact fun h ↦ hna (h ▸ hx)⟩
    have hsortedLT_snoc : ∀ (xs : List ℕ), xs.SortedLT → (∀ x ∈ xs, x < i) →
        (xs ++ [i]).SortedLT := by
      intro xs hxs hlt
      rw [List.sortedLT_iff_pairwise] at hxs ⊢
      rw [List.pairwise_append]
      exact ⟨hxs, List.pairwise_singleton _ _, fun x hx y hy ↦ by
        rw [List.mem_singleton.mp hy]; exact hlt x hx⟩
    rcases hp with
        ⟨j₁, j₂, js, s₁, s₂, ss, hlen, hnd, hj, hs, hlt, hs₁, hs₁q, hs₂, hs₂q, hss, rfl⟩ |
        ⟨l₁, lt, hnd, hs, hlt, hlt_s, rfl⟩
    · refine Or.inl ⟨j₁, j₂, js ++ [i], s₁, s₂, ss ++ [k], by simp [hlen], ?_, hj, ?_, ?_,
        hs₁, hs₁q, hs₂, hs₂q, ?_, ?_⟩
      · have hnot : i ∉ j₁ :: j₂ :: js := fun hm ↦ by have := hlt i hm; omega
        simpa [List.cons_append] using hnodup_snoc i (j₁ :: j₂ :: js) hnot hnd
      · simpa [List.cons_append] using hsortedLT_snoc (j₂ :: js) hs fun x hx ↦
          lt_of_lt_of_le (hlt x (List.mem_cons_of_mem _ hx)) hi
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact lt_of_lt_of_le (hlt x List.mem_cons_self) (by omega)
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact lt_of_lt_of_le (hlt x (List.mem_cons_of_mem _ List.mem_cons_self)) (by omega)
          · rcases List.mem_append.mp hx2 with hx' | hx'
            · exact lt_of_lt_of_le (hlt x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
                (by omega)
            · rw [List.mem_singleton.mp hx']; omega
      · intro s hs'
        rcases List.mem_append.mp hs' with hs1 | hs2
        · exact hss s hs1
        · rw [List.mem_singleton.mp hs2]; exact ⟨hk_pos, hk⟩
      · rw [qCommTypeI_def, qCommTypeI_def, List.zip_append hlen]
        simp [iterCommutatorSeq_append]
    · refine Or.inr ⟨l₁, lt ++ [(i, k)], ?_, ?_, ?_, ?_, ?_⟩
      · have hnot : i ∉ l₁ :: lt.map Prod.fst := fun hm ↦ by have := hlt i hm; omega
        simpa [List.map_append, List.cons_append] using
          hnodup_snoc i (l₁ :: lt.map Prod.fst) hnot hnd
      · simpa [List.map_append] using hsortedLT_snoc (lt.map Prod.fst) hs fun x hx ↦
          lt_of_lt_of_le (hlt x (List.mem_cons_of_mem _ hx)) hi
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact lt_of_lt_of_le (hlt x List.mem_cons_self) (by omega)
        · simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
            List.mem_singleton] at hx1
          rcases hx1 with hx' | rfl
          · exact lt_of_lt_of_le (hlt x (List.mem_cons_of_mem _ hx')) (by omega)
          · omega
      · intro t ht
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
          List.mem_singleton] at ht
        rcases ht with ht' | rfl
        · exact hlt_s t ht'
        · exact hk
      · rw [qCommTypeII_append_one]

private noncomputable def zYTailSpan (F : Type*) [Field F] [Fintype F]
    (j : ℕ) (is : List ℕ) (bound : ℕ) : Submodule F (NonUnitalFreeAlgebra F SuperVar) :=
  Submodule.span F
    {q | ∃ (ts : List ℕ) (p : NonUnitalFreeAlgebra F ℕ),
      ts.length = is.length ∧ (∀ t ∈ ts, t < Fintype.card F) ∧
      IsOrderedQCommutatorLt F bound p ∧
      q = zYIterComm F j (is.zip ts) * embedY F p}

private theorem zYTailSpan_mono_bound {F : Type*} [Field F] [Fintype F]
    (j : ℕ) (is : List ℕ) {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    zYTailSpan F j is b₁ ≤ zYTailSpan F j is b₂ :=
  Submodule.span_mono fun _ ⟨ts, p, hlen, ht, hp, hq⟩ ↦
    ⟨ts, p, hlen, ht, hp.mono hb, hq⟩

private theorem iterCommutator_zYTailSpan_mem {F : Type*} [Field F] [Fintype F]
    (j : ℕ) (is : List ℕ) {bound i k : ℕ} (hi : bound ≤ i) (hk : k < Fintype.card F)
    {g : NonUnitalFreeAlgebra F SuperVar} (hg : g ∈ zYTailSpan F j is bound) :
    iterCommutator g (NonUnitalFreeAlgebra.of (.y i)) k ∈
      zYTailSpan F j (is ++ [i]) (i + 1) := by
  induction hg using Submodule.span_induction with
  | zero => rw [iterCommutator_zero_left]; exact Submodule.zero_mem _
  | add a b _ _ iha ihb => rw [iterCommutator_add_left]; exact add_mem iha ihb
  | smul r a _ iha => rw [iterCommutator_smul_left]; exact Submodule.smul_mem _ r iha
  | mem q hq =>
    obtain ⟨ts, p, hlen, hts, hp, rfl⟩ := hq
    rw [iterCommutator_mul]
    refine (zYTailSpan F j (is ++ [i]) (i + 1)).sum_mem fun l hl ↦ ?_
    have hle : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [← Nat.cast_smul_eq_nsmul F]
    refine Submodule.smul_mem _ _ ?_
    have hzip : (is ++ [i]).zip (ts ++ [l]) = is.zip ts ++ [(i, l)] :=
      List.zip_append hlen.symm
    have hl_lt : l < Fintype.card F := lt_of_le_of_lt hle hk
    have hkl_lt : k - l < Fintype.card F := lt_of_le_of_lt (Nat.sub_le _ _) hk
    have hleft : iterCommutator (zYIterComm F j (is.zip ts)) (NonUnitalFreeAlgebra.of (.y i)) l =
        zYIterComm F j ((is ++ [i]).zip (ts ++ [l])) := by
      rw [hzip, zYIterComm_snoc]
    have hright : iterCommutator (embedY F p) (NonUnitalFreeAlgebra.of (.y i)) (k - l) =
        embedY F (iterCommutator p (NonUnitalFreeAlgebra.of i) (k - l)) := by
      rw [← embedY_of F i, ← map_iterCommutator]
    rw [hleft, hright]
    refine Submodule.subset_span ⟨ts ++ [l], iterCommutator p (NonUnitalFreeAlgebra.of i) (k - l),
      by simp [hlen], fun t ht ↦ ?_, hp.iterCommutator_of hi hkl_lt, rfl⟩
    rcases List.mem_append.mp ht with ht1 | ht2
    · exact hts t ht1
    · rw [List.mem_singleton.mp ht2]; exact hl_lt

private theorem zYTailSpan_mul_frobDiff_mem_idealM {F : Type*} [Field F] [Fintype F]
    (j : ℕ) (is : List ℕ) (bound i : ℕ)
    {g : NonUnitalFreeAlgebra F SuperVar} (hg : g ∈ zYTailSpan F j is bound) :
    g * frobDiff F (NonUnitalFreeAlgebra.of (.y i)) ∈ idealM F := by
  induction hg using Submodule.span_induction with
  | zero => simp
  | add a b _ _ iha ihb => rw [add_mul]; exact (idealM F).add_mem iha ihb
  | smul r a _ iha => rw [smul_mul_assoc]; exact (idealM F).smul_mem r iha
  | mem q hq =>
    obtain ⟨ts, p, _, _, hp, rfl⟩ := hq
    rw [mul_assoc]
    have h1 := hp.isOrderedQCommutator
    have h2 := isOrderedQCommutator_frobDiff_of F i
    have hprod := h1.embedY_mul_embedY_mem_idealM h2
    rw [map_frobDiff, embedY_of] at hprod
    exact (isT2Ideal_idealM F).1 _ _ hprod

private def boundOfList (l : List ℕ) : ℕ :=
  l.foldr (fun x m ↦ max (x + 1) m) 0

private theorem boundOfList_le {l : List ℕ} {i : ℕ} (hl : ∀ x ∈ l, x < i) :
    boundOfList l ≤ i := by
  induction l with
  | nil => exact Nat.zero_le i
  | cons a tl ih =>
    simp only [boundOfList, List.foldr_cons]
    have ha : a < i := hl a List.mem_cons_self
    have htl : boundOfList tl ≤ i := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
    change max (a + 1) (boundOfList tl) ≤ i
    omega

private theorem boundOfList_append_singleton {l : List ℕ} {i : ℕ} (hl : ∀ x ∈ l, x < i) :
    boundOfList (l ++ [i]) = i + 1 := by
  induction l with
  | nil => simp [boundOfList]
  | cons a tl ih =>
    have ha : a < i := hl a List.mem_cons_self
    have htl := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
    change max (a + 1) (boundOfList (tl ++ [i])) = i + 1
    rw [htl]
    omega

private theorem zYIterComm_sortedLT_prefix_mod_idealM {F : Type*} [Field F] [Fintype F]
    (j : ℕ) : ∀ (is rs : List ℕ), is.length = rs.length → is.SortedLT → (∀ r ∈ rs, 1 ≤ r) →
      ∃ (ss : List ℕ) (err : NonUnitalFreeAlgebra F SuperVar),
        ss.length = is.length ∧
        (∀ s ∈ ss, 1 ≤ s ∧ s < Fintype.card F) ∧
        err ∈ zYTailSpan F j is (boundOfList is) ∧
        zYIterComm F j (is.zip rs) - (zYIterComm F j (is.zip ss) + err) ∈ idealM F := by
  intro is
  induction is using List.reverseRecOn with
  | nil =>
    intro rs hlen _ _
    cases rs with
    | nil => exact ⟨[], 0, rfl, by simp, Submodule.zero_mem _, by simp⟩
    | cons _ _ => simp at hlen
  | append_singleton init i ih =>
    intro rs hlen hsort hrs
    rcases rs.eq_nil_or_concat with rfl | ⟨rs₀, r, rfl⟩
    · simp at hlen
    · rw [List.concat_eq_append] at hlen hrs ⊢
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
      have hsort_init : init.SortedLT := by
        rw [List.sortedLT_iff_pairwise] at hsort ⊢
        exact (List.pairwise_append.mp hsort).1
      have hinit_lt : ∀ x ∈ init, x < i := by
        rw [List.sortedLT_iff_pairwise] at hsort
        intro x hx
        exact (List.pairwise_append.mp hsort).2.2 x hx i List.mem_cons_self
      have hbound_le : boundOfList init ≤ i := boundOfList_le hinit_lt
      have hrs₀ : ∀ r' ∈ rs₀, 1 ≤ r' := fun r' hr' ↦ hrs r' (List.mem_append_left _ hr')
      have hr : 1 ≤ r := hrs r (List.mem_append_right _ List.mem_cons_self)
      obtain ⟨ss₀, err₀, hss₀_len, hss₀_bnd, herr₀_mem, herr₀_ideal⟩ :=
        ih rs₀ hlen hsort_init hrs₀
      have hp_mem : zYIterComm F j (init.zip ss₀) ∈ freeSuperGrading F 1 :=
        zYIterComm_mem_freeSuperGrading_one F j _
      obtain ⟨s, β, hs1, hsq, hred⟩ :=
        iterCommutator_z_y_mod_idealM hp_mem (of_y_mem_freeSuperGrading_zero F i) hr
      have herr_fold :
          iterCommutator (zYIterComm F j (init.zip rs₀) -
              (zYIterComm F j (init.zip ss₀) + err₀)) (NonUnitalFreeAlgebra.of (.y i)) r ∈
            idealM F :=
        iterCommutator_mem_idealM_left' herr₀_ideal _ r
      rw [iterCommutator_sub_left, iterCommutator_add_left] at herr_fold
      have herr₀_odd : err₀ ∈ freeSuperGrading F 1 := by
        have hFG := isSuperGrading_freeSuperGrading F
        clear herr_fold herr₀_ideal hred
        induction herr₀_mem using Submodule.span_induction with
        | zero => exact (freeSuperGrading F 1).zero_mem
        | add a b _ _ iha ihb => exact (freeSuperGrading F 1).add_mem iha ihb
        | smul c a _ iha => exact (freeSuperGrading F 1).smul_mem c iha
        | mem q hq =>
          obtain ⟨ts, p, _, _, _, rfl⟩ := hq
          have hp0 : embedY F p ∈ freeSuperGrading F 0 := embedY_mem_freeSuperGrading_zero F p
          simpa using hFG.mul_mem (zYIterComm_mem_freeSuperGrading_one F j _) hp0
      obtain ⟨s', γ, _, hs'q, hred_err⟩ :=
        iterCommutator_z_y_mod_idealM herr₀_odd (of_y_mem_freeSuperGrading_zero F i) hr
      have hsum_err_ideal :
          ∑ k : Fin (Fintype.card F),
            γ k • (iterCommutator err₀ (NonUnitalFreeAlgebra.of (.y i)) k.1 *
              frobDiff F (NonUnitalFreeAlgebra.of (.y i))) ∈ idealM F := by
        refine (idealM F).sum_mem fun k _ ↦ (idealM F).smul_mem _ ?_
        have hk_mem := iterCommutator_zYTailSpan_mem j init hbound_le k.2 herr₀_mem
        exact zYTailSpan_mul_frobDiff_mem_idealM j (init ++ [i]) (i + 1) i hk_mem
      have herr_mod :
          iterCommutator err₀ (NonUnitalFreeAlgebra.of (.y i)) r -
            iterCommutator err₀ (NonUnitalFreeAlgebra.of (.y i)) s' ∈ idealM F := by
        have heq :
            iterCommutator err₀ (NonUnitalFreeAlgebra.of (.y i)) r -
              iterCommutator err₀ (NonUnitalFreeAlgebra.of (.y i)) s' =
              (iterCommutator err₀ (NonUnitalFreeAlgebra.of (.y i)) r -
                (iterCommutator err₀ (NonUnitalFreeAlgebra.of (.y i)) s' +
                  ∑ k : Fin (Fintype.card F),
                    γ k • (iterCommutator err₀ (NonUnitalFreeAlgebra.of (.y i)) k.1 *
                      frobDiff F (NonUnitalFreeAlgebra.of (.y i))))) +
              ∑ k : Fin (Fintype.card F),
                γ k • (iterCommutator err₀ (NonUnitalFreeAlgebra.of (.y i)) k.1 *
                  frobDiff F (NonUnitalFreeAlgebra.of (.y i))) := by abel
        rw [heq]
        exact (idealM F).add_mem hred_err hsum_err_ideal
      let sum_p : NonUnitalFreeAlgebra F SuperVar :=
        ∑ k : Fin (Fintype.card F),
          β k • (iterCommutator (zYIterComm F j (init.zip ss₀))
            (NonUnitalFreeAlgebra.of (.y i)) k.1 *
            frobDiff F (NonUnitalFreeAlgebra.of (.y i)))
      have hsum_p_mem : sum_p ∈ zYTailSpan F j (init ++ [i]) (i + 1) := by
        refine (zYTailSpan F j (init ++ [i]) (i + 1)).sum_mem fun k _ ↦ ?_
        refine Submodule.smul_mem _ _ ?_
        have hzip : (init ++ [i]).zip (ss₀ ++ [k.1]) = init.zip ss₀ ++ [(i, k.1)] :=
          List.zip_append hss₀_len.symm
        have hleft : iterCommutator (zYIterComm F j (init.zip ss₀))
            (NonUnitalFreeAlgebra.of (.y i)) k.1 =
            zYIterComm F j ((init ++ [i]).zip (ss₀ ++ [k.1])) := by
          rw [hzip, zYIterComm_snoc]
        have hright : frobDiff F (NonUnitalFreeAlgebra.of (.y i)) =
            embedY F (frobDiff F (NonUnitalFreeAlgebra.of i)) := by
          rw [map_frobDiff, embedY_of]
        have hterm : iterCommutator (zYIterComm F j (init.zip ss₀))
            (NonUnitalFreeAlgebra.of (.y i)) k.1 *
            frobDiff F (NonUnitalFreeAlgebra.of (.y i)) =
            zYIterComm F j ((init ++ [i]).zip (ss₀ ++ [k.1])) *
            embedY F (frobDiff F (NonUnitalFreeAlgebra.of i)) := by
          rw [hleft, hright]
        rw [hterm]
        refine Submodule.subset_span ⟨ss₀ ++ [k.1], frobDiff F (NonUnitalFreeAlgebra.of i),
          by simp [hss₀_len], fun t ht ↦ ?_, frobDiff_isOrderedQCommutatorLt F i, rfl⟩
        rcases List.mem_append.mp ht with ht1 | ht2
        · exact (hss₀_bnd t ht1).2
        · rw [List.mem_singleton.mp ht2]; exact k.2
      have herr_s'_mem :
          iterCommutator err₀ (NonUnitalFreeAlgebra.of (.y i)) s' ∈
            zYTailSpan F j (init ++ [i]) (i + 1) :=
        iterCommutator_zYTailSpan_mem j init hbound_le hs'q herr₀_mem
      have hfold_bound : boundOfList (init ++ [i]) = i + 1 :=
        boundOfList_append_singleton hinit_lt
      refine ⟨ss₀ ++ [s], sum_p + iterCommutator err₀ (NonUnitalFreeAlgebra.of (.y i)) s',
        by simp [hss₀_len], fun x hx ↦ ?_,
        by rw [hfold_bound]; exact add_mem hsum_p_mem herr_s'_mem, ?_⟩
      · rcases List.mem_append.mp hx with hx1 | hx2
        · exact hss₀_bnd x hx1
        · rw [List.mem_singleton.mp hx2]; exact ⟨hs1, hsq⟩
      · have hzip_r : (init ++ [i]).zip (rs₀ ++ [r]) = init.zip rs₀ ++ [(i, r)] :=
          List.zip_append hlen
        have hzip_s : (init ++ [i]).zip (ss₀ ++ [s]) = init.zip ss₀ ++ [(i, s)] :=
          List.zip_append hss₀_len.symm
        rw [hzip_r, hzip_s, zYIterComm_snoc, zYIterComm_snoc]
        have heq :
            iterCommutator (zYIterComm F j (init.zip rs₀)) (NonUnitalFreeAlgebra.of (.y i)) r -
              (iterCommutator (zYIterComm F j (init.zip ss₀)) (NonUnitalFreeAlgebra.of (.y i)) s +
                (sum_p + iterCommutator err₀ (NonUnitalFreeAlgebra.of (.y i)) s')) =
              (iterCommutator (zYIterComm F j (init.zip rs₀)) (NonUnitalFreeAlgebra.of (.y i)) r -
                (iterCommutator (zYIterComm F j (init.zip ss₀)) (NonUnitalFreeAlgebra.of (.y i)) r +
                  iterCommutator err₀ (NonUnitalFreeAlgebra.of (.y i)) r)) +
              (iterCommutator (zYIterComm F j (init.zip ss₀)) (NonUnitalFreeAlgebra.of (.y i)) r -
                (iterCommutator (zYIterComm F j (init.zip ss₀)) (NonUnitalFreeAlgebra.of (.y i)) s +
                  sum_p)) +
              (iterCommutator err₀ (NonUnitalFreeAlgebra.of (.y i)) r -
                iterCommutator err₀ (NonUnitalFreeAlgebra.of (.y i)) s') := by abel
        rw [heq]
        exact (idealM F).add_mem ((idealM F).add_mem herr_fold hred) herr_mod

/-- Strictly monotonic renamings of `ℕ` preserve `qCommTypeI`, `qCommTypeII`, and
`IsOrderedQCommutator`. -/
theorem IsOrderedQCommutator.rename_of_strictMono {F : Type*} [Field F] [Fintype F]
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {p : NonUnitalFreeAlgebra F ℕ}
    (hp : IsOrderedQCommutator F p) :
    IsOrderedQCommutator F (NonUnitalFreeAlgebra.rename σ p) := by
  have hnodup_map : ∀ {l : List ℕ}, l.Nodup → (l.map σ).Nodup :=
    fun h ↦ h.map hσ.injective
  have hsortedLT_map : ∀ {l : List ℕ}, l.SortedLT → (l.map σ).SortedLT := by
    intro l hl
    rw [List.sortedLT_iff_pairwise] at hl ⊢
    rw [List.pairwise_map]
    exact hl.imp fun {a b} hab ↦ hσ hab
  have hseq : ∀ (u : NonUnitalFreeAlgebra F ℕ) (lt : List (ℕ × ℕ)),
      NonUnitalFreeAlgebra.rename σ
        (iterCommutatorSeq u (lt.map fun q ↦ (NonUnitalFreeAlgebra.of q.1, q.2))) =
      iterCommutatorSeq (NonUnitalFreeAlgebra.rename σ u)
        ((lt.map fun q ↦ (σ q.1, q.2)).map fun q ↦ (NonUnitalFreeAlgebra.of q.1, q.2)) := by
    intro u lt
    rw [map_iterCommutatorSeq]
    simp [List.map_map, Function.comp_def]
  rcases hp with ⟨j₁, j₂, js, s₁, s₂, ss, hlen, hnd, hj, hs, hs₁, hs₁q, hs₂, hs₂q, hss, rfl⟩ |
      ⟨l₁, lt, hnd, hs, hlt, rfl⟩
  · refine Or.inl ⟨σ j₁, σ j₂, js.map σ, s₁, s₂, ss, by simp [hlen], ?_, hσ hj, ?_,
      hs₁, hs₁q, hs₂, hs₂q, hss, ?_⟩
    · simpa [List.map_cons] using hnodup_map hnd
    · simpa [List.map_cons] using hsortedLT_map hs
    · simp only [qCommTypeI_def, map_iterCommutatorSeq, NonUnitalFreeAlgebra.rename_of,
        List.map_cons, List.map_map, Function.comp_def, List.zip_map_left]
      congr 1
  · refine Or.inr ⟨σ l₁, lt.map (fun q ↦ (σ q.1, q.2)), ?_, ?_, ?_, ?_⟩
    · have hmap : (σ l₁ :: (lt.map fun q ↦ (σ q.1, q.2)).map Prod.fst) =
          (l₁ :: lt.map Prod.fst).map σ := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]
      exact hnodup_map hnd
    · have hmap : (lt.map fun q ↦ (σ q.1, q.2)).map Prod.fst = (lt.map Prod.fst).map σ := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]
      exact hsortedLT_map hs
    · intro t ht
      simp only [List.map_map, Function.comp_def, List.mem_map] at ht
      obtain ⟨q, hq, rfl⟩ := ht
      exact hlt q.2 (List.mem_map_of_mem hq)
    · rw [qCommTypeII_def, qCommTypeII_def, hseq, map_frobDiff, NonUnitalFreeAlgebra.rename_of]

/-- **Sorted-indices Lemma 3.3 (`lemma z variable q commutator`)**: for any strictly increasing
sequence of even variable indices `is` ($j_1 < \cdots < j_n$) and positive exponents `rs`
($r_k \ge 1$), there exist bounded exponents `ss` ($1 \le s_k < q$) and a finite $F$-linear
combination of products $f_\delta \cdot p_\delta$, where each
$f_\delta = [z_j, y_{j_1}^{(t_1)}, \ldots, y_{j_n}^{(t_n)}]$ ($0 \le t_k < q$) and each
$p_\delta$ is an ordered $q$-commutator (`IsOrderedQCommutator F p_δ`), congruent to
`zYIterComm F j (is.zip rs)` modulo `idealM F`. -/
theorem zYIterComm_sorted_mod_idealM {F : Type*} [Field F] [Fintype F]
    (j : ℕ) {is rs : List ℕ} (hlen : is.length = rs.length) (hsort : is.SortedLT)
    (hrs : ∀ r ∈ rs, 1 ≤ r) :
    ∃ ss : List ℕ,
      ss.length = is.length ∧
      (∀ s ∈ ss, 1 ≤ s ∧ s < Fintype.card F) ∧
      zYIterComm F j (is.zip rs) - zYIterComm F j (is.zip ss) ∈
        Submodule.span F
          {q : NonUnitalFreeAlgebra F SuperVar |
            ∃ (ts : List ℕ) (p : NonUnitalFreeAlgebra F ℕ),
              ts.length = is.length ∧ (∀ t ∈ ts, t < Fintype.card F) ∧
              IsOrderedQCommutator F p ∧
              q = zYIterComm F j (is.zip ts) * embedY F p} ⊔ idealM F := by
  obtain ⟨ss, err, hlen_ss, hbnd, herr_span, herr_ideal⟩ :=
    zYIterComm_sortedLT_prefix_mod_idealM (F := F) j is rs hlen hsort hrs
  have herr_le : zYTailSpan F j is (boundOfList is) ≤
      Submodule.span F
        {q : NonUnitalFreeAlgebra F SuperVar |
          ∃ (ts : List ℕ) (p : NonUnitalFreeAlgebra F ℕ),
            ts.length = is.length ∧ (∀ t ∈ ts, t < Fintype.card F) ∧
            IsOrderedQCommutator F p ∧
            q = zYIterComm F j (is.zip ts) * embedY F p} :=
    Submodule.span_mono fun _ ⟨ts, p, hts_len, hts, hp, hq⟩ ↦
      ⟨ts, p, hts_len, hts, hp.isOrderedQCommutator, hq⟩
  refine ⟨ss, hlen_ss, hbnd, ?_⟩
  rw [Submodule.mem_sup]
  exact ⟨err, herr_le herr_span, zYIterComm F j (is.zip rs) - (zYIterComm F j (is.zip ss) + err),
    herr_ideal, by abel⟩

/-- **Literal `List.range n` / `Fin n` form of Lemma 3.3 (`lemma z variable q commutator`)**:
for `n ≥ 0` and any `r : Fin n → ℕ` with `∀ k, 1 ≤ r k`, there exist `s : Fin n → ℕ` with
`1 ≤ s k < q` such that `[z_j, y_1^{(r_1)}, \ldots, y_n^{(r_n)}]` agrees modulo `idealM F` with
`[z_j, y_1^{(s_1)}, \ldots, y_n^{(s_n)}]` plus a linear combination of `f_δ * embedY F p_δ`,
where `f_δ = [z_j, y_1^{(t_1)}, \ldots, y_n^{(t_n)}]` (`t_k < q`) and
`IsOrderedQCommutator F p_δ`. -/
theorem zYIterComm_mod_idealM {F : Type*} [Field F] [Fintype F]
    (j n : ℕ) {r : Fin n → ℕ} (hr : ∀ k : Fin n, 1 ≤ r k) :
    ∃ s : Fin n → ℕ,
      (∀ k : Fin n, 1 ≤ s k ∧ s k < Fintype.card F) ∧
      zYIterComm F j ((List.finRange n).map fun k ↦ (k.1 + 1, r k)) -
          zYIterComm F j ((List.finRange n).map fun k ↦ (k.1 + 1, s k)) ∈
        Submodule.span F
          {q : NonUnitalFreeAlgebra F SuperVar |
            ∃ (t : Fin n → ℕ) (p : NonUnitalFreeAlgebra F ℕ),
              (∀ k : Fin n, t k < Fintype.card F) ∧
              IsOrderedQCommutator F p ∧
              q = zYIterComm F j ((List.finRange n).map fun k ↦ (k.1 + 1, t k)) * embedY F p} ⊔
          idealM F := by
  let is := (List.finRange n).map (fun k : Fin n ↦ k.1 + 1)
  let rs := (List.finRange n).map r
  have hlen : is.length = rs.length := by simp [is, rs]
  have hsort : is.SortedLT := by
    rw [List.sortedLT_iff_pairwise, List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [is, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    exact Nat.add_lt_add_right hab 1
  have hrs : ∀ x ∈ rs, 1 ≤ x := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact hr k
  have hzip_r : is.zip rs = (List.finRange n).map fun k ↦ (k.1 + 1, r k) := by
    apply List.ext_getElem
    · simp [is, rs]
    · intro idx _ hi2
      simp only [is, rs, List.getElem_zip, List.getElem_map, List.getElem_finRange]
  obtain ⟨ss, hss_len, hss_bnd, hmem⟩ := zYIterComm_sorted_mod_idealM (F := F) j hlen hsort hrs
  let s : Fin n → ℕ := fun k ↦ ss[k.1]'(by rw [hss_len]; simp [is])
  have hzip_s : is.zip ss = (List.finRange n).map fun k ↦ (k.1 + 1, s k) := by
    apply List.ext_getElem
    · simp [is, hss_len]
    · intro idx _ hi2
      simp [is, s]
  have hs_bnd : ∀ k : Fin n, 1 ≤ s k ∧ s k < Fintype.card F := fun k ↦
    hss_bnd (s k) (List.getElem_mem _)
  refine ⟨s, hs_bnd, ?_⟩
  rw [← hzip_r, ← hzip_s]
  have hspan_le :
      Submodule.span F
        {q : NonUnitalFreeAlgebra F SuperVar |
          ∃ (ts : List ℕ) (p : NonUnitalFreeAlgebra F ℕ),
            ts.length = is.length ∧ (∀ t ∈ ts, t < Fintype.card F) ∧
            IsOrderedQCommutator F p ∧
            q = zYIterComm F j (is.zip ts) * embedY F p} ≤
      Submodule.span F
        {q : NonUnitalFreeAlgebra F SuperVar |
          ∃ (t : Fin n → ℕ) (p : NonUnitalFreeAlgebra F ℕ),
            (∀ k : Fin n, t k < Fintype.card F) ∧
            IsOrderedQCommutator F p ∧
            q = zYIterComm F j ((List.finRange n).map fun k ↦ (k.1 + 1, t k)) * embedY F p} := by
    refine Submodule.span_mono ?_
    rintro _ ⟨ts, p, hts_len, hts_bnd, hp, rfl⟩
    let t : Fin n → ℕ := fun k ↦ ts[k.1]'(by rw [hts_len]; simp [is])
    have hzip_t : is.zip ts = (List.finRange n).map fun k ↦ (k.1 + 1, t k) := by
      apply List.ext_getElem
      · simp [is, hts_len]
      · intro idx _ hi2
        simp [is, t]
    exact ⟨t, p, fun k ↦ hts_bnd (t k) (List.getElem_mem _), hp, by rw [hzip_t]⟩
  exact sup_le_sup_right hspan_le (idealM F) hmem

/-- General `List (ℕ × ℕ)` form of Lemma 3.3 for pairs `ys` with strictly increasing first
components and positive second components. -/
theorem zYIterComm_mod_idealM_nat {F : Type*} [Field F] [Fintype F]
    (j : ℕ) {ys : List (ℕ × ℕ)} (hsort : (ys.map Prod.fst).SortedLT)
    (hpos : ∀ s ∈ ys.map Prod.snd, 1 ≤ s) :
    ∃ ss : List ℕ,
      ss.length = ys.length ∧
      (∀ s ∈ ss, 1 ≤ s ∧ s < Fintype.card F) ∧
      zYIterComm F j ys - zYIterComm F j ((ys.map Prod.fst).zip ss) ∈
        Submodule.span F
          {q : NonUnitalFreeAlgebra F SuperVar |
            ∃ (ts : List ℕ) (p : NonUnitalFreeAlgebra F ℕ),
              ts.length = ys.length ∧ (∀ t ∈ ts, t < Fintype.card F) ∧
              IsOrderedQCommutator F p ∧
              q = zYIterComm F j ((ys.map Prod.fst).zip ts) * embedY F p} ⊔ idealM F := by
  have hzip : ∀ l : List (ℕ × ℕ), (l.map Prod.fst).zip (l.map Prod.snd) = l := fun l ↦ by
    induction l with
    | nil => rfl
    | cons p tl ih => simp only [List.map_cons, List.zip_cons_cons, ih, Prod.mk.eta]
  obtain ⟨ss, hlen, hbnd, hmem⟩ :=
    zYIterComm_sorted_mod_idealM (F := F) j
      (by simp : (ys.map Prod.fst).length = (ys.map Prod.snd).length) hsort hpos
  refine ⟨ss, by simpa using hlen, hbnd, ?_⟩
  rw [hzip ys] at hmem
  simpa using hmem

end ExponentReduction

end Papers.arxiv_2105_03359
