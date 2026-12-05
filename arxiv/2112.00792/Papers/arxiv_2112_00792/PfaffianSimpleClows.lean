module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00792.PfaffianSimpleMatchings

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bijection Between Simple Valid Clow Sequences and Perfect Matchings

Establishes the bijection between simple valid clow sequences of total length `t`
and canonical perfect matchings of `Fin (2 * t)`, proving
`sum_simple_clowSeqWeight_eq_pfaffian` over every commutative ring `R`.
-/

public section

namespace Papers.arxiv_2112_00792

open Matrix

section SimpleClowsBijection

/-- **Bijection between Simple Valid Clow Sequences and Canonical Perfect Matchings**:
every canonical matching `σ` arises as the matching of a UNIQUE simple valid clow sequence `C`! -/
theorem exists_unique_simpleClowSeq_of_canonicalMatching {t : ℕ} (ht : 0 < t)
    (σ : Equiv.Perm (Fin (2 * t))) :
    ∃! C : List (List (Fin (2 * t))),
      ∃ (hval : IsValidClowSeq ht C) (hs : IsSimpleClowSeq C),
        matchingInvolution (clowSeqPerm ht hval hs) = matchingInvolution σ := by
  classical
  let f : Equiv.Perm (Fin (2 * t)) := matchingInvolution σ
  have hf_inv : ∀ x, f (f x) = x := matchingInvolution_self σ
  have hf_ne : ∀ x, f x ≠ x := matchingInvolution_ne σ
  let g : Equiv.Perm (Fin (2 * t)) := f * matePerm t
  have hg_conj : ∀ x, g⁻¹ x = mate (g (mate x)) := by
    intro x
    have h1 : f⁻¹ = f := by
      apply Equiv.ext; intro y; exact (Equiv.symm_apply_eq f).2 (hf_inv y).symm
    simp [g, mul_inv_rev, h1, matePerm_inv, matePerm_apply, mate_mate]
  -- Key lemma: NO orbit of `g` ever meets both `x` and `mate x`!
  have hg_no_mate : ∀ (k : ℕ) (x : Fin (2 * t)), (g ^ k) x ≠ mate x := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro x hEq
      cases k with
      | zero => exact mate_ne x hEq.symm
      | succ k' =>
        cases k' with
        | zero =>
          change f (mate x) = mate x at hEq
          exact hf_ne (mate x) hEq
        | succ k'' =>
          -- Apply `g⁻¹` to `(g ^ (k'' + 2)) x = mate x`:
          -- `(g ^ (k'' + 1)) x = g⁻¹ (mate x) = mate (g x)`!
          have h1 : (g ^ (k'' + 1)) x = mate (g x) := by
            have hpow : (g ^ (k'' + 2)) x = g ((g ^ (k'' + 1)) x) := by
              rw [pow_succ', Equiv.Perm.mul_apply]
            have h2 := congrArg (fun z => g⁻¹ z) (hpow.symm.trans hEq)
            change g.symm (g ((g ^ (k'' + 1)) x)) = g⁻¹ (mate x) at h2
            rw [Equiv.symm_apply_apply, hg_conj, mate_mate] at h2
            exact h2
          have hstep : (g ^ k'') (g x) = mate (g x) := by
            rwa [pow_succ, Equiv.Perm.mul_apply] at h1
          exact ih k'' (by omega) (g x) hstep
  -- Notice `clowSeqPerm` satisfies `matchingInvolution (clowSeqPerm) = f` iff for every clow `c ∈
  -- C`, each consecutive cyclic step `(v, w)` in `c` satisfies `w = g v`!
  have hchar : ∀ (C : List (List (Fin (2 * t)))) (hval : IsValidClowSeq ht C)
      (hs : IsSimpleClowSeq C),
      matchingInvolution (clowSeqPerm ht hval hs) = f ↔
      ∀ c ∈ C, match c with
        | [] => True
        | v₀ :: ws =>
          ∀ i (hi : i < (v₀ :: ws).length),
            (v₀ :: ws)[(i + 1) % (v₀ :: ws).length]'(Nat.mod_lt _ (by simp)) =
              g ((v₀ :: ws)[i]'hi) := by
    intro C hval hs
    let π := clowSeqPerm ht hval hs
    have hmatch_iff : matchingInvolution π = f ↔
        ∀ i : Fin t, π ⟨2 * i.1 + 1, by omega⟩ = f (π ⟨2 * i.1, by omega⟩) := by
      constructor
      · intro h i
        have h1 := congrArg (fun p => p (π ⟨2 * i.1, by omega⟩)) h
        simp only [matchingInvolution_def, Equiv.Perm.coe_mul, Function.comp_apply,
          matePerm_apply] at h1
        change π (mate (π.symm (π ⟨2 * i.1, by omega⟩))) = f (π ⟨2 * i.1, by omega⟩) at h1
        rw [Equiv.symm_apply_apply] at h1
        have hm : mate (⟨2 * i.1, by omega⟩ : Fin (2 * t)) = ⟨2 * i.1 + 1, by omega⟩ := by
          ext; simp [mate_def]
        rw [hm] at h1; exact h1
      · intro h
        ext x
        let k := π⁻¹ x
        have hx : x = π k := (Equiv.apply_symm_apply π x).symm
        rw [hx]
        simp only [matchingInvolution_def, Equiv.Perm.coe_mul, Function.comp_apply,
          matePerm_apply]
        change (π (mate (π.symm (π k)))).1 = (f (π k)).1
        rw [Equiv.symm_apply_apply]
        let q : Fin t := ⟨k.1 / 2, by omega⟩
        by_cases hmod : k.1 % 2 = 0
        · have hk : k = ⟨2 * q.1, by omega⟩ := Fin.ext (by dsimp [q]; omega)
          have hkm : mate k = ⟨2 * q.1 + 1, by omega⟩ :=
            Fin.ext (by simp [mate_def, hmod, q]; omega)
          rw [hkm, hk, h q]
        · have hk : k = ⟨2 * q.1 + 1, by omega⟩ := Fin.ext (by dsimp [q]; omega)
          have hkm : mate k = ⟨2 * q.1, by omega⟩ := Fin.ext (by simp [mate_def, hmod, q]; omega)
          rw [hkm, hk, h q, hf_inv]
    rw [hmatch_iff]
    -- Relate pairs `(π (2*i), π (2*i+1))` to cyclic consecutive pairs `(mate v_j, v_{j+1})` in each
    -- clow!
    have hpairs : ∀ (D : List (List (Fin (2 * t)))),
        (∀ c ∈ D, c ≠ []) →
        ((∀ i : Fin (D.map List.length).sum,
          (clowSeqVerts D)[2 * i.1 + 1]'(by rw [clowSeqVerts_length]; omega) =
            f ((clowSeqVerts D)[2 * i.1]'(by rw [clowSeqVerts_length]; omega))) ↔
         ∀ c ∈ D, match c with
           | [] => True
           | v₀ :: ws =>
             ∀ j (hj : j < (v₀ :: ws).length),
               (v₀ :: ws)[(j + 1) % (v₀ :: ws).length]'(Nat.mod_lt _ (by simp)) =
                 g ((v₀ :: ws)[j]'hj)) := by
      intro D
      induction D with
      | nil => intro _; simp
      | cons c cs ih =>
        intro hneD
        have hc_ne := hneD c (List.mem_cons_self ..)
        have hcs_ne : ∀ d ∈ cs, d ≠ [] := fun d hd => hneD d (List.mem_cons_of_mem _ hd)
        obtain ⟨v₀, ws, rfl⟩ := List.exists_cons_of_ne_nil hc_ne
        have hsingle : ∀ j (hj : j < (v₀ :: ws).length),
            (clowVerts (v₀ :: ws))[2 * j]'(by rw [clowVerts_length]; omega) =
              mate ((v₀ :: ws)[j]'hj) ∧
            (clowVerts (v₀ :: ws))[2 * j + 1]'(by rw [clowVerts_length]; omega) =
              (v₀ :: ws)[(j + 1) % (v₀ :: ws).length]'(Nat.mod_lt _ (by simp)) := by
          intro j hj
          have hpair_at : ∀ (L : List (Fin (2 * t))) (q : ℕ) (hq : q < L.length),
              (L.flatMap fun v => [v, mate v])[2 * q]'(by simp [List.length_flatMap]; omega) =
                L[q]'hq ∧
              (L.flatMap fun v => [v, mate v])[2 * q + 1]'(by simp [List.length_flatMap]; omega) =
                mate (L[q]'hq) := by
            intro L
            induction L with
            | nil => intro q hq; simp at hq
            | cons a as iha =>
              intro q hq
              cases q with
              | zero => simp
              | succ q' =>
                have hrec := iha q' (by simp at hq; omega)
                have h1 : 2 * (q' + 1) = 2 * q' + 1 + 1 := by omega
                simp only [List.flatMap_cons, List.cons_append, List.nil_append, h1,
                  List.getElem_cons_succ]
                exact hrec
          simp only [clowVerts_cons]
          have hplen : ((v₀ :: ws).flatMap fun v => [v, mate v]).length =
            2 * (v₀ :: ws).length := by
            simp [List.length_flatMap]; omega
          constructor
          · have hlt : 2 * j < (((v₀ :: ws).flatMap fun v => [v, mate v]).drop 1).length := by
              rw [List.length_drop, hplen]; omega
            rw [List.getElem_append_left hlt, List.getElem_drop]
            have h12 : 1 + 2 * j = 2 * j + 1 := by omega
            simp only [h12]
            exact (hpair_at (v₀ :: ws) j hj).2
          · by_cases hlt : j + 1 < (v₀ :: ws).length
            · have hlt' : 2 * j +
                1 < (((v₀ :: ws).flatMap fun v => [v, mate v]).drop 1).length := by
                rw [List.length_drop, hplen]; omega
              simp only [List.getElem_append_left hlt', List.getElem_drop, Nat.mod_eq_of_lt hlt]
              have h2 : 1 + (2 * j + 1) = 2 * (j + 1) := by omega
              simp only [h2]
              exact (hpair_at (v₀ :: ws) (j + 1) hlt).1
            · have hjeq : j + 1 = (v₀ :: ws).length := by omega
              have hge : (((v₀ :: ws).flatMap fun v => [v, mate v]).drop 1).length ≤ 2 * j + 1 := by
                rw [List.length_drop, hplen]; omega
              simp only [List.getElem_append_right hge, hjeq, Nat.mod_self]
              simp
        constructor
        · intro hall d hd
          rcases List.mem_cons.1 hd with rfl | hcs
          · intro j hj
            have h0 := hall ⟨j, by simp only [List.map_cons, List.sum_cons]; omega⟩
            have hlt1 : 2 * j < (clowVerts (v₀ :: ws)).length := by rw [clowVerts_length]; omega
            have hlt2 : 2 * j + 1 < (clowVerts (v₀ :: ws)).length := by rw [clowVerts_length]; omega
            simp only [clowSeqVerts_def, List.map_cons, List.flatten_cons,
              List.getElem_append_left hlt1, List.getElem_append_left hlt2] at h0
            rw [(hsingle j hj).1, (hsingle j hj).2] at h0
            exact h0
          · refine (ih hcs_ne).1 (fun i => ?_) d hcs
            have h0 := hall ⟨(v₀ :: ws).length + i.1, by
              simp only [List.map_cons, List.sum_cons]; omega⟩
            have hlen1 : (clowVerts (v₀ :: ws)).length = 2 * (v₀ :: ws).length := clowVerts_length _
            have hge1 : (clowVerts (v₀ :: ws)).length ≤ 2 * ((v₀ :: ws).length + i.1) := by omega
            have hge2 : (clowVerts (v₀ :: ws)).length ≤ 2 * ((v₀ :: ws).length + i.1) + 1 := by
              omega
            simp only [clowSeqVerts_def, List.map_cons, List.flatten_cons,
              List.getElem_append_right hge1, List.getElem_append_right hge2] at h0
            have ha1 : 2 * ((v₀ :: ws).length + i.1) - (clowVerts (v₀ :: ws)).length = 2 * i.1 := by
              omega
            have ha2 : 2 * ((v₀ :: ws).length + i.1) + 1 - (clowVerts (v₀ :: ws)).length =
                2 * i.1 + 1 := by omega
            simpa only [ha1, ha2, clowSeqVerts_def] using h0
        · intro hall i
          by_cases hi : i.1 < (v₀ :: ws).length
          · have hlt1 : 2 * i.1 < (clowVerts (v₀ :: ws)).length := by rw [clowVerts_length]; omega
            have hlt2 : 2 * i.1 + 1 < (clowVerts (v₀ :: ws)).length := by
              rw [clowVerts_length]; omega
            simp only [clowSeqVerts_def, List.map_cons, List.flatten_cons,
              List.getElem_append_left hlt1, List.getElem_append_left hlt2]
            rw [(hsingle i.1 hi).1, (hsingle i.1 hi).2]
            exact hall (v₀ :: ws) (List.mem_cons_self ..) i.1 hi
          · have hge : (v₀ :: ws).length ≤ i.1 := not_lt.1 hi
            have hlen1 : (clowVerts (v₀ :: ws)).length = 2 * (v₀ :: ws).length := clowVerts_length _
            have hge1 : (clowVerts (v₀ :: ws)).length ≤ 2 * i.1 := by omega
            have hge2 : (clowVerts (v₀ :: ws)).length ≤ 2 * i.1 + 1 := by omega
            simp only [clowSeqVerts_def, List.map_cons, List.flatten_cons,
              List.getElem_append_right hge1, List.getElem_append_right hge2]
            have hi' : i.1 - (v₀ :: ws).length < (cs.map List.length).sum := by
              have hlt := i.2
              simp only [List.map_cons, List.sum_cons] at hlt
              omega
            have hcs := (ih hcs_ne).2 (fun d hd => hall d (List.mem_cons_of_mem _ hd))
              ⟨i.1 - (v₀ :: ws).length, hi'⟩
            have ha1 : 2 * i.1 - (clowVerts (v₀ :: ws)).length =
                2 * (i.1 - (v₀ :: ws).length) := by omega
            have ha2 : 2 * i.1 + 1 - (clowVerts (v₀ :: ws)).length =
                2 * (i.1 - (v₀ :: ws).length) + 1 := by omega
            simpa only [ha1, ha2, clowSeqVerts_def] using hcs
    have hp := hpairs C (fun c hc => isValidClow_ne_nil (hval.2.1 c hc))
    rw [← hp]
    constructor
    · intro h i
      exact h ⟨i.1, by have := hval.1; omega⟩
    · intro h i
      exact h ⟨i.1, by have := hval.1; omega⟩
  -- For any `x`, let `ord x` be the minimal positive `k` with `(g ^ k) x = x` (finite orbit order).
  have hord_ex : ∀ x : Fin (2 * t), ∃ k ≥ 1, (g ^ k) x = x := by
    intro x
    exact ⟨orderOf g, orderOf_pos g, by rw [pow_orderOf_eq_one]; rfl⟩
  let ord : Fin (2 * t) → ℕ := fun x => Nat.find (hord_ex x)
  have hord_pos : ∀ x, 1 ≤ ord x := fun x => (Nat.find_spec (hord_ex x)).1
  have hord_pow : ∀ x, (g ^ ord x) x = x := fun x => (Nat.find_spec (hord_ex x)).2
  have hord_min : ∀ x k, 1 ≤ k → k < ord x → (g ^ k) x ≠ x := fun x k hk hlt hEq =>
    Nat.find_min (hord_ex x) hlt ⟨hk, hEq⟩
  let orbList : Fin (2 * t) → List (Fin (2 * t)) := fun x =>
    (List.range (ord x)).map fun k => (g ^ k) x
  have horb_nodup_blk : ∀ x, ((orbList x).map blockOf).Nodup := by
    intro x
    rw [List.map_map, List.nodup_map_iff_inj_on (List.nodup_range)]
    intro a ha b hb hEq
    simp only [List.mem_range] at ha hb
    wlog hab : a ≤ b generalizing a b
    · exact (this b a hEq.symm hb ha (by omega)).symm
    by_contra hne
    have hlt : a < b := lt_of_le_of_ne hab hne
    rcases blockOf_eq_iff.1 hEq with h1 | h1
    · -- `(g ^ b) x = (g ^ a) x` → `(g ^ (b - a)) x = x` with `1 ≤ b - a < ord x`!
      have hsub : (g ^ (b - a)) x = x := by
        apply (g ^ a).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hab]; exact h1
      exact hord_min x (b - a) (by omega) (by omega) hsub
    · -- `(g ^ b) x = mate ((g ^ a) x)` → `(g ^ (b - a)) ((g ^ a) x) = mate ((g ^ a) x)`!
      have hsub : (g ^ (b - a)) ((g ^ a) x) = mate ((g ^ a) x) := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hab]; exact h1
      exact hg_no_mate (b - a) ((g ^ a) x) hsub
  have horb_g : ∀ x j (hj : j < (orbList x).length),
      (orbList x)[(j + 1) % (orbList x).length]'(Nat.mod_lt _ (by
        simp only [orbList, List.length_map, List.length_range]
        exact Nat.lt_of_lt_of_le Nat.zero_lt_one (hord_pos x))) =
        g ((orbList x)[j]'hj) := by
    intro x j hj
    have hlen : (orbList x).length = ord x := by simp [orbList]
    have hj' : j < ord x := hlen ▸ hj
    by_cases hlt : j + 1 < ord x
    · simp only [orbList, List.length_map, List.length_range, Nat.mod_eq_of_lt hlt,
        List.getElem_map, List.getElem_range]
      rw [pow_succ', Equiv.Perm.mul_apply]
    · have hjeq : j + 1 = ord x := by omega
      simp only [orbList, List.length_map, List.length_range, hjeq, Nat.mod_self,
        List.getElem_map, List.getElem_range, pow_zero, Equiv.Perm.coe_one, id_eq]
      rw [← Equiv.Perm.mul_apply, ← pow_succ', hjeq, hord_pow]
  -- Pick heads `h : Fin t` whose orbit `orbList (evenVert h)` has `h` as minimum block!
  let isMinHead : Fin t → Prop := fun h =>
    ∀ k < ord (evenVert h), h ≤ blockOf ((g ^ k) (evenVert h))
  let heads : List (Fin t) := (List.finRange t).filter fun h => decide (isMinHead h)
  let C₀ : List (List (Fin (2 * t))) := heads.map fun h => orbList (evenVert h)
  -- Show every block `b : Fin t` belongs to `orbList (evenVert h)` for a UNIQUE `h ∈ heads`!
  have hblk_orbit : ∀ b : Fin t, ∃! h : Fin t,
      isMinHead h ∧ b ∈ (orbList (evenVert h)).map blockOf := by
    intro b
    -- Consider the set of blocks in `orbList (evenVert b)` (its minimum `h` is the unique
    -- min-head!).
    let B := ((orbList (evenVert b)).map blockOf).toFinset
    have hB_ne : B.Nonempty := ⟨b, List.mem_toFinset.2 (List.mem_map.2 ⟨evenVert b,
      List.mem_map.2 ⟨0, List.mem_range.2 (hord_pos _), by simp⟩, blockOf_evenVert b⟩)⟩
    let h := B.min' hB_ne
    have hh_mem : h ∈ (orbList (evenVert b)).map blockOf :=
      List.mem_toFinset.1 (Finset.min'_mem B hB_ne)
    rcases List.mem_map.1 hh_mem with ⟨z, hz, hzb⟩
    rcases List.mem_map.1 hz with ⟨k₀, hk₀, rfl⟩
    -- Either `(g ^ k₀) (evenVert b) = evenVert h` or `= mate (evenVert h)`!
    have hsame_blks : ∀ (x : Fin (2 * t)) (k : ℕ),
        ∃ j < ord x, (g ^ k) x = (g ^ j) x := by
      intro x k
      refine ⟨k % ord x, Nat.mod_lt _ (hord_pos x), ?_⟩
      have hdiv : ∀ q, (g ^ (ord x * q)) x = x := by
        intro q; induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hord_pow, ih]
      conv_lhs =>
        rw [← Nat.div_add_mod k (ord x), pow_add, Equiv.Perm.mul_apply,
          show (g ^ (ord x * (k / ord x))) ((g ^ (k % ord x)) x) =
               (g ^ (k % ord x)) ((g ^ (ord x * (k / ord x))) x) by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm, pow_add, Equiv.Perm.mul_apply],
          hdiv]
    have hmem_orb : ∀ x y, (∃ k, (g ^ k) x = y) →
        ∀ w, (∃ m, (g ^ m) x = w) ↔ (∃ m, (g ^ m) y = w) := by
      rintro x y ⟨k, rfl⟩ w
      constructor
      · rintro ⟨m, rfl⟩
        rcases hsame_blks x k with ⟨k', hk', hk'_eq⟩
        refine ⟨m + (ord x - k'), ?_⟩
        rw [hk'_eq, ← Equiv.Perm.mul_apply, ← pow_add,
          show m + (ord x - k') + k' = m + ord x by omega, pow_add, Equiv.Perm.mul_apply,
          hord_pow]
      · rintro ⟨m, rfl⟩
        exact ⟨m + k, by rw [pow_add, Equiv.Perm.mul_apply]⟩
    have hmate_orb : ∀ x m, (g ^ m) (mate x) = mate ((g⁻¹ ^ m) x) := by
      intro x m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply g (g ^ m), ih, pow_succ',
          Equiv.Perm.mul_apply g⁻¹ (g⁻¹ ^ m), hg_conj, mate_mate]
    have hinv_mem : ∀ x m, ∃ k, (g ^ k) x = (g⁻¹ ^ m) x := by
      intro x m
      refine ⟨m * (ord x - 1), ?_⟩
      induction m with
      | zero => simp
      | succ m ih =>
        have hmul : (m + 1) * (ord x - 1) = m * (ord x - 1) + (ord x - 1) :=
          Nat.succ_mul m (ord x - 1)
        rw [hmul, Nat.add_comm, pow_add, Equiv.Perm.mul_apply, ih,
          pow_succ', Equiv.Perm.mul_apply]
        apply g.injective
        change g ((g ^ (ord x - 1)) ((g⁻¹ ^ m) x)) = g (g.symm ((g⁻¹ ^ m) x))
        rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
          show ord x - 1 + 1 = ord x by have := hord_pos x; omega]
        -- `(g ^ ord x)` fixes every point in the orbit of `x`, in particular `(g⁻¹ ^ m) x`!
        have hfix : ∀ u, (∃ j, (g ^ j) x = u) → (g ^ ord x) u = u := by
          rintro u ⟨j, rfl⟩
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm, pow_add, Equiv.Perm.mul_apply,
            hord_pow]
        exact hfix _ ⟨m * (ord x - 1), ih⟩
    have horb_blks_eq : ∀ b', b' ∈ (orbList (evenVert h)).map blockOf ↔
        b' ∈ (orbList (evenVert b)).map blockOf := by
      intro b'
      rcases blockOf_eq_iff.1 (hzb.trans (blockOf_evenVert h).symm) with hEq | hEq
      · -- `evenVert h = (g ^ k₀) (evenVert b)`
        constructor
        · intro hb'
          rcases List.mem_map.1 hb' with ⟨w, hw, rfl⟩
          rcases List.mem_map.1 hw with ⟨m, _, rfl⟩
          have h1 : ∃ j, (g ^ j) (evenVert b) = (g ^ m) (evenVert h) :=
            (hmem_orb (evenVert b) (evenVert h) ⟨k₀, hEq.symm⟩ _).2 ⟨m, rfl⟩
          rcases h1 with ⟨j, hj⟩
          rcases hsame_blks (evenVert b) j with ⟨j', hj', hj'_eq⟩
          exact List.mem_map.2 ⟨(g ^ j') (evenVert b),
            List.mem_map.2 ⟨j', List.mem_range.2 hj', rfl⟩, by rw [← hj'_eq, hj]⟩
        · intro hb'
          rcases List.mem_map.1 hb' with ⟨w, hw, rfl⟩
          rcases List.mem_map.1 hw with ⟨m, _, rfl⟩
          have h1 : ∃ j, (g ^ j) (evenVert h) = (g ^ m) (evenVert b) :=
            (hmem_orb (evenVert b) (evenVert h) ⟨k₀, hEq.symm⟩ _).1 ⟨m, rfl⟩
          rcases h1 with ⟨j, hj⟩
          rcases hsame_blks (evenVert h) j with ⟨j', hj', hj'_eq⟩
          exact List.mem_map.2 ⟨(g ^ j') (evenVert h),
            List.mem_map.2 ⟨j', List.mem_range.2 hj', rfl⟩, by rw [← hj'_eq, hj]⟩
      · -- `evenVert h = mate ((g ^ k₀) (evenVert b))`
        constructor
        · intro hb'
          rcases List.mem_map.1 hb' with ⟨w, hw, rfl⟩
          rcases List.mem_map.1 hw with ⟨m, _, rfl⟩
          rw [hEq, hmate_orb, blockOf_mate]
          rcases hinv_mem ((g ^ k₀) (evenVert b)) m with ⟨r, hr⟩
          rw [← hr]
          have h1 : ∃ j, (g ^ j) (evenVert b) = (g ^ r) ((g ^ k₀) (evenVert b)) :=
            (hmem_orb (evenVert b) _ ⟨k₀, rfl⟩ _).2 ⟨r, rfl⟩
          rcases h1 with ⟨j, hj⟩
          rcases hsame_blks (evenVert b) j with ⟨j', hj', hj'_eq⟩
          exact List.mem_map.2 ⟨(g ^ j') (evenVert b),
            List.mem_map.2 ⟨j', List.mem_range.2 hj', rfl⟩, by rw [← hj'_eq, hj]⟩
        · intro hb'
          rcases List.mem_map.1 hb' with ⟨w, hw, rfl⟩
          rcases List.mem_map.1 hw with ⟨m, _, rfl⟩
          have h1 : ∃ r, (g ^ r) ((g ^ k₀) (evenVert b)) = (g ^ m) (evenVert b) :=
            (hmem_orb (evenVert b) _ ⟨k₀, rfl⟩ _).1 ⟨m, rfl⟩
          rcases h1 with ⟨r, hr⟩
          -- `mate ((g ^ r) z) = (g⁻¹ ^ r) (mate z) = (g ^ j) (evenVert h)`!
          have h2 : mate ((g ^ r) ((g ^ k₀) (evenVert b))) = (g⁻¹ ^ r) (evenVert h) := by
            rw [hEq, ← mate_mate ((g⁻¹ ^ r) _), ← hmate_orb, mate_mate]
          rcases hinv_mem (evenVert h) r with ⟨j, hj⟩
          rcases hsame_blks (evenVert h) j with ⟨j', hj', hj'_eq⟩
          exact List.mem_map.2 ⟨(g ^ j') (evenVert h),
            List.mem_map.2 ⟨j', List.mem_range.2 hj', rfl⟩, by
              rw [← hj'_eq, hj, ← h2, hr, blockOf_mate]⟩
    have hh_min : isMinHead h := by
      intro k hk
      have hmem : blockOf ((g ^ k) (evenVert h)) ∈ B :=
        List.mem_toFinset.2 ((horb_blks_eq _).1 (List.mem_map.2 ⟨(g ^ k) (evenVert h),
          List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩, rfl⟩))
      exact Finset.min'_le B _ hmem
    have hb_in : b ∈ (orbList (evenVert h)).map blockOf :=
      (horb_blks_eq b).2 (List.mem_map.2 ⟨evenVert b,
        List.mem_map.2 ⟨0, List.mem_range.2 (hord_pos _), by simp⟩, blockOf_evenVert b⟩)
    refine ⟨h, ⟨hh_min, hb_in⟩, ?_⟩
    rintro h' ⟨hh'_min, hb_in'⟩
    -- Both `orbList (evenVert h)` and `orbList (evenVert h')` contain block `b`, so they have the
    -- SAME set of blocks, hence their minimum blocks `h` and `h'` are equal!
    have hsame_h' : ∀ b', b' ∈ (orbList (evenVert h')).map blockOf ↔
        b' ∈ (orbList (evenVert h)).map blockOf := by
      rcases List.mem_map.1 hb_in with ⟨u, hu, hub⟩
      rcases List.mem_map.1 hu with ⟨k₁, _, rfl⟩
      rcases List.mem_map.1 hb_in' with ⟨v, hv, hvb⟩
      rcases List.mem_map.1 hv with ⟨k₂, _, rfl⟩
      have hrel : (g ^ k₂) (evenVert h') = (g ^ k₁) (evenVert h) ∨
          (g ^ k₂) (evenVert h') = mate ((g ^ k₁) (evenVert h)) :=
        blockOf_eq_iff.1 (hub.trans hvb.symm)
      intro b'
      rcases hrel with hEq | hEq
      · constructor
        · intro hb'
          rcases List.mem_map.1 hb' with ⟨w, hw, rfl⟩
          rcases List.mem_map.1 hw with ⟨m, _, rfl⟩
          have h1 : ∃ r, (g ^ r) ((g ^ k₂) (evenVert h')) = (g ^ m) (evenVert h') :=
            (hmem_orb (evenVert h') _ ⟨k₂, rfl⟩ _).1 ⟨m, rfl⟩
          rcases h1 with ⟨r, hr⟩
          rw [hEq] at hr
          have h2 : ∃ j, (g ^ j) (evenVert h) = (g ^ m) (evenVert h') :=
            (hmem_orb (evenVert h) _ ⟨k₁, rfl⟩ _).2 ⟨r, hr⟩
          rcases h2 with ⟨j, hj⟩
          rcases hsame_blks (evenVert h) j with ⟨j', hj', hj'_eq⟩
          exact List.mem_map.2 ⟨(g ^ j') (evenVert h),
            List.mem_map.2 ⟨j', List.mem_range.2 hj', rfl⟩, by rw [← hj'_eq, hj]⟩
        · intro hb'
          rcases List.mem_map.1 hb' with ⟨w, hw, rfl⟩
          rcases List.mem_map.1 hw with ⟨m, _, rfl⟩
          have h1 : ∃ r, (g ^ r) ((g ^ k₁) (evenVert h)) = (g ^ m) (evenVert h) :=
            (hmem_orb (evenVert h) _ ⟨k₁, rfl⟩ _).1 ⟨m, rfl⟩
          rcases h1 with ⟨r, hr⟩
          rw [← hEq] at hr
          have h2 : ∃ j, (g ^ j) (evenVert h') = (g ^ m) (evenVert h) :=
            (hmem_orb (evenVert h') _ ⟨k₂, rfl⟩ _).2 ⟨r, hr⟩
          rcases h2 with ⟨j, hj⟩
          rcases hsame_blks (evenVert h') j with ⟨j', hj', hj'_eq⟩
          exact List.mem_map.2 ⟨(g ^ j') (evenVert h'),
            List.mem_map.2 ⟨j', List.mem_range.2 hj', rfl⟩, by rw [← hj'_eq, hj]⟩
      · have hmate_rev : ∀ (x : Fin (2 * t)) (r : ℕ), mate ((g ^ r) x) = (g⁻¹ ^ r) (mate x) := by
          intro x r; induction r with
          | zero => simp
          | succ r ihr =>
            rw [pow_succ', Equiv.Perm.mul_apply g (g ^ r), pow_succ',
              Equiv.Perm.mul_apply g⁻¹ (g⁻¹ ^ r), hg_conj, ← ihr, mate_mate]
        constructor
        · intro hb'
          rcases List.mem_map.1 hb' with ⟨w, hw, rfl⟩
          rcases List.mem_map.1 hw with ⟨m, _, rfl⟩
          have h1 : ∃ r, (g ^ r) ((g ^ k₂) (evenVert h')) = (g ^ m) (evenVert h') :=
            (hmem_orb (evenVert h') _ ⟨k₂, rfl⟩ _).1 ⟨m, rfl⟩
          rcases h1 with ⟨r, hr⟩
          rw [hEq, hmate_orb] at hr
          rcases hinv_mem ((g ^ k₁) (evenVert h)) r with ⟨s, hs⟩
          have h2 : ∃ j, (g ^ j) (evenVert h) = (g ^ s) ((g ^ k₁) (evenVert h)) :=
            (hmem_orb (evenVert h) _ ⟨k₁, rfl⟩ _).2 ⟨s, rfl⟩
          rcases h2 with ⟨j, hj⟩
          rcases hsame_blks (evenVert h) j with ⟨j', hj', hj'_eq⟩
          exact List.mem_map.2 ⟨(g ^ j') (evenVert h),
            List.mem_map.2 ⟨j', List.mem_range.2 hj', rfl⟩, by
              rw [← hj'_eq, hj, hs, ← blockOf_mate, hr]⟩
        · intro hb'
          rcases List.mem_map.1 hb' with ⟨w, hw, rfl⟩
          rcases List.mem_map.1 hw with ⟨m, _, rfl⟩
          have h1 : ∃ r, (g ^ r) ((g ^ k₁) (evenVert h)) = (g ^ m) (evenVert h) :=
            (hmem_orb (evenVert h) _ ⟨k₁, rfl⟩ _).1 ⟨m, rfl⟩
          rcases h1 with ⟨r, hr⟩
          have h2 := congrArg mate hr
          rw [hmate_rev, ← hEq] at h2
          rcases hinv_mem ((g ^ k₂) (evenVert h')) r with ⟨s, hs⟩
          have h3 : ∃ j, (g ^ j) (evenVert h') = (g ^ s) ((g ^ k₂) (evenVert h')) :=
            (hmem_orb (evenVert h') _ ⟨k₂, rfl⟩ _).2 ⟨s, rfl⟩
          rcases h3 with ⟨j, hj⟩
          rcases hsame_blks (evenVert h') j with ⟨j', hj', hj'_eq⟩
          exact List.mem_map.2 ⟨(g ^ j') (evenVert h'),
            List.mem_map.2 ⟨j', List.mem_range.2 hj', rfl⟩, by
              rw [← hj'_eq, hj, hs, h2, blockOf_mate]⟩
    have hle1 : h ≤ h' := by
      have hm : h' ∈ (orbList (evenVert h)).map blockOf :=
        (hsame_h' h').1 (List.mem_map.2 ⟨evenVert h',
          List.mem_map.2 ⟨0, List.mem_range.2 (hord_pos _), by simp⟩, blockOf_evenVert h'⟩)
      rcases List.mem_map.1 hm with ⟨u, hu, hub⟩
      rcases List.mem_map.1 hu with ⟨k, hk, rfl⟩
      exact hub ▸ hh_min k (List.mem_range.1 hk)
    have hle2 : h' ≤ h := by
      have hm : h ∈ (orbList (evenVert h')).map blockOf :=
        (hsame_h' h).2 (List.mem_map.2 ⟨evenVert h,
          List.mem_map.2 ⟨0, List.mem_range.2 (hord_pos _), by simp⟩, blockOf_evenVert h⟩)
      rcases List.mem_map.1 hm with ⟨u, hu, hub⟩
      rcases List.mem_map.1 hu with ⟨k, hk, rfl⟩
      exact hub ▸ hh'_min k (List.mem_range.1 hk)
    exact le_antisymm hle2 hle1
  -- Verify `C₀` is simple and valid and matches `f`!
  have hheads_pw : heads.Pairwise (· < ·) :=
    (List.pairwise_lt_finRange t).filter _
  have hC₀_s : IsSimpleClowSeq C₀ := by
    simp only [IsSimpleClowSeq_def]
    rw [show C₀ = heads.map fun h => orbList (evenVert h) from rfl]
    have hpw_disj : ∀ (H : List (Fin t)), H.Nodup → (∀ h ∈ H, isMinHead h) →
        ((H.map fun h => orbList (evenVert h)).flatten.map blockOf).Nodup := by
      intro H
      induction H with
      | nil => intro _ _; exact List.nodup_nil
      | cons h hs' ihH =>
        intro hnd hmin
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.flatten_cons, List.map_append, List.nodup_append]
        refine ⟨horb_nodup_blk _, ihH hnd.2 (fun h' hh' => hmin h' (List.mem_cons_of_mem _ hh')),
          fun b hb b' hb' hEq => ?_⟩
        subst hEq
        rcases List.mem_map.1 hb' with ⟨v, hv, rfl⟩
        rcases List.mem_flatten.1 hv with ⟨c, hc, hvc⟩
        rcases List.mem_map.1 hc with ⟨h', hh', rfl⟩
        have hhh' : h = h' := (hblk_orbit (blockOf v)).unique
          ⟨hmin h (List.mem_cons_self ..), hb⟩
          ⟨hmin h' (List.mem_cons_of_mem _ hh'), List.mem_map_of_mem hvc⟩
        exact hnd.1 (hhh' ▸ hh')
    exact hpw_disj heads (hheads_pw.imp ne_of_lt) (fun h hh => by
      simp only [heads, List.mem_filter, decide_eq_true_eq] at hh; exact hh.2)
  have hC₀_len : (C₀.map List.length).sum = t := by
    have hlen_blks : (C₀.flatten.map blockOf).length = (C₀.map List.length).sum := by
      rw [List.length_map, List.length_flatten]
    rw [← hlen_blks]
    have hsub : (C₀.flatten.map blockOf).toFinset = Finset.univ := by
      ext b
      simp only [Finset.mem_univ, iff_true, List.mem_toFinset]
      rcases (hblk_orbit b).exists with ⟨h, hh_min, hb_in⟩
      rcases List.mem_map.1 hb_in with ⟨v, hv, rfl⟩
      have hh_mem : h ∈ heads := by
        simp only [heads, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact hh_min
      exact List.mem_map_of_mem (List.mem_flatten.2 ⟨orbList (evenVert h),
        List.mem_map_of_mem hh_mem, hv⟩)
    have hcard := congrArg Finset.card hsub
    rw [List.toFinset_card_of_nodup hC₀_s, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hC₀_val : IsValidClowSeq ht C₀ := by
    refine ⟨hC₀_len, ?_, ?_⟩
    · intro c hc
      rcases List.mem_map.1 hc with ⟨h, hh, rfl⟩
      have hh_min : isMinHead h := by
        simp only [heads, List.mem_filter, decide_eq_true_eq] at hh; exact hh.2
      have hpos : 1 ≤ ord (evenVert h) := hord_pos _
      have horb_cons : orbList (evenVert h) =
          evenVert h :: ((List.range (ord (evenVert h) - 1)).map fun k => (g ^ (k +
            1)) (evenVert h)) := by
        unfold orbList
        have heq : ord (evenVert h) = (ord (evenVert h) - 1) + 1 := by omega
        conv_lhs => rw [heq, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp [Function.comp_def]
      rw [horb_cons]
      refine ⟨evenVert_mod h, ?_, ?_⟩
      · intro v hv
        rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
        have hklt : k + 1 < ord (evenVert h) := by simp only [List.mem_range] at hk; omega
        have hle := hh_min (k + 1) hklt
        rw [blockOf_evenVert]
        have hnd := horb_nodup_blk (evenVert h)
        rw [horb_cons, List.map_cons, List.nodup_cons, blockOf_evenVert] at hnd
        have hne : h ≠ blockOf ((g ^ (k + 1)) (evenVert h)) :=
          fun hEq => hnd.1 (List.mem_map.2 ⟨_, hv, hEq.symm⟩)
        exact lt_of_le_of_ne hle hne
      · -- `NoMateStep`: adjacent elements are `(u, g u)`, and `g u = f (mate u) ≠ mate u`!
        have hno_adj : ∀ (L : List (Fin (2 * t))),
            (∀ j (hj : j + 1 < L.length), L[j + 1]'hj = g (L[j]'(by omega))) → NoAdjMate L := by
          intro L
          induction L with
          | nil => intro _; trivial
          | cons a rest ihL =>
            cases rest with
            | nil => intro _; trivial
            | cons b rest' =>
              intro hgL
              refine ⟨?_, ihL fun j hj => hgL (j + 1) (by simp at hj ⊢; omega)⟩
              have h0 := hgL 0 (by simp)
              simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h0
              rw [h0]
              exact hf_ne (mate a)
        rw [← horb_cons]
        have hne_o : orbList (evenVert h) ≠ [] := by rw [horb_cons]; exact List.cons_ne_nil _ _
        cases ho : orbList (evenVert h) with
        | nil => exact absurd ho hne_o
        | cons u us =>
          change NoAdjMate (u :: us ++ [u])
          apply hno_adj
          intro j hj
          have hlen_o : (u :: us).length = (orbList (evenVert h)).length := by rw [ho]
          have hlen_app : ((u :: us) ++ [u]).length = (u :: us).length + 1 := by simp
          by_cases hlt : j + 1 < (u :: us).length
          · have hstep := horb_g (evenVert h) j (by omega)
            simp only [ho, Nat.mod_eq_of_lt hlt] at hstep
            have hlt' : j < (u :: us).length := by omega
            rw [List.getElem_append_left hlt, List.getElem_append_left hlt']
            exact hstep
          · have hjeq : j + 1 = (u :: us).length := by omega
            have hstep := horb_g (evenVert h) j (by omega)
            simp only [ho, hjeq, Nat.mod_self] at hstep
            have hlt' : j < (u :: us).length := by omega
            have hge : (u :: us).length ≤ j + 1 := by omega
            have hr : ((u :: us) ++ [u])[j + 1]'hj = u := by
              rw [List.getElem_append_right hge]; simp
            rw [hr, List.getElem_append_left hlt']
            exact hstep
    · have hmap : C₀.map (clowHead ht) = heads := by
        simp only [C₀, List.map_map]
        conv_rhs => rw [← List.map_id heads]
        apply List.map_congr_left
        intro h _
        have hpos := hord_pos (evenVert h)
        have horb_cons : orbList (evenVert h) =
            evenVert h :: ((List.range (ord (evenVert h) - 1)).map fun k => (g ^ (k +
              1)) (evenVert h)) := by
          unfold orbList
          have heq : ord (evenVert h) = (ord (evenVert h) - 1) + 1 := by omega
          conv_lhs => rw [heq, List.range_succ_eq_map, List.map_cons, List.map_map]
          simp [Function.comp_def]
        simp [horb_cons, clowHead_cons, blockOf_evenVert]
      rw [hmap]; exact hheads_pw
  have hC₀_match : matchingInvolution (clowSeqPerm ht hC₀_val hC₀_s) = f := by
    rw [hchar C₀ hC₀_val hC₀_s]
    intro c hc
    rcases List.mem_map.1 hc with ⟨h, _, rfl⟩
    have hpos := hord_pos (evenVert h)
    cases ho : orbList (evenVert h) with
    | nil => trivial
    | cons v₀ ws =>
      intro j hj
      have hstep := horb_g (evenVert h) j (by rw [ho]; exact hj)
      simpa [ho] using hstep
  refine ⟨C₀, ⟨hC₀_val, hC₀_s, hC₀_match⟩, ?_⟩
  -- Uniqueness: any simple valid `C` matching `f` must equal `C₀`!
  rintro C ⟨hvalC, hsC, hmatchC⟩
  have hCg := (hchar C hvalC hsC).1 hmatchC
  -- Every clow `c ∈ C` with head `h` must equal `orbList (evenVert h)` and satisfy `isMinHead h`!
  have hc_eq : ∀ c ∈ C, ∃ h, isMinHead h ∧ c = orbList (evenVert h) := by
    intro c hc
    have hcv := hvalC.2.1 c hc
    cases c with
    | nil => exact False.elim hcv
    | cons v₀ ws =>
      let h := blockOf v₀
      have hv₀ : v₀ = evenVert h := (evenVert_blockOf_of_even hcv.1).symm
      have hstep := hCg (v₀ :: ws) hc
      have hpow_c : ∀ j (hj : j < (v₀ :: ws).length), (v₀ :: ws)[j]'hj = (g ^ j) v₀ := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ihj =>
          intro hj
          have hprev := hstep j (by omega)
          simp only [Nat.mod_eq_of_lt hj, ihj (by omega)] at hprev
          rw [hprev]
          exact (Equiv.Perm.mul_apply g (g ^ j) v₀).symm.trans (by rw [← pow_succ'])
      have hlen_eq : (v₀ :: ws).length = ord v₀ := by
        have hclose := hstep ((v₀ :: ws).length - 1) (by simp)
        have hmod0 : ((v₀ :: ws).length - 1 + 1) % (v₀ :: ws).length = 0 := by
          rw [Nat.sub_add_cancel (by simp), Nat.mod_self]
        simp only [hmod0, hpow_c ((v₀ :: ws).length - 1) (by simp),
          List.getElem_cons_zero] at hclose
        have hclose' : (g ^ (v₀ :: ws).length) v₀ = v₀ := by
          have hexp : (v₀ :: ws).length = (v₀ :: ws).length - 1 + 1 := by simp
          rw [hexp, pow_succ', Equiv.Perm.mul_apply]
          exact hclose.symm
        have hge : ord v₀ ≤ (v₀ :: ws).length :=
          Nat.find_min' (hord_ex v₀) ⟨by simp, hclose'⟩
        by_contra hne
        have hlt : ord v₀ < (v₀ :: ws).length := lt_of_le_of_ne hge (Ne.symm hne)
        have hdup := hpow_c (ord v₀) hlt
        rw [hord_pow] at hdup
        have hc_nd : ((v₀ :: ws).map blockOf).Nodup := by
          have h1 := hsC
          simp only [IsSimpleClowSeq_def] at h1
          rcases List.append_of_mem hc with ⟨C₁, C₂, hEq⟩
          rw [hEq, List.flatten_append, List.flatten_cons, List.map_append, List.map_append,
            List.nodup_append, List.nodup_append] at h1
          exact h1.2.1.1
        have h0_eq : ((v₀ :: ws).map blockOf)[0]'(by simp) =
            ((v₀ :: ws).map blockOf)[ord v₀]'(by rw [List.length_map]; exact hlt) := by
          simp only [List.getElem_map, List.getElem_cons_zero, hdup]
        have := (List.Nodup.getElem_inj_iff hc_nd).1 h0_eq
        have := hord_pos v₀; omega
      have hceq : v₀ :: ws = orbList (evenVert h) := by
        apply List.ext_getElem (by rw [hlen_eq, hv₀]; simp [orbList])
        intro j hj₁ hj₂
        rw [hpow_c j hj₁]; simp [orbList, hv₀]
      have hmin_h : isMinHead h := by
        intro k hk
        rw [← hv₀] at hk ⊢
        have hkl : k < (v₀ :: ws).length := hlen_eq ▸ hk
        rw [← hpow_c k hkl]
        cases k with
        | zero => simp [h]
        | succ k' =>
          have hmem : (v₀ :: ws)[k' + 1]'hkl ∈ ws := List.getElem_mem (by simp at hkl; omega)
          exact le_of_lt (hcv.2.1 _ hmem)
      exact ⟨h, hmin_h, hceq⟩
  -- Compare the head lists `C.map (clowHead ht)` and `heads`: both are strictly increasing lists
  -- of `Fin t` with the SAME elements (every `h` with `isMinHead h` must appear since `C` covers
  -- all `t` blocks)!
  have hhd_mem : ∀ h : Fin t, h ∈ C.map (clowHead ht) ↔ h ∈ heads := by
    intro h
    simp only [heads, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · intro hm
      rcases List.mem_map.1 hm with ⟨c, hc, rfl⟩
      rcases hc_eq c hc with ⟨h', hh'_min, rfl⟩
      have hhd : clowHead ht (orbList (evenVert h')) = h' := by
        have hpos := hord_pos (evenVert h')
        have horb_cons : orbList (evenVert h') =
            evenVert h' :: ((List.range (ord (evenVert h') - 1)).map fun k => (g ^ (k +
              1)) (evenVert h')) := by
          unfold orbList
          have heq : ord (evenVert h') = (ord (evenVert h') - 1) + 1 := by omega
          conv_lhs => rw [heq, List.range_succ_eq_map, List.map_cons, List.map_map]
          simp [Function.comp_def]
        simp [horb_cons, clowHead_cons, blockOf_evenVert]
      rw [hhd]; exact hh'_min
    · intro hh_min
      -- Block `h` must appear in some clow `c ∈ C` (since `C.flatten.map blockOf` has `t` distinct
      -- blocks)!
      have hcard : (C.flatten.map blockOf).toFinset.card = t := by
        rw [List.toFinset_card_of_nodup hsC, List.length_map, List.length_flatten, hvalC.1]
      have huniv : (C.flatten.map blockOf).toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hcard, Fintype.card_fin])
      have hmem_blk : h ∈ C.flatten.map blockOf :=
        List.mem_toFinset.1 (by rw [huniv]; exact Finset.mem_univ h)
      rcases List.mem_map.1 hmem_blk with ⟨v, hv, hvb⟩
      rcases List.mem_flatten.1 hv with ⟨c, hc, hvc⟩
      rcases hc_eq c hc with ⟨h', hh'_min, rfl⟩
      have hhh' : h' = h := (hblk_orbit h).unique
        ⟨hh'_min, hvb ▸ List.mem_map_of_mem hvc⟩
        ⟨hh_min, List.mem_map.2 ⟨evenVert h,
          List.mem_map.2 ⟨0, List.mem_range.2 (hord_pos _), by simp⟩, blockOf_evenVert h⟩⟩
      subst hhh'
      refine List.mem_map.2 ⟨orbList (evenVert h'), hc, ?_⟩
      have hpos := hord_pos (evenVert h')
      have horb_cons : orbList (evenVert h') =
          evenVert h' :: ((List.range (ord (evenVert h') - 1)).map fun k => (g ^ (k +
            1)) (evenVert h')) := by
        unfold orbList
        have heq : ord (evenVert h') = (ord (evenVert h') - 1) + 1 := by omega
        conv_lhs => rw [heq, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp [Function.comp_def]
      simp [horb_cons, clowHead_cons, blockOf_evenVert]
  have hhd_eq : C.map (clowHead ht) = heads := by
    have hsorted_eq : ∀ (L₁ L₂ : List (Fin t)),
        L₁.Pairwise (· < ·) → L₂.Pairwise (· < ·) → (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂ := by
      intro L₁
      induction L₁ with
      | nil =>
        intro L₂ _ _ hiff
        cases L₂ with
        | nil => rfl
        | cons a _ => exact False.elim ((hiff a).2 (List.mem_cons_self ..) |> List.not_mem_nil)
      | cons a as ih =>
        intro L₂ h1 h2 hiff
        cases L₂ with
        | nil => exact False.elim ((hiff a).1 (List.mem_cons_self ..) |> List.not_mem_nil)
        | cons b bs =>
          rw [List.pairwise_cons] at h1 h2
          have hab : a = b := by
            have ha_mem : a ∈ b :: bs := (hiff a).1 (List.mem_cons_self ..)
            have hb_mem : b ∈ a :: as := (hiff b).2 (List.mem_cons_self ..)
            rcases List.mem_cons.1 ha_mem with rfl | habs
            · rfl
            · rcases List.mem_cons.1 hb_mem with rfl | hbas
              · rfl
              · exact absurd (lt_trans (h1.1 b hbas) (h2.1 a habs)) (lt_irrefl _)
          subst hab
          congr 1
          refine ih bs h1.2 h2.2 fun x => ?_
          constructor
          · intro hx
            have hne : x ≠ a := ne_of_gt (h1.1 x hx)
            exact (List.mem_cons.1 ((hiff x).1 (List.mem_cons_of_mem _ hx))).resolve_left hne
          · intro hx
            have hne : x ≠ a := ne_of_gt (h2.1 x hx)
            exact (List.mem_cons.1 ((hiff x).2 (List.mem_cons_of_mem _ hx))).resolve_left hne
    exact hsorted_eq _ _ hvalC.2.2 hheads_pw hhd_mem
  -- Now `C = C.map (fun c => orbList (evenVert (clowHead ht c))) = heads.map ... = C₀`!
  have hC_map : C = (C.map (clowHead ht)).map (fun h => orbList (evenVert h)) := by
    rw [List.map_map]
    conv_lhs => rw [← List.map_id C]
    apply List.map_congr_left
    intro c hc
    rcases hc_eq c hc with ⟨h, _, rfl⟩
    have hpos := hord_pos (evenVert h)
    have horb_cons : orbList (evenVert h) =
        evenVert h :: ((List.range (ord (evenVert h) - 1)).map fun k => (g ^ (k +
          1)) (evenVert h)) := by
      unfold orbList
      have heq : ord (evenVert h) = (ord (evenVert h) - 1) + 1 := by omega
      conv_lhs => rw [heq, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp [Function.comp_def]
    simp [horb_cons, clowHead_cons, blockOf_evenVert]
  rw [hC_map, hhd_eq]

/-- **Simple Clow Sequences Sum to the Pfaffian** over every commutative ring `R`! -/
theorem sum_simple_clowSeqWeight_eq_pfaffian {R : Type*} [CommRing R] {t : ℕ} (ht : 0 < t)
    {A : Matrix (Fin (2 * t)) (Fin (2 * t)) R} (hA : IsAlternating A)
    (S : Finset (List (List (Fin (2 * t)))))
    (hS_iff : ∀ C, C ∈ S ↔ IsValidClowSeq ht C) :
    ∑ C ∈ S.filter IsSimpleClowSeq, clowSeqWeight A C = pfaffian t A := by
  classical
  rw [pfaffian_eq_sum_matchings t A]
  -- Define map from `S.filter IsSimpleClowSeq` to `Finset.univ.filter IsCanonicalMatching`:
  -- Wait: use `Finset.sum_bij'` in the reverse direction `σ ↦ unique C`!
  refine (Finset.sum_bij (fun σ (_ : σ ∈ Finset.univ.filter IsCanonicalMatching) =>
      Classical.choose (exists_unique_simpleClowSeq_of_canonicalMatching ht σ).exists)
      ?_ ?_ ?_ ?_).symm
  · intro σ _
    have hspec := Classical.choose_spec
      (exists_unique_simpleClowSeq_of_canonicalMatching ht σ).exists
    rcases hspec with ⟨hval, hs, _⟩
    exact Finset.mem_filter.2 ⟨(hS_iff _).2 hval, hs⟩
  · intro σ₁ hσ₁ σ₂ hσ₂ hEq
    have hcan₁ := (Finset.mem_filter.1 hσ₁).2
    have hcan₂ := (Finset.mem_filter.1 hσ₂).2
    rcases Classical.choose_spec
      (exists_unique_simpleClowSeq_of_canonicalMatching ht σ₁).exists
      with ⟨hval₁, hs₁, hm₁⟩
    rcases Classical.choose_spec
      (exists_unique_simpleClowSeq_of_canonicalMatching ht σ₂).exists
      with ⟨hval₂, hs₂, hm₂⟩
    have hmatch : matchingInvolution σ₁ = matchingInvolution σ₂ := by
      rw [← hm₁, ← hm₂]
      congr 1
      have h1 : ∀ {C₁ C₂} (hE : C₁ = C₂) (hv₁ : IsValidClowSeq ht C₁) (hs₁ : IsSimpleClowSeq C₁)
          (hv₂ : IsValidClowSeq ht C₂) (hs₂ : IsSimpleClowSeq C₂),
          clowSeqPerm ht hv₁ hs₁ = clowSeqPerm ht hv₂ hs₂ := by
        rintro C _ rfl _ _ _ _; rfl
      exact h1 hEq hval₁ hs₁ hval₂ hs₂
    exact canonicalMatching_eq_of_same_matching hcan₁ hcan₂ hmatch
  · intro C hC
    have hval := (hS_iff C).1 (Finset.mem_filter.1 hC).1
    have hs := (Finset.mem_filter.1 hC).2
    -- Every permutation `π` has a canonical matching `σ` with the same `matchingInvolution`!
    -- Build `σ` by sorting the unordered pairs `{π (2i), π (2i+1)}` by their smaller element!
    let π := clowSeqPerm ht hval hs
    let f := matchingInvolution π
    let mins : List (Fin (2 * t)) := (List.finRange (2 * t)).filter fun x => decide (x < f x)
    have hmins_len : mins.length = t := by
      have hpart : (Finset.univ.filter fun x : Fin (2 * t) => x < f x).card = t := by
        have hcard_eq : (Finset.univ.filter fun x : Fin (2 * t) => x < f x).card =
            (Finset.univ.filter fun x : Fin (2 * t) => f x < x).card := by
          refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
          · intro x hx
            have hlt : x < f x := (Finset.mem_filter.1 hx).2
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
              by rw [matchingInvolution_self]; exact hlt⟩
          · intro a _ b _ h; exact f.injective h
          · intro y hy
            have hlt : f y < y := (Finset.mem_filter.1 hy).2
            exact ⟨f y, Finset.mem_filter.2 ⟨Finset.mem_univ _,
              by rw [matchingInvolution_self]; exact hlt⟩,
              matchingInvolution_self π y⟩
        have hdisj : Disjoint (Finset.univ.filter fun x : Fin (2 * t) => x < f x)
            (Finset.univ.filter fun x : Fin (2 * t) => f x < x) :=
          Finset.disjoint_filter.2 fun x _ h1 h2 => lt_asymm h1 h2
        have hunion : (Finset.univ.filter fun x : Fin (2 * t) => x < f x) ∪
            (Finset.univ.filter fun x : Fin (2 * t) => f x < x) = Finset.univ := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          exact lt_or_gt_of_ne (matchingInvolution_ne π x).symm
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
        omega
      have hnd : mins.Nodup := (List.nodup_finRange _).filter _
      have hto : mins.toFinset = Finset.univ.filter fun x : Fin (2 * t) => x < f x := by
        ext x; simp [mins]
      rw [← List.toFinset_card_of_nodup hnd, hto, hpart]
    have hmins_pw : mins.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
    let σFun : Fin (2 * t) → Fin (2 * t) := fun i =>
      if i.1 % 2 = 0 then mins[i.1 / 2]'(by omega) else f (mins[i.1 / 2]'(by omega))
    have hσ_inj : Function.Injective σFun := by
      intro i j hEq
      have hlt_min : ∀ k (hk : k < mins.length), mins[k]'hk < f (mins[k]'hk) := by
        intro k hk
        have hm := List.getElem_mem hk
        simp only [mins, List.mem_filter, decide_eq_true_eq] at hm
        exact hm.2
      by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0
      · simp only [σFun, hi, hj, ↓reduceIte] at hEq
        have hdiv := (List.Nodup.getElem_inj_iff ((List.nodup_finRange _).filter _)).1 hEq
        exact Fin.ext (by omega)
      · simp only [σFun, hi, hj, ↓reduceIte] at hEq
        exfalso
        have h1 := hlt_min (i.1 / 2) (by omega)
        have h2 := hlt_min (j.1 / 2) (by omega)
        rw [hEq, matchingInvolution_self] at h1
        exact lt_asymm h1 h2
      · simp only [σFun, hi, hj, ↓reduceIte] at hEq
        exfalso
        have h1 := hlt_min (i.1 / 2) (by omega)
        have h2 := hlt_min (j.1 / 2) (by omega)
        rw [← hEq, matchingInvolution_self] at h2
        exact lt_asymm h1 h2
      · simp only [σFun, hi, hj, ↓reduceIte] at hEq
        have hdiv :=
          (List.Nodup.getElem_inj_iff ((List.nodup_finRange _).filter _)).1 (f.injective hEq)
        exact Fin.ext (by omega)
    let σ : Equiv.Perm (Fin (2 * t)) :=
      Equiv.ofBijective σFun (Finite.injective_iff_bijective.1 hσ_inj)
    have hσ_can : IsCanonicalMatching σ := by
      constructor
      · intro k
        have hm := List.getElem_mem (show k.1 < mins.length by omega)
        simp only [mins, List.mem_filter, decide_eq_true_eq] at hm
        have h1 : σ ⟨2 * k.1, by omega⟩ = mins[k.1]'(by omega) := by
          simp [σ, σFun]
        have h2 : σ ⟨2 * k.1 + 1, by omega⟩ = f (mins[k.1]'(by omega)) := by
          have hd : (2 * k.1 + 1) / 2 = k.1 := by omega
          simp [σ, σFun, hd]
        rw [h1, h2]; exact hm.2
      · intro k₁ k₂ hlt
        have h1 : σ ⟨2 * k₁.1, by omega⟩ = mins[k₁.1]'(by omega) := by simp [σ, σFun]
        have h2 : σ ⟨2 * k₂.1, by omega⟩ = mins[k₂.1]'(by omega) := by simp [σ, σFun]
        rw [h1, h2]
        exact List.pairwise_iff_getElem.1 hmins_pw k₁.1 k₂.1 (by omega) (by omega) hlt
    have hσ_match : matchingInvolution σ = f := by
      ext x
      have hx : ∃ i, σ i = x := σ.surjective x
      rcases hx with ⟨i, rfl⟩
      simp only [matchingInvolution_def, Equiv.Perm.coe_mul, Function.comp_apply, matePerm_apply]
      change (σ (mate (σ.symm (σ i)))).1 = (f (σ i)).1
      rw [Equiv.symm_apply_apply]
      by_cases hm : i.1 % 2 = 0
      · have hm2 : (mate i).1 % 2 ≠ 0 := by simp [mate_def, hm]; omega
        have hd : (mate i).1 / 2 = i.1 / 2 := by simp [mate_def, hm]; omega
        simp [σ, σFun, hm, hm2, hd]
      · have hm2 : (mate i).1 % 2 = 0 := by simp [mate_def, hm]; omega
        have hd : (mate i).1 / 2 = i.1 / 2 := by simp [mate_def, hm]; omega
        have hff : f (f (mins[i.1 / 2]'(by omega))) = mins[i.1 / 2]'(by omega) :=
          matchingInvolution_self π _
        simp only [σ, σFun, Equiv.ofBijective_apply, hm, hm2, hd, ↓reduceIte, hff]
    refine ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ_can⟩, ?_⟩
    exact (exists_unique_simpleClowSeq_of_canonicalMatching ht σ).unique
      (Classical.choose_spec (exists_unique_simpleClowSeq_of_canonicalMatching ht σ).exists)
      ⟨hval, hs, hσ_match.symm⟩
  · intro σ _
    rcases Classical.choose_spec (exists_unique_simpleClowSeq_of_canonicalMatching ht σ).exists
      with ⟨hval, hs, hm⟩
    rw [← sign_mul_matchingProd_clowSeqPerm ht hval hs]
    exact (sign_mul_matchingProd_eq_of_same_matching hA hm).symm

end SimpleClowsBijection


end Papers.arxiv_2112_00792
