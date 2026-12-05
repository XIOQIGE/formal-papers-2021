module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghui Liu, Zhiyi Tang, "A note on
   circular wirelength for hypercubes", arXiv:2108.08177, https://arxiv.org/abs/2108.08177, DOI:
   https://doi.org/10.1007/s10473-023-0223-3. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08177.GrayCode
import Papers.arxiv_2108_08177.Claim15

/-!
# Gray-Code Boundary Formulas and Wirelength

This module formalizes the second half of Section 2.4 of Qinghui Liu and Zhiyi Tang, *A note on
circular wirelength for hypercubes* (`arXiv:2108.08177v1`), proving `\eqref{small}`, `\eqref{n-3}`,
`\eqref{thetagray}`, Proposition `\ref{graycwl}` (`wirelength_grayEmbedding` for `2 ≤ n`), and the
exact `n = 1` Gray wirelength (`wirelength_grayEmbedding_one`).

## Main declarations

* `Papers.arxiv_2108_08177.minHypercubeThetaOfType_small`: `\eqref{small}`,
  `minHypercubeThetaOfType n (2 ^ (n - 1)) t = 2 * minHypercubeTheta (n - 2) t + 2 ^ (n - 1)` for
  `3 ≤ n` and `t ≤ 2 ^ (n - 3)`.
* `Papers.arxiv_2108_08177.minHypercubeThetaOfType_n_sub_three`,
  `Papers.arxiv_2108_08177.minHypercubeThetaOfType_n_sub_three_real`: `\eqref{n-3}`,
  `minHypercubeThetaOfType n (2 ^ (n - 1)) (2 ^ (n - 3)) = 3 * 2 ^ (n - 2)` (equivalently
  `(3 / 4) * 2 ^ n`).
* `Papers.arxiv_2108_08177.hypercubeTheta_grayPath_castSucc`: `\eqref{thetagray}`, every Gray
  partition-path vertex minimizes `hypercubeTheta` for its type.
* `Papers.arxiv_2108_08177.wirelength_grayEmbedding`,
  `Papers.arxiv_2108_08177.wirelength_grayEmbedding_one`: Proposition `\ref{graycwl}` for
  `2 ≤ n` and the `n = 1` wirelength `1`.

## Source correspondence

* `cwl-2021.tex` (`arXiv:2108.08177v1`), Section 2.4
  (`\eqref{thetagray}`, `\eqref{small}`, `\eqref{n-3}`, lines 504--552).

## Formalization Notes

* Section 2.4, Proposition `\ref{graycwl}` (lines 538--541 of `arXiv:2108.08177v1`): the closed
  formula `3 · 2^{2n-3} - 2^{n-1}` holds for `n ≥ 2` (`wirelength_grayEmbedding`) but fails at
  `n = 1`, where `WL(Q_1, C_2; \xi_1) = 1` (`wirelength_grayEmbedding_one`).
-/

public section

namespace Papers.arxiv_2108_08177

open Finset SimpleGraph

private lemma two_pow_relations {n : ℕ} (hn : 3 ≤ n) :
    2 ^ n = 8 * 2 ^ (n - 3) ∧
    2 ^ (n - 1) = 4 * 2 ^ (n - 3) ∧
    2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_add]; ring
  · conv_lhs => rw [← Nat.sub_add_cancel (by omega : 2 ≤ n - 1)]
    rw [pow_add, show n - 1 - 2 = n - 3 by omega]; ring
  · conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n - 2)]
    rw [pow_add, show n - 2 - 1 = n - 3 by omega]; ring

/-! ### 1. Hypercube Automorphisms and Prefix Boundaries -/

private lemma hypercubeTheta_image_iso {n : ℕ} (e : hypercubeGraph n ≃g hypercubeGraph n)
    (S : Finset (Fin n → Bool)) :
    hypercubeTheta n (S.image e) = hypercubeTheta n S := by
  classical
  rw [hypercubeTheta_def, hypercubeTheta_def]
  refine (Finset.card_bij (fun p _ ↦ p.map e) ?_
    (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h) ?_).symm
  · intro p hp
    induction p using Sym2.ind with | _ u v =>
    obtain ⟨hadj, hcross⟩ := (mk_mem_edgeBoundaryFinset (hypercubeGraph n)).mp hp
    refine (mk_mem_edgeBoundaryFinset (hypercubeGraph n)).mpr ⟨e.map_adj_iff.mpr hadj, ?_⟩
    simp only [e.injective.mem_finset_image]
    exact hcross
  · intro q hq
    induction q using Sym2.ind with | _ u v =>
    obtain ⟨hadj, hcross⟩ := (mk_mem_edgeBoundaryFinset (hypercubeGraph n)).mp hq
    have hadj' : (hypercubeGraph n).Adj (e.symm u) (e.symm v) := by
      simpa using e.symm.map_adj_iff.mpr hadj
    have he_mem : ∀ w, w ∈ S.image e ↔ e.symm w ∈ S := fun w ↦ by
      simp only [mem_image]
      exact ⟨fun ⟨a, ha, hae⟩ ↦ by subst hae; simpa using ha,
        fun hs ↦ ⟨e.symm w, hs, e.apply_symm_apply w⟩⟩
    have hcross' : (e.symm u ∈ S ∧ e.symm v ∉ S) ∨ (e.symm u ∉ S ∧ e.symm v ∈ S) := by
      rwa [← he_mem u, ← he_mem v]
    refine ⟨s(e.symm u, e.symm v),
      (mk_mem_edgeBoundaryFinset (hypercubeGraph n)).mpr ⟨hadj', hcross'⟩, ?_⟩
    simp

private lemma xor_xor_cancel (b a : Bool) : xor b (xor b a) = a := by
  cases b <;> cases a <;> rfl

private lemma xor_inj_left {b a₁ a₂ : Bool} : xor b a₁ = xor b a₂ ↔ a₁ = a₂ := by
  cases b <;> cases a₁ <;> cases a₂ <;> simp

private def hypercubeIsoOfCoordXor {n : ℕ} (e : Fin n ≃ Fin n) (f : Fin n → Bool) :
    hypercubeGraph n ≃g hypercubeGraph n where
  toFun x i := xor (f i) (x (e i))
  invFun y j := xor (f (e.symm j)) (y (e.symm j))
  left_inv x := by ext j; dsimp; simp
  right_inv y := by ext i; dsimp; simp
  map_rel_iff' {x y} := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨i, hne, heq⟩ := hypercubeGraph_adj.mp h
      dsimp at hne heq
      refine hypercubeGraph_adj.mpr ⟨e i, fun h ↦ hne (by simp [h]), fun j hj ↦ ?_⟩
      have hne_i : e.symm j ≠ i := fun h ↦ hj (by rw [← h, e.apply_symm_apply])
      have hxy := heq (e.symm j) hne_i
      rw [e.apply_symm_apply] at hxy
      exact xor_inj_left.mp hxy
    · obtain ⟨j, hne, heq⟩ := hypercubeGraph_adj.mp h
      refine hypercubeGraph_adj.mpr ⟨e.symm j, ?_, fun i hi ↦ ?_⟩
      · dsimp; simp [hne]
      · have hne_j : e i ≠ j := fun h ↦ hi (by subst h; simp)
        dsimp; simp [heq (e i) hne_j]

private def flipHeadIso {n : ℕ} (_hn : 1 ≤ n) : hypercubeGraph n ≃g hypercubeGraph n :=
  hypercubeIsoOfCoordXor (Equiv.refl (Fin n)) (fun i ↦ decide (i.val = 0))

private lemma flipHeadIso_apply {m : ℕ} (x : Fin (m + 1) → Bool) :
    flipHeadIso (by omega : 1 ≤ m + 1) x = Fin.cons (!(x 0)) (Fin.tail x) := by
  ext j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨q, rfl⟩ <;>
    simp [flipHeadIso, hypercubeIsoOfCoordXor, Fin.tail]

private lemma flipHeadIso_invol {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    flipHeadIso hn (flipHeadIso hn x) = x := by
  ext j; simp [flipHeadIso, hypercubeIsoOfCoordXor]

private lemma grayEquiv_flipHeadIso {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Bool) :
    (grayEquiv n (flipHeadIso hn x)).val = 2 ^ n - 1 - (grayEquiv n x).val := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hx : x = Fin.cons (x 0) (Fin.tail x) := by
    ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨q, rfl⟩ <;> simp [Fin.tail]
  rw [show flipHeadIso hn x = flipHeadIso (by omega : 1 ≤ m + 1) x from rfl, flipHeadIso_apply]
  conv_rhs => rw [hx]
  have hlt := (grayEquiv m (Fin.tail x)).isLt
  cases hx0 : x 0
  · simp [grayEquiv_cons_false, grayEquiv_cons_true]
  · simp only [Bool.not_true, grayEquiv_cons_false, grayEquiv_cons_true]
    rw [pow_succ'] at *
    omega

private def quarterShiftIso {n : ℕ} (hn : 3 ≤ n) : hypercubeGraph n ≃g hypercubeGraph n :=
  hypercubeIsoOfCoordXor (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)
    (fun i ↦ decide (i.val = 1 ∨ i.val = 2))

private lemma quarterShiftIso_apply {m : ℕ} (x : Fin (m + 3) → Bool) :
    quarterShiftIso (by omega : 3 ≤ m + 3) x =
      Fin.cons (x ⟨1, by omega⟩) (Fin.cons (!(x ⟨0, by omega⟩))
        (Fin.cons (!(x ⟨2, by omega⟩)) (fun k : Fin m ↦ x ⟨k.val + 3, by omega⟩))) := by
  ext j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j1, rfl⟩
  · simp [quarterShiftIso, hypercubeIsoOfCoordXor]
  · rcases Fin.eq_zero_or_eq_succ j1 with rfl | ⟨j2, rfl⟩
    · simp [quarterShiftIso, hypercubeIsoOfCoordXor]
    · rcases Fin.eq_zero_or_eq_succ j2 with rfl | ⟨k, rfl⟩
      · have hne0 : (0 : Fin (m + 1)).succ.succ ≠ ⟨0, by omega⟩ :=
          Fin.ne_of_val_ne (by simp only [Fin.val_succ, Fin.val_zero]; omega)
        have hne1 : (0 : Fin (m + 1)).succ.succ ≠ ⟨1, by omega⟩ :=
          Fin.ne_of_val_ne (by simp only [Fin.val_succ, Fin.val_zero]; omega)
        have hq_def : quarterShiftIso (by omega : 3 ≤ m + 3) x (0 : Fin (m + 1)).succ.succ =
            (decide ((0 : Fin (m + 1)).succ.succ.val = 1 ∨
              (0 : Fin (m + 1)).succ.succ.val = 2) ^^
              x (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ (0 : Fin (m + 1)).succ.succ)) := rfl
        rw [hq_def, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        have hdec : decide ((0 : Fin (m + 1)).succ.succ.val = 1 ∨
            (0 : Fin (m + 1)).succ.succ.val = 2) = true := by
          simp only [Fin.val_succ, Fin.val_zero]; decide
        rw [hdec, Bool.true_xor, Fin.cons_succ, Fin.cons_succ, Fin.cons_zero]
        exact congrArg (fun idx ↦ !(x idx)) (Fin.ext (by simp only [Fin.val_succ, Fin.val_zero]))
      · have hne0 : k.succ.succ.succ ≠ (⟨0, by omega⟩ : Fin (m + 3)) :=
          Fin.ne_of_val_ne (by simp only [Fin.val_succ]; omega)
        have hne1 : k.succ.succ.succ ≠ (⟨1, by omega⟩ : Fin (m + 3)) :=
          Fin.ne_of_val_ne (by simp only [Fin.val_succ]; omega)
        have hq_def : quarterShiftIso (by omega : 3 ≤ m + 3) x k.succ.succ.succ =
            (decide (k.succ.succ.succ.val = 1 ∨ k.succ.succ.succ.val = 2) ^^
              x (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ k.succ.succ.succ)) := rfl
        rw [hq_def, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        have hdec : decide (k.succ.succ.succ.val = 1 ∨ k.succ.succ.succ.val = 2) = false := by
          simp only [Fin.val_succ, decide_eq_false_iff_not, not_or]; omega
        rw [hdec, Bool.false_xor, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]
        exact congrArg x (Fin.ext (by simp only [Fin.val_succ]))

private lemma grayParityVec_tail_two {n : ℕ} (a b c : Bool) (z : Fin n → Bool) :
    grayParityVec (Fin.cons a (Fin.cons b (Fin.cons c z))) =
      Fin.cons a (Fin.cons (xor a b)
        (Fin.cons (xor (xor a b) c) (fun k ↦ xor (xor (xor a b) c) (grayParityVec z k)))) := by
  ext j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j1, rfl⟩
  · simp
  · rcases Fin.eq_zero_or_eq_succ j1 with rfl | ⟨j2, rfl⟩
    · rw [grayParityVec_succ, Fin.tail_cons, grayParityVec_zero, Fin.cons_zero, Fin.cons_succ,
        Fin.cons_zero, Fin.cons_zero]
    · rcases Fin.eq_zero_or_eq_succ j2 with rfl | ⟨j3, rfl⟩
      · rw [grayParityVec_succ, Fin.tail_cons, grayParityVec_succ, Fin.tail_cons,
          grayParityVec_zero, Fin.cons_zero, Fin.cons_succ, Fin.cons_succ, Fin.cons_zero,
          Fin.cons_zero, Fin.cons_zero, Bool.xor_assoc]
      · rw [grayParityVec_succ, Fin.tail_cons, grayParityVec_succ, Fin.tail_cons,
          grayParityVec_succ, Fin.tail_cons, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ,
          Fin.cons_zero, Fin.cons_zero, Fin.cons_zero, Bool.xor_assoc, Bool.xor_assoc]

private lemma msbToNat_cons_three {n : ℕ} (b0 b1 b2 : Bool) (z : Fin n → Bool) :
    msbToNat (Fin.cons b0 (Fin.cons b1 (Fin.cons b2 z))) =
      (if b0 then 4 * 2 ^ n else 0) + (if b1 then 2 * 2 ^ n else 0) +
        (if b2 then 2 ^ n else 0) + msbToNat z := by
  rw [msbToNat_succ, Fin.cons_zero, Fin.tail_cons, msbToNat_succ, Fin.cons_zero, Fin.tail_cons,
    msbToNat_succ, Fin.cons_zero, Fin.tail_cons]
  have h1 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
  rw [h1, h2]; ring

private lemma grayEquiv_quarterShiftIso {n : ℕ} (hn : 3 ≤ n) (x : Fin n → Bool) :
    grayEquiv n (quarterShiftIso hn x) =
      grayEquiv n x + ⟨2 ^ (n - 2), Nat.pow_lt_pow_right (by decide) (by omega)⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [show m + 3 - 2 = m + 1 by omega]
  let z : Fin m → Bool := fun k ↦ x ⟨k.val + 3, by omega⟩
  have hx_eq : x = Fin.cons (x ⟨0, by omega⟩) (Fin.cons (x ⟨1, by omega⟩)
      (Fin.cons (x ⟨2, by omega⟩) z)) := by
    ext j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j1, rfl⟩
    · rfl
    · rcases Fin.eq_zero_or_eq_succ j1 with rfl | ⟨j2, rfl⟩
      · rfl
      · rcases Fin.eq_zero_or_eq_succ j2 with rfl | ⟨k, rfl⟩ <;> rfl
  have hqx_eq : quarterShiftIso hn x =
      Fin.cons (x ⟨1, by omega⟩) (Fin.cons (!(x ⟨0, by omega⟩))
        (Fin.cons (!(x ⟨2, by omega⟩)) z)) := quarterShiftIso_apply x
  have htail_eq : xor (xor (x ⟨1, by omega⟩) (!(x ⟨0, by omega⟩))) (!(x ⟨2, by omega⟩)) =
      xor (xor (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)) (x ⟨2, by omega⟩) := by
    cases x ⟨0, by omega⟩ <;> cases x ⟨1, by omega⟩ <;> cases x ⟨2, by omega⟩ <;> rfl
  set ztail : ℕ := msbToNat (fun k ↦ xor (xor (xor (x ⟨0, by omega⟩) (x ⟨1, by omega⟩))
    (x ⟨2, by omega⟩)) (grayParityVec z k))
  have hx_val : (grayEquiv (m + 3) x).val =
      (if x ⟨0, by omega⟩ then 4 * 2 ^ m else 0) +
      (if xor (x ⟨0, by omega⟩) (x ⟨1, by omega⟩) then 2 * 2 ^ m else 0) +
      (if xor (xor (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)) (x ⟨2, by omega⟩) then 2 ^ m else 0) +
      ztail := by
    rw [grayEquiv_val_eq_msbToNat]; conv_lhs => rw [hx_eq, grayParityVec_tail_two]
    exact msbToNat_cons_three _ _ _ _
  have hqx_val : (grayEquiv (m + 3) (quarterShiftIso hn x)).val =
      (if x ⟨1, by omega⟩ then 4 * 2 ^ m else 0) +
      (if xor (x ⟨1, by omega⟩) (!(x ⟨0, by omega⟩)) then 2 * 2 ^ m else 0) +
      (if xor (xor (x ⟨0, by omega⟩) (x ⟨1, by omega⟩)) (x ⟨2, by omega⟩) then 2 ^ m else 0) +
      ztail := by
    rw [grayEquiv_val_eq_msbToNat]; conv_lhs => rw [hqx_eq, grayParityVec_tail_two]
    rw [htail_eq]; exact msbToNat_cons_three _ _ _ _
  have hlt1 : ztail < 2 ^ m := msbToNat_lt_two_pow _
  have hpow3 : 2 ^ (m + 3) = 8 * 2 ^ m := by rw [pow_add]; ring
  have hpow1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
  have hmod1 : (⟨2 ^ (m + 1), Nat.pow_lt_pow_right (by decide) (by omega)⟩ :
      Fin (2 ^ (m + 3))).val = 2 ^ (m + 1) := rfl
  ext
  rw [Fin.val_add, hmod1, hqx_val, hx_val, hpow3, hpow1]
  cases h0 : x ⟨0, by omega⟩ <;> cases h1 : x ⟨1, by omega⟩ <;>
      cases h2 : x ⟨2, by omega⟩ <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
        Bool.bne_true, Bool.bne_false, bne_self_eq_false, zero_add, add_zero]
  · rw [Nat.mod_eq_of_lt (by omega)]; ring
  · rw [Nat.mod_eq_of_lt (by omega)]; ring
  · rw [Nat.mod_eq_of_lt (by omega)]; ring
  · rw [Nat.mod_eq_of_lt (by omega)]; ring
  · rw [show (4 * 2 ^ m + 2 * 2 ^ m + 2 ^ m + ztail) + 2 * 2 ^ m =
        (ztail + 2 ^ m) + 8 * 2 ^ m by ring,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; ring
  · rw [show (4 * 2 ^ m + 2 * 2 ^ m + ztail) + 2 * 2 ^ m = ztail + 8 * 2 ^ m by ring,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; ring
  · rw [Nat.mod_eq_of_lt (by omega)]; ring

private lemma grayEquiv_quarterShift_symm {n : ℕ} (hn : 3 ≤ n) (w : Fin n → Bool) :
    grayEquiv n ((quarterShiftIso hn).symm w) =
      grayEquiv n w - ⟨2 ^ (n - 2), Nat.pow_lt_pow_right (by decide) (by omega)⟩ := by
  have h := grayEquiv_quarterShiftIso hn ((quarterShiftIso hn).symm w)
  have hid : quarterShiftIso hn ((quarterShiftIso hn).symm w) = w :=
    (quarterShiftIso hn).apply_symm_apply w
  rw [hid] at h
  exact eq_sub_of_add_eq h.symm

private def grayPrefix (m k : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun x ↦ (grayEquiv m x).val < k

private lemma mem_grayPrefix_iff {m k : ℕ} {x : Fin m → Bool} :
    x ∈ grayPrefix m k ↔ (grayEquiv m x).val < k := by
  simp [grayPrefix]

private lemma card_grayPrefix {m k : ℕ} (hk : k ≤ 2 ^ m) : (grayPrefix m k).card = k := by
  have heq : (grayPrefix m k).card = (Finset.univ.filter fun y : Fin (2 ^ m) ↦ y.val < k).card :=
    Finset.card_bij (fun x _ ↦ grayEquiv m x)
      (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, mem_grayPrefix_iff.mp hx⟩)
      (fun _ _ _ _ h ↦ (grayEquiv m).injective h)
      (fun y hy ↦ ⟨(grayEquiv m).symm y,
        mem_grayPrefix_iff.mpr (by simpa using (mem_filter.mp hy).2),
        (grayEquiv m).apply_symm_apply y⟩)
  rw [heq]
  simpa using card_filter_fin_Ico (a := 0) (b := k) (Nat.zero_le k) hk

private lemma insertNth_zero_eq_cons {m : ℕ} (b : Bool) (z : Fin m → Bool) :
    (0 : Fin (m + 1)).insertNth (α := fun _ ↦ Bool) b z =
      Fin.cons (α := fun _ ↦ Bool) b z := by
  ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨q, rfl⟩ <;> simp

private lemma hypercubeTheta_grayPrefix_eq_minHypercubeTheta :
    ∀ {m k : ℕ}, k ≤ 2 ^ m → hypercubeTheta m (grayPrefix m k) = minHypercubeTheta m k
  | 0, k, hk => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using hk) with rfl | rfl
    · have hem : grayPrefix 0 0 = ∅ := by ext x; simp [grayPrefix]
      simp [hem]
    · have hu : grayPrefix 0 1 = Finset.univ := by ext x; simp [grayPrefix]
      rw [hu, hypercubeTheta_univ]
      exact (minHypercubeTheta_two_pow 0).symm
  | m + 1, k, hk => by
    have hrec : ∀ r ≤ 2 ^ m,
        hypercubeTheta (m + 1) (grayPrefix (m + 1) r) = minHypercubeTheta (m + 1) r := by
      intro r hr
      have hc0 : coordSlicePreimage 0 false (grayPrefix (m + 1) r) = grayPrefix m r := by
        ext z
        simp only [mem_coordSlicePreimage_iff, insertNth_zero_eq_cons, mem_grayPrefix_iff,
          grayEquiv_cons_false]
      have hc1 : coordSlicePreimage 0 true (grayPrefix (m + 1) r) = ∅ := by
        ext z
        simp only [mem_coordSlicePreimage_iff, insertNth_zero_eq_cons, mem_grayPrefix_iff,
          grayEquiv_cons_true, notMem_empty, iff_false, not_lt]
        have := (grayEquiv m z).isLt
        rw [pow_succ']
        omega
      have hsd : symmDiff (grayPrefix m r) ∅ = grayPrefix m r := by simp
      rw [hypercubeTheta_eq_add_card_symmDiff (grayPrefix (m + 1) r) 0, hc0, hc1, hsd,
        hypercubeTheta_empty, add_zero, card_grayPrefix hr,
        hypercubeTheta_grayPrefix_eq_minHypercubeTheta hr,
        minHypercubeTheta_of_le_half (n := m + 1) (by omega) (by simpa using hr),
        Nat.add_sub_cancel]
    by_cases hle : k ≤ 2 ^ m
    · exact hrec k hle
    · let r := 2 ^ (m + 1) - k
      have hr : r ≤ 2 ^ m := by dsimp [r]; rw [pow_succ'] at hk ⊢; omega
      have hcompl : (grayPrefix (m + 1) k)ᶜ =
          (grayPrefix (m + 1) r).image (flipHeadIso (by omega : 1 ≤ m + 1)) := by
        ext x
        rw [mem_compl, mem_grayPrefix_iff, not_lt, mem_image]
        constructor
        · intro hx
          refine ⟨flipHeadIso (by omega) x, mem_grayPrefix_iff.mpr ?_, flipHeadIso_invol _ x⟩
          rw [grayEquiv_flipHeadIso]
          have := (grayEquiv (m + 1) x).isLt
          omega
        · rintro ⟨z, hz, rfl⟩
          rw [grayEquiv_flipHeadIso]
          rw [mem_grayPrefix_iff] at hz
          have := (grayEquiv (m + 1) z).isLt
          dsimp [r] at hz
          omega
      rw [← hypercubeTheta_compl, hcompl, hypercubeTheta_image_iso, hrec r hr,
        minHypercubeTheta_sub hk]

/-! ### 2. Quadrant Automorphisms, `\eqref{small}`, `\eqref{n-3}`, and `\eqref{thetagray}` -/

private lemma hypercubeTheta_grayPath_q1 {n : ℕ} (hn : 3 ≤ n)
    (j : Fin (2 ^ (n - 1))) (hj : j.val ≤ 2 ^ (n - 3)) :
    hypercubeTheta n (grayPath n (by omega) j.castSucc).1 =
      2 * minHypercubeTheta (n - 2) j.val + 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hm2 : 2 ≤ m := by omega
  simp only [Nat.add_sub_cancel] at hj ⊢
  have hj' : j.val ≤ 2 ^ (m - 2) := by
    simpa [show m + 1 - 3 = m - 2 by omega] using hj
  have h2m_4 : 2 ^ m = 4 * 2 ^ (m - 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm2]
    rw [pow_add]; ring
  let S := (grayPath (m + 1) (by omega) j.castSucc).1
  change hypercubeTheta (m + 1) S = 2 * minHypercubeTheta (m - 1) j.val + 2 ^ m
  have hi_half : j.val ≤ 2 ^ m := hj'.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hS0 : coordSlicePreimage 0 false S = (grayPrefix m j.val)ᶜ := by
    ext z
    simp only [S, grayPath_def, equivToPartitionPath_apply_castSucc, mem_coordSlicePreimage_iff,
      insertNth_zero_eq_cons, mem_filter, mem_univ, true_and,
      mem_circularArc_iff_nat (by omega : 1 ≤ m + 1), grayEquiv_cons_false, mem_compl,
      mem_grayPrefix_iff, Nat.add_sub_cancel]
    have := (grayEquiv m z).isLt
    omega
  have hS1 : coordSlicePreimage 0 true S =
      (grayPrefix m j.val).image (flipHeadIso (by omega : 1 ≤ m)) := by
    ext z
    simp only [S, grayPath_def, equivToPartitionPath_apply_castSucc, mem_coordSlicePreimage_iff,
      insertNth_zero_eq_cons, mem_filter, mem_univ, true_and,
      mem_circularArc_iff_nat (by omega : 1 ≤ m + 1), grayEquiv_cons_true, mem_image,
      mem_grayPrefix_iff, Nat.add_sub_cancel]
    have hz_lt := (grayEquiv m z).isLt
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    constructor
    · intro h
      refine ⟨flipHeadIso (by omega) z, ?_, flipHeadIso_invol _ z⟩
      rw [grayEquiv_flipHeadIso]
      omega
    · rintro ⟨w, hw, rfl⟩
      rw [grayEquiv_flipHeadIso]
      have hw_lt := (grayEquiv m w).isLt
      omega
  have hS1' : coordSlicePreimage 0 true S =
      Finset.univ.filter fun z : Fin m → Bool ↦ 2 ^ m - 1 - (grayEquiv m z).val < j.val := by
    ext z
    simp only [S, grayPath_def, equivToPartitionPath_apply_castSucc, mem_coordSlicePreimage_iff,
      insertNth_zero_eq_cons, mem_filter, mem_univ, true_and,
      mem_circularArc_iff_nat (by omega : 1 ≤ m + 1), grayEquiv_cons_true, Nat.add_sub_cancel]
    have := (grayEquiv m z).isLt
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    omega
  have hS1_sub_S0 : coordSlicePreimage 0 true S ⊆ coordSlicePreimage 0 false S := by
    intro z hz
    rw [hS1', mem_filter] at hz
    rw [hS0, mem_compl, mem_grayPrefix_iff]
    omega
  have hS1_card : (coordSlicePreimage 0 true S).card = j.val := by
    rw [hS1, Finset.card_image_of_injective _ (flipHeadIso (by omega : 1 ≤ m)).injective,
      card_grayPrefix hi_half]
  have hS0_card : (coordSlicePreimage 0 false S).card = 2 ^ m - j.val := by
    rw [hS0, Finset.card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      card_grayPrefix hi_half]
  have hsd_card :
      (symmDiff (coordSlicePreimage 0 false S) (coordSlicePreimage 0 true S)).card =
        2 ^ m - 2 * j.val := by
    have hsym : symmDiff (coordSlicePreimage 0 false S) (coordSlicePreimage 0 true S) =
        coordSlicePreimage 0 false S \ coordSlicePreimage 0 true S := by
      rw [symmDiff_def, sdiff_eq_empty_iff_subset.mpr hS1_sub_S0, union_empty]
    rw [hsym, Finset.card_sdiff_of_subset hS1_sub_S0, hS0_card, hS1_card]
    omega
  have hi_le_m1 : j.val ≤ 2 ^ (m - 1) := hj'.trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [hypercubeTheta_eq_add_card_symmDiff S 0, hsd_card, hS0, hypercubeTheta_compl, hS1,
    hypercubeTheta_image_iso, hypercubeTheta_grayPrefix_eq_minHypercubeTheta hi_half,
    minHypercubeTheta_of_le_half (n := m) (by omega) hi_le_m1]
  omega

private lemma grayPath_q4_eq_image_flipHead {n : ℕ} (hn : 3 ≤ n)
    {j₀ j₁ : Fin (2 ^ (n - 1))} (hsum : j₀.val + j₁.val = 2 ^ (n - 1)) :
    (grayPath n (by omega) j₁.castSucc).1 =
      (grayPath n (by omega) j₀.castSucc).1.image (flipHeadIso (by omega : 1 ≤ n)) := by
  have hn1 : 1 ≤ n := by omega
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
  ext x
  simp only [grayPath_def, equivToPartitionPath_apply_castSucc, mem_filter, mem_univ, true_and,
    mem_circularArc_iff_nat hn1, mem_image]
  have hx_lt := (grayEquiv n x).isLt
  constructor
  · intro h
    refine ⟨flipHeadIso hn1 x, ?_, flipHeadIso_invol hn1 x⟩
    rw [grayEquiv_flipHeadIso]
    omega
  · rintro ⟨w, hw, rfl⟩
    rw [grayEquiv_flipHeadIso]
    have hw_lt := (grayEquiv n w).isLt
    omega

private lemma grayPath_add_quarter_eq_image {n : ℕ} (hn : 3 ≤ n)
    {j₀ j₁ : Fin (2 ^ (n - 1))} (hdiff : j₁.val = j₀.val + 2 ^ (n - 2)) :
    (grayPath n (by omega) j₁.castSucc).1 =
      (grayPath n (by omega) j₀.castSucc).1.image (quarterShiftIso hn) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨h2n, h2n1, h2n2⟩ := two_pow_relations hn
  have hj0 : j₀.val < 2 ^ (n - 2) := by have := j₁.isLt; omega
  ext x
  simp only [grayPath_def, equivToPartitionPath_apply_castSucc, mem_filter, mem_univ, true_and,
    mem_circularArc_iff_nat hn1, mem_image]
  constructor
  · intro hx
    refine ⟨(quarterShiftIso hn).symm x, ?_, (quarterShiftIso hn).apply_symm_apply x⟩
    have hval := congrArg Fin.val (grayEquiv_quarterShift_symm hn x)
    have hx_lt := (grayEquiv n x).isLt
    have hq_val : (⟨2 ^ (n - 2), Nat.pow_lt_pow_right (by decide) (by omega)⟩ :
        Fin (2 ^ n)).val = 2 ^ (n - 2) := rfl
    rw [Fin.val_sub, hq_val] at hval
    have hge : 2 ^ (n - 2) ≤ (grayEquiv n x).val := by omega
    have hsub_val : (2 ^ n - 2 ^ (n - 2) + (grayEquiv n x).val) % 2 ^ n =
        (grayEquiv n x).val - 2 ^ (n - 2) := by
      have : 2 ^ n - 2 ^ (n - 2) + (grayEquiv n x).val =
          2 ^ n + ((grayEquiv n x).val - 2 ^ (n - 2)) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hsub_val] at hval
    rw [hval]
    omega
  · rintro ⟨w, hw, rfl⟩
    rw [grayEquiv_quarterShiftIso, Fin.val_add]
    have hw_lt := (grayEquiv n w).isLt
    dsimp only
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

private lemma grayPath_add_quarter_compl_eq_image {n : ℕ} (hn : 3 ≤ n)
    {j₀ j₁ : Fin (2 ^ (n - 1))} (hdiff : j₁.val = j₀.val + 2 ^ (n - 2)) :
    (grayPath n (by omega) j₀.castSucc).1ᶜ =
      (grayPath n (by omega) j₁.castSucc).1.image (quarterShiftIso hn) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨h2n, h2n1, h2n2⟩ := two_pow_relations hn
  have hj1_lt : j₁.val < 2 ^ (n - 1) := j₁.isLt
  ext x
  simp only [grayPath_def, equivToPartitionPath_apply_castSucc, mem_compl, mem_filter, mem_univ,
    true_and, mem_circularArc_iff_nat hn1, mem_image]
  constructor
  · intro hx
    refine ⟨(quarterShiftIso hn).symm x, ?_, (quarterShiftIso hn).apply_symm_apply x⟩
    have hval := congrArg Fin.val (grayEquiv_quarterShift_symm hn x)
    have hx_lt := (grayEquiv n x).isLt
    have hq_val : (⟨2 ^ (n - 2), Nat.pow_lt_pow_right (by decide) (by omega)⟩ :
        Fin (2 ^ n)).val = 2 ^ (n - 2) := rfl
    rw [Fin.val_sub, hq_val] at hval
    by_cases hlow : (grayEquiv n x).val < 2 ^ (n - 2)
    · have hsub_val : (2 ^ n - 2 ^ (n - 2) + (grayEquiv n x).val) % 2 ^ n =
          3 * 2 ^ (n - 2) + (grayEquiv n x).val := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hsub_val] at hval; rw [hval]; omega
    · have hsub_val : (2 ^ n - 2 ^ (n - 2) + (grayEquiv n x).val) % 2 ^ n =
          (grayEquiv n x).val - 2 ^ (n - 2) := by
        have : 2 ^ n - 2 ^ (n - 2) + (grayEquiv n x).val =
            2 ^ n + ((grayEquiv n x).val - 2 ^ (n - 2)) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hsub_val] at hval; rw [hval]; omega
  · rintro ⟨w, hw, rfl⟩
    rw [grayEquiv_quarterShiftIso, Fin.val_add]
    have hw_lt := (grayEquiv n w).isLt
    dsimp only
    by_cases hwrap : (grayEquiv n w).val + 2 ^ (n - 2) < 2 ^ n
    · rw [Nat.mod_eq_of_lt hwrap]; omega
    · have : (grayEquiv n w).val + 2 ^ (n - 2) =
          ((grayEquiv n w).val - 3 * 2 ^ (n - 2)) + 2 ^ n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

/-- Equation `\eqref{small}`: for `3 ≤ n` and `t ≤ 2 ^ (n - 3)`,
`minHypercubeThetaOfType n (2 ^ (n - 1)) t = 2 * minHypercubeTheta (n - 2) t + 2 ^ (n - 1)`. -/
theorem minHypercubeThetaOfType_small {n t : ℕ} (hn : 3 ≤ n) (ht : t ≤ 2 ^ (n - 3)) :
    minHypercubeThetaOfType n (2 ^ (n - 1)) t =
      2 * minHypercubeTheta (n - 2) t + 2 ^ (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨_, h2n1, _⟩ := two_pow_relations hn
  have hpos : 0 < 2 ^ (n - 3) := by positivity
  let j : Fin (2 ^ (n - 1)) := ⟨t, by omega⟩
  have hjval : j.val = t := rfl
  have hG_card : (grayPath n hn1 j.castSucc).1.card = 2 ^ (n - 1) := (grayPath n hn1 _).2
  have hcard := card_grayPath_q1_inter_hypercubeSlice_zero_true hn (j := j) ht
  have hG_type : hypercubeType (grayPath n hn1 j.castSucc).1 = t := by
    rw [← hjval, ← hcard]
    exact hypercubeType_eq_of_card_inter_le_nat hn hG_card
      (mem_halfPlanes_iff.mpr ⟨⟨0, hn1⟩, true, rfl⟩) (by rw [hcard]; exact ht)
  have hle := minHypercubeThetaOfType_le hG_card hG_type
  have hth := hypercubeTheta_grayPath_q1 hn j ht
  rw [hjval] at hth
  have hge := minHypercubeThetaOfType_half_ge hn ht
  omega

/-- Equation `\eqref{n-3}`: for `3 ≤ n`,
`minHypercubeThetaOfType n (2 ^ (n - 1)) (2 ^ (n - 3)) = 3 * 2 ^ (n - 2)`
(equivalently `(3 / 4) * 2 ^ n` in `ℝ`). -/
theorem minHypercubeThetaOfType_n_sub_three {n : ℕ} (hn : 3 ≤ n) :
    minHypercubeThetaOfType n (2 ^ (n - 1)) (2 ^ (n - 3)) = 3 * 2 ^ (n - 2) := by
  rw [minHypercubeThetaOfType_small hn le_rfl]
  have h1 : minHypercubeTheta (n - 2) (2 ^ (n - 3)) = 2 ^ (n - 3) := by
    simpa [show n - 2 - 1 = n - 3 by omega] using
      minHypercubeTheta_two_pow_pred (n := n - 2) (by omega)
  obtain ⟨_, h2n1, h2n2⟩ := two_pow_relations hn
  omega

theorem minHypercubeThetaOfType_n_sub_three_real {n : ℕ} (hn : 3 ≤ n) :
    (minHypercubeThetaOfType n (2 ^ (n - 1)) (2 ^ (n - 3)) : ℝ) = (3 : ℝ) / 4 * (2 : ℝ) ^ n := by
  rw [minHypercubeThetaOfType_n_sub_three hn]
  have hpow : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (n - 2) := by
    conv_lhs => rw [show n = (n - 2) + 2 by omega, pow_add]
    ring
  push_cast
  linarith

/-- Equation `\eqref{thetagray}`: for `3 ≤ n` and every `j : Fin (2 ^ (n - 1))`,
`hypercubeTheta n (grayPath n hn j.castSucc).1` equals
`minHypercubeThetaOfType n (2 ^ (n - 1)) (hypercubeType (grayPath n hn j.castSucc).1)`. -/
theorem hypercubeTheta_grayPath_castSucc {n : ℕ} (hn : 3 ≤ n) (j : Fin (2 ^ (n - 1))) :
    hypercubeTheta n (grayPath n (by omega) j.castSucc).1 =
      minHypercubeThetaOfType n (2 ^ (n - 1))
        (hypercubeType (grayPath n (by omega) j.castSucc).1) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨_, h2n1, h2n2⟩ := two_pow_relations hn
  have hj := j.isLt
  have h_type := hypercubeType_grayPath_castSucc hn j
  let idx : Fin (4 * 2 ^ (n - 3)) :=
    ⟨(j.val + 3 * 2 ^ (n - 3)) % (4 * 2 ^ (n - 3)), Nat.mod_lt _ (by positivity)⟩
  have hidx : idx.val = (j.val + 3 * 2 ^ (n - 3)) % (4 * 2 ^ (n - 3)) := rfl
  change hypercubeType (grayPath n hn1 j.castSucc).1 = grayTypeModel (2 ^ (n - 3)) idx at h_type
  have hmod : ∀ v : ℕ, 2 ^ (n - 3) < v → v < 4 * 2 ^ (n - 3) →
      (v + 3 * 2 ^ (n - 3)) % (4 * 2 ^ (n - 3)) = v - 2 ^ (n - 3) := fun v hv1 hv2 ↦ by
    rw [show v + 3 * 2 ^ (n - 3) = (v - 2 ^ (n - 3)) + 4 * 2 ^ (n - 3) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hq1 : ∀ q : Fin (2 ^ (n - 1)), q.val ≤ 2 ^ (n - 3) →
      hypercubeTheta n (grayPath n hn1 q.castSucc).1 =
        minHypercubeThetaOfType n (2 ^ (n - 1)) q.val := fun q hq ↦ by
    rw [hypercubeTheta_grayPath_q1 hn q hq, minHypercubeThetaOfType_small hn hq]
  by_cases hc1 : j.val ≤ 2 ^ (n - 3)
  · have ht : hypercubeType (grayPath n hn1 j.castSucc).1 = j.val := by
      rcases eq_or_lt_of_le hc1 with heq | hlt1
      · have hmod0 : (j.val + 3 * 2 ^ (n - 3)) % (4 * 2 ^ (n - 3)) = 0 := by
          rw [heq, show 2 ^ (n - 3) + 3 * 2 ^ (n - 3) = 4 * 2 ^ (n - 3) by ring, Nat.mod_self]
        rw [h_type, grayTypeModel_def, hidx, hmod0, heq]
        split_ifs <;> omega
      · rw [h_type, grayTypeModel_def, hidx,
          Nat.mod_eq_of_lt (show j.val + 3 * 2 ^ (n - 3) < 4 * 2 ^ (n - 3) by omega)]
        split_ifs <;> omega
    rw [ht]
    exact hq1 j hc1
  · by_cases hc2 : j.val ≤ 2 ^ (n - 2)
    · let i := 2 ^ (n - 2) - j.val
      have ht : hypercubeType (grayPath n hn1 j.castSucc).1 = i := by
        rw [h_type, grayTypeModel_def, hidx, hmod j.val (by omega) (by omega)]
        split_ifs <;> dsimp [i] <;> omega
      rcases eq_or_lt_of_le hc2 with heq2 | hlt2
      · have hi0 : i = 0 := by dsimp [i]; omega
        let j₀ : Fin (2 ^ (n - 1)) := ⟨0, by positivity⟩
        have hq0 := grayPath_add_quarter_eq_image hn (j₀ := j₀) (j₁ := j)
          (by dsimp [j₀]; omega)
        rw [ht, hi0, hq0, hypercubeTheta_image_iso]
        exact hq1 j₀ (by dsimp [j₀]; omega)
      · let j' : Fin (2 ^ (n - 1)) := ⟨j.val + 2 ^ (n - 2), by omega⟩
        let j₀ : Fin (2 ^ (n - 1)) := ⟨i, by dsimp [i]; omega⟩
        have hcompl := grayPath_add_quarter_compl_eq_image hn (j₀ := j) (j₁ := j') rfl
        have hq4 := grayPath_q4_eq_image_flipHead hn (j₀ := j₀) (j₁ := j')
          (by dsimp [j₀, j', i]; omega)
        rw [ht, ← hypercubeTheta_compl, hcompl, hypercubeTheta_image_iso, hq4,
          hypercubeTheta_image_iso]
        exact hq1 j₀ (by dsimp [j₀, i]; omega)
    · by_cases hc3 : j.val ≤ 3 * 2 ^ (n - 3)
      · let i := j.val - 2 ^ (n - 2)
        have ht : hypercubeType (grayPath n hn1 j.castSucc).1 = i := by
          rw [h_type, grayTypeModel_def, hidx, hmod j.val (by omega) (by omega)]
          split_ifs <;> dsimp [i] <;> omega
        let j₀ : Fin (2 ^ (n - 1)) := ⟨i, by dsimp [i]; omega⟩
        have hq3 := grayPath_add_quarter_eq_image hn (j₀ := j₀) (j₁ := j) (by dsimp [j₀, i]; omega)
        rw [ht, hq3, hypercubeTheta_image_iso]
        exact hq1 j₀ (by dsimp [j₀, i]; omega)
      · let i := 2 ^ (n - 1) - j.val
        have ht : hypercubeType (grayPath n hn1 j.castSucc).1 = i := by
          rw [h_type, grayTypeModel_def, hidx, hmod j.val (by omega) (by omega)]
          split_ifs <;> dsimp [i] <;> omega
        let j₀ : Fin (2 ^ (n - 1)) := ⟨i, by dsimp [i]; omega⟩
        have hq4 := grayPath_q4_eq_image_flipHead hn (j₀ := j₀) (j₁ := j) (by dsimp [j₀, i]; omega)
        rw [ht, hq4, hypercubeTheta_image_iso]
        exact hq1 j₀ (by dsimp [j₀, i]; omega)

/-! ### 3. Proposition `\ref{graycwl}` and Exact Low-Dimensional Cases -/

private lemma grayEquiv_two_val (a b : Bool) :
    (grayEquiv 2 (Fin.cons a (Fin.cons b Fin.elim0))).val =
      match a, b with
      | false, false => 0
      | false, true => 1
      | true, true => 2
      | true, false => 3 := by
  have h0 : (grayEquiv 0 Fin.elim0).val = 0 := by simp
  cases a <;> cases b
  · rw [grayEquiv_cons_false, grayEquiv_cons_false, h0]
  · rw [grayEquiv_cons_false, grayEquiv_cons_true, h0]; norm_num
  · rw [grayEquiv_cons_true, grayEquiv_cons_false, h0]; norm_num
  · rw [grayEquiv_cons_true, grayEquiv_cons_true, h0]; norm_num

private lemma grayEquiv_two_eq (w : Fin 2 → Bool) :
    grayEquiv 2 w =
      ⟨match w 0, w 1 with
        | false, false => 0
        | false, true => 1
        | true, true => 2
        | true, false => 3,
        by cases w 0 <;> cases w 1 <;> decide⟩ := by
  have hw : w = Fin.cons (w 0) (Fin.cons (w 1) Fin.elim0) := by
    ext k; rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
    · rfl
    · obtain rfl : j = 0 := Fin.eq_zero j; rfl
  refine Fin.ext ?_
  conv_lhs => rw [hw, grayEquiv_two_val]

private lemma cycleGraph_four_adj_grayEquiv {u v : Fin 2 → Bool}
    (hadj : (hypercubeGraph 2).Adj u v) :
    (cycleGraph (2 ^ 2)).Adj (grayEquiv 2 u) (grayEquiv 2 v) := by
  obtain ⟨i, hne, heq⟩ := hypercubeGraph_adj.mp hadj
  have hdiff : (u 0 ≠ v 0 ∧ u 1 = v 1) ∨ (u 0 = v 0 ∧ u 1 ≠ v 1) := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact Or.inl ⟨hne, heq 1 (by decide)⟩
    · exact Or.inr ⟨heq 0 (by decide), hne⟩
  rw [grayEquiv_two_eq u, grayEquiv_two_eq v]
  cases h0 : u 0 <;> cases h1 : u 1 <;> cases k0 : v 0 <;> cases k1 : v 1 <;>
    simp only [h0, h1, k0, k1] at hdiff ⊢ <;>
    first | exact absurd hdiff (by decide) | decide

/-- Proposition `\ref{graycwl}` (`n ≥ 2`): `wirelength (grayEmbedding n) = 3 * 2 ^ (2 * n - 3) -
2 ^ (n - 1)`. -/
theorem wirelength_grayEmbedding {n : ℕ} (hn : 2 ≤ n) :
    wirelength (grayEmbedding n) = 3 * 2 ^ (2 * n - 3) - 2 ^ (n - 1) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [wirelength_def]
    have hsum : ∑ e ∈ (hypercubeGraph 2).edgeFinset,
        Sym2.lift ⟨fun u v ↦ (cycleGraph (2 ^ 2)).dist ((grayEmbedding 2).toEquiv u)
          ((grayEmbedding 2).toEquiv v), fun _ _ ↦ SimpleGraph.dist_comm⟩ e =
        ∑ _e ∈ (hypercubeGraph 2).edgeFinset, 1 := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      induction e using Sym2.ind with | _ u v =>
      have hadj : (hypercubeGraph 2).Adj u v := ((hypercubeGraph 2).mem_edgeFinset).mp he
      rw [Sym2.lift_mk, grayEmbedding_toEquiv]
      exact (SimpleGraph.dist_eq_one_iff_adj).mpr (cycleGraph_four_adj_grayEquiv hadj)
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, SimpleGraph.card_edgeFinset_hypercubeGraph]
    norm_num
  · have hn1 : 1 ≤ n := by omega
    rw [wirelength_eq_sum_equivToPartitionPath hn1 (grayEmbedding n)]
    simp_rw [grayEmbedding_toEquiv, ← grayPath_def]
    have hcongr : (∑ j : Fin (2 ^ (n - 1)), hypercubeTheta n (grayPath n hn1 j.castSucc).1) =
        ∑ j : Fin (2 ^ (n - 1)),
          minHypercubeThetaOfType n (2 ^ (n - 1))
            (grayTypeModel (2 ^ (n - 3))
              ⟨(j.val + 3 * 2 ^ (n - 3)) % (4 * 2 ^ (n - 3)), Nat.mod_lt _ (by positivity)⟩) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hypercubeTheta_grayPath_castSucc hn3 j, hypercubeType_grayPath_castSucc hn3 j]
    rw [hcongr]
    obtain ⟨_, h4K, _⟩ := two_pow_relations hn3
    let K := 2 ^ (n - 3)
    have hK : 1 ≤ K := Nat.one_le_two_pow
    let σ : Equiv.Perm (Fin (4 * K)) :=
      { toFun := fun i ↦ ⟨(i.val + 3 * K) % (4 * K), Nat.mod_lt _ (by omega)⟩
        invFun := fun i ↦ ⟨(i.val + K) % (4 * K), Nat.mod_lt _ (by omega)⟩
        left_inv := fun i ↦ by
          ext; dsimp
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show i.val + 3 * K + K = i.val + 4 * K by ring,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        right_inv := fun i ↦ by
          ext; dsimp
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show i.val + K + 3 * K = i.val + 4 * K by ring,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
    have hshift :
        (∑ j : Fin (2 ^ (n - 1)),
          minHypercubeThetaOfType n (2 ^ (n - 1))
            (grayTypeModel K ⟨(j.val + 3 * K) % (4 * K), Nat.mod_lt _ (by omega)⟩)) =
        ∑ i : Fin (4 * K), minHypercubeThetaOfType n (2 ^ (n - 1)) (grayTypeModel K i) := by
      have h1 :
          (∑ j : Fin (2 ^ (n - 1)),
            minHypercubeThetaOfType n (2 ^ (n - 1))
              (grayTypeModel K ⟨(j.val + 3 * K) % (4 * K), Nat.mod_lt _ (by omega)⟩)) =
          ∑ i : Fin (4 * K), minHypercubeThetaOfType n (2 ^ (n - 1)) (grayTypeModel K (σ i)) :=
        Fintype.sum_equiv (finCongr h4K) _ _ fun j ↦ rfl
      rw [h1]
      exact Equiv.Perm.sum_comp σ Finset.univ
        (fun i ↦ minHypercubeThetaOfType n (2 ^ (n - 1)) (grayTypeModel K i)) (by simp)
    rw [hshift, sum_weight_grayTypeModel hK]
    have hIco :
        (∑ t ∈ Finset.Ico 1 K, minHypercubeThetaOfType n (2 ^ (n - 1)) t) =
          ∑ t ∈ Finset.Ico 1 K, (2 * minHypercubeTheta (n - 2) t + 2 ^ (n - 1)) :=
      Finset.sum_congr rfl fun t ht ↦
        minHypercubeThetaOfType_small hn3 (Finset.mem_Ico.mp ht).2.le
    rw [hIco, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul,
      ← Finset.mul_sum]
    have hsum_all := sum_minHypercubeTheta_le_half (n := n - 2) (by omega)
    simp only [show n - 2 - 1 = n - 3 by omega,
      show 2 * (n - 2) - 2 = 2 * n - 6 by omega] at hsum_all
    change (∑ i ∈ Finset.range (K + 1), minHypercubeTheta (n - 2) i) = 2 ^ (2 * n - 6) at hsum_all
    have hsplit : (∑ i ∈ Finset.range (K + 1), minHypercubeTheta (n - 2) i) =
        minHypercubeTheta (n - 2) 0 + (∑ i ∈ Finset.Ico 1 K, minHypercubeTheta (n - 2) i) +
          minHypercubeTheta (n - 2) K := by
      rw [Finset.sum_range_succ, Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hK, Nat.Ico_succ_singleton 0,
        Finset.sum_singleton]
    have hthetaK : minHypercubeTheta (n - 2) K = K := by
      simpa [K, show n - 2 - 1 = n - 3 by omega] using
        minHypercubeTheta_two_pow_pred (n := n - 2) (by omega)
    rw [hsplit, minHypercubeTheta_zero, zero_add, hthetaK] at hsum_all
    have hico_theta :
        (∑ i ∈ Finset.Ico 1 K, minHypercubeTheta (n - 2) i) = 2 ^ (2 * n - 6) - K := by
      omega
    rw [hico_theta, minHypercubeThetaOfType_small hn3 (Nat.zero_le K), minHypercubeTheta_zero,
      mul_zero, zero_add, minHypercubeThetaOfType_n_sub_three hn3]
    have hKK : K * K = 2 ^ (2 * n - 6) := by
      dsimp [K]; rw [← pow_add, show (n - 3) + (n - 3) = 2 * n - 6 by omega]
    have hK_le : K ≤ 2 ^ (2 * n - 6) := by
      calc K = K * 1 := (mul_one K).symm
        _ ≤ K * K := Nat.mul_le_mul_left K hK
        _ = 2 ^ (2 * n - 6) := hKK
    have hpow2n6 : 8 * 2 ^ (2 * n - 6) = 2 ^ (2 * n - 3) := by
      rw [show 2 * n - 3 = 3 + (2 * n - 6) by omega, pow_add]; ring
    have hpow_cross : 4 * (K * 2 ^ (n - 1)) = 2 * 2 ^ (2 * n - 3) := by
      have : K * 2 ^ (n - 1) = 4 * K * K := by dsimp [K]; rw [h4K]; ring
      rw [this, mul_assoc, hKK]
      omega
    have hpow_le : 2 ^ (n - 1) ≤ 3 * 2 ^ (2 * n - 3) := by
      rw [← hpow2n6, ← hKK]
      nlinarith
    have h1 : 4 * (2 * (2 ^ (2 * n - 6) - K) + (K - 1) * 2 ^ (n - 1)) =
        8 * 2 ^ (2 * n - 6) - 8 * K + 4 * (K * 2 ^ (n - 1)) - 4 * 2 ^ (n - 1) := by
      have hle2 : 2 ^ (n - 1) ≤ K * 2 ^ (n - 1) := Nat.le_mul_of_pos_left _ hK
      rw [Nat.mul_add, Nat.mul_sub, Nat.mul_sub, Nat.sub_mul, one_mul, Nat.mul_sub]
      omega
    omega

/-- At `n = 1`, `wirelength (grayEmbedding 1) = 1` (contrasting with Proposition `\ref{graycwl}`,
which asserts `3 · 2^{2n-3} - 2^{n-1}` for all `n ≥ 1`). -/
theorem wirelength_grayEmbedding_one : wirelength (grayEmbedding 1) = 1 := by
  rw [wirelength_def]
  have hsum : ∑ e ∈ (hypercubeGraph 1).edgeFinset,
      Sym2.lift ⟨fun u v ↦ (cycleGraph (2 ^ 1)).dist ((grayEmbedding 1).toEquiv u)
        ((grayEmbedding 1).toEquiv v), fun _ _ ↦ SimpleGraph.dist_comm⟩ e =
      ∑ _e ∈ (hypercubeGraph 1).edgeFinset, 1 := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    have hadj : (hypercubeGraph 1).Adj u v := ((hypercubeGraph 1).mem_edgeFinset).mp he
    rw [Sym2.lift_mk, grayEmbedding_toEquiv]
    have hne : grayEquiv 1 u ≠ grayEquiv 1 v := (grayEquiv 1).injective.ne hadj.ne
    have hadjC : (cycleGraph (2 ^ 1)).Adj (grayEquiv 1 u) (grayEquiv 1 v) := by
      have ha : (grayEquiv 1 u).val = 0 ∨ (grayEquiv 1 u).val = 1 := by
        have := (grayEquiv 1 u).isLt; omega
      have hb : (grayEquiv 1 v).val = 0 ∨ (grayEquiv 1 v).val = 1 := by
        have := (grayEquiv 1 v).isLt; omega
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact absurd (Fin.ext (ha.trans hb.symm)) hne
      · rw [show grayEquiv 1 u = 0 from Fin.ext ha, show grayEquiv 1 v = 1 from Fin.ext hb]
        decide
      · rw [show grayEquiv 1 u = 1 from Fin.ext ha, show grayEquiv 1 v = 0 from Fin.ext hb]
        decide
      · exact absurd (Fin.ext (ha.trans hb.symm)) hne
    exact (SimpleGraph.dist_eq_one_iff_adj).mpr hadjC
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, SimpleGraph.card_edgeFinset_hypercubeGraph]
  norm_num

end Papers.arxiv_2108_08177
