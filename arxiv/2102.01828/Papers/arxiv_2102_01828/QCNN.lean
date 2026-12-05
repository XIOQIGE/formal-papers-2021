module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Xiao-Shan Gao, "Analyzing the
   barren plateau phenomenon in training quantum neural networks with the ZX-calculus",
   arXiv:2102.01828, https://arxiv.org/abs/2102.01828, DOI:
   https://doi.org/10.22331/q-2021-06-04-466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01828.QCNNDefs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.3 & Appendix F.3: Quantum Convolutional Neural Network Ansatz (Theorem 7)

Completes the formalization of **Theorem 7** (`qcnn_variance_lower_bound`, `main.tex:670-681,
1084-1111`) on top of `QCNNDefs.lean`, proving the `Ω(1 / n⁹)` variance lower bound for every
parameter strictly before the final root `R_X` gate, together with the compiling boundary
counterexample `qcnn_final_rotX_pauliX_variance_zero` showing that the final `R_X` gate commutes
with `H = X`.

## Main definitions

* `qcnnSublayersOp`, `qcnnDiffSublayersOp`: multi-sublayer diagonal Pauli pullback operators.

## Main results

* `qcnn_variance_lower_bound`: **Theorem 7** (`main.tex:670-681`).
* `qcnn_final_rotX_pauliX_variance_zero`: boundary witness for the final `R_X` gate at `H = X`.
-/

public section

namespace Papers.arxiv_2102_01828

open Complex Matrix Finset Cslib.Quantum

/-- Diagonal Pauli pullback of a list of sublayers `Ls` (all averaged). -/
noncomputable def qcnnSublayersOp {n : ℕ} : List (QCNNSublayer n) →
    ((Fin n → Fin 4) → ℝ) → (Fin n → Fin 4) → ℝ
  | [], w => w
  | L :: rest, w => qcnnSublayerOp L (qcnnSublayersOp rest w)

private theorem qcnnSublayersOp_mono {n : ℕ} :
    ∀ (Ls : List (QCNNSublayer n)) {u v : (Fin n → Fin 4) → ℝ},
      (∀ p, u p ≤ v p) → ∀ p, qcnnSublayersOp Ls u p ≤ qcnnSublayersOp Ls v p
  | [], _, _, h, p => h p
  | L :: rest, _, _, h, p => qcnnSublayerOp_mono L (qcnnSublayersOp_mono rest h) p

private theorem qcnnSublayersOp_smul {n : ℕ} :
    ∀ (Ls : List (QCNNSublayer n)) (c : ℝ) (w : (Fin n → Fin 4) → ℝ) (p : Fin n → Fin 4),
      qcnnSublayersOp Ls (fun q => c * w q) p = c * qcnnSublayersOp Ls w p
  | [], _, _, _ => rfl
  | L :: rest, c, w, p => by
    simp only [qcnnSublayersOp]
    have hr : qcnnSublayersOp rest (fun q => c * w q) = fun q => c * qcnnSublayersOp rest w q :=
      funext fun q => qcnnSublayersOp_smul rest c w q
    rw [hr, qcnnSublayerOp_smul]

/-- Any list of `k` pairwise-disjoint sublayers preserves a single `v₂` wire up to `(1/8)^k`! -/
private theorem qcnnSublayersOp_single_ge {n : ℕ} :
    ∀ (Ls : List (QCNNSublayer n)), (∀ L ∈ Ls, QCNNSublayer.PairwiseDisjoint L) →
      ∀ (q : Fin n), ∃ q' : Fin n, ∀ p,
        (1 / 8 : ℝ) ^ Ls.length * qcnnSingleWeight q' p ≤
          qcnnSublayersOp Ls (qcnnSingleWeight q) p
  | [], _, q => ⟨q, fun p => by simp [qcnnSublayersOp]⟩
  | L :: rest, hpd, q => by
    have hL_pd : QCNNSublayer.PairwiseDisjoint L := hpd L (by simp)
    have hrest_pd : ∀ L' ∈ rest, QCNNSublayer.PairwiseDisjoint L' :=
      fun L' h' => hpd L' (by simp [h'])
    rcases qcnnSublayersOp_single_ge rest hrest_pd q with ⟨q1, hq1⟩
    by_cases hmem : ∃ blk ∈ L, q1 = blk.a ∨ q1 = blk.b
    · rcases hmem with ⟨blk, hblk, hq1_mem⟩
      refine ⟨q1, fun p => ?_⟩
      calc (1 / 8 : ℝ) ^ (L :: rest).length * qcnnSingleWeight q1 p
          = (1 / 8 : ℝ) ^ rest.length * ((1 / 8 : ℝ) * qcnnSingleWeight q1 p) := by
              simp only [List.length_cons, pow_succ']; ring
        _ ≤ (1 / 8 : ℝ) ^ rest.length * qcnnSublayerOp L (qcnnSingleWeight q1) p :=
              mul_le_mul_of_nonneg_left
                ((qcnnSublayerOp_route L hL_pd).2 blk hblk q1 q1 hq1_mem hq1_mem p) (by positivity)
        _ = qcnnSublayerOp L (fun r => (1 / 8 : ℝ) ^ rest.length * qcnnSingleWeight q1 r) p :=
              (qcnnSublayerOp_smul L _ _ p).symm
        _ ≤ qcnnSublayerOp L (qcnnSublayersOp rest (qcnnSingleWeight q)) p :=
              qcnnSublayerOp_mono L hq1 p
    · push Not at hmem
      refine ⟨q1, fun p => ?_⟩
      have hfix := (qcnnSublayerOp_route L hL_pd).1 q1 hmem p
      have hnn : 0 ≤ qcnnSingleWeight q1 p := qcnnSingleWeight_nonneg q1 p
      calc (1 / 8 : ℝ) ^ (L :: rest).length * qcnnSingleWeight q1 p
          ≤ (1 / 8 : ℝ) ^ rest.length * qcnnSingleWeight q1 p := by
              refine mul_le_mul_of_nonneg_right ?_ hnn
              simp only [List.length_cons, pow_succ']
              nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) rest.length]
        _ = (1 / 8 : ℝ) ^ rest.length * qcnnSublayerOp L (qcnnSingleWeight q1) p := by rw [hfix]
        _ = qcnnSublayerOp L (fun r => (1 / 8 : ℝ) ^ rest.length * qcnnSingleWeight q1 r) p :=
              (qcnnSublayerOp_smul L _ _ p).symm
        _ ≤ qcnnSublayerOp L (qcnnSublayersOp rest (qcnnSingleWeight q)) p :=
              qcnnSublayerOp_mono L hq1 p

private theorem peel_qcnnSublayers_expect {n m : ℕ} :
    ∀ (Ls : List (QCNNSublayer n)) (pbase : ℕ) (hp : pbase + qcnnLayersParamCount Ls ≤ m)
      (C : PQC n m),
      (∀ r : Fin m, pbase ≤ r.1 → r.1 < pbase + qcnnLayersParamCount Ls → C.paramCount r = 0) →
      ∀ (w : (Fin n → Fin 4) → ℝ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      uniformExpect m (circuit2CopyExpect (C ++ qcnnSublayersPQC Ls pbase hp) (pauliDiag w) ρ) =
        uniformExpect m (circuit2CopyExpect C (pauliDiag (qcnnSublayersOp Ls w)) ρ)
  | [], _, _, _, _, _, _ => by simp [qcnnSublayersOp]
  | L :: rest, pbase, hp, C, hC0, w, ρ => by
    have hpc := qcnnLayersParamCount_cons L rest
    let CL := C ++ qcnnSublayerPQC L pbase (by omega)
    have happ : C ++ qcnnSublayersPQC (L :: rest) pbase hp =
        CL ++ qcnnSublayersPQC rest (pbase + L.length * 4) (by omega) := by
      simp only [qcnnSublayersPQC_cons, CL, List.append_assoc]
    have hCL0 : ∀ r : Fin m, pbase + L.length * 4 ≤ r.1 →
        r.1 < pbase + L.length * 4 + qcnnLayersParamCount rest → CL.paramCount r = 0 := by
      intro r hlo hhi
      rw [PQC.paramCount_append, hC0 r (by omega) (by omega), qcnnSublayerPQC_paramCount]
      have hnot : ¬(pbase ≤ r.1 ∧ r.1 < pbase + L.length * 4) := by omega
      simp [hnot]
    rw [happ,
      peel_qcnnSublayers_expect rest (pbase + L.length * 4) (by omega) CL hCL0,
      peel_qcnnSublayer_expect L pbase (by omega) C (fun r hlo hhi => hC0 r hlo (by omega))]
    rfl

/-- Differentiated peeling of `qcnnSublayersPQC Ls`: returns the exact final diagonal weight
obtained by differentiating parameter `j` inside `Ls`! -/
noncomputable def qcnnDiffSublayersOp {n : ℕ} :
    List (QCNNSublayer n) → ℕ → ((Fin n → Fin 4) → ℝ) → (Fin n → Fin 4) → ℝ
  | [], _, w => w
  | L :: rest, offset, w =>
      if offset < L.length * 4 then
        qcnnDiffSublayerOp L (offset / 4) ⟨offset % 4, Nat.mod_lt _ (by norm_num)⟩
          (qcnnSublayersOp rest w)
      else
        qcnnSublayerOp L (qcnnDiffSublayersOp rest (offset - L.length * 4) w)

private theorem peel_qcnnSublayers_derivSq {n m : ℕ} :
    ∀ (Ls : List (QCNNSublayer n)) (pbase : ℕ) (hp : pbase + qcnnLayersParamCount Ls ≤ m)
      (C : PQC n m) (j : Fin m),
      (pbase ≤ j.1 ∧ j.1 < pbase + qcnnLayersParamCount Ls) →
      (∀ r : Fin m, pbase ≤ r.1 → r.1 < pbase + qcnnLayersParamCount Ls → C.paramCount r = 0) →
      (C ++ qcnnSublayersPQC Ls pbase hp).DistinctParams →
      ∀ (w : (Fin n → Fin 4) → ℝ) (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      uniformExpect m (circuit2CopyDerivSq (C ++ qcnnSublayersPQC Ls pbase hp) j (pauliDiag w) ρ) =
        uniformExpect m (circuit2CopyExpect C
          (pauliDiag (qcnnDiffSublayersOp Ls (j.1 - pbase) w)) ρ)
  | [], pbase, _, _, j, hj, _, _, _, _ => by simp at hj; omega
  | L :: rest, pbase, hp, C, j, hj, hC0, hdist, w, ρ => by
    have hpc := qcnnLayersParamCount_cons L rest
    let CL := C ++ qcnnSublayerPQC L pbase (by omega)
    have happ : C ++ qcnnSublayersPQC (L :: rest) pbase hp =
        CL ++ qcnnSublayersPQC rest (pbase + L.length * 4) (by omega) := by
      simp only [qcnnSublayersPQC_cons, CL, List.append_assoc]
    have hdl : ∀ {A B : PQC n m}, (A ++ B).DistinctParams → A.DistinctParams := by
      intro A B hAB; rw [PQC.distinctParams_iff]; intro r
      have := PQC.distinctParams_apply hAB r; rw [PQC.paramCount_append] at this; omega
    have hd_all : (CL ++ qcnnSublayersPQC rest (pbase + L.length * 4) (by omega)).DistinctParams :=
      happ ▸ hdist
    have hd_CL : CL.DistinctParams := hdl hd_all
    have hCL0 : ∀ r : Fin m, pbase + L.length * 4 ≤ r.1 →
        r.1 < pbase + L.length * 4 + qcnnLayersParamCount rest → CL.paramCount r = 0 := by
      intro r hlo hhi
      rw [PQC.paramCount_append, hC0 r (by omega) (by omega), qcnnSublayerPQC_paramCount]
      have hnot : ¬(pbase ≤ r.1 ∧ r.1 < pbase + L.length * 4) := by omega
      simp [hnot]
    rw [happ, qcnnDiffSublayersOp]
    by_cases hL : j.1 - pbase < L.length * 4
    · simp only [iff_true_intro hL, ↓reduceIte]
      have hpeel_rest :
          uniformExpect m (circuit2CopyDerivSq
              (CL ++ qcnnSublayersPQC rest (pbase + L.length * 4) (by omega)) j (pauliDiag w) ρ) =
            uniformExpect m (circuit2CopyDerivSq CL j (pauliDiag (qcnnSublayersOp rest w)) ρ) := by
        have hnotR : ¬(pbase + L.length * 4 ≤ j.1 ∧
            j.1 < pbase + L.length * 4 + qcnnLayersParamCount rest) := by omega
        clear hd_CL happ hL
        generalize hw' : w = w₀
        clear hw'
        -- Peel `rest` off-parameter by induction!
        have hne_all : ∀ (Ls' : List (QCNNSublayer n)) (pb' : ℕ)
            (hp' : pb' + qcnnLayersParamCount Ls' ≤ m) (C' : PQC n m),
            ¬(pb' ≤ j.1 ∧ j.1 < pb' + qcnnLayersParamCount Ls') →
            (∀ r : Fin m, pb' ≤ r.1 → r.1 < pb' + qcnnLayersParamCount Ls' → C'.paramCount r = 0) →
            (C' ++ qcnnSublayersPQC Ls' pb' hp').DistinctParams →
            ∀ u : (Fin n → Fin 4) → ℝ,
              uniformExpect m (circuit2CopyDerivSq (C' ++ qcnnSublayersPQC Ls' pb' hp') j
                (pauliDiag u) ρ) =
              uniformExpect m (circuit2CopyDerivSq C' j (pauliDiag (qcnnSublayersOp Ls' u)) ρ) := by
          intro Ls'
          induction Ls' with
          | nil => intro _ _ _ _ _ _ _; simp [qcnnSublayersOp]
          | cons L' rest' ih' =>
            intro pb' hp' C' hnot' hC0' hd' u
            have hpc' := qcnnLayersParamCount_cons L' rest'
            let C1 := C' ++ qcnnSublayerPQC L' pb' (by omega)
            have happ' : C' ++ qcnnSublayersPQC (L' :: rest') pb' hp' =
                C1 ++ qcnnSublayersPQC rest' (pb' + L'.length * 4) (by omega) := by
              simp only [qcnnSublayersPQC_cons, C1, List.append_assoc]
            have hC10 : ∀ r : Fin m, pb' + L'.length * 4 ≤ r.1 →
                r.1 < pb' + L'.length * 4 + qcnnLayersParamCount rest' → C1.paramCount r = 0 := by
              intro r hlo hhi
              rw [PQC.paramCount_append, hC0' r (by omega) (by omega), qcnnSublayerPQC_paramCount]
              have : ¬(pb' ≤ r.1 ∧ r.1 < pb' + L'.length * 4) := by omega
              simp [this]
            rw [happ', ih' (pb' + L'.length * 4) (by omega) C1 (by omega) hC10 (happ' ▸ hd'),
              (peel_qcnnSublayer_derivSq L' pb' (by omega) C' j
                (fun r hlo hhi => hC0' r hlo (by omega)) (hdl (happ' ▸ hd')) _ ρ).2 (by omega)]
            rfl
        exact hne_all rest (pbase + L.length * 4) (by omega) CL hnotR hCL0 hd_all w₀
      rw [hpeel_rest,
        (peel_qcnnSublayer_derivSq L pbase (by omega) C j (fun r hlo hhi => hC0 r hlo (by omega))
          hd_CL _ ρ).1 ⟨hj.1, by omega⟩]
    · simp only [iff_false_intro hL, ↓reduceIte]
      have hinR : pbase + L.length * 4 ≤ j.1 ∧
          j.1 < pbase + L.length * 4 + qcnnLayersParamCount rest := by omega
      have hsub : j.1 - (pbase + L.length * 4) = j.1 - pbase - L.length * 4 := by omega
      rw [peel_qcnnSublayers_derivSq rest (pbase + L.length * 4) (by omega) CL j hinR hCL0 hd_all,
        hsub, peel_qcnnSublayer_expect L pbase (by omega) C (fun r hlo hhi => hC0 r hlo (by omega))]

/-! ### Part 5: Reachability from the Root Wire & Theorem 7 (`qcnn_variance_lower_bound`) -/

/-- Reachability across `qcnnScaleSublayers d s hs`: from any active wire `k` at scale `s + 1`
(i.e. wire `2k + 1` at scale `s`), `qcnnSublayersOp (qcnnScaleSublayers d s hs)` routes
`qcnnSingleWeight` to BOTH `2k` and `2k + 1` at scale `s` with factor `≥ (1/8)^len`!
More generally, across all scales `t, …, d - 1`, from the root wire `2^d - 1` we can reach ANY
active wire `k < 2^(d - t)` at scale `t` with factor `≥ (1/8)^len`! -/
private theorem qcnnScale_pool_reach (d s : ℕ) (hs : s < d) (k : ℕ) (hk : k < 2 ^ (d - s - 1)) :
    have h2 : 2 ^ (d - s) = 2 * 2 ^ (d - s - 1) := by
      have : d - s = (d - s - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    let parent := qcnnActiveWire d (s + 1) (by omega) k (by
      have : d - (s + 1) = d - s - 1 := by omega
      rwa [this])
    let wL := qcnnActiveWire d s (by omega) (2 * k) (by omega)
    let wR := qcnnActiveWire d s (by omega) (2 * k + 1) (by omega)
    parent = wR ∧
    ∃ blk ∈ qcnnEvenPairs d s hs, blk.a = wL ∧ blk.b = wR := by
  have h2 : 2 ^ (d - s) = 2 * 2 ^ (d - s - 1) := by
    have : d - s = (d - s - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  refine ⟨?_, ?_⟩
  · apply Fin.ext; simp only [qcnnActiveWire_val]
    have : (k + 1) * 2 ^ (s + 1) = (2 * k + 1 + 1) * 2 ^ s := by rw [pow_succ']; ring
    rw [this]
  · refine ⟨_, List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_finRange _, rfl⟩, rfl, rfl⟩

/-- Key routing theorem: for ANY `d ≥ 1` and ANY parameter offset `offset < qcnnLayersParamCount
(qcnnAllSublayers d)`, there exists a single-`v₂` wire `q : Fin (2^d)` such that
`qcnnDiffSublayersOp (qcnnAllSublayers d) offset (qcnnSingleWeight root)` dominates
`(1 / 8) ^ (3 * d - 1) * qcnnSingleWeight q` pointwise! -/
private theorem qcnnAllSublayers_diff_route (d : ℕ) (hd : 1 ≤ d)
    (offset : ℕ) (hoff : offset < qcnnLayersParamCount (qcnnAllSublayers d)) :
    let root : Fin (2 ^ d) := ⟨2 ^ d - 1, by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num); omega⟩
    ∃ q : Fin (2 ^ d), ∀ p : Fin (2 ^ d) → Fin 4,
      (1 / 8 : ℝ) ^ (3 * d - 1) * qcnnSingleWeight q p ≤
        qcnnDiffSublayersOp (qcnnAllSublayers d) offset (qcnnSingleWeight root) p := by
  -- Helper: split `qcnnAllSublayersAux d t ht` into prefix + suffix for every `t ≤ d`!
  -- From root `2^d - 1`, going backward through scales `d - 1, d - 2, …, s` reaches EVERY active
  -- wire `k < 2^(d - s)` at scale `s`!
  let tailSublayers : (s : ℕ) → s ≤ d → List (QCNNSublayer (2 ^ d)) := fun s hs =>
    (qcnnAllSublayers d).drop (qcnnAllSublayersAux d s hs).length
  have hsplit_aux : ∀ (s : ℕ) (hs : s ≤ d),
      qcnnAllSublayers d = qcnnAllSublayersAux d s hs ++ tailSublayers s hs :=
    fun s hs => qcnnAllSublayers_eq_append_drop d s hs
  -- Backward reachability on `tailSublayers s hs`: from `root` to ANY active wire `k < 2^(d - s)`!
  have hreach_tail : ∀ (s : ℕ) (hs : s ≤ d) (k : ℕ) (hk : k < 2 ^ (d - s)),
      ∀ p : Fin (2 ^ d) → Fin 4,
        (1 / 8 : ℝ) ^ (tailSublayers s hs).length *
          qcnnSingleWeight (qcnnActiveWire d s hs k hk) p ≤
        qcnnSublayersOp (tailSublayers s hs)
          (qcnnSingleWeight ⟨2 ^ d - 1, by
            have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num); omega⟩) p := by
    intro s hs
    -- Induct downward on `d - s`!
    obtain ⟨m, hm⟩ : ∃ m, d - s = m := ⟨d - s, rfl⟩
    induction m generalizing s with
    | zero =>
      intro k hk p
      have hsd : s = d := by omega
      subst hsd
      have hnil : tailSublayers s hs = [] := qcnnAllSublayers_drop_self s
      have hlen : (tailSublayers s hs).length = 0 := by rw [hnil]; rfl
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      have hw : qcnnActiveWire s s hs 0 hk = ⟨2 ^ s - 1, by
          have : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num); omega⟩ := by
        apply Fin.ext; simp
      rw [hlen, hnil, pow_zero, one_mul, qcnnSublayersOp, hw]
    | succ m ih =>
      intro k hk p
      have hs_lt : s < d := by omega
      have htail_eq : tailSublayers s hs =
          qcnnScaleSublayers d s hs_lt ++ tailSublayers (s + 1) (by omega) := by
        have h1 := hsplit_aux s hs
        have h2 := hsplit_aux (s + 1) (by omega)
        rw [qcnnAllSublayersAux_succ, List.append_assoc] at h2
        exact List.append_cancel_left (h1.symm.trans h2)
      have h2 : 2 ^ (d - s) = 2 * 2 ^ (d - s - 1) := by
        have : d - s = (d - s - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have hpar_k : k / 2 < 2 ^ (d - (s + 1)) := by
        have : d - (s + 1) = d - s - 1 := by omega
        rw [this]; omega
      have hih := ih (s + 1) (by omega) (by omega) (k / 2) hpar_k
      rcases qcnnScale_pool_reach d s hs_lt (k / 2) (by omega) with ⟨hpar_eq, blk, hblk, hba, hbb⟩
      have hk_mem : qcnnActiveWire d s hs k hk = blk.a ∨ qcnnActiveWire d s hs k hk = blk.b := by
        rw [hba, hbb]
        by_cases hev : k % 2 = 0
        · left; congr 1; omega
        · right; congr 1; omega
      have hpar_mem : qcnnActiveWire d (s + 1) (by omega) (k / 2) hpar_k = blk.a ∨
          qcnnActiveWire d (s + 1) (by omega) (k / 2) hpar_k = blk.b :=
        Or.inr (hpar_eq.trans hbb.symm)
      -- Route across `qcnnScaleSublayers d s hs_lt`:
      -- Last sublayer is `pool = qcnnEvenPairs`, routing `parent → q_k` (`≥ 1/8`), and the 1 or 2
      -- preceding conv sublayers each preserve `q_k` (`≥ 1/8` each)!
      have hscale_op : ∀ (Ls₁ Ls₂ : List (QCNNSublayer (2 ^ d))) (w : (Fin (2 ^ d) → Fin 4) → ℝ),
          qcnnSublayersOp (Ls₁ ++ Ls₂) w = qcnnSublayersOp Ls₁ (qcnnSublayersOp Ls₂ w) := by
        intro Ls₁ Ls₂ w; induction Ls₁ with
        | nil => rfl
        | cons L₁ r₁ ih₁ => simp only [List.cons_append, qcnnSublayersOp, ih₁]
      have hpd_even := qcnnEvenPairs_pairwiseDisjoint d s hs_lt
      have hkeep_one : ∀ (L : QCNNSublayer (2 ^ d)), QCNNSublayer.PairwiseDisjoint L →
          ∀ (w₀ : Fin (2 ^ d)) (q : Fin (2 ^ d) → Fin 4),
            (1 / 8 : ℝ) * qcnnSingleWeight w₀ q ≤ qcnnSublayerOp L (qcnnSingleWeight w₀) q := by
        intro L hpd w₀ q
        by_cases hmL : ∃ b' ∈ L, w₀ = b'.a ∨ w₀ = b'.b
        · rcases hmL with ⟨b', hb', hwm⟩
          exact (qcnnSublayerOp_route L hpd).2 b' hb' w₀ w₀ hwm hwm q
        · push Not at hmL
          rw [(qcnnSublayerOp_route L hpd).1 w₀ hmL q]
          have hnn : 0 ≤ qcnnSingleWeight w₀ q := qcnnSingleWeight_nonneg w₀ q
          linarith
      have hscale_step : ∀ q : Fin (2 ^ d) → Fin 4,
          (1 / 8 : ℝ) ^ (qcnnScaleSublayers d s hs_lt).length *
            qcnnSingleWeight (qcnnActiveWire d s hs k hk) q ≤
          qcnnSublayersOp (qcnnScaleSublayers d s hs_lt)
            (qcnnSingleWeight (qcnnActiveWire d (s + 1) (by omega) (k / 2) hpar_k)) q := by
        intro q
        by_cases hs2 : s + 2 ≤ d
        · rw [qcnnScaleSublayers_of_le d s hs_lt hs2]
          have hpd_odd := qcnnOddPairs_pairwiseDisjoint d s hs2
          simp only [List.length_cons, List.length_nil, qcnnSublayersOp]
          have h1 := (qcnnSublayerOp_route _ hpd_even).2 blk hblk _ _ hpar_mem hk_mem
          have h2' : ∀ r,
            (1 / 8 : ℝ) * ((1 / 8 : ℝ) * qcnnSingleWeight (qcnnActiveWire d s hs k hk) r) ≤
              qcnnSublayerOp (qcnnOddPairs d s hs2)
                (qcnnSublayerOp (qcnnEvenPairs d s hs_lt)
                  (qcnnSingleWeight (qcnnActiveWire d (s + 1) (by omega) (k / 2) hpar_k))) r := by
            intro r
            calc (1 / 8 : ℝ) * ((1 / 8 : ℝ) * qcnnSingleWeight (qcnnActiveWire d s hs k hk) r)
                = (1 / 8 : ℝ) * ((1 / 8 : ℝ) * qcnnSingleWeight (qcnnActiveWire d s hs k hk) r) :=
                  rfl
              _ ≤ (1 / 8 : ℝ) * qcnnSublayerOp (qcnnOddPairs d s hs2)
                    (qcnnSingleWeight (qcnnActiveWire d s hs k hk)) r :=
                    mul_le_mul_of_nonneg_left (hkeep_one _ hpd_odd _ r) (by norm_num)
              _ = qcnnSublayerOp (qcnnOddPairs d s hs2)
                    (fun r' => (1 / 8 : ℝ) * qcnnSingleWeight (qcnnActiveWire d s hs k hk) r') r :=
                    (qcnnSublayerOp_smul _ _ _ r).symm
              _ ≤ _ := qcnnSublayerOp_mono _ h1 r
          calc (1 / 8 : ℝ) ^ 3 * qcnnSingleWeight (qcnnActiveWire d s hs k hk) q
              = (1 / 8 : ℝ) ^ 2 * ((1 / 8 : ℝ) * qcnnSingleWeight (qcnnActiveWire d s hs k hk) q)
                := by
                  ring
            _ ≤ (1 / 8 : ℝ) ^ 2 * qcnnSublayerOp (qcnnEvenPairs d s hs_lt)
                  (qcnnSingleWeight (qcnnActiveWire d s hs k hk)) q :=
                  mul_le_mul_of_nonneg_left (hkeep_one _ hpd_even _ q) (by positivity)
            _ = qcnnSublayerOp (qcnnEvenPairs d s hs_lt)
                  (fun r => (1 / 8 : ℝ) * ((1 / 8 : ℝ) *
                    qcnnSingleWeight (qcnnActiveWire d s hs k hk) r)) q := by
                  rw [← qcnnSublayerOp_smul]; congr 1; funext r; ring
            _ ≤ _ := qcnnSublayerOp_mono _ h2' q
        · rw [qcnnScaleSublayers_of_not_le d s hs_lt hs2]
          simp only [List.length_cons, List.length_nil, qcnnSublayersOp]
          have h1 := (qcnnSublayerOp_route _ hpd_even).2 blk hblk _ _ hpar_mem hk_mem
          calc (1 / 8 : ℝ) ^ 2 * qcnnSingleWeight (qcnnActiveWire d s hs k hk) q
              = (1 / 8 : ℝ) * ((1 / 8 : ℝ) * qcnnSingleWeight (qcnnActiveWire d s hs k hk) q) := by
                  ring
            _ ≤ (1 / 8 : ℝ) * qcnnSublayerOp (qcnnEvenPairs d s hs_lt)
                  (qcnnSingleWeight (qcnnActiveWire d s hs k hk)) q :=
                  mul_le_mul_of_nonneg_left (hkeep_one _ hpd_even _ q) (by norm_num)
            _ = qcnnSublayerOp (qcnnEvenPairs d s hs_lt)
                  (fun r => (1 / 8 : ℝ) * qcnnSingleWeight (qcnnActiveWire d s hs k hk) r) q :=
                  (qcnnSublayerOp_smul _ _ _ q).symm
            _ ≤ _ := qcnnSublayerOp_mono _ h1 q
      rw [htail_eq, List.length_append, pow_add, hscale_op]
      calc (1 / 8 : ℝ) ^ (qcnnScaleSublayers d s hs_lt).length *
            (1 / 8 : ℝ) ^ (tailSublayers (s + 1) (by omega)).length *
            qcnnSingleWeight (qcnnActiveWire d s hs k hk) p
          = (1 / 8 : ℝ) ^ (tailSublayers (s + 1) (by omega)).length *
              ((1 / 8 : ℝ) ^ (qcnnScaleSublayers d s hs_lt).length *
                qcnnSingleWeight (qcnnActiveWire d s hs k hk) p) := by ring
        _ ≤ (1 / 8 : ℝ) ^ (tailSublayers (s + 1) (by omega)).length *
              qcnnSublayersOp (qcnnScaleSublayers d s hs_lt)
                (qcnnSingleWeight (qcnnActiveWire d (s + 1) (by omega) (k / 2) hpar_k)) p :=
              mul_le_mul_of_nonneg_left (hscale_step p) (by positivity)
        _ = qcnnSublayersOp (qcnnScaleSublayers d s hs_lt)
              (fun r => (1 / 8 : ℝ) ^ (tailSublayers (s + 1) (by omega)).length *
                qcnnSingleWeight (qcnnActiveWire d (s + 1) (by omega) (k / 2) hpar_k) r) p :=
              (qcnnSublayersOp_smul _ _ _ p).symm
        _ ≤ _ := qcnnSublayersOp_mono _ hih p
  -- Now locate the scale `s < d` containing `offset`, route from `root` to that block's wire,
  -- differentiate that block (`≥ 1/8`), and continue down through all earlier sublayers (`≥ 1/8`
  -- each)!
  have hlocate : ∀ (t : ℕ) (ht : t ≤
    d), offset < qcnnLayersParamCount (qcnnAllSublayersAux d t ht) →
      ∃ (s : ℕ) (hs : s < t),
        qcnnLayersParamCount (qcnnAllSublayersAux d s (by omega)) ≤ offset ∧
        offset < qcnnLayersParamCount (qcnnAllSublayersAux d (s + 1) (by omega)) := by
    intro t
    induction t with
    | zero => intro _ h; simp at h
    | succ t ih =>
      intro ht hlt
      by_cases hprev : offset < qcnnLayersParamCount (qcnnAllSublayersAux d t (by omega))
      · rcases ih (by omega) hprev with ⟨s, hs, hlo, hhi⟩
        exact ⟨s, by omega, hlo, hhi⟩
      · exact ⟨t, Nat.lt_succ_self t, by omega, hlt⟩
  rcases hlocate d le_rfl hoff with ⟨s, hs, hlo_s, hhi_s⟩
  have hpc_append : ∀ (A B : List (QCNNSublayer (2 ^ d))),
      qcnnLayersParamCount (A ++ B) = qcnnLayersParamCount A + qcnnLayersParamCount B :=
    fun A B => qcnnLayersParamCount_append A B
  have hdiff_append : ∀ (A B : List (QCNNSublayer (2 ^ d))) (off : ℕ) (w : (Fin (2 ^ d) → Fin 4) →
    ℝ),
      qcnnLayersParamCount A ≤ off →
      qcnnDiffSublayersOp (A ++ B) off w =
        qcnnSublayersOp A (qcnnDiffSublayersOp B (off - qcnnLayersParamCount A) w) := by
    intro A; induction A with
    | nil => intro B off w _; simp [qcnnSublayersOp]
    | cons L rest ih =>
      intro B off w hge
      have hpc := qcnnLayersParamCount_cons L rest
      rw [List.cons_append, qcnnDiffSublayersOp, qcnnSublayersOp]
      have hnot : ¬(off < L.length * 4) := by omega
      simp only [iff_false_intro hnot, ↓reduceIte]
      rw [ih B (off - L.length * 4) w (by omega)]
      have hsub : off - L.length * 4 - qcnnLayersParamCount rest =
          off - qcnnLayersParamCount (L :: rest) := by rw [hpc]; omega
      rw [hsub]
  have hdiff_prefix : ∀ (A B : List (QCNNSublayer (2 ^ d))) (off : ℕ) (w : (Fin (2 ^ d) → Fin 4) →
    ℝ),
      off < qcnnLayersParamCount A →
      qcnnDiffSublayersOp (A ++ B) off w = qcnnDiffSublayersOp A off (qcnnSublayersOp B w) := by
    intro A; induction A with
    | nil => intro B off w h; simp at h
    | cons L rest ih =>
      intro B off w hlt
      have hpc := qcnnLayersParamCount_cons L rest
      have hsub_app : ∀ (Ls₁ Ls₂ : List (QCNNSublayer (2 ^ d))) (u : (Fin (2 ^ d) → Fin 4) → ℝ),
          qcnnSublayersOp (Ls₁ ++ Ls₂) u = qcnnSublayersOp Ls₁ (qcnnSublayersOp Ls₂ u) := by
        intro Ls₁ Ls₂ u; induction Ls₁ with
        | nil => rfl
        | cons L₁ r₁ ih₁ => simp only [List.cons_append, qcnnSublayersOp, ih₁]
      rw [List.cons_append, qcnnDiffSublayersOp, qcnnDiffSublayersOp]
      by_cases hL : off < L.length * 4
      · simp only [iff_true_intro hL, ↓reduceIte, hsub_app]
      · simp only [iff_false_intro hL, ↓reduceIte, ih B (off - L.length * 4) w (by omega)]
  -- Split `qcnnAllSublayers d = pref_s ++ scale_s ++ tail_{s+1}`!
  have hsplit_s1 := hsplit_aux (s + 1) (by omega)
  have hsplit_all : qcnnAllSublayers d =
      qcnnAllSublayersAux d s (by omega) ++
        (qcnnScaleSublayers d s hs ++ tailSublayers (s + 1) (by omega)) := by
    rw [hsplit_s1, qcnnAllSublayersAux_succ, List.append_assoc]
  let pref := qcnnAllSublayersAux d s (by omega)
  let sc := qcnnScaleSublayers d s hs
  let tail := tailSublayers (s + 1) (by omega)
  let off_sc := offset - qcnnLayersParamCount pref
  have hoff_sc : off_sc < qcnnLayersParamCount sc := by
    have : qcnnLayersParamCount (qcnnAllSublayersAux d (s + 1) (by omega)) =
        qcnnLayersParamCount pref + qcnnLayersParamCount sc := by
      rw [qcnnAllSublayersAux_succ, hpc_append]
    dsimp only [off_sc, pref, sc] at this ⊢; omega
  -- Helper: every block in `qcnnEvenPairs d s hs` or `qcnnOddPairs d s _` has `blk.a` an active
  -- wire at scale `s`, hence reachable from a parent wire at scale `s + 1` via `pool`!
  have hblk_active : ∀ (L : QCNNSublayer (2 ^ d)),
      (L = qcnnEvenPairs d s hs ∨ ∃ h2 : s + 2 ≤ d, L = qcnnOddPairs d s h2) →
      ∀ blk ∈ L, ∃ k : ℕ, ∃ hk : k < 2 ^ (d - s), blk.a = qcnnActiveWire d s (by omega) k hk := by
    intro L hL blk hblk
    rcases hL with rfl | ⟨h2, rfl⟩
    · exact qcnnEvenPairs_mem_a d s hs blk hblk
    · exact qcnnOddPairs_mem_a d s h2 blk hblk
  -- Route from `root` through `tail`, then through `sc` (with `off_sc` differentiated!), giving
  -- some active wire `q_mid` with factor `(1/8)^(sc.length + tail.length)`!
  have hsc_diff : ∃ q_mid : Fin (2 ^ d), ∀ p,
      (1 / 8 : ℝ) ^ (sc.length + tail.length) * qcnnSingleWeight q_mid p ≤
        qcnnDiffSublayersOp sc off_sc
          (qcnnSublayersOp tail (qcnnSingleWeight ⟨2 ^ d - 1, by
            have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num); omega⟩)) p := by
    -- Helper: route from `tail` (`s + 1`) through `pool = qcnnEvenPairs` to ANY active wire `k`
    -- at scale `s`!
    have hreach_s_from_pool : ∀ (k : ℕ) (hk : k < 2 ^ (d - s)) (p : Fin (2 ^ d) → Fin 4),
        (1 / 8 : ℝ) ^ (1 + tail.length) * qcnnSingleWeight (qcnnActiveWire d s (by omega) k hk) p ≤
          qcnnSublayerOp (qcnnEvenPairs d s hs)
            (qcnnSublayersOp tail (qcnnSingleWeight ⟨2 ^ d - 1, by
              have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num); omega⟩)) p := by
      intro k hk p
      have h2p : 2 ^ (d - s) = 2 * 2 ^ (d - s - 1) := by
        have : d - s = (d - s - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      have hpar_k : k / 2 < 2 ^ (d - (s + 1)) := by
        have : d - (s + 1) = d - s - 1 := by omega
        rw [this]; omega
      have htail_bd := hreach_tail (s + 1) (by omega) (k / 2) hpar_k
      rcases qcnnScale_pool_reach d s hs (k / 2) (by omega) with ⟨hpar_eq, blk, hblk, hba, hbb⟩
      have hk_mem : qcnnActiveWire d s (by omega) k hk = blk.a ∨
          qcnnActiveWire d s (by omega) k hk = blk.b := by
        rw [hba, hbb]
        by_cases hev : k % 2 = 0
        · left; congr 1; omega
        · right; congr 1; omega
      have hpar_mem : qcnnActiveWire d (s + 1) (by omega) (k / 2) hpar_k = blk.a ∨
          qcnnActiveWire d (s + 1) (by omega) (k / 2) hpar_k = blk.b :=
        Or.inr (hpar_eq.trans hbb.symm)
      calc (1 / 8 : ℝ) ^ (1 + tail.length) * qcnnSingleWeight (qcnnActiveWire d s (by omega) k hk) p
          = (1 / 8 : ℝ) ^ tail.length *
              ((1 / 8 : ℝ) * qcnnSingleWeight (qcnnActiveWire d s (by omega) k hk) p) := by
              rw [pow_add, pow_one]; ring
        _ ≤ (1 / 8 : ℝ) ^ tail.length *
              qcnnSublayerOp (qcnnEvenPairs d s hs)
                (qcnnSingleWeight (qcnnActiveWire d (s + 1) (by omega) (k / 2) hpar_k)) p :=
              mul_le_mul_of_nonneg_left
                ((qcnnSublayerOp_route _ (qcnnEvenPairs_pairwiseDisjoint d s hs)).2
                  blk hblk _ _ hpar_mem hk_mem p) (by positivity)
        _ = qcnnSublayerOp (qcnnEvenPairs d s hs)
              (fun r => (1 / 8 : ℝ) ^ tail.length *
                qcnnSingleWeight (qcnnActiveWire d (s + 1) (by omega) (k / 2) hpar_k) r) p :=
              (qcnnSublayerOp_smul _ _ _ p).symm
        _ ≤ _ := qcnnSublayerOp_mono _ htail_bd p
    have hkeep_one : ∀ (L : QCNNSublayer (2 ^ d)), QCNNSublayer.PairwiseDisjoint L →
        ∀ (w₀ : Fin (2 ^ d)) (q : Fin (2 ^ d) → Fin 4),
          (1 / 8 : ℝ) * qcnnSingleWeight w₀ q ≤ qcnnSublayerOp L (qcnnSingleWeight w₀) q := by
      intro L hpd w₀ q
      by_cases hmL : ∃ b' ∈ L, w₀ = b'.a ∨ w₀ = b'.b
      · rcases hmL with ⟨b', hb', hwm⟩
        exact (qcnnSublayerOp_route L hpd).2 b' hb' w₀ w₀ hwm hwm q
      · push Not at hmL
        rw [(qcnnSublayerOp_route L hpd).1 w₀ hmL q]
        have hnn : 0 ≤ qcnnSingleWeight w₀ q := qcnnSingleWeight_nonneg w₀ q
        linarith
    have hpd_even := qcnnEvenPairs_pairwiseDisjoint d s hs
    -- Split by which sublayer of `sc` contains `off_sc`!
    dsimp only [sc] at hoff_sc ⊢
    by_cases hs2 : s + 2 ≤ d
    · rw [qcnnScaleSublayers_of_le d s hs hs2] at hoff_sc ⊢
      -- 3 sublayers: `L0 = even`, `L1 = odd`, `L2 = even (pool)`!
      let L0 := qcnnEvenPairs d s hs
      let L1 := qcnnOddPairs d s hs2
      have hpd_odd := qcnnOddPairs_pairwiseDisjoint d s hs2
      simp only [List.length_cons, List.length_nil]
      by_cases h0 : off_sc < L0.length * 4
      · -- Differentiated block is in `L0`!
        have hidx : off_sc / 4 < L0.length := by omega
        rcases hblk_active L0 (Or.inl rfl) (L0[off_sc / 4]'hidx) (List.getElem_mem hidx) with
          ⟨k, hk, hka⟩
        let w₀ := qcnnActiveWire d s (by omega) k hk
        rcases qcnnDiffSublayerOp_route L0 hpd_even (off_sc / 4) hidx
            ⟨off_sc % 4, Nat.mod_lt _ (by norm_num)⟩ w₀ (Or.inl hka.symm) with ⟨q', _, hq'⟩
        refine ⟨q', fun p => ?_⟩
        rw [qcnnDiffSublayersOp]
        dsimp only [L0] at h0
        simp only [iff_true_intro h0, ↓reduceIte]
        rw [qcnnSublayersOp, qcnnSublayersOp, qcnnSublayersOp]
        have hstep1 : ∀ r, (1 / 8 : ℝ) ^ (2 + tail.length) * qcnnSingleWeight w₀ r ≤
            qcnnSublayerOp L1 (qcnnSublayerOp L0 (qcnnSublayersOp tail
              (qcnnSingleWeight ⟨2 ^ d - 1, by
                have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num); omega⟩))) r := by
          intro r
          calc (1 / 8 : ℝ) ^ (2 + tail.length) * qcnnSingleWeight w₀ r
              = (1 / 8 : ℝ) ^ (1 + tail.length) * ((1 / 8 : ℝ) * qcnnSingleWeight w₀ r) := by
                  rw [show 2 + tail.length = 1 + (1 + tail.length) by omega, pow_add, pow_one]; ring
            _ ≤ (1 / 8 : ℝ) ^ (1 + tail.length) * qcnnSublayerOp L1 (qcnnSingleWeight w₀) r :=
                  mul_le_mul_of_nonneg_left (hkeep_one L1 hpd_odd w₀ r) (by positivity)
            _ = qcnnSublayerOp L1 (fun u => (1 / 8 : ℝ) ^ (1 + tail.length) *
                  qcnnSingleWeight w₀ u) r := (qcnnSublayerOp_smul L1 _ _ r).symm
            _ ≤ _ := qcnnSublayerOp_mono L1 (hreach_s_from_pool k hk) r
        calc (1 / 8 : ℝ) ^ (3 + tail.length) * qcnnSingleWeight q' p
            = (1 / 8 : ℝ) ^ (2 + tail.length) * ((1 / 8 : ℝ) * qcnnSingleWeight q' p) := by
                rw [show 3 + tail.length = 1 + (2 + tail.length) by omega, pow_add, pow_one]; ring
          _ ≤ (1 / 8 : ℝ) ^ (2 + tail.length) *
                qcnnDiffSublayerOp L0 (off_sc / 4) ⟨off_sc % 4, Nat.mod_lt _ (by norm_num)⟩
                  (qcnnSingleWeight w₀) p := mul_le_mul_of_nonneg_left (hq' p) (by positivity)
          _ = qcnnDiffSublayerOp L0 (off_sc / 4) ⟨off_sc % 4, Nat.mod_lt _ (by norm_num)⟩
                (fun u => (1 / 8 : ℝ) ^ (2 + tail.length) * qcnnSingleWeight w₀ u) p :=
                (qcnnDiffSublayerOp_smul L0 _ _ _ _ p).symm
          _ ≤ _ := qcnnDiffSublayerOp_mono L0 _ _ hstep1 p
      · by_cases h1 : off_sc - L0.length * 4 < L1.length * 4
        · -- Differentiated block is in `L1`!
          let o1 := off_sc - L0.length * 4
          have hidx : o1 / 4 < L1.length := by omega
          rcases hblk_active L1 (Or.inr ⟨hs2, rfl⟩) (L1[o1 / 4]'hidx) (List.getElem_mem hidx) with
            ⟨k, hk, hka⟩
          let w₀ := qcnnActiveWire d s (by omega) k hk
          rcases qcnnDiffSublayerOp_route L1 hpd_odd (o1 / 4) hidx
              ⟨o1 % 4, Nat.mod_lt _ (by norm_num)⟩ w₀ (Or.inl hka.symm) with ⟨q', _, hq'⟩
          refine ⟨q', fun p => ?_⟩
          rw [qcnnDiffSublayersOp]
          dsimp only [L0, L1] at h0 h1
          simp only [iff_false_intro h0, ↓reduceIte]
          rw [qcnnDiffSublayersOp]
          simp only [iff_true_intro h1, ↓reduceIte]
          rw [qcnnSublayersOp, qcnnSublayersOp]
          have hstep1 : ∀ r, (1 / 8 : ℝ) ^ (2 + tail.length) * qcnnSingleWeight q' r ≤
              qcnnDiffSublayerOp L1 (o1 / 4) ⟨o1 % 4, Nat.mod_lt _ (by norm_num)⟩
                (qcnnSublayerOp L0 (qcnnSublayersOp tail (qcnnSingleWeight ⟨2 ^ d - 1, by
                  have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num); omega⟩))) r := by
            intro r
            calc (1 / 8 : ℝ) ^ (2 + tail.length) * qcnnSingleWeight q' r
                = (1 / 8 : ℝ) ^ (1 + tail.length) * ((1 / 8 : ℝ) * qcnnSingleWeight q' r) := by
                    rw [show 2 + tail.length = 1 + (1 + tail.length) by omega, pow_add, pow_one]
                    ring
              _ ≤ (1 / 8 : ℝ) ^ (1 + tail.length) *
                    qcnnDiffSublayerOp L1 (o1 / 4) ⟨o1 % 4, Nat.mod_lt _ (by norm_num)⟩
                      (qcnnSingleWeight w₀) r := mul_le_mul_of_nonneg_left (hq' r) (by positivity)
              _ = qcnnDiffSublayerOp L1 (o1 / 4) ⟨o1 % 4, Nat.mod_lt _ (by norm_num)⟩
                    (fun u => (1 / 8 : ℝ) ^ (1 + tail.length) * qcnnSingleWeight w₀ u) r :=
                    (qcnnDiffSublayerOp_smul L1 _ _ _ _ r).symm
              _ ≤ _ := qcnnDiffSublayerOp_mono L1 _ _ (hreach_s_from_pool k hk) r
          calc (1 / 8 : ℝ) ^ (3 + tail.length) * qcnnSingleWeight q' p
              = (1 / 8 : ℝ) ^ (2 + tail.length) * ((1 / 8 : ℝ) * qcnnSingleWeight q' p) := by
                  rw [show 3 + tail.length = 1 + (2 + tail.length) by omega, pow_add, pow_one]; ring
            _ ≤ (1 / 8 : ℝ) ^ (2 + tail.length) * qcnnSublayerOp L0 (qcnnSingleWeight q') p :=
                  mul_le_mul_of_nonneg_left (hkeep_one L0 hpd_even q' p) (by positivity)
            _ = qcnnSublayerOp L0 (fun u => (1 / 8 : ℝ) ^ (2 + tail.length) *
                  qcnnSingleWeight q' u) p := (qcnnSublayerOp_smul L0 _ _ p).symm
            _ ≤ _ := qcnnSublayerOp_mono L0 hstep1 p
        · -- Differentiated block is in `L2 = pool`!
          let o2 := off_sc - L0.length * 4 - L1.length * 4
          have h2_lt : o2 < L0.length * 4 := by
            simp only [qcnnLayersParamCount_cons, qcnnLayersParamCount_nil, add_zero] at hoff_sc
            dsimp only [o2, L0, L1] at h0 h1 ⊢; omega
          have hidx : o2 / 4 < L0.length := by omega
          have hpar_k : o2 / 4 < 2 ^ (d - (s + 1)) := by
            have hlen0 : L0.length = 2 ^ (d - s - 1) := qcnnEvenPairs_length d s hs
            have : d - (s + 1) = d - s - 1 := by omega
            rw [this]; omega
          let w_par := qcnnActiveWire d (s + 1) (by omega) (o2 / 4) hpar_k
          have hpar_mem : w_par = (L0[o2 / 4]'hidx).a ∨ w_par = (L0[o2 / 4]'hidx).b := by
            right
            rw [qcnnEvenPairs_getElem_b d s hs (o2 / 4) hidx]
            apply Fin.ext; simp only [w_par, qcnnActiveWire_val]
            have : (o2 / 4 + 1) * 2 ^ (s + 1) = (2 * (o2 / 4) + 1 + 1) * 2 ^ s := by
              rw [pow_succ']; ring
            rw [this]
          rcases qcnnDiffSublayerOp_route L0 hpd_even (o2 / 4) hidx
              ⟨o2 % 4, Nat.mod_lt _ (by norm_num)⟩ w_par hpar_mem with ⟨q', _, hq'⟩
          refine ⟨q', fun p => ?_⟩
          rw [qcnnDiffSublayersOp]
          dsimp only [o2, L0, L1] at h0 h1 h2_lt
          simp only [iff_false_intro h0, ↓reduceIte]
          rw [qcnnDiffSublayersOp]
          simp only [iff_false_intro h1, ↓reduceIte]
          rw [qcnnDiffSublayersOp]
          simp only [iff_true_intro h2_lt, ↓reduceIte]
          rw [qcnnSublayersOp]
          have hstep1 : ∀ r, (1 / 8 : ℝ) ^ (1 + tail.length) * qcnnSingleWeight q' r ≤
              qcnnDiffSublayerOp L0 (o2 / 4) ⟨o2 % 4, Nat.mod_lt _ (by norm_num)⟩
                (qcnnSublayersOp tail (qcnnSingleWeight ⟨2 ^ d - 1, by
                  have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num); omega⟩)) r := by
            intro r
            calc (1 / 8 : ℝ) ^ (1 + tail.length) * qcnnSingleWeight q' r
                = (1 / 8 : ℝ) ^ tail.length * ((1 / 8 : ℝ) * qcnnSingleWeight q' r) := by
                    rw [pow_add, pow_one]; ring
              _ ≤ (1 / 8 : ℝ) ^ tail.length *
                    qcnnDiffSublayerOp L0 (o2 / 4) ⟨o2 % 4, Nat.mod_lt _ (by norm_num)⟩
                      (qcnnSingleWeight w_par) r :=
                        mul_le_mul_of_nonneg_left (hq' r) (by positivity)
              _ = qcnnDiffSublayerOp L0 (o2 / 4) ⟨o2 % 4, Nat.mod_lt _ (by norm_num)⟩
                    (fun u => (1 / 8 : ℝ) ^ tail.length * qcnnSingleWeight w_par u) r :=
                    (qcnnDiffSublayerOp_smul L0 _ _ _ _ r).symm
              _ ≤ _ := qcnnDiffSublayerOp_mono L0 _ _
                    (hreach_tail (s + 1) (by omega) (o2 / 4) hpar_k) r
          have hstep2 : ∀ r, (1 / 8 : ℝ) ^ (2 + tail.length) * qcnnSingleWeight q' r ≤
              qcnnSublayerOp L1 (qcnnDiffSublayerOp L0 (o2 / 4)
                ⟨o2 % 4, Nat.mod_lt _ (by norm_num)⟩
                (qcnnSublayersOp tail (qcnnSingleWeight ⟨2 ^ d - 1, by
                  have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num); omega⟩))) r := by
            intro r
            calc (1 / 8 : ℝ) ^ (2 + tail.length) * qcnnSingleWeight q' r
                = (1 / 8 : ℝ) ^ (1 + tail.length) * ((1 / 8 : ℝ) * qcnnSingleWeight q' r) := by
                    rw [show 2 + tail.length = 1 + (1 + tail.length) by omega, pow_add, pow_one]
                    ring
              _ ≤ (1 / 8 : ℝ) ^ (1 + tail.length) * qcnnSublayerOp L1 (qcnnSingleWeight q') r :=
                    mul_le_mul_of_nonneg_left (hkeep_one L1 hpd_odd q' r) (by positivity)
              _ = qcnnSublayerOp L1 (fun u => (1 / 8 : ℝ) ^ (1 + tail.length) *
                    qcnnSingleWeight q' u) r := (qcnnSublayerOp_smul L1 _ _ r).symm
              _ ≤ _ := qcnnSublayerOp_mono L1 hstep1 r
          calc (1 / 8 : ℝ) ^ (3 + tail.length) * qcnnSingleWeight q' p
              = (1 / 8 : ℝ) ^ (2 + tail.length) * ((1 / 8 : ℝ) * qcnnSingleWeight q' p) := by
                  rw [show 3 + tail.length = 1 + (2 + tail.length) by omega, pow_add, pow_one]; ring
            _ ≤ (1 / 8 : ℝ) ^ (2 + tail.length) * qcnnSublayerOp L0 (qcnnSingleWeight q') p :=
                  mul_le_mul_of_nonneg_left (hkeep_one L0 hpd_even q' p) (by positivity)
            _ = qcnnSublayerOp L0 (fun u => (1 / 8 : ℝ) ^ (2 + tail.length) *
                  qcnnSingleWeight q' u) p := (qcnnSublayerOp_smul L0 _ _ p).symm
            _ ≤ _ := qcnnSublayerOp_mono L0 hstep2 p
    · rw [qcnnScaleSublayers_of_not_le d s hs hs2] at hoff_sc ⊢
      -- Top scale `s + 1 = d` (`2` active wires, 2 sublayers: `L0 = conv`, `L1 = pool`)!
      let L0 := qcnnEvenPairs d s hs
      simp only [List.length_cons, List.length_nil]
      by_cases h0 : off_sc < L0.length * 4
      · have hidx : off_sc / 4 < L0.length := by omega
        rcases hblk_active L0 (Or.inl rfl) (L0[off_sc / 4]'hidx) (List.getElem_mem hidx) with
          ⟨k, hk, hka⟩
        let w₀ := qcnnActiveWire d s (by omega) k hk
        rcases qcnnDiffSublayerOp_route L0 hpd_even (off_sc / 4) hidx
            ⟨off_sc % 4, Nat.mod_lt _ (by norm_num)⟩ w₀ (Or.inl hka.symm) with ⟨q', _, hq'⟩
        refine ⟨q', fun p => ?_⟩
        rw [qcnnDiffSublayersOp]
        dsimp only [L0] at h0
        simp only [iff_true_intro h0, ↓reduceIte]
        rw [qcnnSublayersOp, qcnnSublayersOp]
        calc (1 / 8 : ℝ) ^ (2 + tail.length) * qcnnSingleWeight q' p
            = (1 / 8 : ℝ) ^ (1 + tail.length) * ((1 / 8 : ℝ) * qcnnSingleWeight q' p) := by
                rw [show 2 + tail.length = 1 + (1 + tail.length) by omega, pow_add, pow_one]; ring
          _ ≤ (1 / 8 : ℝ) ^ (1 + tail.length) *
                qcnnDiffSublayerOp L0 (off_sc / 4) ⟨off_sc % 4, Nat.mod_lt _ (by norm_num)⟩
                  (qcnnSingleWeight w₀) p := mul_le_mul_of_nonneg_left (hq' p) (by positivity)
          _ = qcnnDiffSublayerOp L0 (off_sc / 4) ⟨off_sc % 4, Nat.mod_lt _ (by norm_num)⟩
                (fun u => (1 / 8 : ℝ) ^ (1 + tail.length) * qcnnSingleWeight w₀ u) p :=
                (qcnnDiffSublayerOp_smul L0 _ _ _ _ p).symm
          _ ≤ _ := qcnnDiffSublayerOp_mono L0 _ _ (hreach_s_from_pool k hk) p
      · let o1 := off_sc - L0.length * 4
        have h1_lt : o1 < L0.length * 4 := by
          simp only [qcnnLayersParamCount_cons, qcnnLayersParamCount_nil, add_zero] at hoff_sc
          dsimp only [o1, L0] at h0 ⊢; omega
        have hidx : o1 / 4 < L0.length := by omega
        have hpar_k : o1 / 4 < 2 ^ (d - (s + 1)) := by
          have hlen0 : L0.length = 2 ^ (d - s - 1) := qcnnEvenPairs_length d s hs
          have : d - (s + 1) = d - s - 1 := by omega
          rw [this]; omega
        let w_par := qcnnActiveWire d (s + 1) (by omega) (o1 / 4) hpar_k
        have hpar_mem : w_par = (L0[o1 / 4]'hidx).a ∨ w_par = (L0[o1 / 4]'hidx).b := by
          right
          rw [qcnnEvenPairs_getElem_b d s hs (o1 / 4) hidx]
          apply Fin.ext; simp only [w_par, qcnnActiveWire_val]
          have : (o1 / 4 + 1) * 2 ^ (s + 1) = (2 * (o1 / 4) + 1 + 1) * 2 ^ s := by
            rw [pow_succ']; ring
          rw [this]
        rcases qcnnDiffSublayerOp_route L0 hpd_even (o1 / 4) hidx
            ⟨o1 % 4, Nat.mod_lt _ (by norm_num)⟩ w_par hpar_mem with ⟨q', _, hq'⟩
        refine ⟨q', fun p => ?_⟩
        rw [qcnnDiffSublayersOp]
        dsimp only [o1, L0] at h0 h1_lt
        simp only [iff_false_intro h0, ↓reduceIte]
        rw [qcnnDiffSublayersOp]
        simp only [iff_true_intro h1_lt, ↓reduceIte]
        rw [qcnnSublayersOp]
        have hstep1 : ∀ r, (1 / 8 : ℝ) ^ (1 + tail.length) * qcnnSingleWeight q' r ≤
            qcnnDiffSublayerOp L0 (o1 / 4) ⟨o1 % 4, Nat.mod_lt _ (by norm_num)⟩
              (qcnnSublayersOp tail (qcnnSingleWeight ⟨2 ^ d - 1, by
                have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num); omega⟩)) r := by
          intro r
          calc (1 / 8 : ℝ) ^ (1 + tail.length) * qcnnSingleWeight q' r
              = (1 / 8 : ℝ) ^ tail.length * ((1 / 8 : ℝ) * qcnnSingleWeight q' r) := by
                  rw [pow_add, pow_one]; ring
            _ ≤ (1 / 8 : ℝ) ^ tail.length *
                  qcnnDiffSublayerOp L0 (o1 / 4) ⟨o1 % 4, Nat.mod_lt _ (by norm_num)⟩
                    (qcnnSingleWeight w_par) r := mul_le_mul_of_nonneg_left (hq' r) (by positivity)
            _ = qcnnDiffSublayerOp L0 (o1 / 4) ⟨o1 % 4, Nat.mod_lt _ (by norm_num)⟩
                  (fun u => (1 / 8 : ℝ) ^ tail.length * qcnnSingleWeight w_par u) r :=
                  (qcnnDiffSublayerOp_smul L0 _ _ _ _ r).symm
            _ ≤ _ := qcnnDiffSublayerOp_mono L0 _ _
                  (hreach_tail (s + 1) (by omega) (o1 / 4) hpar_k) r
        calc (1 / 8 : ℝ) ^ (2 + tail.length) * qcnnSingleWeight q' p
            = (1 / 8 : ℝ) ^ (1 + tail.length) * ((1 / 8 : ℝ) * qcnnSingleWeight q' p) := by
                rw [show 2 + tail.length = 1 + (1 + tail.length) by omega, pow_add, pow_one]; ring
          _ ≤ (1 / 8 : ℝ) ^ (1 + tail.length) * qcnnSublayerOp L0 (qcnnSingleWeight q') p :=
                mul_le_mul_of_nonneg_left (hkeep_one L0 hpd_even q' p) (by positivity)
          _ = qcnnSublayerOp L0 (fun u => (1 / 8 : ℝ) ^ (1 + tail.length) *
                qcnnSingleWeight q' u) p := (qcnnSublayerOp_smul L0 _ _ p).symm
          _ ≤ _ := qcnnSublayerOp_mono L0 hstep1 p
  -- Finally, push `q_mid` down through `pref` via `qcnnSublayersOp_single_ge`!
  rcases hsc_diff with ⟨q_mid, hq_mid⟩
  have hpref_pd : ∀ L ∈ pref, QCNNSublayer.PairwiseDisjoint L := fun L hL =>
    qcnnAllSublayers_pairwiseDisjoint d L (by rw [hsplit_all]; simp [pref, hL])
  rcases qcnnSublayersOp_single_ge pref hpref_pd q_mid with ⟨q_final, hq_final⟩
  have hlen_tot : pref.length + (sc.length + tail.length) = 3 * d - 1 := by
    have h1 := congrArg List.length hsplit_all
    simp only [List.length_append] at h1
    rw [qcnnAllSublayers_length d hd] at h1
    dsimp only [pref, sc, tail]; omega
  refine ⟨q_final, fun p => ?_⟩
  rw [hsplit_all, hdiff_append pref _ offset _ hlo_s, hdiff_prefix sc tail off_sc _ hoff_sc,
    ← hlen_tot, pow_add]
  calc (1 / 8 : ℝ) ^ pref.length * (1 / 8 : ℝ) ^ (sc.length + tail.length) *
        qcnnSingleWeight q_final p
      = (1 / 8 : ℝ) ^ (sc.length + tail.length) *
          ((1 / 8 : ℝ) ^ pref.length * qcnnSingleWeight q_final p) := by ring
    _ ≤ (1 / 8 : ℝ) ^ (sc.length + tail.length) *
          qcnnSublayersOp pref (qcnnSingleWeight q_mid) p :=
          mul_le_mul_of_nonneg_left (hq_final p) (by positivity)
    _ = qcnnSublayersOp pref
          (fun u => (1 / 8 : ℝ) ^ (sc.length + tail.length) * qcnnSingleWeight q_mid u) p :=
          (qcnnSublayersOp_smul pref _ _ p).symm
    _ ≤ _ := qcnnSublayersOp_mono pref hq_mid p

/-- **Theorem 7 (QCNN Absence of Barren Plateaus, `main.tex:670-681, 1087-1111`)**:
For every depth `d ≥ 1` (`n = 2^d` qubits) and every parameter `j : Fin (qcnnParamCount d)`
strictly before the final root `R_X` gate (`j.1 < qcnnParamCount d - 1`), there exists an
explicit single-`v₂` basis tuple `u = Function.update 0 q 1`
(`tildeI_QCNN (pureStateZero n) u = 1/2`)
such that for EVERY state `ρ` and EVERY 1-qubit Hermitian observable
`H = k₀ I + k₁ X + k₂ Y + k₃ Z` on the root wire `2^d - 1`:
$$\mathrm{Var}\!\left(\frac{\partial\langle H\rangle}{\partial\theta_j}\right) \ge
  \frac{k_2^2 + k_3^2}{n^9}\,\tilde{I}_{\mathrm{QCNN}}(\rho, u) +
  \frac{k_1^2}{n^9}\,\tilde{I}_{\mathrm{QCNN}}(\rho, u).$$ -/
theorem qcnn_variance_lower_bound (d : ℕ) (hd : 1 ≤ d) (j : Fin (qcnnParamCount d))
    (hj : j.1 < qcnnParamCount d - 1) :
    ∃ u : Fin (2 ^ d) → Fin 3, tildeI_QCNN (pureStateZero (2 ^ d)) u = 1 / 2 ∧
      ∀ (ρ : Matrix (Fin (2 ^ d) → Bool) (Fin (2 ^ d) → Bool) ℂ) (k₀ k₁ k₂ k₃ : ℝ),
        uniformVariance (qcnnParamCount d)
          (fun θ => partialDeriv
            (fun φ => realCostExpectation ρ
              (singleQubitObs ⟨2 ^ d - 1, by
                have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num); omega⟩ k₀ k₁ k₂ k₃)
              ((qcnnPQC d).unitary φ : Matrix _ _ ℂ)) j θ) ≥
          ((k₂ ^ 2 + k₃ ^ 2) / ((2 ^ d : ℝ) ^ 9)) * tildeI_QCNN ρ u +
          (k₁ ^ 2 / ((2 ^ d : ℝ) ^ 9)) * tildeI_QCNN ρ u := by
  let n := 2 ^ d
  let m := qcnnParamCount d
  let base := qcnnLayersParamCount (qcnnAllSublayers d)
  have hm_eq : m = base + 3 := qcnnParamCount_eq d
  let r : Fin n := ⟨n - 1, by have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num); omega⟩
  let pX1 : Fin m := ⟨base, by omega⟩
  let pZ : Fin m := ⟨base + 1, by omega⟩
  let pX2 : Fin m := ⟨base + 2, by omega⟩
  have hpow9 : (1 / 4 : ℝ) * (1 / 8 : ℝ) ^ (3 * d - 1) = 2 / ((2 ^ d : ℝ) ^ 9) := by
    have h8 : (8 : ℝ) ^ (3 * d - 1) * 8 = (2 ^ d : ℝ) ^ 9 := by
      have h3d : 1 ≤ 3 * d := by omega
      rw [← pow_succ, Nat.sub_add_cancel h3d]
      have : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      rw [this, ← pow_mul, ← pow_mul, show 3 * (3 * d) = d * 9 by ring]
    rw [one_div (8 : ℝ), inv_pow]
    have h8ne : (8 : ℝ) ^ (3 * d - 1) ≠ 0 := by positivity
    have h2ne : ((2 ^ d : ℝ) ^ 9) ≠ 0 := by positivity
    field_simp [h8ne, h2ne]; linarith
  have hdl : ∀ {A B : PQC n m}, (A ++ B).DistinctParams → A.DistinctParams := by
    intro A B hAB; rw [PQC.distinctParams_iff]; intro t
    have := PQC.distinctParams_apply hAB t; rw [PQC.paramCount_append] at this; omega
  let C0 : PQC n m := qcnnSublayersPQC (qcnnAllSublayers d) 0 (by omega)
  let C1 := C0 ++ RotAxis.X.gadget r pX1
  let C2 := C1 ++ RotAxis.Z.gadget r pZ
  have hd_all : (C2 ++ RotAxis.X.gadget r pX2).DistinctParams := qcnnPQC_distinctParams d
  have hd_2 : C2.DistinctParams := hdl hd_all
  have hd_1 : C1.DistinctParams := hdl hd_2
  have hC0_ge : ∀ c : Fin m, base ≤ c.1 → C0.paramCount c = 0 := by
    intro c hc; simp only [C0, qcnnSublayersPQC_paramCount, zero_add]
    have hnot : ¬(0 ≤ c.1 ∧ c.1 < qcnnLayersParamCount (qcnnAllSublayers d)) := by
      dsimp only [base] at hc; omega
    simp only [iff_false_intro hnot, ↓reduceIte]
  have hpX1_ne_X2 : pX1 ≠ pX2 := fun h => by
    have := congrArg Fin.val h; dsimp [pX1, pX2] at this; omega
  have hpZ_ne_X2 : pZ ≠ pX2 := fun h => by
    have := congrArg Fin.val h; dsimp [pZ, pX2] at this; omega
  have hpX1_ne_Z : pX1 ≠ pZ := fun h => by
    have := congrArg Fin.val h; dsimp [pX1, pZ] at this; omega
  have hc2_X2 : C2.paramCount pX2 = 0 := by
    simp only [C2, C1, PQC.paramCount_append, hC0_ge pX2 (by dsimp [pX2]; omega),
      RotAxis.gadget_paramCount_ne .X r hpX1_ne_X2.symm,
      RotAxis.gadget_paramCount_ne .Z r hpZ_ne_X2.symm, add_zero]
  have hc1_Z : C1.paramCount pZ = 0 := by
    simp only [C1, PQC.paramCount_append, hC0_ge pZ (by dsimp [pZ]; omega),
      RotAxis.gadget_paramCount_ne .X r hpX1_ne_Z.symm, add_zero]
  have hj_ne_X2 : pX2 ≠ j := fun h => by
    have := congrArg Fin.val h; dsimp only [pX2] at this; omega
  -- Helper: evaluate `avgRotPullback .Z r` and `derivRotPullback .Z r` on `avgRotPullback .X r
  -- (pauliOuter H)`!
  -- BOTH are 100% PURELY DIAGONAL (killing all off-diagonal pairs `(I, X)` and `(X, I)`
  -- immediately)!
  have hroot_diag : ∀ (k₀ k₁ k₂ k₃ : ℝ),
      let H := singleQubitObs r k₀ k₁ k₂ k₃
      let T0 := avgRotPullback .X r (pauliOuter fun p => (pauliCoord H p).re)
      (avgRotPullback .Z r T0 = pauliDiag (fun p =>
        if ∀ i : Fin n, i ≠ r → p i = 0 then
          match p r with
          | 0 => k₀ ^ 2
          | 1 => k₁ ^ 2 / 2 + (k₂ ^ 2 + k₃ ^ 2) / 4
          | 2 => k₁ ^ 2 / 2 + (k₂ ^ 2 + k₃ ^ 2) / 4
          | 3 => (k₂ ^ 2 + k₃ ^ 2) / 2
        else 0)) ∧
      (derivRotPullback .Z r T0 = pauliDiag (fun p =>
        if ∀ i : Fin n, i ≠ r → p i = 0 then
          match p r with
          | 0 => 0
          | 1 => k₁ ^ 2 / 2 + (k₂ ^ 2 + k₃ ^ 2) / 4
          | 2 => k₁ ^ 2 / 2 + (k₂ ^ 2 + k₃ ^ 2) / 4
          | 3 => 0
        else 0)) := by
    intro k₀ k₁ k₂ k₃
    have hcoord := fun p => pauliCoord_singleQubitObs r k₀ k₁ k₂ k₃ p
    constructor
    · funext p q
      rw [pauliDiag_apply]
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte, avgRotPullback_apply, pauliOuter_apply, hcoord]
        by_cases hall : ∀ i : Fin n, i ≠ r → p i = 0
        · have hall' : ∀ c : Fin 4, ∀ i : Fin n, i ≠ r → Function.update p r c i = 0 :=
            fun c i hi => by rw [Function.update_of_ne hi]; exact hall i hi
          simp only [iff_true_intro hall, iff_true_intro (hall' _), ↓reduceIte,
            Function.update_self, Function.update_idem]
          generalize p r = c
          fin_cases c <;>
            (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, RotAxis.idx_X, RotAxis.idx_Z,
              RotAxis.partner_X_two, RotAxis.partner_X_three, RotAxis.partner_Z_one,
              RotAxis.partner_Z_two, RotAxis.sinSign_X_two, RotAxis.sinSign_X_three,
              RotAxis.sinSign_Z_one, RotAxis.sinSign_Z_two, Fin.reduceEq, or_self, or_true,
              or_false, and_self, not_false_eq_true, ↓reduceIte]; ring)
        · have hall' : ∀ c : Fin 4, ¬∀ i : Fin n, i ≠ r → Function.update p r c i = 0 :=
            fun c h' => hall fun i hi => by have := h' i hi; rwa [Function.update_of_ne hi] at this
          simp only [iff_false_intro hall, iff_false_intro (hall' _), ↓reduceIte,
            Function.update_self, Function.update_idem]
          split_ifs <;> ring
      · simp only [iff_false_intro hpq, ↓reduceIte]
        by_cases hpr : p r ≠ q r
        · exact avgRotPullback_two_axes_eq_zero_of_ne (by decide) r _ hpr
        · push Not at hpr
          have hne_other : ∃ i : Fin n, i ≠ r ∧ p i ≠ q i := by
            rcases Function.ne_iff.mp hpq with ⟨i, hi⟩
            exact ⟨i, fun hir => by subst hir; exact hi hpr, hi⟩
          rcases hne_other with ⟨i, hir, hipq⟩
          have hT0_zero : ∀ a b : Fin n → Fin 4, a i ≠ b i →
              avgRotPullback .X r (pauliOuter fun t =>
                (pauliCoord (singleQubitObs r k₀ k₁ k₂ k₃) t).re) a b = 0 := by
            intro a b hab
            rw [avgRotPullback_apply]
            have hupd_ne : Function.update a r (RotAxis.X.partner (a r)) i ≠
                Function.update b r (RotAxis.X.partner (b r)) i := by
              rw [Function.update_of_ne hir, Function.update_of_ne hir]; exact hab
            have hout0 : ∀ u v : Fin n → Fin 4, u i ≠ v i →
                pauliOuter (fun t => (pauliCoord (singleQubitObs r k₀ k₁ k₂ k₃) t).re) u v = 0 := by
              intro u v huv
              rw [pauliOuter_apply, hcoord, hcoord]
              by_cases hu : ∀ t, t ≠ r → u t = 0
              · have hv : ¬∀ t, t ≠ r → v t = 0 := fun hv => huv ((hu i hir).trans (hv i hir).symm)
                simp [hv]
              · simp [hu]
            split_ifs
            · exact hout0 a b hab
            · rw [hout0 a b hab, hout0 _ _ hupd_ne]; ring
            · rfl
          rw [avgRotPullback_apply]
          have hupd_ne : Function.update p r (RotAxis.Z.partner (p r)) i ≠
              Function.update q r (RotAxis.Z.partner (q r)) i := by
            rw [Function.update_of_ne hir, Function.update_of_ne hir]; exact hipq
          split_ifs
          · exact hT0_zero p q hipq
          · rw [hT0_zero p q hipq, hT0_zero _ _ hupd_ne]; ring
          · rfl
    · funext p q
      rw [pauliDiag_apply]
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte, derivRotPullback_apply, avgRotPullback_apply, pauliOuter_apply,
          hcoord]
        by_cases hall : ∀ i : Fin n, i ≠ r → p i = 0
        · have hall' : ∀ c : Fin 4, ∀ i : Fin n, i ≠ r → Function.update p r c i = 0 :=
            fun c i hi => by rw [Function.update_of_ne hi]; exact hall i hi
          simp only [iff_true_intro hall, iff_true_intro (hall' _), ↓reduceIte,
            Function.update_self, Function.update_idem]
          generalize p r = c
          fin_cases c <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, RotAxis.idx_X, RotAxis.idx_Z,
              RotAxis.partner_X_two, RotAxis.partner_Z_one, RotAxis.partner_Z_two,
              RotAxis.sinSign_X_two, RotAxis.sinSign_Z_one, RotAxis.sinSign_Z_two,
              Fin.reduceEq, or_self, or_true, or_false, and_self,
              not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
            ring
        · have hall' : ∀ c : Fin 4, ¬∀ i : Fin n, i ≠ r → Function.update p r c i = 0 :=
            fun c h' => hall fun i hi => by have := h' i hi; rwa [Function.update_of_ne hi] at this
          simp only [iff_false_intro hall, iff_false_intro (hall' _), ↓reduceIte,
            Function.update_self, Function.update_idem]
          split_ifs <;> ring
      · simp only [iff_false_intro hpq, ↓reduceIte, derivRotPullback_apply]
        by_cases hpr : p r = q r
        · have hne_other : ∃ i : Fin n, i ≠ r ∧ p i ≠ q i := by
            rcases Function.ne_iff.mp hpq with ⟨i, hi⟩
            exact ⟨i, fun hir => by subst hir; exact hi hpr, hi⟩
          rcases hne_other with ⟨i, hir, hipq⟩
          have hT0_zero : ∀ a b : Fin n → Fin 4, a i ≠ b i →
              avgRotPullback .X r (pauliOuter fun t =>
                (pauliCoord (singleQubitObs r k₀ k₁ k₂ k₃) t).re) a b = 0 := by
            intro a b hab
            rw [avgRotPullback_apply]
            have hupd_ne : Function.update a r (RotAxis.X.partner (a r)) i ≠
                Function.update b r (RotAxis.X.partner (b r)) i := by
              rw [Function.update_of_ne hir, Function.update_of_ne hir]; exact hab
            have hout0 : ∀ u v : Fin n → Fin 4, u i ≠ v i →
                pauliOuter (fun t => (pauliCoord (singleQubitObs r k₀ k₁ k₂ k₃) t).re) u v = 0 := by
              intro u v huv; rw [pauliOuter_apply, hcoord, hcoord]
              by_cases hu : ∀ t, t ≠ r → u t = 0
              · have hv : ¬∀ t, t ≠ r → v t = 0 := fun hv => huv ((hu i hir).trans (hv i hir).symm)
                simp [hv]
              · simp [hu]
            split_ifs
            · exact hout0 a b hab
            · rw [hout0 a b hab, hout0 _ _ hupd_ne]; ring
            · rfl
          have hupd_ne : Function.update p r (RotAxis.Z.partner (p r)) i ≠
              Function.update q r (RotAxis.Z.partner (q r)) i := by
            rw [Function.update_of_ne hir, Function.update_of_ne hir]; exact hipq
          split_ifs
          · rw [hT0_zero p q hipq, hT0_zero _ _ hupd_ne]; ring
          · rfl
        · split_ifs with hact
          · have hT0_12 : ∀ a b : Fin n → Fin 4, a r ≠ b r →
                (a r = 1 ∨ a r = 2) → (b r = 1 ∨ b r = 2) →
                avgRotPullback .X r (pauliOuter fun t =>
                  (pauliCoord (singleQubitObs r k₀ k₁ k₂ k₃) t).re) a b = 0 := by
              intro a b hab ha hb; rw [avgRotPullback_apply]
              rcases ha with ha | ha <;> rcases hb with hb | hb
              · exact absurd (ha.trans hb.symm) hab
              · simp [ha, hb]
              · simp [ha, hb]
              · exact absurd (ha.trans hb.symm) hab
            have hpr12 : p r = 1 ∨ p r = 2 := by
              have := hact.1; generalize p r = c at this
              fin_cases c <;> simp at this ⊢
            have hqr12 : q r = 1 ∨ q r = 2 := by
              have := hact.2; generalize q r = c at this
              fin_cases c <;> simp at this ⊢
            have hupd_pr : Function.update p r (RotAxis.Z.partner (p r)) r = 1 ∨
                Function.update p r (RotAxis.Z.partner (p r)) r = 2 := by
              rw [Function.update_self]; rcases hpr12 with h | h <;> simp [h]
            have hupd_qr : Function.update q r (RotAxis.Z.partner (q r)) r = 1 ∨
                Function.update q r (RotAxis.Z.partner (q r)) r = 2 := by
              rw [Function.update_self]; rcases hqr12 with h | h <;> simp [h]
            have hupd_ne : Function.update p r (RotAxis.Z.partner (p r)) r ≠
                Function.update q r (RotAxis.Z.partner (q r)) r := by
              rw [Function.update_self, Function.update_self]
              rcases hpr12 with h1 | h1 <;> rcases hqr12 with h2 | h2 <;>
                simp [h1, h2] at hpr ⊢
            rw [hT0_12 p q hpr hpr12 hqr12, hT0_12 _ _ hupd_ne hupd_pr hupd_qr]; ring
          · rfl
  -- Now consider the 3 parameter regimes (`j < base`, `j = pX1`, `j = pZ`)!
  have hsingle_eval : ∀ (p : Fin n → Fin 4),
      qcnnSingleWeight r p =
        if ∀ i : Fin n, i ≠ r → p i = 0 then qcnnVecWeight 1 (p r) else 0 :=
    fun p => qcnnSingleWeight_eq_ite r p
  have hge_finish : ∀ (q : Fin n) (W : (Fin n → Fin 4) → ℝ) (k₁ k₂ k₃ : ℝ)
      (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      (∀ p, ((k₂ ^ 2 + k₃ ^ 2) / 4 + k₁ ^ 2 / 2) * (1 / 8 : ℝ) ^ (3 * d - 1) *
          qcnnSingleWeight q p ≤ W p) →
      ((k₂ ^ 2 + k₃ ^ 2) / ((2 ^ d : ℝ) ^ 9)) * tildeI_QCNN ρ (Function.update 0 q 1) +
        (k₁ ^ 2 / ((2 ^ d : ℝ) ^ 9)) * tildeI_QCNN ρ (Function.update 0 q 1) ≤
      ∑ p : Fin n → Fin 4, W p * (pauliExpect ρ p) ^ 2 := by
    intro q W k₁ k₂ k₃ ρ hW
    have hcoeff : ((k₂ ^ 2 + k₃ ^ 2) / ((2 ^ d : ℝ) ^ 9)) + (k₁ ^ 2 / ((2 ^ d : ℝ) ^ 9)) ≤
        ((k₂ ^ 2 + k₃ ^ 2) / 4 + k₁ ^ 2 / 2) * (1 / 8 : ℝ) ^ (3 * d - 1) := by
      have h1 : ((k₂ ^ 2 + k₃ ^ 2) / 4 + k₁ ^ 2 / 2) * (1 / 8 : ℝ) ^ (3 * d - 1) =
          (k₂ ^ 2 + k₃ ^ 2) * ((1 / 4 : ℝ) * (1 / 8 : ℝ) ^ (3 * d - 1)) +
          k₁ ^ 2 * (2 * ((1 / 4 : ℝ) * (1 / 8 : ℝ) ^ (3 * d - 1))) := by ring
      rw [h1, hpow9]
      have h2pos : (0 : ℝ) < (2 ^ d : ℝ) ^ 9 := by positivity
      have hk23 : 0 ≤ k₂ ^ 2 + k₃ ^ 2 := by positivity
      have hk1 : 0 ≤ k₁ ^ 2 := sq_nonneg k₁
      have ha : (k₂ ^ 2 + k₃ ^ 2) / (2 ^ d : ℝ) ^ 9 ≤
          (k₂ ^ 2 + k₃ ^ 2) * (2 / (2 ^ d : ℝ) ^ 9) := by
        have : (k₂ ^ 2 + k₃ ^ 2) * (2 / (2 ^ d : ℝ) ^ 9) =
            2 * ((k₂ ^ 2 + k₃ ^ 2) / (2 ^ d : ℝ) ^ 9) := by ring
        rw [this]; linarith [div_nonneg hk23 h2pos.le]
      have hb : k₁ ^ 2 / (2 ^ d : ℝ) ^ 9 ≤ k₁ ^ 2 * (2 * (2 / (2 ^ d : ℝ) ^ 9)) := by
        have : k₁ ^ 2 * (2 * (2 / (2 ^ d : ℝ) ^ 9)) = 4 * (k₁ ^ 2 / (2 ^ d : ℝ) ^ 9) := by ring
        rw [this]; linarith [div_nonneg hk1 h2pos.le]
      linarith
    calc ((k₂ ^ 2 + k₃ ^ 2) / ((2 ^ d : ℝ) ^ 9)) * tildeI_QCNN ρ (Function.update 0 q 1) +
          (k₁ ^ 2 / ((2 ^ d : ℝ) ^ 9)) * tildeI_QCNN ρ (Function.update 0 q 1)
        = (((k₂ ^ 2 + k₃ ^ 2) / ((2 ^ d : ℝ) ^ 9)) + (k₁ ^ 2 / ((2 ^ d : ℝ) ^ 9))) *
            tildeI_QCNN ρ (Function.update 0 q 1) := by ring
      _ ≤ (((k₂ ^ 2 + k₃ ^ 2) / 4 + k₁ ^ 2 / 2) * (1 / 8 : ℝ) ^ (3 * d - 1)) *
            tildeI_QCNN ρ (Function.update 0 q 1) :=
            mul_le_mul_of_nonneg_right hcoeff (tildeI_QCNN_nonneg ρ _)
      _ = ∑ p : Fin n → Fin 4,
            (((k₂ ^ 2 + k₃ ^ 2) / 4 + k₁ ^ 2 / 2) * (1 / 8 : ℝ) ^ (3 * d - 1) *
              qcnnSingleWeight q p) * (pauliExpect ρ p) ^ 2 := by
            rw [tildeI_QCNN_single, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ ∑ p : Fin n → Fin 4, W p * (pauliExpect ρ p) ^ 2 :=
            Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hW p) (sq_nonneg _)
  by_cases hj_in : j.1 < base
  · rcases qcnnAllSublayers_diff_route d hd j.1 hj_in with ⟨q, hq_bd⟩
    refine ⟨Function.update 0 q 1, tildeI_QCNN_pureStateZero_single q, fun ρ k₀ k₁ k₂ k₃ => ?_⟩
    rw [uniformVariance_pqc_eq_circuit2CopyDerivSq (qcnnPQC d) (qcnnPQC_distinctParams d) ρ
      (singleQubitObs_isHermitian r k₀ k₁ k₂ k₃)]
    have hj_ne_Z : pZ ≠ j := fun h => by have := congrArg Fin.val h; dsimp [pZ] at this; omega
    have hj_ne_X1 : pX1 ≠ j := fun h => by have := congrArg Fin.val h; dsimp [pX1] at this; omega
    change uniformExpect m (circuit2CopyDerivSq (C2 ++ RotAxis.X.gadget r pX2) j _ ρ) ≥ _
    rw [uniformExpect_circuit2CopyDerivSq_append_rot_ne C2 .X r hj_ne_X2 hc2_X2 hd_all,
      uniformExpect_circuit2CopyDerivSq_append_rot_ne C1 .Z r hj_ne_Z hc1_Z hd_2,
      (hroot_diag k₀ k₁ k₂ k₃).1,
      uniformExpect_circuit2CopyDerivSq_append_rot_ne C0 .X r hj_ne_X1 (hC0_ge pX1 le_rfl) hd_1,
      avgRotPullback_pauliDiag]
    let wIn : (Fin n → Fin 4) → ℝ := diagAvgRot .X r (fun p =>
      if ∀ i : Fin n, i ≠ r → p i = 0 then
        match p r with
        | 0 => k₀ ^ 2
        | 1 => k₁ ^ 2 / 2 + (k₂ ^ 2 + k₃ ^ 2) / 4
        | 2 => k₁ ^ 2 / 2 + (k₂ ^ 2 + k₃ ^ 2) / 4
        | 3 => (k₂ ^ 2 + k₃ ^ 2) / 2
      else 0)
    have hpeel := peel_qcnnSublayers_derivSq (qcnnAllSublayers d) 0
      (by omega) ([] : PQC n m) j
      ⟨Nat.zero_le _, by dsimp only [base] at hj_in; omega⟩ (fun _ _ _ => by simp)
      (by simpa [C0] using hdl hd_1) wIn ρ
    simp only [List.nil_append, Nat.sub_zero] at hpeel
    rw [hpeel, uniformExpect_congr fun θ => circuit2CopyExpect_nil_diag _ ρ θ, uniformExpect_const]
    refine hge_finish q _ k₁ k₂ k₃ ρ fun p => ?_
    have hdom_in : ∀ t : Fin n → Fin 4,
        ((k₂ ^ 2 + k₃ ^ 2) / 4 + k₁ ^ 2 / 2) * qcnnSingleWeight r t ≤ wIn t := by
      intro t; rw [hsingle_eval]; dsimp only [wIn]; rw [diagAvgRot_apply]
      by_cases hall : ∀ i : Fin n, i ≠ r → t i = 0
      · have hall' : ∀ i : Fin n, i ≠ r → Function.update t r (RotAxis.X.partner (t r)) i = 0 :=
          fun i hi => by rw [Function.update_of_ne hi]; exact hall i hi
        simp only [iff_true_intro hall, iff_true_intro hall', ↓reduceIte, Function.update_self]
        generalize t r = c; fin_cases c <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, RotAxis.idx_X,
            RotAxis.partner_X_two, RotAxis.partner_X_three, qcnnVecWeight_one, Fin.reduceEq,
            or_self, or_true, or_false, ↓reduceIte] <;>
          nlinarith [sq_nonneg k₀, sq_nonneg k₁, sq_nonneg k₂, sq_nonneg k₃]
      · have hall' : ¬∀ i : Fin n, i ≠ r → Function.update t r (RotAxis.X.partner (t r)) i = 0 :=
          fun h' => hall fun i hi => by have := h' i hi; rwa [Function.update_of_ne hi] at this
        simp only [iff_false_intro hall, iff_false_intro hall', ↓reduceIte]
        split_ifs <;> linarith
    have hdiff_mono_all : ∀ (Ls : List (QCNNSublayer n)) (off : ℕ) {u v : (Fin n → Fin 4) → ℝ},
        (∀ t, u t ≤ v t) →
          ∀ t, qcnnDiffSublayersOp Ls off u t ≤ qcnnDiffSublayersOp Ls off v t := by
      intro Ls; induction Ls with
      | nil => intro _ _ _ h t; exact h t
      | cons L rest ih =>
        intro off u v h t; simp only [qcnnDiffSublayersOp]; split_ifs
        · exact qcnnDiffSublayerOp_mono L _ _ (qcnnSublayersOp_mono rest h) t
        · exact qcnnSublayerOp_mono L (ih _ h) t
    have hdiff_smul_all : ∀ (Ls : List (QCNNSublayer n)) (off : ℕ) (c : ℝ)
        (u : (Fin n → Fin 4) → ℝ) (t : Fin n → Fin 4),
        qcnnDiffSublayersOp Ls off (fun x => c * u x) t = c * qcnnDiffSublayersOp Ls off u t := by
      intro Ls; induction Ls with
      | nil => intro _ _ _ _; rfl
      | cons L rest ih =>
        intro off c u t; simp only [qcnnDiffSublayersOp]; split_ifs
        · have hr : qcnnSublayersOp rest (fun x => c * u x) =
          fun x => c * qcnnSublayersOp rest u x :=
            funext fun x => qcnnSublayersOp_smul rest c u x
          rw [hr, qcnnDiffSublayerOp_smul]
        · have hr : qcnnDiffSublayersOp rest (off - L.length * 4) (fun x => c * u x) =
              fun x => c * qcnnDiffSublayersOp rest (off - L.length * 4) u x :=
            funext fun x => ih _ c u x
          rw [hr, qcnnSublayerOp_smul]
    calc ((k₂ ^ 2 + k₃ ^ 2) / 4 + k₁ ^ 2 / 2) * (1 / 8 : ℝ) ^ (3 * d - 1) * qcnnSingleWeight q p
        = ((k₂ ^ 2 + k₃ ^ 2) / 4 + k₁ ^ 2 / 2) *
            ((1 / 8 : ℝ) ^ (3 * d - 1) * qcnnSingleWeight q p) := by ring
      _ ≤ ((k₂ ^ 2 + k₃ ^ 2) / 4 + k₁ ^ 2 / 2) *
            qcnnDiffSublayersOp (qcnnAllSublayers d) j.1 (qcnnSingleWeight r) p :=
            mul_le_mul_of_nonneg_left (hq_bd p) (by positivity)
      _ = qcnnDiffSublayersOp (qcnnAllSublayers d) j.1
            (fun t => ((k₂ ^ 2 + k₃ ^ 2) / 4 + k₁ ^ 2 / 2) * qcnnSingleWeight r t) p :=
            (hdiff_smul_all _ _ _ _ p).symm
      _ ≤ _ := hdiff_mono_all _ _ hdom_in p
  · -- `j = pX1` or `j = pZ`: both peel cleanly to `qcnnSublayersOp (qcnnAllSublayers d)`!
    rcases qcnnSublayersOp_single_ge (qcnnAllSublayers d) (qcnnAllSublayers_pairwiseDisjoint d) r
      with ⟨q, hq_bd⟩
    rw [qcnnAllSublayers_length d hd] at hq_bd
    refine ⟨Function.update 0 q 1, tildeI_QCNN_pureStateZero_single q, fun ρ k₀ k₁ k₂ k₃ => ?_⟩
    rw [uniformVariance_pqc_eq_circuit2CopyDerivSq (qcnnPQC d) (qcnnPQC_distinctParams d) ρ
      (singleQubitObs_isHermitian r k₀ k₁ k₂ k₃)]
    change uniformExpect m (circuit2CopyDerivSq (C2 ++ RotAxis.X.gadget r pX2) j _ ρ) ≥ _
    rw [uniformExpect_circuit2CopyDerivSq_append_rot_ne C2 .X r hj_ne_X2 hc2_X2 hd_all]
    by_cases hjZ : pZ = j
    · rw [← hjZ,
        uniformExpect_circuit2CopyDerivSq_append_rot_eq C1 .Z r pZ hc1_Z hd_2,
        (hroot_diag k₀ k₁ k₂ k₃).2,
        uniformExpect_circuit2CopyExpect_append_rot C0 .X r pX1 (hC0_ge pX1 le_rfl),
        avgRotPullback_pauliDiag]
      let wZ : (Fin n → Fin 4) → ℝ := diagAvgRot .X r (fun p =>
        if ∀ i : Fin n, i ≠ r → p i = 0 then
          match p r with
          | 0 => 0
          | 1 => k₁ ^ 2 / 2 + (k₂ ^ 2 + k₃ ^ 2) / 4
          | 2 => k₁ ^ 2 / 2 + (k₂ ^ 2 + k₃ ^ 2) / 4
          | 3 => 0
        else 0)
      have hpeel := peel_qcnnSublayers_expect (qcnnAllSublayers d) 0
        (by omega) ([] : PQC n m) (fun _ _ _ => by simp) wZ ρ
      simp only [List.nil_append] at hpeel
      rw [hpeel, uniformExpect_congr fun θ => circuit2CopyExpect_nil_diag _ ρ θ,
        uniformExpect_const]
      refine hge_finish q _ k₁ k₂ k₃ ρ fun p => ?_
      have hdom_in : ∀ t : Fin n → Fin 4,
          ((k₂ ^ 2 + k₃ ^ 2) / 4 + k₁ ^ 2 / 2) * qcnnSingleWeight r t ≤ wZ t := by
        intro t; rw [hsingle_eval]; dsimp only [wZ]; rw [diagAvgRot_apply]
        by_cases hall : ∀ i : Fin n, i ≠ r → t i = 0
        · have hall' : ∀ i : Fin n, i ≠ r → Function.update t r (RotAxis.X.partner (t r)) i = 0 :=
            fun i hi => by rw [Function.update_of_ne hi]; exact hall i hi
          simp only [iff_true_intro hall, iff_true_intro hall', ↓reduceIte, Function.update_self]
          generalize t r = c; fin_cases c <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, RotAxis.idx_X,
              RotAxis.partner_X_two, RotAxis.partner_X_three, qcnnVecWeight_one, Fin.reduceEq,
              or_self, or_true, or_false, ↓reduceIte] <;>
            nlinarith [sq_nonneg k₁, sq_nonneg k₂, sq_nonneg k₃]
        · have hall' : ¬∀ i : Fin n, i ≠ r → Function.update t r (RotAxis.X.partner (t r)) i = 0 :=
            fun h' => hall fun i hi => by have := h' i hi; rwa [Function.update_of_ne hi] at this
          simp only [iff_false_intro hall, iff_false_intro hall', ↓reduceIte]
          split_ifs <;> linarith
      calc ((k₂ ^ 2 + k₃ ^ 2) / 4 + k₁ ^ 2 / 2) * (1 / 8 : ℝ) ^ (3 * d - 1) * qcnnSingleWeight q p
          = ((k₂ ^ 2 + k₃ ^ 2) / 4 + k₁ ^ 2 / 2) *
              ((1 / 8 : ℝ) ^ (3 * d - 1) * qcnnSingleWeight q p) := by ring
        _ ≤ ((k₂ ^ 2 + k₃ ^ 2) / 4 + k₁ ^ 2 / 2) *
              qcnnSublayersOp (qcnnAllSublayers d) (qcnnSingleWeight r) p :=
              mul_le_mul_of_nonneg_left (hq_bd p) (by positivity)
        _ = qcnnSublayersOp (qcnnAllSublayers d)
              (fun t => ((k₂ ^ 2 + k₃ ^ 2) / 4 + k₁ ^ 2 / 2) * qcnnSingleWeight r t) p :=
              (qcnnSublayersOp_smul _ _ _ p).symm
        _ ≤ _ := qcnnSublayersOp_mono _ hdom_in p
    · have hjX1 : pX1 = j := Fin.ext (by
        have h1 : pZ.1 ≠ j.1 := fun h => hjZ (Fin.ext h)
        dsimp only [pX1, pZ] at h1 ⊢; omega)
      rw [uniformExpect_circuit2CopyDerivSq_append_rot_ne C1 .Z r hjZ hc1_Z hd_2,
        (hroot_diag k₀ k₁ k₂ k₃).1, ← hjX1,
        uniformExpect_circuit2CopyDerivSq_append_rot_eq C0 .X r pX1 (hC0_ge pX1 le_rfl) hd_1,
        derivRotPullback_pauliDiag]
      let wX1 : (Fin n → Fin 4) → ℝ := diagDerivRot .X r (fun p =>
        if ∀ i : Fin n, i ≠ r → p i = 0 then
          match p r with
          | 0 => k₀ ^ 2
          | 1 => k₁ ^ 2 / 2 + (k₂ ^ 2 + k₃ ^ 2) / 4
          | 2 => k₁ ^ 2 / 2 + (k₂ ^ 2 + k₃ ^ 2) / 4
          | 3 => (k₂ ^ 2 + k₃ ^ 2) / 2
        else 0)
      have hpeel := peel_qcnnSublayers_expect (qcnnAllSublayers d) 0
        (by omega) ([] : PQC n m) (fun _ _ _ => by simp) wX1 ρ
      simp only [List.nil_append] at hpeel
      rw [hpeel, uniformExpect_congr fun θ => circuit2CopyExpect_nil_diag _ ρ θ,
        uniformExpect_const]
      refine hge_finish q _ k₁ k₂ k₃ ρ fun p => ?_
      have hdom_in : ∀ t : Fin n → Fin 4,
          ((k₂ ^ 2 + k₃ ^ 2) / 4 + k₁ ^ 2 / 2) * qcnnSingleWeight r t ≤ wX1 t := by
        intro t; rw [hsingle_eval]; dsimp only [wX1]; rw [diagDerivRot_apply]
        by_cases hall : ∀ i : Fin n, i ≠ r → t i = 0
        · have hall' : ∀ i : Fin n, i ≠ r → Function.update t r (RotAxis.X.partner (t r)) i = 0 :=
            fun i hi => by rw [Function.update_of_ne hi]; exact hall i hi
          simp only [iff_true_intro hall, iff_true_intro hall', ↓reduceIte, Function.update_self]
          generalize t r = c; fin_cases c <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, RotAxis.idx_X,
              RotAxis.partner_X_two, RotAxis.partner_X_three, qcnnVecWeight_one, Fin.reduceEq,
              or_self, or_true, or_false, ↓reduceIte] <;>
            nlinarith [sq_nonneg k₁, sq_nonneg k₂, sq_nonneg k₃]
        · have hall' : ¬∀ i : Fin n, i ≠ r → Function.update t r (RotAxis.X.partner (t r)) i = 0 :=
            fun h' => hall fun i hi => by have := h' i hi; rwa [Function.update_of_ne hi] at this
          simp only [iff_false_intro hall, iff_false_intro hall', ↓reduceIte]
          split_ifs <;> linarith
      calc ((k₂ ^ 2 + k₃ ^ 2) / 4 + k₁ ^ 2 / 2) * (1 / 8 : ℝ) ^ (3 * d - 1) * qcnnSingleWeight q p
          = ((k₂ ^ 2 + k₃ ^ 2) / 4 + k₁ ^ 2 / 2) *
              ((1 / 8 : ℝ) ^ (3 * d - 1) * qcnnSingleWeight q p) := by ring
        _ ≤ ((k₂ ^ 2 + k₃ ^ 2) / 4 + k₁ ^ 2 / 2) *
              qcnnSublayersOp (qcnnAllSublayers d) (qcnnSingleWeight r) p :=
              mul_le_mul_of_nonneg_left (hq_bd p) (by positivity)
        _ = qcnnSublayersOp (qcnnAllSublayers d)
              (fun t => ((k₂ ^ 2 + k₃ ^ 2) / 4 + k₁ ^ 2 / 2) * qcnnSingleWeight r t) p :=
              (qcnnSublayersOp_smul _ _ _ p).symm
        _ ≤ _ := qcnnSublayersOp_mono _ hdom_in p

/-- **Boundary Counterexample to Theorem 7 (`main.tex:676`)**:
At the final root `R_X` gate (`j = qcnnParamCount d - 1`) and observable `H = X` on the root wire
(`k₁ = 1, k₀ = k₂ = k₃ = 0`), `R_X` commutes with `X`, so the gradient variance is identically `0`
for EVERY density matrix `ρ`, whereas for every `w : Fin (2^d) → Fin 3`, `∃ ρ, IsDensityMatrix ρ
∧ 0 < tildeI_QCNN ρ w`. -/
theorem qcnn_final_rotX_pauliX_variance_zero (d : ℕ) (c : ℝ) (hc : 0 < c) :
    ¬∃ w : Fin (2 ^ d) → Fin 3,
      ∀ ρ : Matrix (Fin (2 ^ d) → Bool) (Fin (2 ^ d) → Bool) ℂ, IsDensityMatrix ρ →
        uniformVariance (qcnnParamCount d)
          (fun θ => partialDeriv
            (fun φ => realCostExpectation ρ
              (singleQubitObs ⟨2 ^ d - 1, by
                have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num); omega⟩ 0 1 0 0)
              ((qcnnPQC d).unitary φ : Matrix _ _ ℂ))
            ⟨qcnnParamCount d - 1, by rw [qcnnParamCount_eq]; omega⟩ θ) ≥
          c * tildeI_QCNN ρ w := by
  rintro ⟨w, hw⟩
  rcases tildeI_QCNN_pos_exists w with ⟨ρ, hρ, hpos⟩
  have hge := hw ρ hρ
  let n := 2 ^ d
  let m := qcnnParamCount d
  let base := qcnnLayersParamCount (qcnnAllSublayers d)
  have hm_eq : m = base + 3 := qcnnParamCount_eq d
  let r : Fin n := ⟨n - 1, by have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by norm_num); omega⟩
  let pX1 : Fin m := ⟨base, by omega⟩
  let pZ : Fin m := ⟨base + 1, by omega⟩
  let pX2 : Fin m := ⟨base + 2, by omega⟩
  have hj_eq : (⟨qcnnParamCount d - 1, by rw [qcnnParamCount_eq]; omega⟩ : Fin m) = pX2 := by
    apply Fin.ext; dsimp only [pX2]; omega
  rw [hj_eq, uniformVariance_pqc_eq_circuit2CopyDerivSq (qcnnPQC d) (qcnnPQC_distinctParams d) ρ
    (singleQubitObs_isHermitian r 0 1 0 0)] at hge
  let C0 : PQC n m := qcnnSublayersPQC (qcnnAllSublayers d) 0 (by omega)
  let C2 := C0 ++ RotAxis.X.gadget r pX1 ++ RotAxis.Z.gadget r pZ
  have hC0_ge : C0.paramCount pX2 = 0 := by
    simp only [C0, qcnnSublayersPQC_paramCount, zero_add]
    have hnot : ¬(0 ≤ pX2.1 ∧ pX2.1 < qcnnLayersParamCount (qcnnAllSublayers d)) := by
      dsimp [pX2, base]; omega
    simp only [iff_false_intro hnot, ↓reduceIte]
  have hpX1_ne : pX1 ≠ pX2 := fun h => by
    have := congrArg Fin.val h; dsimp [pX1, pX2] at this; omega
  have hpZ_ne : pZ ≠ pX2 := fun h => by
    have := congrArg Fin.val h; dsimp [pZ, pX2] at this; omega
  have hc2_X2 : C2.paramCount pX2 = 0 := by
    simp only [C2, PQC.paramCount_append, hC0_ge,
      RotAxis.gadget_paramCount_ne .X r hpX1_ne.symm,
      RotAxis.gadget_paramCount_ne .Z r hpZ_ne.symm, add_zero]
  have hpeel :
      uniformExpect m (circuit2CopyDerivSq (C2 ++ RotAxis.X.gadget r pX2) pX2
        (pauliOuter fun p => (pauliCoord (singleQubitObs r 0 1 0 0) p).re) ρ) = 0 := by
    rw [uniformExpect_circuit2CopyDerivSq_append_rot_eq C2 .X r pX2 hc2_X2
        (qcnnPQC_distinctParams d)]
    have hzero : derivRotPullback .X r
        (pauliOuter fun p => (pauliCoord (singleQubitObs r 0 1 0 0) p).re) = 0 := by
      funext p q; rw [derivRotPullback_apply, Pi.zero_apply, Pi.zero_apply]
      split_ifs with h1
      · have hcoord := fun t => pauliCoord_singleQubitObs r 0 1 0 0 t
        have hp_zero : (pauliCoord (singleQubitObs r 0 1 0 0) p).re = 0 := by
          rw [hcoord]; split_ifs
          · have hnot : ¬(p r = 0 ∨ p r = RotAxis.X.idx) := h1.1
            generalize p r = c at hnot ⊢; fin_cases c <;> simp at hnot ⊢
          · rfl
        have hp'_zero : (pauliCoord (singleQubitObs r 0 1 0 0)
            (Function.update p r (RotAxis.X.partner (p r)))).re = 0 := by
          rw [hcoord]; split_ifs
          · have hnot : ¬(p r = 0 ∨ p r = RotAxis.X.idx) := h1.1
            simp only [Function.update_self]
            generalize p r = c at hnot ⊢
            fin_cases c <;> simp at hnot ⊢
          · rfl
        simp [pauliOuter_apply, hp_zero, hp'_zero]
      · rfl
    rw [hzero]
    have hz : ∀ θ, circuit2CopyExpect C2 0 ρ θ = 0 := fun θ => by
      simp [circuit2CopyExpect_eq]
    rw [uniformExpect_congr hz, uniformExpect_zero]
  change uniformExpect m (circuit2CopyDerivSq (C2 ++ RotAxis.X.gadget r pX2) pX2 _ ρ) ≥ _ at hge
  rw [hpeel] at hge
  linarith [mul_pos hc hpos]

end Papers.arxiv_2102_01828

end
