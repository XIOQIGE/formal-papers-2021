module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Marwen Zorgui, Zhiying
   Wang, "Age of Information for Multiple-Source Multiple-Server Networks", arXiv:2106.07247
   (v1), https://arxiv.org/abs/2106.07247. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import «Papers».arxiv_2106_07247.HeterogeneousPermutations
public import «Papers».arxiv_2106_07247.StochasticHybridSystem
import Mathlib.Tactic

/-!
# Steady-State Distribution and Matrix Formulation for Heterogeneous Multi-Server Networks

This module formalizes the Plackett-Luce steady-state distribution `\pi_q` (Lemma 2),
the heterogeneous Stochastic Hybrid System `heteroSHS` (incoming-transition diagram
`\label{fig:hete_transitions}`), the coordinate-reordering equivalence between Yates's SHS balance
equations and the age-rank reordered transition equations, and the
`(n+1)! \times (n+1)!` linear matrix formulation `T \mathbf{v} = \boldsymbol{\pi}` (Lemma 3)
from Section IV-C and Appendix A of Alireza Javani, Marwen
Zorgui, and Zhiying Wang, *Age of Information for Multiple-Source Multiple-Server Networks*
(`arXiv:2106.07247v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_07247.heteroStationaryDist`,
  `Papers.arxiv_2106_07247.sum_heteroStationaryDist`, and
  `Papers.arxiv_2106_07247.heteroStationaryDist_balance`: steady-state probability `\pi_q` of
  permutation state `q` and its normalization and Markov balance identities.
* `Papers.arxiv_2106_07247.heteroSHS` and
  `Papers.arxiv_2106_07247.isStationaryDist_heteroSHS`: linear Stochastic Hybrid System of an
  `n`-server heterogeneous status updating network and stationarity of `heteroStationaryDist`.
* `Papers.arxiv_2106_07247.heteroReorder`, `Papers.arxiv_2106_07247.heteroUnreorder`,
  `Papers.arxiv_2106_07247.IsHeteroGeneralEqSolution`, and
  `Papers.arxiv_2106_07247.isYatesBalance_heteroSHS_iff_isHeteroGeneralEqSolution`: age-rank
  coordinate reordering `(v_{q,0}, v_{q,q_0}, \dots, v_{q,q_{n-1}})` and equivalence between Yates
  SHS balance on `heteroSHS` and `IsHeteroGeneralEqSolution`.
* `Papers.arxiv_2106_07247.heteroMatrixT`, `Papers.arxiv_2106_07247.heteroPiVec`, and
  `Papers.arxiv_2106_07247.isHeteroGeneralEqSolution_iff_mulVec_heteroMatrixT`: the
  `(n+1)! \times (n+1)!` coefficient matrix `T` and equivalence `T \mathbf{v} = \boldsymbol{\pi}`.

## Source correspondence

* Section IV-C, SHS description and incoming-transition diagram (`\label{fig:hete_transitions}`,
  lines 1200-1284): `heteroArrivalResetMatrix`, `heteroDeliveryResetMatrix`, `heteroSHS`.
* Section IV-C, Lemma 2 (`\label{ss}`, lines 1320-1326; Appendix A proof, lines 2466-2562):
  `heteroStationaryDist`, `heteroStationaryDist_pos`, `sum_heteroStationaryDist`,
  `heteroStationaryDist_balance`, `isStationaryDist_heteroSHS`.
* Section IV-C, age-rank transition equations (`\label{general_eq}`, lines 1286-1299):
  `heteroReorder`, `heteroUnreorder`, `heteroShiftIndex`, `heteroFirstRate`,
  `IsHeteroGeneralEqSolution`, `isYatesBalance_heteroSHS_iff_isHeteroGeneralEqSolution`,
  `isYatesSolution_heteroSHS_iff`.
* Section IV-C, Lemma 3 (`\label{gen_mat}`, lines 1344-1367; Appendix A proof,
  lines 2564-2575): `heteroMatrixT`, `heteroPiVec`,
  `isHeteroGeneralEqSolution_iff_mulVec_heteroMatrixT`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2106_07247

/-! ### Steady-State Distribution and Heterogeneous SHS -/

/-- Product formula `\prod_{k \in \mathrm{Fin}\ n} \frac{f(k)}{\sum_{j \ge k} f(j)}` on an
arbitrary rate tuple `f : \mathrm{Fin}\ n \to \mathbb{R}`. -/
private noncomputable def tuplePi {n : ℕ} (f : Fin n → ℝ) : ℝ :=
  ∏ k : Fin n, (f k / ∑ j ∈ Finset.Ici k, f j)
/-- The steady-state probability `\pi_q = \prod_{k=0}^{n-1} \frac{\lambda_{q_k}}{\sum_{j=k}^{n-1}
\lambda_{q_j}}` of discrete permutation state `q : \mathrm{PermState}\ n` in an `n`-server
heterogeneous network with arrival rates `\lambda`. -/
noncomputable def heteroStationaryDist {n : ℕ} (lam : Fin n → ℝ) (q : PermState n) : ℝ :=
  ∏ k : Fin n, (lam (q k) / ∑ j ∈ Finset.Ici k, lam (q j))
@[simp] theorem heteroStationaryDist_def {n : ℕ} (lam : Fin n → ℝ) (q : PermState n) :
    heteroStationaryDist lam q = ∏ k : Fin n, (lam (q k) / ∑ j ∈ Finset.Ici k, lam (q j)) := by
  unfold heteroStationaryDist; rfl
private theorem heteroStationaryDist_eq_tuplePi {n : ℕ} (lam : Fin n → ℝ) (q : PermState n) :
    heteroStationaryDist lam q = tuplePi (lam ∘ q) := rfl
private theorem tuplePi_pos {n : ℕ} {f : Fin n → ℝ} (hf : ∀ i : Fin n, 0 < f i) : 0 < tuplePi f :=
  Finset.prod_pos fun k _ ↦ div_pos (hf k)
    (Finset.sum_pos (fun j _ ↦ hf j) ⟨k, Finset.mem_Ici.mpr le_rfl⟩)
/-- When all server arrival rates are strictly positive, every permutation state has strictly
positive steady-state probability `\pi_q > 0`. -/
theorem heteroStationaryDist_pos {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i : Fin n, 0 < lam i) (q : PermState n) : 0 < heteroStationaryDist lam q :=
  tuplePi_pos fun k ↦ hlam (q k)
theorem heteroStationaryDist_nonneg {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i : Fin n, 0 < lam i) (q : PermState n) : 0 ≤ heteroStationaryDist lam q :=
  le_of_lt (heteroStationaryDist_pos hlam q)
private theorem sum_Ici_succ {n : ℕ} (g : Fin (n + 1) → ℝ) (k : Fin n) :
    ∑ j ∈ Finset.Ici k.succ, g j = ∑ j ∈ Finset.Ici k, g j.succ := by
  refine (Finset.sum_nbij (fun j : Fin n ↦ j.succ) ?_ ?_ ?_ ?_).symm
  · intro j hj; simp only [Finset.mem_Ici] at hj ⊢; exact Fin.succ_le_succ_iff.mpr hj
  · intro _ _ _ _ h; exact Fin.succ_inj.mp h
  · intro j hj; simp only [Finset.coe_Ici, Set.mem_Ici, Set.mem_image] at hj ⊢
    have hj0 : j ≠ 0 := by rintro rfl; change k.val + 1 ≤ 0 at hj; omega
    refine ⟨j.pred hj0, ?_, Fin.succ_pred j hj0⟩
    rw [← Fin.succ_le_succ_iff, Fin.succ_pred]; exact hj
  · intro _ _; rfl
private theorem tuplePi_succ {n : ℕ} (f : Fin (n + 1) → ℝ) :
    tuplePi f = (f 0 / ∑ j : Fin (n + 1), f j) * tuplePi (f ∘ Fin.succ) := by
  unfold tuplePi; rw [Fin.prod_univ_succ]
  have h0 : Finset.Ici (0 : Fin (n + 1)) = Finset.univ := by ext x; simp
  rw [h0]; congr 2; ext k; dsimp; rw [sum_Ici_succ]

/-- The steady-state probabilities `\pi_q` sum to `1` over all `n!` permutation states. -/
theorem sum_heteroStationaryDist {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i : Fin n, 0 < lam i) :
    ∑ q : PermState n, heteroStationaryDist lam q = 1 := by
  induction n with
  | zero => simp [heteroStationaryDist]
  | succ n ih =>
    rw [← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type]
    have hsum_pos : 0 < ∑ i : Fin (n + 1), lam i :=
      Finset.sum_pos (fun i _ ↦ hlam i) ⟨0, Finset.mem_univ 0⟩
    have hterm : ∀ (p : Fin (n + 1)) (e : PermState n),
        heteroStationaryDist lam (Equiv.Perm.decomposeFin.symm (p, e)) =
          (lam p / ∑ i : Fin (n + 1), lam i) *
            heteroStationaryDist (fun x : Fin n ↦ lam (Equiv.swap 0 p x.succ)) e := by
      intro p e; rw [heteroStationaryDist_eq_tuplePi, tuplePi_succ]
      have h0 : (lam ∘ Equiv.Perm.decomposeFin.symm (p, e)) 0 = lam p := by
        simp [Equiv.Perm.decomposeFin_symm_apply_zero]
      have hsum : ∑ j : Fin (n + 1), (lam ∘ Equiv.Perm.decomposeFin.symm (p, e)) j =
            ∑ i : Fin (n + 1), lam i := Equiv.sum_comp (Equiv.Perm.decomposeFin.symm (p, e)) lam
      have hsucc : (lam ∘ Equiv.Perm.decomposeFin.symm (p, e)) ∘ Fin.succ =
          (fun x : Fin n ↦ lam (Equiv.swap 0 p x.succ)) ∘ e := by
        ext x; simp [Equiv.Perm.decomposeFin_symm_apply_succ]
      rw [h0, hsum, hsucc, ← heteroStationaryDist_eq_tuplePi]
    simp_rw [hterm, ← Finset.mul_sum, show ∀ p : Fin (n + 1), ∑ e : PermState n,
            heteroStationaryDist (fun x : Fin n ↦ lam (Equiv.swap 0 p x.succ)) e = 1 from
        fun p ↦ ih (fun x ↦ hlam (Equiv.swap 0 p x.succ)), mul_one, ← Finset.sum_div]
    exact div_self (ne_of_gt hsum_pos)

private theorem cycleFrontPerm_succ_symm_zero (m : ℕ) (i : Fin (m + 1)) :
    (cycleFrontPerm (m + 2) i.succ).symm 0 = 1 := by
  apply Fin.ext; rw [cycleFrontPerm_symm_apply_val]; have hi : 0 < (i.succ).val := Fin.succ_pos i
  change (if (0 : ℕ) = (i.succ).val then 0 else if 0 < (i.succ).val then 0 + 1 else 0) = 1
  split_ifs <;> omega

private theorem cycleFrontPerm_succ_symm_succ (m : ℕ) (i k : Fin (m + 1)) :
    (cycleFrontPerm (m + 2) i.succ).symm k.succ =
      (1 : Fin (m + 2)).succAbove ((cycleFrontPerm (m + 1) i).symm k) := by
  apply Fin.ext; dsimp [Fin.succAbove]; split_ifs with hlt
  · have hlt' : ((cycleFrontPerm (m + 1) i).symm k).val < 1 := hlt
    simp only [Fin.val_castSucc, cycleFrontPerm_symm_apply_val, Fin.val_succ] at hlt' ⊢
    split_ifs at hlt' ⊢ <;> omega
  · have hlt' : ¬ ((cycleFrontPerm (m + 1) i).symm k).val < 1 := hlt
    simp only [Fin.val_succ, cycleFrontPerm_symm_apply_val] at hlt' ⊢
    split_ifs at hlt' ⊢ <;> omega

private theorem tuplePi_balance : ∀ {m : ℕ} (f : Fin (m + 1) → ℝ), (∀ i, 0 < f i) →
      tuplePi f * (∑ i : Fin (m + 1), f i) =
        f 0 * ∑ i : Fin (m + 1), tuplePi (f ∘ (cycleFrontPerm (m + 1) i).symm)
  | 0, f, _ => by simp [cycleFrontPerm_zero, mul_comm]
  | m + 1, f, hf =>
    by
    conv_lhs => rw [Fin.sum_univ_succ, mul_add]
    conv_rhs => rw [Fin.sum_univ_succ, cycleFrontPerm_zero, mul_add]
    change tuplePi f * f 0 + tuplePi f * (∑ i : Fin (m + 1), f i.succ) = f 0 * tuplePi f +
        f 0 * ∑ i : Fin (m + 1), tuplePi (f ∘ (cycleFrontPerm (m + 2) i.succ).symm)
    suffices hrest : tuplePi f * (∑ i : Fin (m + 1), f i.succ) =
          f 0 * ∑ i : Fin (m + 1), tuplePi (f ∘ (cycleFrontPerm (m + 2) i.succ).symm) by
      linarith
    let f' : Fin (m + 1) → ℝ := f ∘ (1 : Fin (m + 2)).succAbove
    have hf' : ∀ i : Fin (m + 1), 0 < f' i := fun i ↦ hf _; have hf'0 : f' 0 = f 0 := rfl
    have hf'_succ : f' ∘ Fin.succ = (f ∘ Fin.succ) ∘ Fin.succ := rfl
    have hsum_f'_pos : 0 < ∑ k : Fin (m + 1), f' k :=
      Finset.sum_pos (fun k _ ↦ hf' k) ⟨0, Finset.mem_univ 0⟩
    have hsum_f_succ_pos : 0 < ∑ i : Fin (m + 1), f i.succ :=
      Finset.sum_pos (fun i _ ↦ hf i.succ) ⟨0, Finset.mem_univ 0⟩
    have hgi : ∀ i : Fin (m + 1), tuplePi (f ∘ (cycleFrontPerm (m + 2) i.succ).symm) =
          (f 1 / ∑ j : Fin (m + 2), f j) * tuplePi (f' ∘ (cycleFrontPerm (m + 1) i).symm) := by
      intro i; rw [tuplePi_succ]
      have hg0 : (f ∘ (cycleFrontPerm (m + 2) i.succ).symm) 0 = f 1 := by
        dsimp; rw [cycleFrontPerm_succ_symm_zero]
      have hgsum : ∑ j : Fin (m + 2), (f ∘ (cycleFrontPerm (m + 2) i.succ).symm) j =
            ∑ j : Fin (m + 2), f j := Equiv.sum_comp ((cycleFrontPerm (m + 2) i.succ).symm) f
      have hgsucc : (f ∘ (cycleFrontPerm (m + 2) i.succ).symm) ∘ Fin.succ =
          f' ∘ (cycleFrontPerm (m + 1) i).symm := by
        ext k; dsimp [f']; rw [cycleFrontPerm_succ_symm_succ]
      rw [hg0, hgsum, hgsucc]
    simp_rw [hgi, ← Finset.mul_sum]; have hih := tuplePi_balance f' hf'; rw [hf'0] at hih
    rw [mul_left_comm (f 0), ← hih]
    have hpi_f' : tuplePi f' * (∑ i : Fin (m + 1), f' i) =
        f 0 * tuplePi ((f ∘ Fin.succ) ∘ Fin.succ) := by
      rw [tuplePi_succ f', hf'0, hf'_succ, mul_comm (f 0 / ∑ j : Fin (m + 1), f' j), mul_assoc,
        div_mul_cancel₀ _ (ne_of_gt hsum_f'_pos), mul_comm]
    have hpi_f : tuplePi f * (∑ i : Fin (m + 1), f i.succ) =
        (f 1 / ∑ j : Fin (m + 2), f j) * (f 0 * tuplePi ((f ∘ Fin.succ) ∘ Fin.succ)) := by
      rw [tuplePi_succ f, tuplePi_succ (f ∘ Fin.succ)]; have h1 : (f ∘ Fin.succ) 0 = f 1 := rfl
      rw [h1]
      have hcancel : (f 1 / ∑ j : Fin (m + 1), (f ∘ Fin.succ) j) *
          tuplePi ((f ∘ Fin.succ) ∘ Fin.succ) * (∑ i : Fin (m + 1), f i.succ) =
            f 1 * tuplePi ((f ∘ Fin.succ) ∘ Fin.succ) := by
        change (f 1 / ∑ i : Fin (m + 1), f i.succ) *
            tuplePi ((f ∘ Fin.succ) ∘ Fin.succ) * (∑ i : Fin (m + 1), f i.succ) = _
        rw [mul_comm (f 1 / _), mul_assoc, div_mul_cancel₀ _ (ne_of_gt hsum_f_succ_pos), mul_comm]
      calc
        (f 0 / ∑ j : Fin (m + 2), f j) * ((f 1 / ∑ j : Fin (m + 1), (f ∘ Fin.succ) j) *
              tuplePi ((f ∘ Fin.succ) ∘ Fin.succ)) * (∑ i : Fin (m + 1), f i.succ)
          = (f 0 / ∑ j : Fin (m + 2), f j) * ((f 1 / ∑ j : Fin (m + 1), (f ∘ Fin.succ) j) *
                tuplePi ((f ∘ Fin.succ) ∘ Fin.succ) * (∑ i : Fin (m + 1), f i.succ)) := by ring
        _ = (f 0 / ∑ j : Fin (m + 2), f j) * (f 1 * tuplePi ((f ∘ Fin.succ) ∘ Fin.succ)) := by
            rw [hcancel]
        _ = (f 1 / ∑ j : Fin (m + 2), f j) * (f 0 * tuplePi ((f ∘ Fin.succ) ∘ Fin.succ)) := by ring
    rw [hpi_f', hpi_f]

/-- Global Markov balance equation for the heterogeneous steady-state distribution:
`\pi_q \sum_{i=0}^{n-1} \lambda_{q_i} = \lambda_{q_0} \sum_{i=0}^{n-1} \pi_{h_i^{-1}(q)}`. -/
theorem heteroStationaryDist_balance {n : ℕ} [NeZero n] {lam : Fin n → ℝ}
    (hlam : ∀ i : Fin n, 0 < lam i) (q : PermState n) :
    heteroStationaryDist lam q * (∑ i : Fin n, lam (q i)) =
      lam (q 0) * ∑ i : Fin n, heteroStationaryDist lam (permHInv i q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  simp_rw [permHInv_def, heteroStationaryDist_eq_tuplePi]
  exact tuplePi_balance (lam ∘ q) (fun i ↦ hlam (q i))

/-- Reset matrix `A_{(q, \mathrm{inl}\ i)}` for an update arrival at the freshest server `q_0`
leading into state `q`. -/
def heteroArrivalResetMatrix (n : ℕ) (q : PermState n) (i : Fin n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun r c ↦ if c = Fin.succ (q ⟨0, i.pos⟩) then 0 else if r = c then 1 else 0

/-- Reset matrix `A_{(q, \mathrm{inr}\ i)}` for an update delivery from server `q_i` to the monitor
in state `q`. -/
def heteroDeliveryResetMatrix (n : ℕ) (q : PermState n) (i : Fin n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun r c ↦
    Fin.cases (if r = Fin.succ (q i) then 1 else 0) (fun s ↦
        if q.symm s < i then if r = Fin.succ s then 1 else 0
        else if r = Fin.succ (q i) then 1 else 0) c

/-- The linear Stochastic Hybrid System `heteroSHS` of an `n`-server single-source heterogeneous
status updating network, with discrete state space `\mathrm{PermState}\ n` and `2n` incoming
transitions `(q, \mathrm{inl}\ i)` and `(q, \mathrm{inr}\ i)` per state `q`. -/
def heteroSHS (n : ℕ) (lam mu : Fin n → ℝ) :
    SHS n (PermState n) (PermState n × (Fin n ⊕ Fin n)) where
  src l := match l.2 with | Sum.inl i => permHInv i l.1 | Sum.inr _ => l.1
  dst l := l.1
  rate l := match l.2 with | Sum.inl i => lam (l.1 ⟨0, i.pos⟩) | Sum.inr i => mu (l.1 i)
  A l := match l.2 with
    | Sum.inl i => heteroArrivalResetMatrix n l.1 i
    | Sum.inr i => heteroDeliveryResetMatrix n l.1 i
  b _ _ := 1

/-- Non-negativity of all transition rates of `heteroSHS n lam mu` for non-negative rates. -/
theorem heteroSHS_rate_nonneg {n : ℕ} {lam mu : Fin n → ℝ}
    (hlam : ∀ i : Fin n, 0 ≤ lam i) (hmu : ∀ i : Fin n, 0 ≤ mu i)
    (l : PermState n × (Fin n ⊕ Fin n)) : 0 ≤ (heteroSHS n lam mu).rate l := by
  rcases l with ⟨q, i | i⟩ <;> [exact hlam _; exact hmu _]

/-- Entrywise non-negativity of every reset matrix of `heteroSHS n lam mu`. -/
theorem heteroSHS_A_nonneg (n : ℕ) (lam mu : Fin n → ℝ)
    (l : PermState n × (Fin n ⊕ Fin n)) (r c : Fin (n + 1)) :
    0 ≤ (heteroSHS n lam mu).A l r c := by
  rcases l with ⟨q, i | i⟩
  · dsimp [heteroSHS, heteroArrivalResetMatrix]; split_ifs <;> norm_num
  · dsimp [heteroSHS, heteroDeliveryResetMatrix]
    cases c using Fin.cases <;> dsimp <;> split_ifs <;> norm_num

@[simp] theorem heteroSHS_b_apply (n : ℕ) (lam mu : Fin n → ℝ)
    (q : PermState n) (i : Fin (n + 1)) : (heteroSHS n lam mu).b q i = 1 := by
  unfold heteroSHS; rfl

private theorem sum_incoming_heteroSHS {n : ℕ} (lam mu : Fin n → ℝ) (q : PermState n)
    (F : PermState n × (Fin n ⊕ Fin n) → ℝ) : ∑ l ∈ (heteroSHS n lam mu).incoming q, F l =
      (∑ i : Fin n, F (q, Sum.inl i)) + ∑ i : Fin n, F (q, Sum.inr i) := by
  have h1 : ∑ l ∈ (heteroSHS n lam mu).incoming q, F l =
      ∑ l : PermState n × (Fin n ⊕ Fin n), if l.1 = q then F l else 0 := by
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext l; simp [heteroSHS]) fun _ _ ↦ rfl
  rw [h1, Fintype.sum_prod_type_right, Fintype.sum_sum_type]; simp

private theorem sum_outgoing_heteroSHS {n : ℕ} (lam mu : Fin n → ℝ) (q : PermState n)
    (F : PermState n × (Fin n ⊕ Fin n) → ℝ) : ∑ l ∈ (heteroSHS n lam mu).outgoing q, F l =
      (∑ i : Fin n, F (permH i q, Sum.inl i)) + ∑ i : Fin n, F (q, Sum.inr i) := by
  have h1 : ∑ l ∈ (heteroSHS n lam mu).outgoing q, F l = ∑ l : PermState n × (Fin n ⊕ Fin n),
        if (heteroSHS n lam mu).src l = q then F l else 0 := by
    rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext l; simp) fun _ _ ↦ rfl
  rw [h1, Fintype.sum_prod_type_right, Fintype.sum_sum_type]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 : (fun p : PermState n ↦
        if (heteroSHS n lam mu).src (p, Sum.inl i) = q then F (p, Sum.inl i) else 0) =
          fun p : PermState n ↦ if p = permH i q then F (p, Sum.inl i) else 0 := by
      ext p; dsimp [heteroSHS]
      have heq : (permHInv i p = q) ↔ (p = permH i q) := by
        rw [eq_comm, ← eq_permH_iff_eq_permHInv, eq_comm]
      exact if_congr heq rfl rfl
    rw [h2]; simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (∑ p : PermState n, if p = q then F (p, Sum.inr i) else 0) = F (q, Sum.inr i); simp

/-- The distribution `heteroStationaryDist lam` is a stationary distribution of the discrete Markov
chain of `heteroSHS n lam mu`. -/
theorem isStationaryDist_heteroSHS {n : ℕ} {lam mu : Fin n → ℝ} (hlam : ∀ i : Fin n, 0 < lam i) :
    (heteroSHS n lam mu).IsStationaryDist (heteroStationaryDist lam) := by
  rw [SHS.isStationaryDist_def]
  refine ⟨heteroStationaryDist_nonneg hlam, sum_heteroStationaryDist hlam, fun q ↦ ?_⟩
  rw [sum_outgoing_heteroSHS, sum_incoming_heteroSHS]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    have hout_l : ∑ i : Fin n, (heteroSHS n lam mu).rate (permH i q, Sum.inl i) =
        ∑ i : Fin n, lam (q i) := Finset.sum_congr rfl fun i _ ↦ by
        change lam (permH i q ⟨0, i.pos⟩) = lam (q i); rw [permH_apply_first]
    have hout_r : ∑ i : Fin n, (heteroSHS n lam mu).rate (q, Sum.inr i) =
        ∑ i : Fin n, mu (q i) := rfl
    have hin_l : ∑ i : Fin n, (heteroSHS n lam mu).rate (q, Sum.inl i) *
          heteroStationaryDist lam ((heteroSHS n lam mu).src (q, Sum.inl i)) =
        lam (q 0) * ∑ i : Fin n, heteroStationaryDist lam (permHInv i q) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
    have hin_r : ∑ i : Fin n, (heteroSHS n lam mu).rate (q, Sum.inr i) *
          heteroStationaryDist lam ((heteroSHS n lam mu).src (q, Sum.inr i)) =
        heteroStationaryDist lam q * ∑ i : Fin n, mu (q i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by dsimp [heteroSHS]; ring
    rw [hout_l, hout_r, hin_l, hin_r, mul_add, heteroStationaryDist_balance hlam q]

/-! ### Age-Rank Coordinate Reordering and Transition Equations -/

/-- Reorder the physical server coordinates of a correlation family `v` in each permutation state
`q` by server age rank: coordinate `0` is `v_{q, 0}` (monitor) and coordinate `\mathrm{Fin.succ}\ a`
is `v_{q, \mathrm{Fin.succ}(q_a)}` (`a`-th ordered server `q_a`). -/
def heteroReorder {n : ℕ} (v : PermState n → Fin (n + 1) → ℝ) : PermState n → Fin (n + 1) → ℝ :=
  fun q i ↦ Fin.cases (v q 0) (fun a ↦ v q (Fin.succ (q a))) i
/-- Inverse of `heteroReorder`, mapping age-rank coordinates back to physical server coordinates. -/
def heteroUnreorder {n : ℕ} (w : PermState n → Fin (n + 1) → ℝ) : PermState n → Fin (n + 1) → ℝ :=
  fun q i ↦ Fin.cases (w q 0) (fun s ↦ w q (Fin.succ (q.symm s))) i
@[simp] theorem heteroReorder_zero {n : ℕ} (v : PermState n → Fin (n + 1) → ℝ) (q : PermState n) :
    heteroReorder v q 0 = v q 0 := by unfold heteroReorder; rfl
@[simp] theorem heteroReorder_succ {n : ℕ} (v : PermState n → Fin (n + 1) → ℝ)
    (q : PermState n) (a : Fin n) :
    heteroReorder v q (Fin.succ a) = v q (Fin.succ (q a)) := by unfold heteroReorder; rfl
@[simp] theorem heteroUnreorder_zero {n : ℕ} (w : PermState n → Fin (n + 1) → ℝ) (q : PermState n) :
    heteroUnreorder w q 0 = w q 0 := by unfold heteroUnreorder; rfl
@[simp] theorem heteroUnreorder_succ {n : ℕ} (w : PermState n → Fin (n + 1) → ℝ)
    (q : PermState n) (s : Fin n) :
    heteroUnreorder w q (Fin.succ s) = w q (Fin.succ (q.symm s)) := by unfold heteroUnreorder; rfl
@[simp] theorem heteroReorder_heteroUnreorder {n : ℕ} (w : PermState n → Fin (n + 1) → ℝ) :
    heteroReorder (heteroUnreorder w) = w := by ext q i; cases i using Fin.cases <;> simp
@[simp] theorem heteroUnreorder_heteroReorder {n : ℕ} (v : PermState n → Fin (n + 1) → ℝ) :
    heteroUnreorder (heteroReorder v) = v := by ext q i; cases i using Fin.cases <;> simp
theorem shsAverageAoI_heteroReorder {n : ℕ} (v : PermState n → Fin (n + 1) → ℝ) :
    shsAverageAoI (heteroReorder v) = shsAverageAoI v := by simp [shsAverageAoI_def]
theorem shsAverageAoI_heteroUnreorder {n : ℕ} (w : PermState n → Fin (n + 1) → ℝ) :
    shsAverageAoI (heteroUnreorder w) = shsAverageAoI w := by simp [shsAverageAoI_def]

/-- The index shift `\langle a \rangle_j` mapping server position `a : \mathrm{Fin}\ n` in state
`q` to its position in incoming state `p = h_j^{-1}(q)`: equals `a - 1` if `a \le j` and `a` if
`a > j`. -/
def heteroShiftIndex {n : ℕ} (a j : Fin n) : Fin n :=
  if a.val ≤ j.val then ⟨a.val - 1, by omega⟩ else a

@[simp] theorem heteroShiftIndex_val {n : ℕ} (a j : Fin n) :
    (heteroShiftIndex a j).val = if a.val ≤ j.val then a.val - 1 else a.val := by
  dsimp [heteroShiftIndex]; split_ifs <;> rfl

theorem cycleFrontPerm_eq_heteroShiftIndex {n : ℕ} (a j : Fin n) (ha : 1 ≤ a.val) :
    cycleFrontPerm n j a = heteroShiftIndex a j := by
  apply Fin.ext; rw [cycleFrontPerm_apply_val, heteroShiftIndex_val]; split_ifs <;> omega

theorem permHInv_heteroShiftIndex {n : ℕ} (q : PermState n) (a j : Fin n) (ha : 1 ≤ a.val) :
    permHInv j q (heteroShiftIndex a j) = q a := by
  rw [← cycleFrontPerm_eq_heteroShiftIndex a j ha]; simp [permHInv_def]
attribute [simp] permHInv_heteroShiftIndex

@[simp] theorem permHInv_symm_apply {n : ℕ} (q : PermState n) (a j : Fin n) (ha : 1 ≤ a.val) :
    (permHInv j q).symm (q a) = heteroShiftIndex a j := by
  apply (permHInv j q).injective; rw [Equiv.apply_symm_apply, permHInv_heteroShiftIndex q a j ha]

theorem heteroShiftIndex_of_val_zero {n : ℕ} (a j : Fin n) (ha : 1 ≤ a.val) (hj : j.val = 0) :
    heteroShiftIndex a j = a := by apply Fin.ext; rw [heteroShiftIndex_val]; split_ifs <;> omega

/-- Arrival rate `\lambda_{q_0}` of the freshest server in state `q` (or `0` when `n = 0`). -/
def heteroFirstRate {n : ℕ} (lam : Fin n → ℝ) (q : PermState n) : ℝ :=
  if h : 0 < n then lam (q ⟨0, h⟩) else 0

@[simp] theorem heteroFirstRate_eq {n : ℕ} [NeZero n] (lam : Fin n → ℝ) (q : PermState n) :
    heteroFirstRate lam q = lam (q 0) := by
  dsimp [heteroFirstRate]; split_ifs with h
  · rfl
  · exact False.elim (h (NeZero.pos n))

/-- State-reordered SHS transition equations for the heterogeneous network: in state
`q : \mathrm{PermState}\ n`, coordinate `0` represents `v_{q, 0}` (the monitor) and coordinate
`\mathrm{Fin.succ}\ a` represents `v_{q, q_a}` (the `a`-th ordered server `q_a`). -/
def IsHeteroGeneralEqSolution (n : ℕ) (lam mu : Fin n → ℝ)
    (v : PermState n → Fin (n + 1) → ℝ) : Prop := ∀ (q : PermState n) (i : Fin (n + 1)),
    v q i * ((∑ j : Fin n, lam (q j)) + ∑ j : Fin n, mu (q j)) = heteroStationaryDist lam q +
      Fin.cases
        (heteroFirstRate lam q * (∑ p ∈ incomingPermSet q, v p 0) +
          ∑ l : Fin n, mu (q l) * v q (Fin.succ l)) (fun a ↦ (if a.val = 0 then 0
           else heteroFirstRate lam q * ∑ p ∈ incomingPermSet q, v p (Fin.succ (p.symm (q a)))) +
          ∑ l : Fin n, mu (q l) * v q (Fin.succ (if a < l then a else l))) i

@[simp]
theorem isHeteroGeneralEqSolution_def (n : ℕ) (lam mu : Fin n → ℝ)
    (v : PermState n → Fin (n + 1) → ℝ) : IsHeteroGeneralEqSolution n lam mu v ↔
      ∀ (q : PermState n) (i : Fin (n + 1)),
        v q i * ((∑ j : Fin n, lam (q j)) + ∑ j : Fin n, mu (q j)) = heteroStationaryDist lam q +
          Fin.cases
            (heteroFirstRate lam q * (∑ p ∈ incomingPermSet q, v p 0) +
              ∑ l : Fin n, mu (q l) * v q (Fin.succ l)) (fun a ↦ (if a.val = 0 then 0
               else heteroFirstRate lam q *
                 ∑ p ∈ incomingPermSet q, v p (Fin.succ (p.symm (q a)))) +
              ∑ l : Fin n, mu (q l) * v q (Fin.succ (if a < l then a else l))) i := Iff.rfl

private theorem vecMul_heteroArrivalResetMatrix_zero {n : ℕ} (x : Fin (n + 1) → ℝ)
    (q : PermState n) (i : Fin n) :
    Matrix.vecMul x (heteroArrivalResetMatrix n q i) 0 = x 0 := by
  have hne : (0 : Fin (n + 1)) ≠ Fin.succ (q ⟨0, i.pos⟩) := (Fin.succ_ne_zero _).symm
  simp [Matrix.vecMul, dotProduct, heteroArrivalResetMatrix, hne]

private theorem vecMul_heteroArrivalResetMatrix_succ {n : ℕ} (x : Fin (n + 1) → ℝ)
    (q : PermState n) (i a : Fin n) :
    Matrix.vecMul x (heteroArrivalResetMatrix n q i) (Fin.succ (q a)) =
      if a.val = 0 then 0 else x (Fin.succ (q a)) := by
  simp only [Matrix.vecMul, dotProduct, heteroArrivalResetMatrix]
  have hcond : (Fin.succ (q a) = Fin.succ (q ⟨0, i.pos⟩)) ↔ a.val = 0 := by
    rw [Fin.succ_inj, q.injective.eq_iff, Fin.ext_iff]
  by_cases ha : a.val = 0
  · simp [ha, hcond.mpr ha]
  · have hne : Fin.succ (q a) ≠ Fin.succ (q ⟨0, i.pos⟩) := mt hcond.mp ha
    simp [ha, hne]

private theorem vecMul_heteroDeliveryResetMatrix_zero {n : ℕ} (x : Fin (n + 1) → ℝ)
    (q : PermState n) (l : Fin n) :
    Matrix.vecMul x (heteroDeliveryResetMatrix n q l) 0 = x (Fin.succ (q l)) := by
  simp only [Matrix.vecMul, dotProduct, heteroDeliveryResetMatrix, Fin.cases_zero, mul_ite,
    mul_one, mul_zero]; simp

private theorem vecMul_heteroDeliveryResetMatrix_succ {n : ℕ} (x : Fin (n + 1) → ℝ)
    (q : PermState n) (l a : Fin n) :
    Matrix.vecMul x (heteroDeliveryResetMatrix n q l) (Fin.succ (q a)) =
      x (Fin.succ (q (if a < l then a else l))) := by
  simp only [Matrix.vecMul, dotProduct, heteroDeliveryResetMatrix, Fin.cases_succ,
    Equiv.symm_apply_apply]; by_cases hal : a < l <;> simp [hal]

private theorem sum_arrival_heteroFirstRate {n : ℕ} (lam : Fin n → ℝ) (q : PermState n)
    (f : PermState n → ℝ) :
    (∑ j : Fin n, lam (q ⟨0, j.pos⟩) * f (permHInv j q)) =
      heteroFirstRate lam q * ∑ p ∈ incomingPermSet q, f p := by
  rw [sum_incomingPermSet, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [heteroFirstRate]; split_ifs with h
  · rfl
  · exact False.elim (h j.pos)

/-- Exact equivalence between Yates's SHS balance equations on `heteroSHS n lam mu` and the
age-rank reordered transition equations `IsHeteroGeneralEqSolution n lam mu (heteroReorder v)`. -/
theorem isYatesBalance_heteroSHS_iff_isHeteroGeneralEqSolution (n : ℕ) (lam mu : Fin n → ℝ)
    (v : PermState n → Fin (n + 1) → ℝ) :
    (heteroSHS n lam mu).IsYatesBalance (heteroStationaryDist lam) v ↔
      IsHeteroGeneralEqSolution n lam mu (heteroReorder v) := by
  rw [SHS.isYatesBalance_def, isHeteroGeneralEqSolution_def]
  have hout : ∀ q : PermState n,
      (∑ tr ∈ (heteroSHS n lam mu).outgoing q, (heteroSHS n lam mu).rate tr) =
        (∑ j : Fin n, lam (q j)) + ∑ j : Fin n, mu (q j) := fun q ↦ by
    rw [sum_outgoing_heteroSHS]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      change lam (permH j q ⟨0, j.pos⟩) = lam (q j); rw [permH_apply_first]
  have hinl_succ : ∀ (q : PermState n) (a : Fin n),
      (∑ j : Fin n, lam (q ⟨0, j.pos⟩) *
        (if a.val = 0 then 0 else v (permHInv j q) (Fin.succ (q a)))) =
      if a.val = 0 then 0
      else heteroFirstRate lam q *
        ∑ p ∈ incomingPermSet q, heteroReorder v p (Fin.succ (p.symm (q a))) := fun q a ↦ by
    by_cases ha0 : a.val = 0
    · simp [ha0]
    · simp only [ite_eq_right_iff.mpr fun h ↦ False.elim (ha0 h)]
      simpa [heteroReorder] using
        sum_arrival_heteroFirstRate lam q (fun p ↦ v p (Fin.succ (q a)))
  constructor
  · intro hbal q i
    induction i using Fin.cases with
    | zero =>
      have h0 := hbal q 0
      rw [hout q, sum_incoming_heteroSHS] at h0; dsimp [heteroSHS] at h0
      simp only [one_mul, vecMul_heteroArrivalResetMatrix_zero,
        vecMul_heteroDeliveryResetMatrix_zero] at h0
      rw [sum_arrival_heteroFirstRate lam q (fun p ↦ v p 0)] at h0
      simpa [heteroReorder] using h0
    | succ a =>
      have ha := hbal q (Fin.succ (q a))
      rw [hout q, sum_incoming_heteroSHS] at ha; dsimp [heteroSHS] at ha
      simp only [one_mul, vecMul_heteroArrivalResetMatrix_succ,
        vecMul_heteroDeliveryResetMatrix_succ, hinl_succ] at ha
      simpa [heteroReorder] using ha
  · intro hgen q c
    rw [hout q, sum_incoming_heteroSHS]
    induction c using Fin.cases with
    | zero =>
      dsimp [heteroSHS]
      simp only [one_mul, vecMul_heteroArrivalResetMatrix_zero,
        vecMul_heteroDeliveryResetMatrix_zero]
      rw [sum_arrival_heteroFirstRate lam q (fun p ↦ v p 0)]
      simpa [heteroReorder] using hgen q 0
    | succ s =>
      rw [← q.apply_symm_apply s]; dsimp [heteroSHS]
      simp only [one_mul, vecMul_heteroArrivalResetMatrix_succ,
        vecMul_heteroDeliveryResetMatrix_succ, hinl_succ]
      simpa [heteroReorder] using hgen q (Fin.succ (q.symm s))

/-- Non-negative Yates SHS solutions on `heteroSHS n lam mu` correspond bijectively via
`heteroReorder` to non-negative solutions of `IsHeteroGeneralEqSolution n lam mu`. -/
theorem isYatesSolution_heteroSHS_iff (n : ℕ) (lam mu : Fin n → ℝ)
    (v : PermState n → Fin (n + 1) → ℝ) :
    (heteroSHS n lam mu).IsYatesSolution (heteroStationaryDist lam) v ↔
      (∀ q i, 0 ≤ heteroReorder v q i) ∧
        IsHeteroGeneralEqSolution n lam mu (heteroReorder v) := by
  rw [SHS.isYatesSolution_def, isYatesBalance_heteroSHS_iff_isHeteroGeneralEqSolution]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hnn q i
    cases i using Fin.cases with
    | zero => exact hnn q 0
    | succ a => exact hnn q (Fin.succ (q a))
  · intro hnn q c
    cases c using Fin.cases with
    | zero => exact hnn q 0
    | succ s => simpa [heteroReorder] using hnn q (Fin.succ (q.symm s))

/-! ### Coefficient Matrix Formulation `T \mathbf{v} = \boldsymbol{\pi}` -/

/-- The `(n+1)! \times (n+1)!` coefficient matrix `T` for the heterogeneous network transition
equations `T \mathbf{v} = \boldsymbol{\pi}`, indexed by pairs `(q, i)` with `q :
\mathrm{PermState}\ n` and `i : \mathrm{Fin}\ (n + 1)`. -/
def heteroMatrixT (n : ℕ) (lam mu : Fin n → ℝ) :
    Matrix (PermState n × Fin (n + 1)) (PermState n × Fin (n + 1)) ℝ := fun ⟨q, i⟩ ⟨p, k⟩ ↦
    Fin.cases
      (Fin.cases
        (if q = p then
          (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ 1 ≤ l.val), lam (q l)) + ∑ l : Fin n, mu (q l)
         else
          ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ q = permH j p),
            -heteroFirstRate lam q)
        (fun b ↦ if q = p then -mu (q b) else 0) k) (fun a ↦ if a.val = 0 then
          if q = p ∧ k = Fin.succ a then ∑ l : Fin n, lam (q l) else 0
        else
          if q = p ∧ k = Fin.succ a then
            (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ 1 ≤ l.val), lam (q l)) +
              ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), mu (q l) else if q = p then
            Fin.cases 0 (fun b ↦ if b < a then -mu (q b) else 0) k
          else
            ∑ _j ∈ Finset.univ.filter
                (fun j : Fin n ↦ 1 ≤ j.val ∧ q = permH j p ∧ k = Fin.succ (heteroShiftIndex a j)),
              -heteroFirstRate lam q) i

/-- Right-hand side steady-state probability vector `\boldsymbol{\pi}` indexed by `(q, i) \in
\mathrm{PermState}\ n \times \mathrm{Fin}\ (n + 1)`, with entry `\pi_q` in row `(q, i)`. -/
noncomputable def heteroPiVec (n : ℕ) (lam : Fin n → ℝ) : PermState n × Fin (n + 1) → ℝ :=
  fun idx ↦ heteroStationaryDist lam idx.1
@[simp] theorem heteroPiVec_apply (n : ℕ) (lam : Fin n → ℝ) (q : PermState n) (i : Fin (n + 1)) :
    heteroPiVec n lam (q, i) = heteroStationaryDist lam q := by unfold heteroPiVec; rfl
private theorem sum_fin_split_zero_pos {n : ℕ} (f : Fin n → ℝ) : ∑ j : Fin n, f j =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val = 0), f j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val), f j) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val = 0) f]
  congr 2; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
private theorem sum_filter_val_zero_lam {n : ℕ} (lam : Fin n → ℝ) (q : PermState n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val = 0), lam (q j) = heteroFirstRate lam q *
        ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val = 0), (1 : ℝ) := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj0 : j.val = 0 := (Finset.mem_filter.mp hj).2; dsimp [heteroFirstRate]; split_ifs with h
  · rw [mul_one]; congr 2; ext; exact hj0
  · exact False.elim (h j.pos)
private theorem permHInv_of_val_zero {n : ℕ} (q : PermState n) {j : Fin n} (hj : j.val = 0) :
    permHInv j q = q := by
  have : NeZero n := ⟨Nat.ne_of_gt j.pos⟩; have hj0 : j = 0 := Fin.ext hj; rw [hj0, permHInv_zero]
private theorem sum_offDiag_permH {n : ℕ} (q : PermState n) (g : PermState n → Fin n → ℝ) :
    (∑ p ∈ Finset.univ.filter (fun p : PermState n ↦ ¬ q = p),
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ q = permH j p), g p j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val), g (permHInv j q) j := by
  have hmove : (∑ p ∈ Finset.univ.filter (fun p : PermState n ↦ ¬ q = p),
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ q = permH j p), g p j) =
        ∑ p : PermState n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val),
            if p = permHInv j q then g p j else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_filter, Finset.sum_filter]; by_cases hp : ¬ q = p
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp))]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq := eq_permH_iff_eq_permHInv j q p; split_ifs <;> first | rfl | tauto
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hp h))]; symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_; split_ifs with h1 h2
      · exfalso; have hqp : q = p := not_not.mp hp
        exact permH_ne_self_of_pos h1 p (hqp ▸ (eq_permH_iff_eq_permHInv j q p).mpr h2).symm
      · rfl
      · rfl
  rw [hmove, Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ by simp
theorem mulVec_heteroMatrixT_zero (n : ℕ) (lam mu : Fin n → ℝ)
    (v : PermState n → Fin (n + 1) → ℝ) (q : PermState n) :
    Matrix.mulVec (heteroMatrixT n lam mu) (fun idx ↦ v idx.1 idx.2) (q, 0) =
      ((∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ 1 ≤ l.val), lam (q l)) +
        ∑ l : Fin n, mu (q l)) * v q 0 - heteroFirstRate lam q *
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val), v (permHInv j q) 0) -
      ∑ b : Fin n, mu (q b) * v q (Fin.succ b) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [fun p : PermState n ↦
    Fin.sum_univ_succ (fun k : Fin (n + 1) ↦ heteroMatrixT n lam mu (q, 0) (p, k) * v p k),
    Finset.sum_add_distrib]
  have hright : (∑ p : PermState n,
          ∑ b : Fin n, heteroMatrixT n lam mu (q, 0) (p, Fin.succ b) * v p (Fin.succ b)) =
        -∑ b : Fin n, mu (q b) * v q (Fin.succ b) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hterm : (fun p : PermState n ↦
        heteroMatrixT n lam mu (q, 0) (p, Fin.succ b) * v p (Fin.succ b)) =
          fun p : PermState n ↦ if q = p then -mu (q b) * v p (Fin.succ b) else 0 := by
      ext p; dsimp [heteroMatrixT]; split_ifs <;> ring
    rw [hterm]; simp
  rw [hright, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : PermState n ↦ q = p)
    (fun p ↦ heteroMatrixT n lam mu (q, 0) (p, 0) * v p 0)]
  have hdiag : (∑ p ∈ Finset.univ.filter (fun p : PermState n ↦ q = p),
      heteroMatrixT n lam mu (q, 0) (p, 0) * v p 0) =
        ((∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ 1 ≤ l.val), lam (q l)) +
          ∑ l : Fin n, mu (q l)) * v q 0 := by rw [Finset.sum_filter]; simp [heteroMatrixT]
  have hoff : (∑ p ∈ Finset.univ.filter (fun p : PermState n ↦ ¬ q = p),
      heteroMatrixT n lam mu (q, 0) (p, 0) * v p 0) = -heteroFirstRate lam q *
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val), v (permHInv j q) 0 := by
    have hcongr : (∑ p ∈ Finset.univ.filter (fun p : PermState n ↦ ¬ q = p),
        heteroMatrixT n lam mu (q, 0) (p, 0) * v p 0) =
          ∑ p ∈ Finset.univ.filter (fun p : PermState n ↦ ¬ q = p),
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ q = permH j p),
              (-heteroFirstRate lam q) * v p 0 := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : ¬ q = p := (Finset.mem_filter.mp hp).2; dsimp [heteroMatrixT]
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), Finset.sum_mul]
    rw [hcongr, sum_offDiag_permH q (fun p _ ↦ (-heteroFirstRate lam q) * v p 0), ← Finset.mul_sum]
  rw [hdiag, hoff]; ring
theorem mulVec_heteroMatrixT_succ_zero (n : ℕ) (lam mu : Fin n → ℝ)
    (v : PermState n → Fin (n + 1) → ℝ) (q : PermState n) (a : Fin n) (ha : a.val = 0) :
    Matrix.mulVec (heteroMatrixT n lam mu) (fun idx ↦ v idx.1 idx.2) (q, Fin.succ a) =
      (∑ l : Fin n, lam (q l)) * v q (Fin.succ a) := by
  simp only [Matrix.mulVec, dotProduct]
  have hterm : (fun idx : PermState n × Fin (n + 1) ↦
      heteroMatrixT n lam mu (q, Fin.succ a) idx * v idx.1 idx.2) =
        fun idx : PermState n × Fin (n + 1) ↦
          if idx = (q, Fin.succ a) then (∑ l : Fin n, lam (q l)) * v idx.1 idx.2 else 0 := by
    ext ⟨p, k⟩; dsimp [heteroMatrixT]; rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ha))]
    have heq : (q = p ∧ k = Fin.succ a) ↔ ((p, k) = (q, Fin.succ a)) := by
      rw [Prod.mk.injEq, eq_comm, @eq_comm _ k]
    rw [ite_mul, zero_mul]; exact if_congr heq rfl rfl
  rw [hterm]; simp

theorem mulVec_heteroMatrixT_succ_pos (n : ℕ) (lam mu : Fin n → ℝ)
    (v : PermState n → Fin (n + 1) → ℝ) (q : PermState n) (a : Fin n) (ha : 1 ≤ a.val) :
    Matrix.mulVec (heteroMatrixT n lam mu) (fun idx ↦ v idx.1 idx.2) (q, Fin.succ a) =
      ((∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ 1 ≤ l.val), lam (q l)) +
        ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), mu (q l)) * v q (Fin.succ a) -
      (∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b < a), mu (q b) * v q (Fin.succ b)) -
      heteroFirstRate lam q * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val),
          v (permHInv j q) (Fin.succ (heteroShiftIndex a j)) := by
  have ha0 : a.val ≠ 0 := by omega
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : PermState n ↦ q = p)
    (fun p ↦ ∑ k : Fin (n + 1), heteroMatrixT n lam mu (q, Fin.succ a) (p, k) * v p k)]
  have hdiag : (∑ p ∈ Finset.univ.filter (fun p : PermState n ↦ q = p),
      ∑ k : Fin (n + 1), heteroMatrixT n lam mu (q, Fin.succ a) (p, k) * v p k) =
        ((∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ 1 ≤ l.val), lam (q l)) +
          ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), mu (q l)) * v q (Fin.succ a) -
        ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b < a), mu (q b) * v q (Fin.succ b) := by
    rw [Finset.sum_filter]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Fin.sum_univ_succ]
    have h0 : heteroMatrixT n lam mu (q, Fin.succ a) (q, 0) = 0 := by
      dsimp [heteroMatrixT]
      have hne0 : ¬ (q = q ∧ (0 : Fin (n + 1)) = Fin.succ a) := fun h ↦ Fin.succ_ne_zero a h.2.symm
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ha0 h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hne0 h))]; simp
    rw [h0, zero_mul, zero_add,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin n ↦ b = a)
        (fun b ↦ heteroMatrixT n lam mu (q, Fin.succ a) (q, Fin.succ b) * v q (Fin.succ b))]
    have hba : (∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b = a),
        heteroMatrixT n lam mu (q, Fin.succ a) (q, Fin.succ b) * v q (Fin.succ b)) =
          ((∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ 1 ≤ l.val), lam (q l)) +
            ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), mu (q l)) * v q (Fin.succ a) := by
      rw [Finset.sum_filter]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp [heteroMatrixT]; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ha0 h))]; simp
    have hbne : (∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ ¬ b = a),
        heteroMatrixT n lam mu (q, Fin.succ a) (q, Fin.succ b) * v q (Fin.succ b)) =
          -∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b < a), mu (q b) * v q (Fin.succ b) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp [heteroMatrixT]; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ha0 h))]
      simp only [true_and, Fin.succ_inj, ↓reduceIte]
      split_ifs with h1 h2 <;> first | (ring; done) | exact False.elim ((ne_of_lt h2) h1)
    rw [hba, hbne]; ring
  have hoff : (∑ p ∈ Finset.univ.filter (fun p : PermState n ↦ ¬ q = p),
      ∑ k : Fin (n + 1), heteroMatrixT n lam mu (q, Fin.succ a) (p, k) * v p k) =
        -heteroFirstRate lam q * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val),
            v (permHInv j q) (Fin.succ (heteroShiftIndex a j)) := by
    have hinner : ∀ p ∈ Finset.univ.filter (fun p : PermState n ↦ ¬ q = p),
        (∑ k : Fin (n + 1), heteroMatrixT n lam mu (q, Fin.succ a) (p, k) * v p k) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ q = permH j p),
            (-heteroFirstRate lam q) * v p (Fin.succ (heteroShiftIndex a j)) := by
      intro p hp; have hne : ¬ q = p := (Finset.mem_filter.mp hp).2
      have hstep : ∀ k : Fin (n + 1), heteroMatrixT n lam mu (q, Fin.succ a) (p, k) * v p k =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val ∧ q = permH j p),
              if k = Fin.succ (heteroShiftIndex a j) then
                (-heteroFirstRate lam q) * v p k else 0 := by
        intro k; dsimp [heteroMatrixT]; have hnot1 : ¬ (q = p ∧ k = Fin.succ a) := fun h ↦ hne h.1
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ha0 h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot1 h)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)),
          Finset.sum_mul, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> first | rfl | tauto
      simp_rw [hstep]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [Finset.sum_congr rfl hinner, sum_offDiag_permH q
        (fun p j ↦ (-heteroFirstRate lam q) * v p (Fin.succ (heteroShiftIndex a j))),
      ← Finset.mul_sum]
  rw [hdiag, hoff]; ring

/-- The reordered heterogeneous SHS transition equations hold if and only if `T \mathbf{v} =
\boldsymbol{\pi}`. -/
theorem isHeteroGeneralEqSolution_iff_mulVec_heteroMatrixT (n : ℕ) (lam mu : Fin n → ℝ)
    (v : PermState n → Fin (n + 1) → ℝ) : IsHeteroGeneralEqSolution n lam mu v ↔
      Matrix.mulVec (heteroMatrixT n lam mu) (fun idx ↦ v idx.1 idx.2) = heteroPiVec n lam := by
  rw [funext_iff, Prod.forall, isHeteroGeneralEqSolution_def]
  refine forall_congr' fun q ↦ forall_congr' fun i ↦ ?_
  induction i using Fin.cases with
  | zero =>
    rw [mulVec_heteroMatrixT_zero, heteroPiVec_apply]; dsimp
    rw [sum_incomingPermSet q (fun p ↦ v p 0), sum_fin_split_zero_pos (fun j ↦ v (permHInv j q) 0),
      sum_fin_split_zero_pos (fun j ↦ lam (q j)), sum_filter_val_zero_lam lam q]
    have hz : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val = 0), v (permHInv j q) 0) =
        v q 0 * ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val = 0), (1 : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [permHInv_of_val_zero q (Finset.mem_filter.mp hj).2, mul_one]
    rw [hz]; constructor <;> (intro h; linarith)
  | succ a =>
    by_cases ha : a.val = 0
    · rw [mulVec_heteroMatrixT_succ_zero n lam mu v q a ha, heteroPiVec_apply]; dsimp
      rw [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' ha))]
      have hmu : (∑ l : Fin n, mu (q l) * v q (Fin.succ (if a < l then a else l))) =
          v q (Fin.succ a) * ∑ l : Fin n, mu (q l) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hmin : (if a < l then a else l) = a := by
          apply Fin.ext; split_ifs with hlt
          · rfl
          · change ¬ a.val < l.val at hlt; omega
        rw [hmin, mul_comm]
      rw [hmu]; constructor <;> (intro h; linarith)
    · have ha1 : 1 ≤ a.val := by omega
      rw [mulVec_heteroMatrixT_succ_pos n lam mu v q a ha1, heteroPiVec_apply]; dsimp
      rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (ha h')),
        sum_incomingPermSet q (fun p ↦ v p (Fin.succ (p.symm (q a))))]
      have hshift : (∑ j : Fin n, v (permHInv j q) (Fin.succ ((permHInv j q).symm (q a)))) =
            (v q (Fin.succ a) * ∑ _j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val = 0), (1 : ℝ)) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 1 ≤ j.val),
              v (permHInv j q) (Fin.succ (heteroShiftIndex a j)) := by
        simp_rw [permHInv_symm_apply q a _ ha1]
        rw [sum_fin_split_zero_pos
          (fun j ↦ v (permHInv j q) (Fin.succ (heteroShiftIndex a j)))]
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj0 : j.val = 0 := (Finset.mem_filter.mp hj).2
        rw [permHInv_of_val_zero q hj0, heteroShiftIndex_of_val_zero a j ha1 hj0, mul_one]
      have hmu_split : (∑ l : Fin n, mu (q l)) =
          (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), mu (q l)) +
          (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ ¬ l < a), mu (q l)) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n ↦ l < a)
          (fun l ↦ mu (q l))).symm
      have hmu_rhs : (∑ l : Fin n, mu (q l) * v q (Fin.succ (if a < l then a else l))) =
          (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l < a), mu (q l) * v q (Fin.succ l)) +
          v q (Fin.succ a) * ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ ¬ l < a), mu (q l) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin n ↦ l < a)
          (fun l ↦ mu (q l) * v q (Fin.succ (if a < l then a else l)))]; congr 1
        · refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hnot : ¬ a < l := not_lt_of_gt (Finset.mem_filter.mp hl).2
          rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (hnot h'))]
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hge : ¬ l.val < a.val := (Finset.mem_filter.mp hl).2
          have hmin : (if a < l then a else l) = a := by
            apply Fin.ext; split_ifs with hlt
            · rfl
            · change ¬ a.val < l.val at hlt; omega
          rw [hmin, mul_comm]
      rw [hshift, hmu_split, hmu_rhs, sum_fin_split_zero_pos (fun j ↦ lam (q j)),
        sum_filter_val_zero_lam lam q]; constructor <;> (intro h; linarith)

end Papers.arxiv_2106_07247

end
