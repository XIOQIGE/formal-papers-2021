module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel V. Khrapov, "Disorder solutions for
   the free energy of the Ising-like models", arXiv:2103.08425 (v1),
   https://arxiv.org/abs/2103.08425. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08425.NumericalBounds

/-!
# $\nu$-Dimensional Generalized ANNNI Disorder Models (Section 5)

This module formalizes Section 5 (``) of `arXiv:2103.08425v1` under standard
Lean axioms:
1. The $\nu$-dimensional generalized ANNNI support $\mathcal{A}_\nu = \{0, 1, 2\} \times
   \{0, 1\}^{\nu - 1}$ (`annniSupport`) of rank $r = 2^\nu + 2^{\nu - 1} - 1 = 3 \cdot
   2^{\nu - 1} - 1$, together with `annniSupport_eq_set` and $i_{\max} < L$.
2. Exact characterization of $\Phi(\mathcal{A}_\nu)$ as the $2^\nu$ indices $k$ with
   $k \bmod 3 \ne 2$ when $2 \le \nu \implies 4 \le L_0$ (`annniSupport_phiSet`,
   `annniSupport_phiSet_card`, `annniPhiEquiv`).
3. Eigenvector profile specialization (`annniProfile`), general disorder free-energy theorems
   (`annni_eigenvector_eq`, `annni_perronRoot_eq`, `annni_tendsto_freeEnergy`), and spin-reversal
   symmetric reductions (`annni_even_odd_eq_zero`, `annni_even_isEvenSpinCoupling`,
   `annni_even_eq_half_sum`).
4. Concrete non-vacuity instantiation on $\nu = 2, L = (4, 2)$ (`annni_2D_nonvacuity`).

## Main declarations

- `Papers.arxiv_2103_08425.annniPos`, `Papers.arxiv_2103_08425.annniSupport`,
  `Papers.arxiv_2103_08425.annniSupport_eq_set`, `Papers.arxiv_2103_08425.annniSupport_phiSet`,
  `Papers.arxiv_2103_08425.annniSupport_phiSet_card`,
  `Papers.arxiv_2103_08425.annniProfile`: generalized ANNNI support and profile parametrization.
- `Papers.arxiv_2103_08425.annni_eigenvector_eq`,
  `Papers.arxiv_2103_08425.annni_perronRoot_eq`,
  `Papers.arxiv_2103_08425.annni_tendsto_freeEnergy`,
  `Papers.arxiv_2103_08425.annni_even_odd_eq_zero`,
  `Papers.arxiv_2103_08425.annni_even_eq_half_sum`: Section 5 disorder theorems.
- `Papers.arxiv_2103_08425.annni_2D_nonvacuity`: concrete non-vacuity check on
  $\nu = 2, L = (4, 2)$.

## Source correspondence

In `main.tex` (`arXiv:2103.08425v1`):
- ``--``: `annniSupport`, `annniSupport_eq_set`,
  `annniSupport_phiSet`, `annniProfile`, `annni_eigenvector_eq`, `annni_perronRoot_eq`,
  `annni_tendsto_freeEnergy`, `annni_even_odd_eq_zero`, `annni_even_eq_half_sum`.

## Formalization Notes

None for Section 5; note that for $\nu \ge 2$, the characterization
$|\Phi(\mathcal{A}_\nu)| = 2^\nu$ (``) requires $L_1 \ge 4$ (i.e.
`4 ≤ L ⟨0, hν⟩`), since at $L_1 = 3$ the boundary point $\omega^2 = \tau^2$ would satisfy
$\omega^3 = \tau^{L_1} = \tau^3 = \omega^2 + 1$.
-/

public section

namespace Papers.arxiv_2103_08425

open Finset Filter Matrix ProbabilityTheory
open scoped BigOperators Topology

/-! ### 1. $\nu$-Dimensional generalized ANNNI support $\mathcal{A}_\nu$ (``) -/

section AnnniModel

private lemma pow_two_add_sub_one_eq {ν : ℕ} (hν : 1 ≤ ν) :
    2 ^ ν + 2 ^ (ν - 1) = 3 * 2 ^ (ν - 1) := by
  have hpow : 2 ^ ν = 2 * 2 ^ (ν - 1) := by
    conv_lhs => rw [show ν = ν - 1 + 1 by omega, pow_succ']
  omega

private def annniTailSum (m : ℕ) (M : Fin m → ℕ) (n : ℕ) : ℕ :=
  ∑ i : Fin m, if (n / 2 ^ i.1) % 2 = 1 then latticeStride M i else 0

private lemma latticeStride_finSucc_annni {m : ℕ} (M : Fin (m + 1) → ℕ) (i : Fin m) :
    latticeStride M i.succ = M 0 * latticeStride (fun j ↦ M j.succ) i := by
  rw [latticeStride_def, latticeStride_def, Finset.prod_filter, Finset.prod_filter,
    Fin.prod_univ_succ]
  simp only [Fin.succ_pos, ↓reduceIte]
  congr 1
  refine prod_congr rfl fun j _ ↦ ?_
  simp [Fin.succ_lt_succ_iff]

private lemma annniTailSum_succ {m : ℕ} (M : Fin (m + 1) → ℕ) (n : ℕ) :
    annniTailSum (m + 1) M n =
      n % 2 + M 0 * annniTailSum m (fun j ↦ M j.succ) (n / 2) := by
  rw [annniTailSum, Fin.sum_univ_succ, annniTailSum, mul_sum]
  have h0 : (if (n / 2 ^ (0 : Fin (m + 1)).1) % 2 = 1 then latticeStride M 0 else 0) =
      n % 2 := by
    simp only [Fin.val_zero, pow_zero, Nat.div_one, latticeStride_zero]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
  have htail :
      (∑ i : Fin m,
        if (n / 2 ^ i.succ.1) % 2 = 1 then latticeStride M i.succ else 0) =
      ∑ i : Fin m,
        M 0 * (if (n / 2 / 2 ^ i.1) % 2 = 1 then
          latticeStride (fun j ↦ M j.succ) i else 0) := by
    refine sum_congr rfl fun i _ ↦ ?_
    have hdiv : n / 2 ^ i.succ.1 = n / 2 / 2 ^ i.1 := by
      rw [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
    rw [hdiv, latticeStride_finSucc_annni]
    split_ifs <;> ring
  rw [h0, htail]

private lemma annniTailSum_strictMono {m : ℕ} (M : Fin m → ℕ) (hM : ∀ i, 2 ≤ M i)
    {a b : ℕ} (hab : a < b) (hb : b < 2 ^ m) :
    annniTailSum m M a < annniTailSum m M b := by
  induction m generalizing a b with
  | zero => simp at hb; omega
  | succ m ih =>
    rw [annniTailSum_succ, annniTailSum_succ]
    have hb_div : b / 2 < 2 ^ m := by rw [pow_succ'] at hb; omega
    have hM' : ∀ j : Fin m, 2 ≤ M j.succ := fun j ↦ hM j.succ
    rcases Nat.lt_or_eq_of_le (Nat.div_le_div_right hab.le (c := 2)) with hdiv_lt | hdiv_eq
    · have hih := ih (fun j ↦ M j.succ) hM' hdiv_lt hb_div
      have hM0 : 2 ≤ M 0 := hM 0
      calc a % 2 + M 0 * annniTailSum m (fun j ↦ M j.succ) (a / 2)
          < M 0 + M 0 * annniTailSum m (fun j ↦ M j.succ) (a / 2) := by omega
        _ = M 0 * (annniTailSum m (fun j ↦ M j.succ) (a / 2) + 1) := by ring
        _ ≤ M 0 * annniTailSum m (fun j ↦ M j.succ) (b / 2) := Nat.mul_le_mul_left _ hih
        _ ≤ b % 2 + M 0 * annniTailSum m (fun j ↦ M j.succ) (b / 2) := Nat.le_add_left _ _
    · have hmod_lt : a % 2 < b % 2 := by omega
      rw [hdiv_eq]; omega

private lemma annniTailSum_all_ones (m : ℕ) (M : Fin m → ℕ) :
    annniTailSum m M (2 ^ m - 1) = ∑ i : Fin m, latticeStride M i := by
  induction m with
  | zero => simp [annniTailSum]
  | succ m ih =>
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 Nat.zero_lt_two
    have hmod : (2 ^ (m + 1) - 1) % 2 = 1 := by
      have : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by rw [pow_succ']; omega
      omega
    have hdiv : (2 ^ (m + 1) - 1) / 2 = 2 ^ m - 1 := by
      have : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by rw [pow_succ']; omega
      omega
    rw [annniTailSum_succ, hmod, hdiv, ih (fun j ↦ M j.succ), mul_sum, Fin.sum_univ_succ,
      latticeStride_zero]
    congr 1
    refine sum_congr rfl fun j _ ↦ ?_
    exact (latticeStride_finSucc_annni M j).symm

/-- Mixed-radix lattice offset for the $k$-th vertex of the $\nu$-dimensional generalized ANNNI
support $\mathcal{A}_\nu = \{0, 1, 2\} \times \{0, 1\}^{\nu - 1}$: $t_1 = k \bmod 3$ and
$t_{j+2} = \lfloor \lfloor k / 3 \rfloor / 2^j \rfloor_2$. -/
def annniPos (ν : ℕ) (L : Fin ν → ℕ) (k : ℕ) : ℕ :=
  k % 3 +
    ∑ i : Fin (ν - 1),
      if ((k / 3) / 2 ^ i.1) % 2 = 1 then latticeStride L ⟨i.1 + 1, by omega⟩ else 0

lemma annniPos_def (ν : ℕ) (L : Fin ν → ℕ) (k : ℕ) :
    annniPos ν L k = k % 3 +
      ∑ i : Fin (ν - 1),
        if ((k / 3) / 2 ^ i.1) % 2 = 1 then latticeStride L ⟨i.1 + 1, by omega⟩ else 0 := by
  rw [annniPos]

private lemma sum_fin_sub_one_eq {m : ℕ} (f : ℕ → ℕ) :
    (∑ i : Fin (m + 1 - 1), f i.1) = ∑ i : Fin m, f i.1 :=
  Fintype.sum_equiv (finCongr (Nat.add_sub_cancel m 1)) _ _ (fun _ ↦ rfl)

private lemma annniPos_eq_tail {m : ℕ} (L : Fin (m + 1) → ℕ) (k : ℕ) :
    annniPos (m + 1) L k =
      k % 3 + L 0 * annniTailSum m (fun j : Fin m ↦ L j.succ) (k / 3) := by
  rw [annniPos_def, annniTailSum, mul_sum]
  congr 1
  have hcast :
      (∑ i : Fin (m + 1 - 1),
        if ((k / 3) / 2 ^ i.1) % 2 = 1 then latticeStride L ⟨i.1 + 1, by omega⟩ else 0) =
      ∑ i : Fin m,
        if ((k / 3) / 2 ^ i.1) % 2 = 1 then latticeStride L i.succ else 0 := by
    refine Fintype.sum_equiv (finCongr (Nat.add_sub_cancel m 1)) _ _ (fun i ↦ ?_)
    have hidx : (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) = (finCongr (Nat.add_sub_cancel m 1) i).succ :=
      Fin.ext rfl
    simp [hidx]
  rw [hcast]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [latticeStride_finSucc_annni]
  split_ifs <;> ring

lemma annniPos_zero (ν : ℕ) (L : Fin ν → ℕ) : annniPos ν L 0 = 0 := by
  simp [annniPos_def]

lemma annniPos_last {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ) :
    annniPos ν L (2 ^ ν + 2 ^ (ν - 1) - 1) =
      2 + ∑ i : Fin (ν - 1), latticeStride L ⟨i.1 + 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hν
  have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 Nat.zero_lt_two
  have hsum : 2 ^ (m + 1) + 2 ^ (m + 1 - 1) - 1 = 3 * (2 ^ m - 1) + 2 := by
    rw [Nat.add_sub_cancel, pow_succ']; omega
  rw [annniPos_eq_tail L, hsum]
  have hmod : (3 * (2 ^ m - 1) + 2) % 3 = 2 := by omega
  have hdiv : (3 * (2 ^ m - 1) + 2) / 3 = 2 ^ m - 1 := by omega
  rw [hmod, hdiv, annniTailSum_all_ones, mul_sum]
  congr 1
  symm
  refine Fintype.sum_equiv (finCongr (Nat.add_sub_cancel m 1)) _ _ (fun i ↦ ?_)
  have hidx : (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) = (finCongr (Nat.add_sub_cancel m 1) i).succ :=
    Fin.ext rfl
  rw [hidx, latticeStride_finSucc_annni]

lemma annniPos_strictMono {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL0 : 3 ≤ L ⟨0, hν⟩) (hL : ∀ i, 2 ≤ L i)
    {a b : ℕ} (hab : a < b) (hb : b < 2 ^ ν + 2 ^ (ν - 1)) :
    annniPos ν L a < annniPos ν L b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hν
  have hb3 : b < 3 * 2 ^ m := by
    have hpow : 2 ^ (m + 1) + 2 ^ (m + 1 - 1) = 3 * 2 ^ m := by
      rw [Nat.add_sub_cancel, pow_succ']; ring
    omega
  rw [annniPos_eq_tail L, annniPos_eq_tail L]
  have hb_div : b / 3 < 2 ^ m := by omega
  rcases Nat.lt_or_eq_of_le (Nat.div_le_div_right hab.le (c := 3)) with hdiv_lt | hdiv_eq
  · have htail := annniTailSum_strictMono (fun j : Fin m ↦ L j.succ)
      (fun j ↦ hL j.succ) hdiv_lt hb_div
    have hL0' : 3 ≤ L 0 := hL0
    calc a % 3 + L 0 * annniTailSum m (fun j ↦ L j.succ) (a / 3)
        < L 0 + L 0 * annniTailSum m (fun j ↦ L j.succ) (a / 3) := by omega
      _ = L 0 * (annniTailSum m (fun j ↦ L j.succ) (a / 3) + 1) := by ring
      _ ≤ L 0 * annniTailSum m (fun j ↦ L j.succ) (b / 3) := Nat.mul_le_mul_left _ htail
      _ ≤ b % 3 + L 0 * annniTailSum m (fun j ↦ L j.succ) (b / 3) := Nat.le_add_left _ _
  · have hmod_lt : a % 3 < b % 3 := by omega
    rw [hdiv_eq]; omega

private lemma annniPos_lt_latticeSize {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL0 : 3 ≤ L ⟨0, hν⟩) (hL : ∀ i, 2 ≤ L i) (k : ℕ) :
    annniPos ν L k < latticeSize L := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hν
  have hLpos : ∀ i, 0 < L i := fun i ↦ Nat.lt_of_lt_of_le Nat.zero_lt_two (hL i)
  let t : ∀ i : Fin (m + 1), Fin (L i) := fun i ↦
    Fin.cases ⟨k % 3, by have : 3 ≤ L 0 := hL0; omega⟩
      (fun j ↦ ⟨((k / 3) / 2 ^ j.1) % 2,
        Nat.lt_of_lt_of_le (Nat.mod_lt _ Nat.zero_lt_two) (hL j.succ)⟩) i
  have hidx : (latticeIdx L hLpos t).1 = annniPos (m + 1) L k := by
    rw [latticeIdx_apply, annniPos_def, Fin.sum_univ_succ]
    have h0 : (t 0).1 * latticeStride L 0 = k % 3 := by simp [t, latticeStride_zero]
    rw [h0]
    congr 1
    symm
    refine Fintype.sum_equiv (finCongr (Nat.add_sub_cancel m 1)) _ _ (fun i ↦ ?_)
    have hidx' : (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) = (finCongr (Nat.add_sub_cancel m 1) i).succ :=
      Fin.ext rfl
    have htv : (t (finCongr (Nat.add_sub_cancel m 1) i).succ).1 =
        ((k / 3) / 2 ^ i.1) % 2 := by
      simp [t]
    rw [hidx', htv]
    rcases Nat.mod_two_eq_zero_or_one ((k / 3) / 2 ^ i.1) with h | h <;> simp [h]
  rw [← hidx]
  exact (latticeIdx L hLpos t).isLt

/-- Hamiltonian support $\mathcal{A}_\nu = \{0, 1, 2\} \times \{0, 1\}^{\nu - 1}$ for the
$\nu$-dimensional generalized ANNNI model (``), of rank
$r = 2^\nu + 2^{\nu - 1} - 1$. -/
def annniSupport {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL0 : 3 ≤ L ⟨0, hν⟩) (hL : ∀ i, 2 ≤ L i) :
    Support (2 ^ ν + 2 ^ (ν - 1) - 1) where
  iMax := 2 + ∑ i : Fin (ν - 1), latticeStride L ⟨i.1 + 1, by omega⟩
  pos k := annniPos ν L k.1
  strictMono_pos a b hab := annniPos_strictMono hν L hL0 hL hab (by
    have hpow : 1 ≤ 2 ^ (ν - 1) := Nat.one_le_pow (ν - 1) 2 Nat.zero_lt_two
    have hsum : 1 ≤ 2 ^ ν + 2 ^ (ν - 1) := by rw [pow_two_add_sub_one_eq hν]; omega
    have hb := b.isLt; omega)
  pos_zero := annniPos_zero ν L
  pos_last := by
    have hpow : 1 ≤ 2 ^ (ν - 1) := Nat.one_le_pow (ν - 1) 2 Nat.zero_lt_two
    have hsum : 1 ≤ 2 ^ ν + 2 ^ (ν - 1) := by rw [pow_two_add_sub_one_eq hν]; omega
    change annniPos ν L (Fin.last (2 ^ ν + 2 ^ (ν - 1) - 1)).1 = _
    rw [Fin.val_last]
    exact annniPos_last hν L

lemma annniSupport_iMax_def {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL0 : 3 ≤ L ⟨0, hν⟩) (hL : ∀ i, 2 ≤ L i) :
    (annniSupport hν L hL0 hL).iMax =
      2 + ∑ i : Fin (ν - 1), latticeStride L ⟨i.1 + 1, by omega⟩ := by
  rw [annniSupport]

lemma annniSupport_pos_apply {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL0 : 3 ≤ L ⟨0, hν⟩) (hL : ∀ i, 2 ≤ L i) (k : Fin (2 ^ ν + 2 ^ (ν - 1) - 1 + 1)) :
    (annniSupport hν L hL0 hL).pos k = annniPos ν L k.1 := by
  rw [annniSupport]

lemma annniSupport_iMax_lt {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL0 : 3 ≤ L ⟨0, hν⟩) (hL : ∀ i, 2 ≤ L i) :
    (annniSupport hν L hL0 hL).iMax < latticeSize L := by
  rw [← (annniSupport hν L hL0 hL).pos_last, annniSupport_pos_apply]
  exact annniPos_lt_latticeSize hν L hL0 hL _

private lemma binaryTail_encode_lt_and_bits :
    ∀ (m : ℕ) (M : Fin m → ℕ) (t : ∀ j : Fin m, Fin (M j)),
      (∀ j, (t j).1 ≤ 1) →
      (∑ j : Fin m, (t j).1 * 2 ^ j.1) < 2 ^ m ∧
        ∀ j : Fin m, ((∑ k : Fin m, (t k).1 * 2 ^ k.1) / 2 ^ j.1) % 2 = (t j).1
  | 0, _, _, _ => ⟨by norm_num, fun j ↦ Fin.elim0 j⟩
  | m + 1, M, t, ht => by
    have ih := binaryTail_encode_lt_and_bits m (fun j ↦ M j.succ) (fun j ↦ t j.succ)
      (fun j ↦ ht j.succ)
    have hsum : (∑ j : Fin (m + 1), (t j).1 * 2 ^ j.1) =
        (t 0).1 + 2 * ∑ j : Fin m, (t j.succ).1 * 2 ^ j.1 := by
      rw [Fin.sum_univ_succ, mul_sum]
      have h0 : (t 0).1 * 2 ^ (0 : Fin (m + 1)).1 = (t 0).1 := by simp
      rw [h0]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_succ, pow_succ']; ring
    have ht0 : (t 0).1 ≤ 1 := ht 0
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [hsum, pow_succ']; omega
    · refine Fin.cases ?_ (fun k ↦ ?_) j
      · rw [hsum]; simp only [Fin.val_zero, pow_zero, Nat.div_one]; omega
      · rw [hsum, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
        have hdiv2 : ((t 0).1 + 2 * ∑ r : Fin m, (t r.succ).1 * 2 ^ r.1) / 2 =
            ∑ r : Fin m, (t r.succ).1 * 2 ^ r.1 := by omega
        rw [hdiv2]; exact ih.2 k

/-- Equivalence between `annniSupport` and the generalized ANNNI set
$\mathcal{A}_\nu = \{t \in \mathcal{L}_\nu \mid t_1 \in \{0,1,2\},\; t_i \in \{0,1\}\ (i \ge 2)\}$
(``). -/
theorem annniSupport_eq_set {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL0 : 3 ≤ L ⟨0, hν⟩) (hL : ∀ i, 2 ≤ L i) (t : ∀ i : Fin ν, Fin (L i)) :
    (∃ k : Fin (2 ^ ν + 2 ^ (ν - 1) - 1 + 1),
        (annniSupport hν L hL0 hL).pos k =
          (latticeIdx L (fun i ↦ Nat.lt_of_lt_of_le Nat.zero_lt_two (hL i)) t).1) ↔
      (t ⟨0, hν⟩).1 ≤ 2 ∧ ∀ i : Fin ν, i ≠ ⟨0, hν⟩ → (t i).1 ≤ 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hν
  have hLpos : ∀ i, 0 < L i := fun i ↦ Nat.lt_of_lt_of_le Nat.zero_lt_two (hL i)
  constructor
  · rintro ⟨k, hk⟩
    let s : ∀ i : Fin (m + 1), Fin (L i) := fun i ↦
      Fin.cases ⟨k.1 % 3, by have : 3 ≤ L 0 := hL0; omega⟩
        (fun j ↦ ⟨((k.1 / 3) / 2 ^ j.1) % 2,
          Nat.lt_of_lt_of_le (Nat.mod_lt _ Nat.zero_lt_two) (hL j.succ)⟩) i
    have hs_eq : (latticeIdx L hLpos s).1 = (annniSupport hν L hL0 hL).pos k := by
      rw [latticeIdx_apply, annniSupport_pos_apply, annniPos_def, Fin.sum_univ_succ]
      have h0 : (s 0).1 * latticeStride L 0 = k.1 % 3 := by simp [s, latticeStride_zero]
      rw [h0]
      congr 1
      symm
      refine Fintype.sum_equiv (finCongr (Nat.add_sub_cancel m 1)) _ _ (fun i ↦ ?_)
      have hidx' : (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) =
          (finCongr (Nat.add_sub_cancel m 1) i).succ := Fin.ext rfl
      have hsv : (s (finCongr (Nat.add_sub_cancel m 1) i).succ).1 =
          ((k.1 / 3) / 2 ^ i.1) % 2 := by simp [s]
      rw [hidx', hsv]
      rcases Nat.mod_two_eq_zero_or_one ((k.1 / 3) / 2 ^ i.1) with h | h <;> simp [h]
    have hst : s = t := (latticeIdx L hLpos).injective (Fin.ext (hs_eq.trans hk))
    rw [← hst]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · have hs0 : s ⟨0, hν⟩ = ⟨k.1 % 3, by have : 3 ≤ L 0 := hL0; omega⟩ := rfl
      rw [hs0]; exact Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
    · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · exact absurd rfl hi
      · exact Nat.le_of_lt_succ (Nat.mod_lt _ Nat.zero_lt_two)
  · rintro ⟨ht0, ht⟩
    have hbin := binaryTail_encode_lt_and_bits m (fun j ↦ L j.succ) (fun j ↦ t j.succ)
      (fun j ↦ ht j.succ (Fin.succ_ne_zero j))
    let q := ∑ j : Fin m, (t j.succ).1 * 2 ^ j.1
    let kNat := (t 0).1 + 3 * q
    have hk3 : kNat < 3 * 2 ^ m := by
      have hq : q < 2 ^ m := hbin.1
      have ht0' : (t 0).1 ≤ 2 := ht0
      dsimp [kNat]; omega
    have hk_lt : kNat < 2 ^ (m + 1) + 2 ^ (m + 1 - 1) := by
      have h3 : 2 ^ (m + 1) + 2 ^ (m + 1 - 1) = 3 * 2 ^ m := by
        rw [Nat.add_sub_cancel, pow_succ']; ring
      omega
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 Nat.zero_lt_two
    have hsum : 1 ≤ 2 ^ (m + 1) + 2 ^ (m + 1 - 1) := by rw [Nat.add_sub_cancel, pow_succ']; omega
    let k : Fin (2 ^ (m + 1) + 2 ^ (m + 1 - 1) - 1 + 1) := ⟨kNat, by omega⟩
    refine ⟨k, ?_⟩
    rw [annniSupport_pos_apply, annniPos_def, latticeIdx_apply, Fin.sum_univ_succ]
    have hmod : kNat % 3 = (t 0).1 := by
      have ht0' : (t 0).1 ≤ 2 := ht0
      dsimp [kNat]; omega
    have hdiv : kNat / 3 = q := by
      have ht0' : (t 0).1 ≤ 2 := ht0
      dsimp [kNat]; omega
    have h0_eq : k.1 % 3 = (t 0).1 * latticeStride L 0 := by
      change kNat % 3 = _
      rw [hmod, latticeStride_zero, mul_one]
    rw [h0_eq]
    congr 1
    refine Fintype.sum_equiv (finCongr (Nat.add_sub_cancel m 1)) _ _ (fun i ↦ ?_)
    have hidx' : (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) =
        (finCongr (Nat.add_sub_cancel m 1) i).succ := Fin.ext rfl
    change (if ((kNat / 3) / 2 ^ i.1) % 2 = 1 then latticeStride L ⟨i.1 + 1, by omega⟩ else 0) =
      (t (finCongr (Nat.add_sub_cancel m 1) i).succ).1 *
        latticeStride L (finCongr (Nat.add_sub_cancel m 1) i).succ
    rw [hidx', hdiv]
    have hbit : (q / 2 ^ (finCongr (Nat.add_sub_cancel m 1) i).1) % 2 =
        (t (finCongr (Nat.add_sub_cancel m 1) i).succ).1 :=
      hbin.2 (finCongr (Nat.add_sub_cancel m 1) i)
    simp only [finCongr_apply, Fin.val_cast] at hbit ⊢
    rw [hbit]
    have htj : (t (finCongr (Nat.add_sub_cancel m 1) i).succ).1 ≤ 1 :=
      ht _ (Fin.succ_ne_zero _)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp htj with hval | hval <;> simp [hval]

/-- Exact characterization of $\Phi(\mathcal{A}_\nu)$ (``): when $2 \le \nu
\implies 4 \le L_0$, the shift-interior indices are precisely $\{k < r \mid k \bmod 3 \ne 2\}$. -/
theorem annniSupport_phiSet {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL0 : 3 ≤ L ⟨0, hν⟩) (hL04 : 2 ≤ ν → 4 ≤ L ⟨0, hν⟩) (hL : ∀ i, 2 ≤ L i)
    (k : Fin (2 ^ ν + 2 ^ (ν - 1) - 1)) :
    k ∈ (annniSupport hν L hL0 hL).phiSet ↔ k.1 % 3 ≠ 2 := by
  have hk_lt_orig : k.1 < 3 * 2 ^ (ν - 1) - 1 := by
    have hpow := pow_two_add_sub_one_eq hν
    have hk := k.isLt
    omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hν
  rw [Support.mem_phiSet_iff, annniSupport_pos_apply, annniSupport_pos_apply,
    annniPos_eq_tail L, annniPos_eq_tail L]
  simp only [Fin.val_succ, Fin.val_castSucc]
  constructor
  · intro h hmod2
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hlt : k.1 < 2 := by simpa using hk_lt_orig
      omega
    · have hL4 : 4 ≤ L 0 := hL04 (by omega)
      have hk_lt : k.1 < 3 * 2 ^ m - 1 := by
        simpa [Nat.add_sub_cancel] using hk_lt_orig
      have hk_div : k.1 / 3 + 1 < 2 ^ m := by omega
      have hmono := annniTailSum_strictMono (fun j : Fin m ↦ L j.succ)
        (fun j ↦ hL j.succ) (Nat.lt_add_one (k.1 / 3)) hk_div
      have hmod1 : (k.1 + 1) % 3 = 0 := by omega
      have hdiv1 : (k.1 + 1) / 3 = k.1 / 3 + 1 := by omega
      rw [hmod1, hdiv1, hmod2] at h
      have hmul : L 0 * annniTailSum m (fun j ↦ L j.succ) (k.1 / 3) + L 0 ≤
          L 0 * annniTailSum m (fun j ↦ L j.succ) (k.1 / 3 + 1) := by
        have hmul0 := Nat.mul_le_mul_left (L 0) hmono
        rwa [Nat.mul_succ] at hmul0
      omega
  · intro hne2
    have hmod_lt : k.1 % 3 < 2 := by omega
    have hmod1 : (k.1 + 1) % 3 = k.1 % 3 + 1 := by omega
    have hdiv1 : (k.1 + 1) / 3 = k.1 / 3 := by omega
    rw [hmod1, hdiv1]
    ring

/-- Bijection between $\Phi(\mathcal{A}_\nu)$ and $\mathrm{Fin}(2^\nu)$ indexing
$\phi^1, \dots, \phi^{2^\nu}$ via $m \mapsto \omega^{3 \lfloor m/2 \rfloor + (m \bmod 2)}$
(``). -/
def annniPhiEquiv {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL0 : 3 ≤ L ⟨0, hν⟩) (hL04 : 2 ≤ ν → 4 ≤ L ⟨0, hν⟩) (hL : ∀ i, 2 ≤ L i) :
    (annniSupport hν L hL0 hL).phiSubtype ≃ Fin (2 ^ ν) where
  toFun φ := ⟨2 * (φ.1.1 / 3) + φ.1.1 % 3, by
    have hne2 : φ.1.1 % 3 ≠ 2 := (annniSupport_phiSet hν L hL0 hL04 hL φ.1).mp φ.2
    have hpow3 := pow_two_add_sub_one_eq hν
    have hlt : φ.1.1 < 3 * 2 ^ (ν - 1) - 1 := by
      have h := φ.1.isLt; omega
    have hpow : 2 ^ ν = 2 * 2 ^ (ν - 1) := by
      conv_lhs => rw [show ν = ν - 1 + 1 by omega, pow_succ']
    omega⟩
  invFun m := ⟨⟨3 * (m.1 / 2) + m.1 % 2, by
    have hpow : 2 ^ ν = 2 * 2 ^ (ν - 1) := by
      conv_lhs => rw [show ν = ν - 1 + 1 by omega, pow_succ']
    have hm := m.isLt
    have hpow3 := pow_two_add_sub_one_eq hν
    omega⟩, (annniSupport_phiSet hν L hL0 hL04 hL _).mpr (by dsimp; omega)⟩
  left_inv φ := by
    ext
    have hne2 : φ.1.1 % 3 ≠ 2 := (annniSupport_phiSet hν L hL0 hL04 hL φ.1).mp φ.2
    dsimp; omega
  right_inv m := by ext; dsimp; omega

@[simp]
lemma annniPhiEquiv_symm_apply {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL0 : 3 ≤ L ⟨0, hν⟩) (hL04 : 2 ≤ ν → 4 ≤ L ⟨0, hν⟩) (hL : ∀ i, 2 ≤ L i)
    (m : Fin (2 ^ ν)) :
    ((annniPhiEquiv hν L hL0 hL04 hL).symm m).1.1 = 3 * (m.1 / 2) + m.1 % 2 := by
  rw [annniPhiEquiv]; rfl

theorem annniSupport_phiSet_card {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL0 : 3 ≤ L ⟨0, hν⟩) (hL04 : 2 ≤ ν → 4 ≤ L ⟨0, hν⟩) (hL : ∀ i, 2 ≤ L i) :
    (annniSupport hν L hL0 hL).phiSet.card = 2 ^ ν := by
  rw [← Fintype.card_coe, Fintype.card_congr (annniPhiEquiv hν L hL0 hL04 hL), Fintype.card_fin]

/-- Profile weight vector $W$ on $\Phi(\mathcal{A}_\nu)$ parametrized by $2^\nu$ spins
(`Fin (2 ^ ν) → Bool`) matching ``:
$\sigma_{\omega^{3k - 3}} = \sigma_{\phi^{2k - 1}}$ and
$\sigma_{\omega^{3k - 2}} = \sigma_{\phi^{2k}}$. -/
def annniProfile {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL0 : 3 ≤ L ⟨0, hν⟩) (hL04 : 2 ≤ ν → 4 ≤ L ⟨0, hν⟩) (hL : ∀ i, 2 ≤ L i)
    (W_phi : (Fin (2 ^ ν) → Bool) → ℝ) :
    ((annniSupport hν L hL0 hL).phiSubtype → Bool) → ℝ :=
  fun τ ↦ W_phi (fun m ↦ τ ((annniPhiEquiv hν L hL0 hL04 hL).symm m))

lemma annniProfile_def {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL0 : 3 ≤ L ⟨0, hν⟩) (hL04 : 2 ≤ ν → 4 ≤ L ⟨0, hν⟩) (hL : ∀ i, 2 ≤ L i)
    (W_phi : (Fin (2 ^ ν) → Bool) → ℝ) (τ : (annniSupport hν L hL0 hL).phiSubtype → Bool) :
    annniProfile hν L hL0 hL04 hL W_phi τ =
      W_phi (fun m ↦ τ ((annniPhiEquiv hν L hL0 hL04 hL).symm m)) := by
  rw [annniProfile]

@[simp]
lemma reducedProfileVec_annniProfile {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL0 : 3 ≤ L ⟨0, hν⟩) (hL04 : 2 ≤ ν → 4 ≤ L ⟨0, hν⟩) (hL : ∀ i, 2 ≤ L i)
    (W_phi : (Fin (2 ^ ν) → Bool) → ℝ) (σ : Fin (2 ^ ν + 2 ^ (ν - 1) - 1) → Bool) :
    reducedProfileVec (annniSupport hν L hL0 hL) (annniProfile hν L hL0 hL04 hL W_phi) σ =
      W_phi (fun m ↦ σ ((annniPhiEquiv hν L hL0 hL04 hL).symm m).1) := by
  rw [reducedProfileVec_def, annniProfile_def]

private lemma annni_rank_pos {ν : ℕ} (hν : 1 ≤ ν) :
    1 ≤ 2 ^ ν + 2 ^ (ν - 1) - 1 := by
  have hpow : 1 ≤ 2 ^ (ν - 1) := Nat.one_le_pow (ν - 1) 2 Nat.zero_lt_two
  rw [pow_two_add_sub_one_eq hν]
  omega

/-- Right eigenvector theorem for the $\nu$-dimensional generalized ANNNI model
(``, ``, ``). -/
theorem annni_eigenvector_eq {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL0 : 3 ≤ L ⟨0, hν⟩) (hL : ∀ i, 2 ≤ L i)
    {W : ((annniSupport hν L hL0 hL).phiSubtype → Bool) → ℝ} (hW : ∀ τ, 0 < W τ)
    (K_free : Finset (Fin (2 ^ ν + 2 ^ (ν - 1) - 1)) → ℝ) :
    let ω := annniSupport hν L hL0 hL
    transferMatrix ω (combinedCoupling K_free (disorderDerivedCoupling ω W K_free)) *ᵥ
        liftedEigenvector ω W =
      disorderLambdaMax ω W K_free • liftedEigenvector ω W :=
  transferMatrix_mulVec_liftedEigenvector (annni_rank_pos hν) (annniSupport hν L hL0 hL) hW K_free

/-- Perron root theorem for the $\nu$-dimensional generalized ANNNI model
(``). -/
theorem annni_perronRoot_eq {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL0 : 3 ≤ L ⟨0, hν⟩) (hL : ∀ i, 2 ≤ L i)
    {W : ((annniSupport hν L hL0 hL).phiSubtype → Bool) → ℝ} (hW : ∀ τ, 0 < W τ)
    (K_free : Finset (Fin (2 ^ ν + 2 ^ (ν - 1) - 1)) → ℝ) :
    let ω := annniSupport hν L hL0 hL
    (transferMatrix ω
        (combinedCoupling K_free (disorderDerivedCoupling ω W K_free))).perronRoot =
      disorderLambdaMax ω W K_free :=
  perronRoot_transferMatrix_disorder (annni_rank_pos hν) (annniSupport hν L hL0 hL) hW K_free

/-- Exact thermodynamic-limit free energy for the $\nu$-dimensional generalized ANNNI model
(``). -/
theorem annni_tendsto_freeEnergy {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL0 : 3 ≤ L ⟨0, hν⟩) (hL : ∀ i, 2 ≤ L i)
    {W : ((annniSupport hν L hL0 hL).phiSubtype → Bool) → ℝ} (hW : ∀ τ, 0 < W τ)
    (K_free : Finset (Fin (2 ^ ν + 2 ^ (ν - 1) - 1)) → ℝ) :
    let ω := annniSupport hν L hL0 hL
    Tendsto (fun L_tot : ℕ ↦ (L_tot : ℝ)⁻¹ *
        Real.log (if h0 : L_tot = 0 then 1 else
          @helicalPartition L_tot ⟨h0⟩ (2 ^ ν + 2 ^ (ν - 1) - 1) ω
            (combinedCoupling K_free (disorderDerivedCoupling ω W K_free))))
      atTop (𝓝 (Real.log (disorderLambdaMax ω W K_free))) :=
  tendsto_freeEnergy_disorder (annni_rank_pos hν) (annniSupport hν L hL0 hL) hW K_free

/-- Vanishing of odd-size derived couplings for spin-reversal symmetric ANNNI models
(``). -/
theorem annni_even_odd_eq_zero {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL0 : 3 ≤ L ⟨0, hν⟩) (hL : ∀ i, 2 ≤ L i)
    {W : ((annniSupport hν L hL0 hL).phiSubtype → Bool) → ℝ} (hW_sym : IsCentSymmProfile W)
    {K_free : Finset (Fin (2 ^ ν + 2 ^ (ν - 1) - 1)) → ℝ} (hK_free : IsEvenFreeCoupling K_free)
    {S : NonemptySubset (2 ^ ν + 2 ^ (ν - 1) - 1)} (hodd : Odd S.1.card) :
    disorderDerivedCoupling (annniSupport hν L hL0 hL) W K_free S = 0 :=
  disorderDerivedCoupling_odd_eq_zero (annniSupport hν L hL0 hL) hW_sym hK_free hodd

/-- Full even-spin invariance of the combined coupling for the ANNNI model
(``). -/
theorem annni_even_isEvenSpinCoupling {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL0 : 3 ≤ L ⟨0, hν⟩) (hL : ∀ i, 2 ≤ L i)
    {W : ((annniSupport hν L hL0 hL).phiSubtype → Bool) → ℝ} (hW_sym : IsCentSymmProfile W)
    {K_free : Finset (Fin (2 ^ ν + 2 ^ (ν - 1) - 1)) → ℝ} (hK_free : IsEvenFreeCoupling K_free) :
    IsEvenSpinCoupling
      (combinedCoupling K_free (disorderDerivedCoupling (annniSupport hν L hL0 hL) W K_free)) :=
  combinedCoupling_isEven (annniSupport hν L hL0 hL) hW_sym hK_free

/-- Halved even-spin disorder coupling formula for the $\nu$-dimensional generalized ANNNI model
(``). -/
theorem annni_even_eq_half_sum {ν : ℕ} (hν : 1 ≤ ν) (L : Fin ν → ℕ)
    (hL0 : 3 ≤ L ⟨0, hν⟩) (hL : ∀ i, 2 ≤ L i)
    {W : ((annniSupport hν L hL0 hL).phiSubtype → Bool) → ℝ} (hW_sym : IsCentSymmProfile W)
    {K_free : Finset (Fin (2 ^ ν + 2 ^ (ν - 1) - 1)) → ℝ} (hK_free : IsEvenFreeCoupling K_free)
    {S : NonemptySubset (2 ^ ν + 2 ^ (ν - 1) - 1)} (heven : Even S.1.card) :
    disorderDerivedCoupling (annniSupport hν L hL0 hL) W K_free S =
      -(∑ τ : Fin (2 ^ ν + 2 ^ (ν - 1) - 2) → Bool,
          let στ : Fin (2 ^ ν + 2 ^ (ν - 1) - 1) → Bool := fun i ↦
            if h : i.1 < 2 ^ ν + 2 ^ (ν - 1) - 2 then τ ⟨i.1, h⟩ else true
          isingSpinProd S.1 στ * rhsVec (annniSupport hν L hL0 hL) W K_free στ) /
        (2 : ℝ) ^ (2 ^ ν + 2 ^ (ν - 1) - 2) := by
  have hr := annni_rank_pos hν
  have hsub : 2 ^ ν + 2 ^ (ν - 1) - 1 - 1 = 2 ^ ν + 2 ^ (ν - 1) - 2 := by omega
  rw [disorderDerivedCoupling_even_eq_half_sum hr (annniSupport hν L hL0 hL) hW_sym hK_free heven]
  let e : (Fin (2 ^ ν + 2 ^ (ν - 1) - 1 - 1) → Bool) ≃
      (Fin (2 ^ ν + 2 ^ (ν - 1) - 2) → Bool) :=
    Equiv.piCongrLeft (fun _ ↦ Bool) (finCongr hsub)
  have hsum :
      (∑ τ : Fin (2 ^ ν + 2 ^ (ν - 1) - 1 - 1) → Bool,
        let στ : Fin (2 ^ ν + 2 ^ (ν - 1) - 1) → Bool := fun i ↦
          if h : i.1 < 2 ^ ν + 2 ^ (ν - 1) - 1 - 1 then τ ⟨i.1, h⟩ else true
        isingSpinProd S.1 στ * rhsVec (annniSupport hν L hL0 hL) W K_free στ) =
      ∑ τ : Fin (2 ^ ν + 2 ^ (ν - 1) - 2) → Bool,
        let στ : Fin (2 ^ ν + 2 ^ (ν - 1) - 1) → Bool := fun i ↦
          if h : i.1 < 2 ^ ν + 2 ^ (ν - 1) - 2 then τ ⟨i.1, h⟩ else true
        isingSpinProd S.1 στ * rhsVec (annniSupport hν L hL0 hL) W K_free στ := by
    refine Fintype.sum_equiv e _ _ fun τ ↦ ?_
    have hfn : (fun i : Fin (2 ^ ν + 2 ^ (ν - 1) - 1) ↦
          if h : i.1 < 2 ^ ν + 2 ^ (ν - 1) - 1 - 1 then τ ⟨i.1, h⟩ else true) =
        (fun i : Fin (2 ^ ν + 2 ^ (ν - 1) - 1) ↦
          if h : i.1 < 2 ^ ν + 2 ^ (ν - 1) - 2 then
            e τ ⟨i.1, h⟩ else true) := by
      ext i
      by_cases hi : i.1 < 2 ^ ν + 2 ^ (ν - 1) - 2
      · have hi1 : i.1 < 2 ^ ν + 2 ^ (ν - 1) - 1 - 1 := by omega
        rw [dite_eq_left hi1, dite_eq_left hi]
        simp [e, Equiv.piCongrLeft, finCongr]
      · have hi1 : ¬ i.1 < 2 ^ ν + 2 ^ (ν - 1) - 1 - 1 := by omega
        rw [dite_eq_right hi1, dite_eq_right hi]
    dsimp only
    rw [hfn]
  rw [hsum, hsub]

end AnnniModel

/-! ### 2. Concrete non-vacuity sanity check (`\nu = 2, L = (4, 2)`) -/

section NonVacuity

/-- Concrete 2D ANNNI non-vacuity sanity check on $\nu = 2$, $L = (4, 2)$:
rank $r = 5$, $i_{\max} = 6 < 8 = L$, $|\Phi(\mathcal{A}_2)| = 4$, strictly positive non-constant
profile $W$, nonzero even-free coupling $K_{\mathrm{free}}$, Perron root equality, and
thermodynamic-limit free energy convergence. -/
theorem annni_2D_nonvacuity :
    let L : Fin 2 → ℕ := ![4, 2]
    let hL0 : 3 ≤ L ⟨0, by norm_num⟩ := by simp [L]
    let hL04 : 2 ≤ 2 → 4 ≤ L ⟨0, by norm_num⟩ := fun _ ↦ by simp [L]
    let hL : ∀ i, 2 ≤ L i := fun i ↦ by fin_cases i <;> simp [L]
    let ω := annniSupport (by norm_num : 1 ≤ 2) L hL0 hL
    let W_phi : (Fin (2 ^ 2) → Bool) → ℝ := fun s ↦ if s 0 then 1 else 2
    let W := annniProfile (by norm_num : 1 ≤ 2) L hL0 hL04 hL W_phi
    let K_free : Finset (Fin 5) → ℝ := fun T ↦
      if T = {3} ∨ T = {4} then 1 else 0
    2 ^ 2 + 2 ^ (2 - 1) - 1 = 5 ∧
    ω.iMax = 6 ∧
    ω.iMax < latticeSize L ∧
    ω.phiSet.card = 4 ∧
    (∀ τ, 0 < W τ) ∧
    (∃ T, K_free T ≠ 0) ∧
    IsEvenFreeCoupling K_free ∧
    0 < disorderLambdaMax ω W K_free ∧
    (transferMatrix ω
      (combinedCoupling K_free (disorderDerivedCoupling ω W K_free))).perronRoot =
      disorderLambdaMax ω W K_free ∧
    Tendsto (fun L_tot : ℕ ↦ (L_tot : ℝ)⁻¹ *
        Real.log (if h0 : L_tot = 0 then 1 else
          @helicalPartition L_tot ⟨h0⟩ 5 ω
            (combinedCoupling K_free (disorderDerivedCoupling ω W K_free))))
      atTop (𝓝 (Real.log (disorderLambdaMax ω W K_free))) := by
  intro L hL0 hL04 hL ω W_phi W K_free
  have hW : ∀ τ, 0 < W τ := by
    intro τ
    dsimp [W]
    rw [annniProfile_def]
    dsimp [W_phi]
    split_ifs <;> norm_num
  have hK_even : IsEvenFreeCoupling K_free := by
    rw [IsEvenFreeCoupling_def]
    intro T hT
    dsimp [K_free]
    split_ifs with h
    · rcases h with rfl | rfl <;> exact absurd hT (by decide)
    · rfl
  have hiMax : ω.iMax = 6 := by
    dsimp [ω]
    rw [annniSupport_iMax_def, Fin.sum_univ_one]
    have h1 : (⟨(0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = (0 : Fin 1).succ := rfl
    rw [h1, latticeStride_succ, Fin.castSucc_zero, latticeStride_zero]
    simp [L]
  have hcard : ω.phiSet.card = 4 := by
    simpa using annniSupport_phiSet_card (by norm_num : 1 ≤ 2) L hL0 hL04 hL
  refine ⟨by norm_num, hiMax, annniSupport_iMax_lt _ L hL0 hL, hcard, hW,
    ⟨{3}, by simp [K_free]⟩, hK_even, disorderLambdaMax_pos ω hW K_free,
    annni_perronRoot_eq _ L hL0 hL hW K_free,
    annni_tendsto_freeEnergy _ L hL0 hL hW K_free⟩

end NonVacuity

end Papers.arxiv_2103_08425

end
