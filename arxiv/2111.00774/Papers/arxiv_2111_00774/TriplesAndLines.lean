module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander M. Romanov, "On the number of
   $q$-ary quasi-perfect codes with covering radius 2", arXiv:2111.00774 (v1),
   https://arxiv.org/abs/2111.00774. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Incidence.AffineLinePencil
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Papers.arxiv_2111_00774.ReedMuller
import PaperLib.Combinatorics.BlockDesign.AffineLines
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination

/-!
# Section 3 (Part 1A): Triples, Affine Lines in $AG(m, q)$, $[m]_q$, and $\mathcal{R}_i$

This module formalizes the geometric foundations of Section 3 (*Switching construction*) of
Alexander M. Romanov, *"On the number of $q$-ary quasi-perfect codes with covering radius 2"*
(`arXiv:2111.00774v1`):

1. **Parity-check columns, triples, and affine lines in $AG(m, q)$**:
   - Parity-check columns `parityCheckCol P` ($\mathbf{h}_P = (1, P_1, \dots, P_m)^T$),
     parity-check matrix `rmCodimTwoParityCheckMatrix F m`
     (`TauCeti.LinearCode.IsParityCheckMatrix`), and `mem_rmCodimTwo_iff_sum_parityCheckCol`.
   - Support and weight invariance under nonzero scalar multiplication (`wordSupport_smul`,
     `hammingNorm_smul`).
   - Triples `IsTriple F c` (codewords of weight $3$ in ${RM}_q((q - 1)m - 2, m)$), canonical
     PaperLib/Mathlib affine lines (`AffineSubspace F (Fin m → F)`, `AffineSubspace.IsLine`,
     `line[F, P, Q]`, `Collinear`), line indicator membership `lineIndicator_mem_rmCodimTwo`, and
     triple properties (1)–(2) (`triple_parityCheckCol_eq_zero`, `liesOnLine_of_isTriple`,
     `isTriple_collinearTriple`).
2. **The $q$-analogue $[m]_q$ (`QAnalogue.qInt`) and the triple-spanned subspace $\mathcal{R}_i$**:
   - Natural-number identities `qInt_nat_mul_sub_one` and `qInt_nat_eq_div` on canonical
     `QAnalogue.qInt` ($[m]_q = \sum_{k=0}^{m-1} q^k = \frac{q^m - 1}{q - 1}$).
   - `tripleSubspace F m P_i` ($\mathcal{R}_i$), `tripleSubspace_le_rmCodimTwo`,
     `mem_tripleSubspace_of_isTriple_of_eq_one`, and `mem_tripleSubspace_of_isTriple`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_00774

open Finset Matrix MvPolynomial Submodule TauCeti
open scoped BigOperators Affine

/-! ### 1. Parity-Check Columns, Affine Lines, and Triples -/

section ParityCheck

/-- The column $\mathbf{h}_P = (1, P_1, \dots, P_m)^T \in F^{m + 1}$ of the parity-check matrix $H$
of ${RM}_q((q - 1)m - 2, m)$ attached to a point $P \in AG(m, q) = F^m$ (Section 3, p. 3). -/
def parityCheckCol {F : Type*} [One F] {m : ℕ} (P : Fin m → F) : Fin (m + 1) → F :=
  Fin.cons 1 P

/-- Definitional expansion of `parityCheckCol`. -/
theorem parityCheckCol_def {F : Type*} [One F] {m : ℕ} (P : Fin m → F) :
    parityCheckCol P = Fin.cons 1 P := by
  rfl

@[simp]
theorem parityCheckCol_zero {F : Type*} [One F] {m : ℕ} (P : Fin m → F) :
    parityCheckCol P 0 = 1 := by
  rfl

@[simp]
theorem parityCheckCol_succ {F : Type*} [One F] {m : ℕ} (P : Fin m → F) (j : Fin m) :
    parityCheckCol P j.succ = P j := by
  rfl

/-- The $(m + 1) \times q^m$ parity-check matrix $H$ of ${RM}_q((q - 1)m - 2, m)$ whose
$P$-th column is $\mathbf{h}_P = (1, P_1, \dots, P_m)^T$ (Section 3, p. 3). -/
def rmCodimTwoParityCheckMatrix (F : Type*) [One F] (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin m → F) F :=
  Matrix.of fun k P ↦ parityCheckCol P k

/-- Definitional expansion of `rmCodimTwoParityCheckMatrix`. -/
theorem rmCodimTwoParityCheckMatrix_def (F : Type*) [One F] (m : ℕ) :
    rmCodimTwoParityCheckMatrix F m = Matrix.of fun k P ↦ parityCheckCol P k := by
  rfl

@[simp]
theorem rmCodimTwoParityCheckMatrix_apply (F : Type*) [One F] (m : ℕ) (k : Fin (m + 1))
    (P : Fin m → F) :
    rmCodimTwoParityCheckMatrix F m k P = parityCheckCol P k := by
  rfl

variable (F : Type*) [Field F] [Fintype F]

/-- A word `c : (Fin m → F) → F` belongs to ${RM}_q((q - 1)m - 2, m)$ if and only if
$\sum_{P \in F^m} c(P) \mathbf{h}_P = \mathbf{0}$ (Section 3, p. 3). -/
theorem mem_rmCodimTwo_iff_sum_parityCheckCol {m : ℕ} {c : (Fin m → F) → F} :
    c ∈ rmCodimTwo F m ↔ ∑ P : Fin m → F, c P • parityCheckCol P = 0 := by
  rw [mem_rmCodimTwo_iff]
  constructor
  · rintro ⟨h0, hP⟩
    ext k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simpa [Finset.sum_apply] using h0
    · simpa [Finset.sum_apply] using congrFun hP j
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [Finset.sum_apply] using congrFun h 0
    · ext j
      simpa [Finset.sum_apply] using congrFun h j.succ

/-- `rmCodimTwoParityCheckMatrix F m` is a parity-check matrix for `rmCodimTwo F m` in the sense
of `TauCeti.LinearCode.IsParityCheckMatrix` (Section 3, p. 3). -/
theorem isParityCheckMatrix_rmCodimTwo (m : ℕ) :
    LinearCode.IsParityCheckMatrix (rmCodimTwo F m) (rmCodimTwoParityCheckMatrix F m) := by
  rw [LinearCode.isParityCheckMatrix_iff_mem]
  intro c
  rw [mem_rmCodimTwo_iff_sum_parityCheckCol, funext_iff, funext_iff]
  refine forall_congr' fun k ↦ ?_
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

end ParityCheck

section Triples

variable (F : Type*) [Field F] [Fintype F]

/-- Scaling a word by a nonzero scalar preserves `wordSupport`. -/
theorem wordSupport_smul [DecidableEq F] {m : ℕ} {a : F} (ha : a ≠ 0) (c : (Fin m → F) → F) :
    wordSupport (a • c) = wordSupport c := by
  ext P
  simp [mem_wordSupport, ha]

/-- Scaling a word by a nonzero scalar preserves `hammingNorm`. -/
theorem hammingNorm_smul [DecidableEq F] {m : ℕ} {a : F} (ha : a ≠ 0) (c : (Fin m → F) → F) :
    hammingNorm (a • c) = hammingNorm c := by
  rw [← card_wordSupport, ← card_wordSupport, wordSupport_smul F ha]

/-- A *triple* is a codeword of Hamming weight $3$ in ${RM}_q((q - 1)m - 2, m)$
(Section 3, p. 3). -/
def IsTriple [DecidableEq F] {m : ℕ} (c : (Fin m → F) → F) : Prop :=
  c ∈ rmCodimTwo F m ∧ hammingNorm c = 3

/-- Definitional expansion of `IsTriple`. -/
@[simp]
theorem isTriple_iff [DecidableEq F] {m : ℕ} {c : (Fin m → F) → F} :
    IsTriple F c ↔ c ∈ rmCodimTwo F m ∧ hammingNorm c = 3 :=
  Iff.rfl

/-- `IsTriple F c` is equivalent to membership in the weight-$3$ shell `codeWeightShell`. -/
theorem isTriple_iff_mem_codeWeightShell [DecidableEq F] {m : ℕ} {c : (Fin m → F) → F} :
    IsTriple F c ↔ c ∈ codeWeightShell (rmCodimTwo F m : Set ((Fin m → F) → F)) 3 :=
  Iff.rfl

/-- Any nonzero scalar multiple of a triple is a triple. -/
theorem IsTriple.smul [DecidableEq F] {m : ℕ} {c : (Fin m → F) → F} (hc : IsTriple F c)
    {a : F} (ha : a ≠ 0) :
    IsTriple F (a • c) := by
  refine ⟨Submodule.smul_mem _ a hc.1, ?_⟩
  rw [hammingNorm_smul F ha, hc.2]

end Triples

section AffineLines

variable (F : Type*) [Field F]

/-- Membership characterization for the affine span `line[F, P, Q]` through `P` and `Q`:
`R ∈ line[F, P, Q]` if and only if `R = P + t • (Q - P)` for some `t : F`. -/
theorem mem_affineSpan_pair_iff {m : ℕ} {P Q R : Fin m → F} :
    R ∈ line[F, P, Q] ↔ ∃ t : F, R = P + t • (Q - P) := by
  have h := vadd_left_mem_affineSpan_pair (k := F) (p₁ := P) (p₂ := Q) (v := R - P)
  simp only [vadd_eq_add, vsub_eq_sub, sub_add_cancel] at h
  rw [h]
  refine exists_congr fun t ↦ ?_
  constructor
  · intro ht
    rw [ht]
    abel
  · intro ht
    rw [ht]
    abel

/-- When `P_i ≠ P_j`, three points `P_i, P_j, P_k` are `Collinear F` if and only if
`P_k ∈ line[F, P_i, P_j]`. -/
theorem collinear_triple_iff_mem_affineSpan_pair {m : ℕ} {P_i P_j P_k : Fin m → F}
    (hij : P_i ≠ P_j) :
    Collinear F ({P_i, P_j, P_k} : Set (Fin m → F)) ↔ P_k ∈ line[F, P_i, P_j] := by
  constructor
  · intro hcoll
    exact hcoll.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hij
  · intro hk
    have h := collinear_insert_of_mem_affineSpan_pair hk
    rwa [Set.insert_comm P_k P_i, Set.pair_comm P_k P_j] at h

/-- The indicator vector $\mathbf{1}_l : F^m \to F$ of an affine line `l` in $AG(m, q)$. -/
def lineIndicator {m : ℕ} (l : AffineSubspace F (Fin m → F)) : (Fin m → F) → F := by
  classical
  exact fun P ↦ if P ∈ l then 1 else 0

/-- Definitional expansion of `lineIndicator`. -/
theorem lineIndicator_def {m : ℕ} (l : AffineSubspace F (Fin m → F)) :
    lineIndicator F l = by classical exact fun P ↦ if P ∈ l then 1 else 0 := by
  rfl

@[simp]
theorem lineIndicator_apply_of_mem {m : ℕ} {l : AffineSubspace F (Fin m → F)} {P : Fin m → F}
    (hP : P ∈ l) :
    lineIndicator F l P = 1 := by
  classical
  change (if P ∈ l then (1 : F) else 0) = 1
  exact ite_eq_left hP

@[simp]
theorem lineIndicator_apply_of_notMem {m : ℕ} {l : AffineSubspace F (Fin m → F)} {P : Fin m → F}
    (hP : P ∉ l) :
    lineIndicator F l P = 0 := by
  classical
  change (if P ∈ l then (1 : F) else 0) = 0
  exact ite_eq_right hP

variable [Fintype F]

/-- For $q = |F| \ge 3$, the indicator vector of every affine line `l` in $AG(m, q)$ belongs to
${RM}_q((q - 1)m - 2, m)$ (Section 3, proof of Proposition 3, p. 3). -/
theorem lineIndicator_mem_rmCodimTwo {m : ℕ} (hq : 3 ≤ Fintype.card F)
    {l : AffineSubspace F (Fin m → F)} (hl : l.IsLine) :
    lineIndicator F l ∈ rmCodimTwo F m := by
  classical
  obtain ⟨P₀, hP₀⟩ := hl.nonempty
  obtain ⟨Q₀, hQ₀, hQ₀_ne⟩ := hl.exists_ne_mem P₀
  have hl_eq : line[F, P₀, Q₀] = l := hl.eq_affineSpan_pair hP₀ hQ₀ hQ₀_ne.symm
  let v : Fin m → F := Q₀ - P₀
  have hv0 : v ≠ 0 := sub_ne_zero.mpr hQ₀_ne
  have hmem : ∀ Q : Fin m → F, Q ∈ l ↔ ∃ t : F, Q = P₀ + t • v := by
    intro Q
    rw [← hl_eq]
    exact mem_affineSpan_pair_iff F
  have hinj : Function.Injective (fun t : F ↦ P₀ + t • v) := by
    intro t₁ t₂ h
    have : (t₁ - t₂) • v = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr (add_left_cancel h)
    exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hv0)
  let S : Finset (Fin m → F) := Finset.univ.image (fun t : F ↦ P₀ + t • v)
  have hS_iff : ∀ Q : Fin m → F, Q ∈ S ↔ Q ∈ l := by
    intro Q
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, hmem, eq_comm]
  rw [mem_rmCodimTwo_iff]
  have hq0 : (Fintype.card F : F) = 0 := Nat.cast_card_eq_zero F
  have hsum_t : ∑ t : F, t = 0 := FiniteField.sum_univ_eq_zero_of_two_lt_card (by omega)
  constructor
  · have hfilt : (∑ Q : Fin m → F, lineIndicator F l Q) = ∑ Q ∈ S, (1 : F) := by
      calc
        ∑ Q : Fin m → F, lineIndicator F l Q
          = ∑ Q ∈ S, lineIndicator F l Q := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun Q _ hQS ↦ ?_
            exact lineIndicator_apply_of_notMem F (fun hQl ↦ hQS ((hS_iff Q).mpr hQl))
        _ = ∑ Q ∈ S, (1 : F) := by
            refine Finset.sum_congr rfl fun Q hQ ↦ ?_
            exact lineIndicator_apply_of_mem F ((hS_iff Q).mp hQ)
    rw [hfilt, Finset.sum_image (fun t₁ _ t₂ _ h ↦ hinj h), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, hq0]
  · have hfilt : (∑ Q : Fin m → F, lineIndicator F l Q • Q) = ∑ Q ∈ S, Q := by
      calc
        ∑ Q : Fin m → F, lineIndicator F l Q • Q
          = ∑ Q ∈ S, lineIndicator F l Q • Q := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun Q _ hQS ↦ ?_
            rw [lineIndicator_apply_of_notMem F (fun hQl ↦ hQS ((hS_iff Q).mpr hQl)), zero_smul]
        _ = ∑ Q ∈ S, Q := by
            refine Finset.sum_congr rfl fun Q hQ ↦ ?_
            rw [lineIndicator_apply_of_mem F ((hS_iff Q).mp hQ), one_smul]
    rw [hfilt, Finset.sum_image (fun t₁ _ t₂ _ h ↦ hinj h)]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← Finset.sum_smul,
      hsum_t, zero_smul, add_zero]
    rw [← Nat.cast_smul_eq_nsmul F (Fintype.card F) P₀, hq0, zero_smul]

end AffineLines

section TripleGeometry

variable (F : Type*) [Field F] [Fintype F]

/-- A word `c : (Fin m → F) → F` *lies on an affine line `l`* if `l.IsLine` and
`wordSupport c ⊆ l` (Section 3, item 1, p. 3). -/
def LiesOnLine [DecidableEq F] {m : ℕ} (c : (Fin m → F) → F)
    (l : AffineSubspace F (Fin m → F)) : Prop :=
  l.IsLine ∧ (wordSupport c : Set (Fin m → F)) ⊆ l

/-- Definitional expansion of `LiesOnLine`. -/
@[simp]
theorem liesOnLine_iff [DecidableEq F] {m : ℕ} {c : (Fin m → F) → F}
    {l : AffineSubspace F (Fin m → F)} :
    LiesOnLine F c l ↔ l.IsLine ∧ (wordSupport c : Set (Fin m → F)) ⊆ l :=
  Iff.rfl

/-- **Triple property (2)** (Section 3, item 2, p. 3): if `c` is a triple with
`wordSupport c = {P_i, P_j, P_k}` for three distinct points `P_i, P_j, P_k`, then
$c_{P_i} \mathbf{h}_{P_i} + c_{P_j} \mathbf{h}_{P_j} + c_{P_k} \mathbf{h}_{P_k} = \mathbf{0}$. -/
theorem triple_parityCheckCol_eq_zero [DecidableEq F] {m : ℕ} {c : (Fin m → F) → F}
    (hc : IsTriple F c) {P_i P_j P_k : Fin m → F} (hij : P_i ≠ P_j) (hik : P_i ≠ P_k)
    (hjk : P_j ≠ P_k) (hsupp : wordSupport c = {P_i, P_j, P_k}) :
    c P_i • parityCheckCol P_i + c P_j • parityCheckCol P_j + c P_k • parityCheckCol P_k = 0 := by
  have hsum := (mem_rmCodimTwo_iff_sum_parityCheckCol F).mp hc.1
  have hfilter : (∑ P : Fin m → F, c P • parityCheckCol P) =
      ∑ P ∈ wordSupport c, c P • parityCheckCol P := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun P _ hnot ↦ ?_
    rw [mem_wordSupport, not_not] at hnot
    simp [hnot]
  rw [hfilter, hsupp, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton,
    ← add_assoc] at hsum
  · exact hsum
  · simp [hjk]
  · simp [hij, hik]

/-- **Triple property (1)** (Section 3, item 1, p. 3): the three support points `P_i, P_j, P_k` of
any triple `c` with `wordSupport c = {P_i, P_j, P_k}` are `Collinear F` and `c` lies on
`line[F, P_i, P_j]`. -/
theorem liesOnLine_of_isTriple [DecidableEq F] {m : ℕ} {c : (Fin m → F) → F}
    (hc : IsTriple F c) {P_i P_j P_k : Fin m → F} (hij : P_i ≠ P_j) (hik : P_i ≠ P_k)
    (hjk : P_j ≠ P_k) (hsupp : wordSupport c = {P_i, P_j, P_k}) :
    LiesOnLine F c line[F, P_i, P_j] ∧ Collinear F ({P_i, P_j, P_k} : Set (Fin m → F)) := by
  have hcol := triple_parityCheckCol_eq_zero F hc hij hik hjk hsupp
  have h0 : c P_i + c P_j + c P_k = 0 := by
    simpa using congrFun hcol 0
  have hP : c P_i • P_i + c P_j • P_j + c P_k • P_k = 0 := by
    ext r
    simpa using congrFun hcol r.succ
  have hcPk_mem : P_k ∈ wordSupport c := by rw [hsupp]; simp
  have hcPk : c P_k ≠ 0 := mem_wordSupport.mp hcPk_mem
  have hci : c P_i = -(c P_j + c P_k) := by linear_combination h0
  have hPk_line : P_k ∈ line[F, P_i, P_j] := by
    rw [mem_affineSpan_pair_iff]
    refine ⟨-(c P_k)⁻¹ * c P_j, ?_⟩
    have hvec : c P_k • P_k = c P_k • P_i + (-c P_j) • (P_j - P_i) := by
      ext r
      have hr := congrFun hP r
      have hci_r : c P_i * P_i r = -(c P_j + c P_k) * P_i r := by rw [hci]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at hr ⊢
      linear_combination hr - hci_r
    have hsmul := congrArg ((c P_k)⁻¹ • ·) hvec
    simpa [smul_add, smul_smul, inv_mul_cancel₀ hcPk] using hsmul
  have hcoll : Collinear F ({P_i, P_j, P_k} : Set (Fin m → F)) :=
    (collinear_triple_iff_mem_affineSpan_pair F hij).mpr hPk_line
  refine ⟨⟨AffineSubspace.isLine_affineSpan_pair hij, ?_⟩, hcoll⟩
  rw [hsupp]
  rintro P hP_mem
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hP_mem
  rcases hP_mem with rfl | rfl | rfl
  · exact left_mem_affineSpan_pair F P P_j
  · exact right_mem_affineSpan_pair F P_i P
  · exact hPk_line

/-- Any triple `c` lies on the affine line `line[F, P_a, P_b]` passing through any two distinct
points `P_a ≠ P_b` of its support. -/
theorem liesOnLine_affineSpan_pair_of_isTriple [DecidableEq F] {m : ℕ} {c : (Fin m → F) → F}
    (hc : IsTriple F c) {P_a P_b : Fin m → F} (ha : P_a ∈ wordSupport c)
    (hb : P_b ∈ wordSupport c) (hab : P_a ≠ P_b) :
    LiesOnLine F c line[F, P_a, P_b] := by
  have hcard : #(wordSupport c) = 3 := hc.2
  have hcard_ab : #({P_a, P_b} : Finset (Fin m → F)) = 2 := Finset.card_pair hab
  obtain ⟨P_d, hPd_mem, hPd_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by omega : #({P_a, P_b} : Finset (Fin m → F)) < #(wordSupport c))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hPd_not
  have hda : P_a ≠ P_d := Ne.symm hPd_not.1
  have hdb : P_b ≠ P_d := Ne.symm hPd_not.2
  have hsupp : wordSupport c = {P_a, P_b, P_d} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro P hP
      simp only [Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl | rfl <;> assumption
    · rw [hcard, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [hdb]
      · simp [hab, hda]
  exact (liesOnLine_of_isTriple F hc hab hda hdb hsupp).1

/-- Given three pairwise distinct collinear points `P_i, P_j, P_k` with
`P_k = P_i + t • (P_j - P_i)`, the explicit triple supported on `{P_i, P_j, P_k}` having value `1`
at `P_i`. -/
def collinearTriple [DecidableEq F] {m : ℕ} (P_i P_j P_k : Fin m → F) (t : F) :
    (Fin m → F) → F :=
  (Pi.single P_i (1 : F) : (Fin m → F) → F) +
    (t / (1 - t)) • (Pi.single P_j (1 : F) : (Fin m → F) → F) +
    (1 / (t - 1)) • (Pi.single P_k (1 : F) : (Fin m → F) → F)

omit [Fintype F] in
/-- Definitional expansion of `collinearTriple`. -/
theorem collinearTriple_def [DecidableEq F] {m : ℕ} (P_i P_j P_k : Fin m → F) (t : F) :
    collinearTriple F P_i P_j P_k t =
      (Pi.single P_i (1 : F) : (Fin m → F) → F) +
        (t / (1 - t)) • (Pi.single P_j (1 : F) : (Fin m → F) → F) +
        (1 / (t - 1)) • (Pi.single P_k (1 : F) : (Fin m → F) → F) := by
  rfl

/-- For pairwise distinct points `P_i, P_j, P_k` with `P_k = P_i + t • (P_j - P_i)`,
`collinearTriple F P_i P_j P_k t` is a triple in `rmCodimTwo F m` with support `{P_i, P_j, P_k}`
and value `1` at `P_i`. -/
theorem isTriple_collinearTriple [DecidableEq F] {m : ℕ} {P_i P_j P_k : Fin m → F} {t : F}
    (hij : P_i ≠ P_j) (hik : P_i ≠ P_k) (hjk : P_j ≠ P_k)
    (hPk : P_k = P_i + t • (P_j - P_i)) :
    IsTriple F (collinearTriple F P_i P_j P_k t) ∧
      collinearTriple F P_i P_j P_k t P_i = 1 ∧
      collinearTriple F P_i P_j P_k t P_j = t / (1 - t) ∧
      collinearTriple F P_i P_j P_k t P_k = 1 / (t - 1) ∧
      wordSupport (collinearTriple F P_i P_j P_k t) = {P_i, P_j, P_k} := by
  have ht0 : t ≠ 0 := by
    intro h0; apply hik; simp [hPk, h0]
  have ht1 : t ≠ 1 := by
    intro h1; apply hjk; simp [hPk, h1]
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have ht1' : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have hval_i : collinearTriple F P_i P_j P_k t P_i = 1 := by
    simp [collinearTriple_def, hij, hik]
  have hval_j : collinearTriple F P_i P_j P_k t P_j = t / (1 - t) := by
    simp [collinearTriple_def, hij.symm, hjk]
  have hval_k : collinearTriple F P_i P_j P_k t P_k = 1 / (t - 1) := by
    simp [collinearTriple_def, hik.symm, hjk.symm]
  have hsupp : wordSupport (collinearTriple F P_i P_j P_k t) = {P_i, P_j, P_k} := by
    ext P
    simp only [mem_wordSupport, Finset.mem_insert, Finset.mem_singleton]
    by_cases hPi : P = P_i
    · subst hPi; simp [hval_i]
    · by_cases hPj : P = P_j
      · subst hPj; simp [hval_j, div_ne_zero ht0 h1t, hPi]
      · by_cases hPk' : P = P_k
        · subst hPk'; simp [hval_k, ht1', hPi, hPj]
        · simp [collinearTriple_def, hPi, hPj, hPk']
  have hwt : hammingNorm (collinearTriple F P_i P_j P_k t) = 3 := by
    rw [← card_wordSupport, hsupp, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [hjk]
    · simp [hij, hik]
  have hmem : collinearTriple F P_i P_j P_k t ∈ rmCodimTwo F m := by
    rw [mem_rmCodimTwo_iff]
    constructor
    · simp only [collinearTriple_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, Fintype.sum_pi_single']
      have : (1 : F) + t / (1 - t) * 1 + 1 / (t - 1) * 1 = 0 := by
        have hneg : t - 1 = -(1 - t) := by ring
        rw [hneg, div_neg, mul_one, mul_one]
        have : t / (1 - t) + -(1 / (1 - t)) = (t - 1) / (1 - t) := by ring
        rw [add_assoc, this, hneg, neg_div, div_self h1t, add_neg_cancel]
      exact this
    · simp only [collinearTriple_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul,
        Finset.sum_add_distrib, sum_smul_piSingle_one, Fintype.sum_single_smul, one_smul, hPk]
      ext r
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
      have hneg : t - 1 = -(1 - t) := by ring
      have hcoef1 : 1 + 1 / (t - 1) * (1 - t) = 0 := by
        rw [hneg, div_neg, one_div, neg_mul, inv_mul_cancel₀ h1t, add_neg_cancel]
      have hcoef2 : t / (1 - t) + 1 / (t - 1) * t = 0 := by
        rw [hneg, div_neg, div_eq_mul_inv, one_div, neg_mul, mul_comm (1 - t)⁻¹, add_neg_cancel]
      linear_combination P_i r * hcoef1 + P_j r * hcoef2
  exact ⟨⟨hmem, hwt⟩, hval_i, hval_j, hval_k, hsupp⟩

end TripleGeometry

/-! ### 2. The $q$-Analogue $[m]_q$ and the Subspace $\mathcal{R}_i$ -/

section QIntHelpers

/-- Geometric sum identity `[m]_q (q - 1) = q^m - 1` on `ℕ` for $q \ge 1$. -/
theorem qInt_nat_mul_sub_one {q : ℕ} (hq : 1 ≤ q) (m : ℕ) :
    QAnalogue.qInt q m * (q - 1) = q ^ m - 1 := by
  have hz := QAnalogue.qInt_mul_sub_one (q := (q : ℤ)) m
  have hmap : QAnalogue.qInt (q : ℤ) m = ((QAnalogue.qInt q m : ℕ) : ℤ) :=
    (QAnalogue.map_qInt (Nat.castRingHom ℤ) q m).symm
  rw [hmap] at hz
  have hqpow : 1 ≤ q ^ m := Nat.one_le_pow m q hq
  have hcast : ((QAnalogue.qInt q m * (q - 1) : ℕ) : ℤ) = ((q ^ m - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub hq, Nat.cast_sub hqpow, Nat.cast_one, Nat.cast_pow]
    exact hz
  exact Int.ofNat.inj hcast

/-- Closed form `[m]_q = (q^m - 1) / (q - 1)` on `ℕ` for $q \ge 2$. -/
theorem qInt_nat_eq_div {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    QAnalogue.qInt q m = (q ^ m - 1) / (q - 1) := by
  rw [QAnalogue.qInt_def]
  exact Nat.geomSum_eq hq m

end QIntHelpers

section TripleSubspaceDef

variable (F : Type*) [Field F] [Fintype F]

/-- The subspace $\mathcal{R}_i \le {RM}_q((q - 1)m - 2, m)$ spanned by all triples of
${RM}_q((q - 1)m - 2, m)$ having `1` in the $P_i$-th coordinate (Section 3, p. 3). -/
def tripleSubspace [DecidableEq F] (m : ℕ) (P_i : Fin m → F) : LinearCode F (Fin m → F) :=
  Submodule.span F {c : (Fin m → F) → F | IsTriple F c ∧ c P_i = 1}

/-- Definitional expansion of `tripleSubspace`. -/
theorem tripleSubspace_def [DecidableEq F] (m : ℕ) (P_i : Fin m → F) :
    tripleSubspace F m P_i =
      Submodule.span F {c : (Fin m → F) → F | IsTriple F c ∧ c P_i = 1} := by
  rfl

/-- Every codeword in $\mathcal{R}_i$ belongs to ${RM}_q((q - 1)m - 2, m)$. -/
theorem tripleSubspace_le_rmCodimTwo [DecidableEq F] (m : ℕ) (P_i : Fin m → F) :
    tripleSubspace F m P_i ≤ rmCodimTwo F m := by
  rw [tripleSubspace_def, Submodule.span_le]
  rintro c ⟨hc, _⟩
  exact hc.1

/-- Every triple `c` with `c P_i = 1` belongs to `tripleSubspace F m P_i`. -/
theorem mem_tripleSubspace_of_isTriple_of_eq_one [DecidableEq F] {m : ℕ} {P_i : Fin m → F}
    {c : (Fin m → F) → F} (hc : IsTriple F c) (hc1 : c P_i = 1) :
    c ∈ tripleSubspace F m P_i := by
  rw [tripleSubspace_def]
  exact Submodule.subset_span ⟨hc, hc1⟩

/-- Every triple `c` with `P_i ∈ wordSupport c` (i.e. `c P_i ≠ 0`) belongs to
`tripleSubspace F m P_i`. -/
theorem mem_tripleSubspace_of_isTriple [DecidableEq F] {m : ℕ} {P_i : Fin m → F}
    {c : (Fin m → F) → F} (hc : IsTriple F c) (hPi : c P_i ≠ 0) :
    c ∈ tripleSubspace F m P_i := by
  have h1 : (c P_i)⁻¹ • c ∈ tripleSubspace F m P_i :=
    mem_tripleSubspace_of_isTriple_of_eq_one F (hc.smul F (inv_ne_zero hPi))
      (inv_mul_cancel₀ hPi)
  simpa [smul_smul, mul_inv_cancel₀ hPi] using Submodule.smul_mem _ (c P_i) h1

end TripleSubspaceDef

end Papers.arxiv_2111_00774

end
