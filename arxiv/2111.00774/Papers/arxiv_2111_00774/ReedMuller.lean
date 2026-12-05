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

public import PaperLib.InformationTheory.Coding.ReedMuller.QaryMinimumWeight
public import Papers.arxiv_2111_00774.Defs
import Mathlib.Data.Nat.Choose.Sum

/-!
# Section 2: Generalized Reed–Muller Codes ${RM}_q((q - 1)m - 2, m)$ (Propositions 1 and 2)

This module formalizes the main results of Section 2 (*Generalized Reed–Muller codes*) of
Alexander M. Romanov, *"On the number of $q$-ary quasi-perfect codes with covering radius 2"*
(`arXiv:2111.00774v1`):

1. **Order $r = (q - 1)m - 2$ Reed–Muller code `rmCodimTwo F m` and Euclidean duality**:
   - `rmCodimTwoOrder`, `rmCodimTwo`, `euclideanDual_rmCodimTwo`,
     `rmCodimTwo_eq_euclideanDual_one`.
   - Parity-check syndrome characterization `mem_rmCodimTwo_iff` and evenness
     `isEvenCode_rmCodimTwo`.
2. **Proposition 1 (``) and binary extended Hamming remark**:
   - `finrank_reedMullerCode_eq_altSum` (alternating-sum dimension formula `(1)`),
     `finrank_rmCodimTwo` ($\dim {RM}_q((q - 1)m - 2, m) = q^m - m - 1$),
     `ncard_rmCodimTwo` ($|{RM}_q((q - 1)m - 2, m)| = q^{q^m - m - 1}$),
     `hammingMinDist_rmCodimTwo` ($d({RM}_q((q - 1)m - 2, m)) = 3$ for $q \ge 3, m \ge 1$),
     Kasami–Lin–Peterson bridge `qaryRMMinDist_rmCodimTwo` /
     `hammingMinDist_rmCodimTwo_eq_qaryRMMinDist`, binary extended Hamming parameters
     `binary_rmCodimTwo_params`, and combined statement `proposition_1`.
3. **Proposition 2 (``)**:
   - Point-to-code distance characterizations `hammingDistInf_rmCodimTwo_eq_one_of_sum_ne_zero`,
     `exists_mem_rmCodimTwo_sub_eq_pair`, `hammingDistInf_rmCodimTwo_eq_two_of_sum_eq_zero`, and
     `hammingDistInf_rmCodimTwo_le_two`.
   - `coveringRadius_rmCodimTwo` ($\rho({RM}_q((q - 1)m - 2, m)) = 2$),
     `isQuasiPerfectCode_rmCodimTwo`, and combined statement `proposition_2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_00774

open Finset Matrix MvPolynomial Submodule TauCeti
open scoped BigOperators

variable (F : Type*) [Field F] [Fintype F]

/-- The order $r = (q - 1)m - 2$ of the codimension-$(m + 1)$ generalized Reed–Muller code over a
finite field `F` ($q = |F|$) in `m` variables (Section 2, p. 2). -/
def rmCodimTwoOrder (m : ℕ) : ℤ :=
  ((Fintype.card F : ℤ) - 1) * (m : ℤ) - 2

omit [Field F] in
/-- Definitional expansion of `rmCodimTwoOrder`. -/
theorem rmCodimTwoOrder_def (m : ℕ) :
    rmCodimTwoOrder F m = ((Fintype.card F : ℤ) - 1) * (m : ℤ) - 2 := by
  rfl

/-- The generalized Reed–Muller code ${RM}_q((q - 1)m - 2, m)$ over a finite field `F` ($q = |F|$)
in `m` variables (Section 2, p. 2). -/
def rmCodimTwo (m : ℕ) : LinearCode F (Fin m → F) :=
  reedMullerCode F (rmCodimTwoOrder F m) m

/-- Definitional expansion of `rmCodimTwo`. -/
theorem rmCodimTwo_def (m : ℕ) :
    rmCodimTwo F m = reedMullerCode F (((Fintype.card F : ℤ) - 1) * (m : ℤ) - 2) m := by
  rfl

/-- The Euclidean dual of ${RM}_q((q - 1)m - 2, m)$ is the first-order generalized Reed–Muller code
${RM}_q(1, m)$ (Section 2, proof of Proposition 1, p. 2). -/
@[simp]
theorem euclideanDual_rmCodimTwo (m : ℕ) :
    Submodule.euclideanDual (rmCodimTwo F m) = reedMullerCode F 1 m := by
  rw [rmCodimTwo_def, euclideanDual_reedMullerCode]
  congr 1
  ring

/-- Conversely, ${RM}_q((q - 1)m - 2, m)$ is the Euclidean dual of ${RM}_q(1, m)$. -/
theorem rmCodimTwo_eq_euclideanDual_one (m : ℕ) :
    rmCodimTwo F m = Submodule.euclideanDual (reedMullerCode F 1 m) := by
  rw [← euclideanDual_rmCodimTwo F m, Submodule.euclideanDual_euclideanDual]

/-- **Parity-check characterization of ${RM}_q((q - 1)m - 2, m)$**: a word `c : (Fin m → F) → F`
belongs to `rmCodimTwo F m` if and only if $\sum_{P \in F^m} c(P) = 0$ and
$\sum_{P \in F^m} c(P) \cdot P = 0$ in $F^m$ (Section 3, p. 3). -/
theorem mem_rmCodimTwo_iff {m : ℕ} {c : (Fin m → F) → F} :
    c ∈ rmCodimTwo F m ↔
      (∑ P : Fin m → F, c P = 0) ∧ (∑ P : Fin m → F, c P • P = 0) := by
  rw [rmCodimTwo_eq_euclideanDual_one, reedMullerCode_def, Submodule.mem_euclideanDual_span,
    reducedExponentsLE_one_eq]
  simp only [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Set.image_insert_eq, ← Set.range_comp, Set.forall_mem_insert, Set.forall_mem_range,
    monomialFun_zero]
  have h0 : (1 : (Fin m → F) → F) ⬝ᵥ c = ∑ P : Fin m → F, c P := by
    simp [dotProduct]
  have hj :
      (∀ j : Fin m,
        (monomialFun F ∘ fun x : Fin m ↦ (Pi.single x 1 : Fin m → ℕ)) j ⬝ᵥ c = 0) ↔
      (∑ P : Fin m → F, c P • P = 0) := by
    rw [funext_iff]
    refine forall_congr' fun j ↦ ?_
    rw [Function.comp_apply, monomialFun_single_one F j]
    simp [dotProduct, Finset.sum_apply, mul_comm]
  rw [h0, hj]

/-- Every codeword of ${RM}_q((q - 1)m - 2, m)$ is an even codeword ($\sum_P c(P) = 0$). -/
theorem isEvenCode_rmCodimTwo (m : ℕ) :
    IsEvenCode (rmCodimTwo F m : Set ((Fin m → F) → F)) := by
  rw [isEvenCode_def]
  intro _ hc
  rw [isEvenWord_iff]
  exact ((mem_rmCodimTwo_iff F).mp hc).1

private def weakCompsLE (m r : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (r + 1)).filter fun i ↦ ∑ j, i j ≤ r

private theorem mem_weakCompsLE_iff {m r : ℕ} {i : Fin m → ℕ} :
    i ∈ weakCompsLE m r ↔ ∑ j, i j ≤ r := by
  simp only [weakCompsLE, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ ?_, h⟩⟩
  have hle : i j ≤ ∑ k, i k := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

private theorem card_weakCompsLE (m r : ℕ) :
    #(weakCompsLE m r) = (m + r).choose r := by
  induction m generalizing r with
  | zero =>
    have huniv : weakCompsLE 0 r = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun _ ↦ mem_weakCompsLE_iff.mpr (by simp)
    rw [huniv, Finset.card_univ, Fintype.card_unique, zero_add, Nat.choose_self]
  | succ m ih =>
    have hsplit : #(weakCompsLE (m + 1) r) =
        ∑ a ∈ Finset.range (r + 1),
          #((weakCompsLE (m + 1) r).filter fun i ↦ i (Fin.last m) = a) := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, mem_weakCompsLE_iff]
        refine ⟨fun hi ↦ ⟨i (Fin.last m), ?_, hi, rfl⟩, ?_⟩
        · have hle : i (Fin.last m) ≤ ∑ j, i j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
          omega
        · rintro ⟨_, _, hi, _⟩
          exact hi
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro i ha hb
        exact hab (((Finset.mem_filter.mp ha).2).symm.trans (Finset.mem_filter.mp hb).2)
    have hfib : ∀ a ∈ Finset.range (r + 1),
        #((weakCompsLE (m + 1) r).filter fun i ↦ i (Fin.last m) = a) =
          #(weakCompsLE m (r - a)) := by
      intro a ha
      have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      refine Finset.card_bij (fun i _ ↦ Fin.init i) (fun i hi ↦ ?_)
        (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun f hf ↦ ?_)
      · rcases Finset.mem_filter.mp hi with ⟨hi_mem, hlast⟩
        rw [mem_weakCompsLE_iff] at hi_mem ⊢
        rw [Fin.sum_univ_castSucc] at hi_mem
        change ∑ k : Fin m, Fin.init i k ≤ r - a
        have hinit : ∑ k : Fin m, i k.castSucc = ∑ k : Fin m, Fin.init i k := rfl
        omega
      · have h1 := (Finset.mem_filter.mp hi₁).2
        have h2 := (Finset.mem_filter.mp hi₂).2
        ext j
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · exact h1.trans h2.symm
        · exact congrFun heq k
      · refine ⟨Fin.snoc (α := fun _ ↦ ℕ) f a, Finset.mem_filter.mpr ⟨?_, by simp⟩,
          by ext k; simp⟩
        rw [mem_weakCompsLE_iff] at hf ⊢
        rw [Fin.sum_univ_castSucc]
        have hinit :
            (∑ k : Fin m, Fin.snoc (α := fun _ ↦ ℕ) f a k.castSucc) = ∑ k : Fin m, f k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Fin.snoc_castSucc]
        rw [hinit, Fin.snoc_last]
        omega
    rw [hsplit, Finset.sum_congr rfl hfib]
    simp_rw [ih]
    have href : (∑ a ∈ Finset.range (r + 1), (m + (r - a)).choose (r - a)) =
        ∑ k ∈ Finset.range (r + 1), (m + k).choose k := by
      simpa using Finset.sum_range_reflect (fun k ↦ (m + k).choose k) (r + 1)
    rw [href]
    have hcomm : (∑ k ∈ Finset.range (r + 1), (m + k).choose k) =
        ∑ k ∈ Finset.range (r + 1), (k + m).choose m := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [add_comm m k, ← Nat.choose_symm (by omega : k ≤ k + m)]
      congr 1
      omega
    rw [hcomm, Nat.sum_range_add_choose r m, show r + m + 1 = m + 1 + r by omega,
      ← Nat.choose_symm (by omega : m + 1 ≤ m + 1 + r)]
    congr 1
    omega

private theorem sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (B : Finset α) :
    ∑ S ∈ B.powerset, (-1 : ℤ) ^ #S = if B = ∅ then 1 else 0 := by
  classical
  have hbinom := add_pow (-1 : ℤ) (1 : ℤ) #B
  simp only [neg_add_cancel, one_pow, mul_one] at hbinom
  rw [Finset.powerset_card_biUnion, Finset.sum_biUnion]
  · have hcard : ∀ k ∈ Finset.range (#B + 1),
        (∑ S ∈ B.powersetCard k, (-1 : ℤ) ^ #S) = (-1 : ℤ) ^ k * (#B).choose k := by
      intro k _
      have : ∀ S ∈ B.powersetCard k, (-1 : ℤ) ^ #S = (-1 : ℤ) ^ k := fun S hS ↦ by
        rw [(Finset.mem_powersetCard.mp hS).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
        mul_comm]
    rw [Finset.sum_congr rfl hcard]
    by_cases hB : B = ∅
    · subst hB; simp
    · rw [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hB))] at hbinom
      rw [ite_eq_right hB, ← hbinom]
  · intro x _ y _ hxy
    exact Finset.pairwise_disjoint_powersetCard B hxy

private theorem card_weakCompsLE_filter_ge {m r q : ℕ} (S : Finset (Fin m)) :
    #((weakCompsLE m r).filter fun i ↦ ∀ j ∈ S, q ≤ i j) =
      if #S * q ≤ r then (m + r - #S * q).choose (r - #S * q) else 0 := by
  classical
  by_cases hle : #S * q ≤ r
  · rw [ite_eq_left hle, Nat.add_sub_assoc hle m, ← card_weakCompsLE m (r - #S * q)]
    refine Finset.card_bij (fun i _ j ↦ if j ∈ S then i j - q else i j)
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun f hf ↦ ?_)
    · rcases Finset.mem_filter.mp hi with ⟨hi_mem, hiS⟩
      rw [mem_weakCompsLE_iff] at hi_mem ⊢
      have hsum_add : (∑ j : Fin m, (if j ∈ S then i j - q else i j)) + #S * q = ∑ j, i j := by
        have hterm : ∀ j : Fin m, (if j ∈ S then i j - q else i j) + (if j ∈ S then q else 0) =
            i j := fun j ↦ by
          by_cases hj : j ∈ S
          · simp [hj, Nat.sub_add_cancel (hiS j hj)]
          · simp [hj]
        rw [← Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib]
        simp [Finset.sum_ite_mem]
      omega
    · ext j
      have hj := congrFun heq j
      by_cases hjS : j ∈ S
      · have h1 := (Finset.mem_filter.mp hi₁).2 j hjS
        have h2 := (Finset.mem_filter.mp hi₂).2 j hjS
        simp only [ite_eq_left hjS] at hj
        omega
      · simpa [hjS] using hj
    · refine ⟨fun j ↦ if j ∈ S then f j + q else f j, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [mem_weakCompsLE_iff] at hf ⊢
        have hterm : ∀ j : Fin m, (if j ∈ S then f j + q else f j) =
            f j + (if j ∈ S then q else 0) := fun j ↦ by
          by_cases hj : j ∈ S <;> simp [hj]
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib]
        simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
        omega
      · intro j hj
        simp [hj]
      · ext j
        by_cases hj : j ∈ S <;> simp [hj]
  · rw [ite_eq_right hle, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi hS
    rw [mem_weakCompsLE_iff] at hi
    have hsumS : #S * q ≤ ∑ j ∈ S, i j := by
      calc
        #S * q = ∑ _ ∈ S, q := by simp
        _ ≤ ∑ j ∈ S, i j := Finset.sum_le_sum fun j hj ↦ hS j hj
    have hle_univ : ∑ j ∈ S, i j ≤ ∑ j : Fin m, i j :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    omega

/-- **Generalized Reed–Muller dimension formula `(1)`** (Section 2, ``, p. 2):
for any finite field `F` ($q = |F|$), `m : ℕ`, and `r : ℕ`,
$$\dim_F {RM}_q(r, m) =
  \sum_{k = 0}^{m} (-1)^k \binom{m}{k} \binom{m + r - kq}{r - kq},$$
where the binomial term vanishes whenever $r < kq$. -/
theorem finrank_reedMullerCode_eq_altSum (r m : ℕ) :
    (Module.finrank F (reedMullerCode F (r : ℤ) m) : ℤ) =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ k * ((m.choose k : ℕ) : ℤ) *
          (if k * Fintype.card F ≤ r then
            (((m + r - k * Fintype.card F).choose (r - k * Fintype.card F) : ℕ) : ℤ)
          else 0) := by
  classical
  let q := Fintype.card F
  rw [finrank_reedMullerCode]
  have hfilter_eq :
      ((reducedExponents q m).filter fun i ↦ (∑ j, i j : ℤ) ≤ (r : ℤ)) =
        (weakCompsLE m r).filter fun i ↦ ∀ j : Fin m, i j < q := by
    ext i
    simp only [Finset.mem_filter, mem_reducedExponents_iff, mem_weakCompsLE_iff]
    norm_cast
    exact and_comm
  rw [hfilter_eq]
  have hind : ∀ i : Fin m → ℕ,
      (if ∀ j : Fin m, i j < q then (1 : ℤ) else 0) =
        ∑ S : Finset (Fin m), if ∀ j ∈ S, q ≤ i j then (-1 : ℤ) ^ #S else 0 := by
    intro i
    let B : Finset (Fin m) := Finset.univ.filter fun j ↦ q ≤ i j
    have hB_empty : B = ∅ ↔ ∀ j : Fin m, i j < q := by
      simp [B, Finset.eq_empty_iff_forall_notMem]
    have hsum_sub : (∑ S : Finset (Fin m), if ∀ j ∈ S, q ≤ i j then (-1 : ℤ) ^ #S else 0) =
        ∑ S ∈ B.powerset, (-1 : ℤ) ^ #S := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext S
      simp [B, Finset.subset_iff]
    rw [hsum_sub, sum_powerset_neg_one_pow]
    simp [hB_empty]
  have hLHS :
      ((#((weakCompsLE m r).filter fun i ↦ ∀ j : Fin m, i j < q) : ℕ) : ℤ) =
        ∑ i ∈ weakCompsLE m r, if ∀ j : Fin m, i j < q then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole]
  rw [hLHS]
  calc
    (∑ i ∈ weakCompsLE m r, if ∀ j : Fin m, i j < q then (1 : ℤ) else 0)
      = ∑ i ∈ weakCompsLE m r,
          ∑ S : Finset (Fin m), if ∀ j ∈ S, q ≤ i j then (-1 : ℤ) ^ #S else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ hind i
    _ = ∑ S : Finset (Fin m),
          ∑ i ∈ weakCompsLE m r, if ∀ j ∈ S, q ≤ i j then (-1 : ℤ) ^ #S else 0 :=
          Finset.sum_comm
    _ = ∑ S : Finset (Fin m), (-1 : ℤ) ^ #S *
          (if #S * q ≤ r then (((m + r - #S * q).choose (r - #S * q) : ℕ) : ℤ) else 0) := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
            card_weakCompsLE_filter_ge]
          split_ifs <;> simp
    _ = ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset, (-1 : ℤ) ^ #S *
          (if #S * q ≤ r then (((m + r - #S * q).choose (r - #S * q) : ℕ) : ℤ) else 0) := by
          simp
    _ = ∑ k ∈ Finset.range (m + 1),
          (-1 : ℤ) ^ k * ((m.choose k : ℕ) : ℤ) *
            (if k * q ≤ r then (((m + r - k * q).choose (r - k * q) : ℕ) : ℤ) else 0) := by
          rw [Finset.powerset_card_biUnion, Finset.card_univ, Fintype.card_fin,
            Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hconst : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
                (-1 : ℤ) ^ #S *
                  (if #S * q ≤ r then (((m + r - #S * q).choose (r - #S * q) : ℕ) : ℤ) else 0) =
                (-1 : ℤ) ^ k *
                  (if k * q ≤ r then (((m + r - k * q).choose (r - k * q) : ℕ) : ℤ) else 0) := by
              intro S hS
              rw [(Finset.mem_powersetCard.mp hS).2]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          · intro x _ y _ hxy
            exact Finset.pairwise_disjoint_powersetCard _ hxy

/-- **Proposition 1 (Dimension)** (``): for every $m \ge 1$ and $n = q^m$, the dimension
of the generalized Reed–Muller code ${RM}_q((q - 1)m - 2, m)$ is $n - m - 1$. -/
@[simp]
theorem finrank_rmCodimTwo (m : ℕ) :
    Module.finrank F (rmCodimTwo F m) = Fintype.card F ^ m - m - 1 := by
  have hdual := Submodule.finrank_add_finrank_euclideanDual (rmCodimTwo F m)
  rw [euclideanDual_rmCodimTwo, finrank_reedMullerCode_one, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hdual
  omega

/-- The cardinality of ${RM}_q((q - 1)m - 2, m)$ is $q^{q^m - m - 1}$. -/
@[simp]
theorem ncard_rmCodimTwo (m : ℕ) :
    (rmCodimTwo F m : Set ((Fin m → F) → F)).ncard =
      Fintype.card F ^ (Fintype.card F ^ m - m - 1) := by
  rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, Module.natCard_eq_pow_finrank (K := F),
    Nat.card_eq_fintype_card, finrank_rmCodimTwo]

/-- Every nonzero codeword `c ∈ rmCodimTwo F m` has Hamming weight at least `3`. -/
theorem three_le_hammingNorm_of_mem_rmCodimTwo [DecidableEq F] {m : ℕ} {c : (Fin m → F) → F}
    (hc : c ∈ rmCodimTwo F m) (hc0 : c ≠ 0) :
    3 ≤ hammingNorm c := by
  rcases (mem_rmCodimTwo_iff F).mp hc with ⟨hsum0, hsumP⟩
  by_contra hlt
  push Not at hlt
  have hpos : 0 < hammingNorm c := hammingNorm_pos_iff.mpr hc0
  have h12 : hammingNorm c = 1 ∨ hammingNorm c = 2 := by omega
  rcases h12 with h1 | h2
  · obtain ⟨P₀, hP₀⟩ := Finset.card_eq_one.mp h1
    have hMem : P₀ ∈ Finset.univ.filter (fun P ↦ c P ≠ 0) := by rw [hP₀]; simp
    have hcP₀ : c P₀ ≠ 0 := (Finset.mem_filter.mp hMem).2
    have hsum_eq : ∑ P : Fin m → F, c P = c P₀ := by
      rw [← Finset.sum_filter_ne_zero, hP₀, Finset.sum_singleton]
    exact hcP₀ (hsum_eq.symm.trans hsum0)
  · obtain ⟨P₀, P₁, hne, hpair⟩ := Finset.card_eq_two.mp h2
    have hP₀_mem : P₀ ∈ Finset.univ.filter (fun P ↦ c P ≠ 0) := by rw [hpair]; simp
    have hcP₀ : c P₀ ≠ 0 := (Finset.mem_filter.mp hP₀_mem).2
    have hsum_eq : ∑ P : Fin m → F, c P = c P₀ + c P₁ := by
      rw [← Finset.sum_filter_ne_zero, hpair, Finset.sum_pair hne]
    have hsumP_eq : ∑ P : Fin m → F, c P • P = c P₀ • P₀ + c P₁ • P₁ := by
      have hfilter : (∑ P : Fin m → F, c P • P) =
          ∑ P ∈ Finset.univ.filter (fun P ↦ c P ≠ 0), c P • P := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun P _ hnot ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        simp [hnot]
      rw [hfilter, hpair, Finset.sum_pair hne]
    have hcP₁_eq : c P₁ = -c P₀ := by
      have h0 : c P₀ + c P₁ = 0 := hsum_eq.symm.trans hsum0
      exact eq_neg_of_add_eq_zero_right h0
    have hdiff : c P₀ • (P₀ - P₁) = 0 := by
      calc
        c P₀ • (P₀ - P₁) = c P₀ • P₀ + (-c P₀) • P₁ := by rw [smul_sub, neg_smul, sub_eq_add_neg]
        _ = c P₀ • P₀ + c P₁ • P₁ := by rw [hcP₁_eq]
        _ = 0 := hsumP_eq.symm.trans hsumP
    rcases smul_eq_zero.mp hdiff with h0 | hsub0
    · exact hcP₀ h0
    · exact hne (sub_eq_zero.mp hsub0)

/-- When $|F| \ge 3$, there exists an element $a \in F$ with $a \ne 0$ and $a \ne 1$. -/
theorem exists_ne_zero_ne_one_of_three_le_card (hq : 3 ≤ Fintype.card F) :
    ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
  classical
  have hcard : #({(0 : F), (1 : F)} : Finset F) ≤ 2 := Finset.card_le_two
  have huniv : #(Finset.univ : Finset F) = Fintype.card F := Finset.card_univ
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (by omega : #({(0 : F), 1} : Finset F) < #(Finset.univ : Finset F))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  exact ⟨a, ha.1, ha.2⟩

/-- When $|F| \ge 3$ and $m \ge 1$, there exists a codeword `c ∈ rmCodimTwo F m` of Hamming weight
`3`. -/
theorem exists_hammingNorm_eq_three_rmCodimTwo [DecidableEq F] {m : ℕ}
    (hq : 3 ≤ Fintype.card F) (hm : 1 ≤ m) :
    ∃ c ∈ rmCodimTwo F m, hammingNorm c = 3 := by
  obtain ⟨a, ha0, ha1⟩ := exists_ne_zero_ne_one_of_three_le_card F hq
  let i₀ : Fin m := ⟨0, hm⟩
  let v : Fin m → F := Pi.single i₀ (1 : F)
  let P₀ : Fin m → F := 0
  let P₁ : Fin m → F := v
  let P₂ : Fin m → F := a • v
  have h01 : P₀ ≠ P₁ := fun h ↦
    one_ne_zero (α := F) (by simpa [P₀, P₁, v] using (congrFun h i₀).symm)
  have h02 : P₀ ≠ P₂ := fun h ↦ ha0 (by simpa [P₀, P₂, v] using (congrFun h i₀).symm)
  have h12 : P₁ ≠ P₂ := fun h ↦ ha1 (by simpa [P₁, P₂, v] using (congrFun h i₀).symm)
  let c : (Fin m → F) → F :=
    (a - 1) • (Pi.single P₀ (1 : F) : (Fin m → F) → F) +
      (-a) • (Pi.single P₁ (1 : F) : (Fin m → F) → F) +
      (Pi.single P₂ (1 : F) : (Fin m → F) → F)
  refine ⟨c, ?_, ?_⟩
  · rw [mem_rmCodimTwo_iff]
    constructor
    · simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Fintype.sum_pi_single']
      ring
    · simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
        sum_smul_piSingle_one, Fintype.sum_single_smul, one_smul, P₀, P₁, P₂]
      ext j
      simp
  · have hfilter : Finset.univ.filter (fun P ↦ c P ≠ 0) = {P₀, P₁, P₂} := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases hP0 : P = P₀
      · subst hP0
        simp [c, h01, h02, sub_ne_zero.mpr ha1]
      · by_cases hP1 : P = P₁
        · subst hP1
          simp [c, hP0, h12, ha0]
        · by_cases hP2 : P = P₂
          · subst hP2
            simp [c, hP0, hP1]
          · simp [c, hP0, hP1, hP2]
    rw [hammingNorm, hfilter, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [h12]
    · simp [h01, h02]

/-- **Proposition 1 (Minimum distance)** (``): for $q \ge 3$ and $m \ge 1$, the minimum
distance of ${RM}_q((q - 1)m - 2, m)$ is $3$. -/
@[simp]
theorem hammingMinDist_rmCodimTwo [DecidableEq F] {m : ℕ}
    (hq : 3 ≤ Fintype.card F) (hm : 1 ≤ m) :
    (rmCodimTwo F m : Set ((Fin m → F) → F)).hammingMinDist = 3 := by
  obtain ⟨c₀, hc₀, hwt₀⟩ := exists_hammingNorm_eq_three_rmCodimTwo F hq hm
  have hc₀_ne : c₀ ≠ 0 := by
    intro h; subst h; simp at hwt₀
  have hne_bot : (rmCodimTwo F m).toAddSubgroup ≠ ⊥ := by
    intro hbot
    exact hc₀_ne ((AddSubgroup.eq_bot_iff_forall _).mp hbot c₀ hc₀)
  refine le_antisymm ?_ ?_
  · rw [← hwt₀]
    exact Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hc₀ hc₀_ne
  · rw [show (rmCodimTwo F m : Set ((Fin m → F) → F)) =
        ((rmCodimTwo F m).toAddSubgroup : Set ((Fin m → F) → F)) from rfl]
    rw [Set.le_hammingMinDist_iff_hammingNorm hne_bot]
    intro x hx hx0
    exact three_le_hammingNorm_of_mem_rmCodimTwo F hx hx0

/-- **Kasami–Lin–Peterson minimum distance formula `(2)`** (Section 2, ``, p. 2):
for $r = (q - 1)a + b$ with $0 \le b < q - 1$ and $r < (q - 1)m$, the minimum distance of
${RM}_q(r, m)$ is $(q - b) q^{m - a - 1}$. -/
theorem hammingMinDist_reedMullerCode_eq_mul_pow [DecidableEq F] {r m a b : ℕ}
    (hb : b < Fintype.card F - 1) (hr : r = (Fintype.card F - 1) * a + b)
    (hrm : r < (Fintype.card F - 1) * m) :
    (reedMullerCode F (r : ℤ) m : Set ((Fin m → F) → F)).hammingMinDist =
      (Fintype.card F - b) * Fintype.card F ^ (m - a - 1) := by
  set q := Fintype.card F
  have hq : 2 ≤ q := by omega
  have ha_lt_m : a < m := by
    have hmul : (q - 1) * a < (q - 1) * m := by omega
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hrm_le : r ≤ m * (q - 1) := by rw [Nat.mul_comm]; exact le_of_lt hrm
  by_cases hb0 : b = 0
  · subst hb0
    have hdiv : m * (q - 1) - r = (m - a) * (q - 1) + 0 := by
      rw [hr, add_zero, Nat.mul_comm m (q - 1), ← Nat.mul_sub_left_distrib,
        Nat.mul_comm (q - 1) (m - a), add_zero]
    rw [CodingTheory.ReedMuller.hammingMinDist_reedMullerCode_of_divMod F hrm_le (by omega) hdiv,
      zero_add, one_mul, Nat.sub_zero]
    have hpow : m - a = (m - a - 1) + 1 := by omega
    conv_lhs => rw [hpow, pow_succ']
  · have hdiv : m * (q - 1) - r = (m - a - 1) * (q - 1) + (q - 1 - b) := by
      have hma1 : m - a = (m - a - 1) + 1 := by omega
      have h1 : (m - a) * (q - 1) = m * (q - 1) - (q - 1) * a := by
        rw [Nat.mul_comm m (q - 1), Nat.mul_comm (m - a) (q - 1), Nat.mul_sub_left_distrib]
      have h2 : (m - a) * (q - 1) = (m - a - 1) * (q - 1) + (q - 1) := by
        conv_lhs => rw [hma1, Nat.add_mul, one_mul]
      omega
    rw [CodingTheory.ReedMuller.hammingMinDist_reedMullerCode_of_divMod F hrm_le (by omega) hdiv]
    congr 1
    omega

/-- Specialization of the Kasami–Lin–Peterson formula `(2)` (`qaryRMMinDist`) to
$r = (q - 1)m - 2 = (q - 1)(m - 1) + (q - 3)$ for $q \ge 3$ and $m \ge 1$
(Section 2, proof of Proposition 1, p. 2). -/
theorem qaryRMMinDist_rmCodimTwo {q m : ℕ} (hq : 3 ≤ q) (hm : 1 ≤ m) :
    CodingTheory.ReedMuller.qaryRMMinDist q ((q - 1) * m - 2) m = 3 := by
  have hcomm : m * (q - 1) = (q - 1) * m := Nat.mul_comm m (q - 1)
  have h2le : 2 ≤ (q - 1) * m := by
    calc
      2 = 2 * 1 := by decide
      _ ≤ (q - 1) * m := Nat.mul_le_mul (by omega) hm
  have hsub : m * (q - 1) - ((q - 1) * m - 2) = 2 := by omega
  by_cases hq4 : 4 ≤ q
  · have hdiv : m * (q - 1) - ((q - 1) * m - 2) = 0 * (q - 1) + 2 := by
      simpa [zero_mul, zero_add] using hsub
    simpa using CodingTheory.ReedMuller.qaryRMMinDist_eq_of_divMod (q := q) (Q := 0) (R := 2)
      (by omega) hdiv
  · have hq3 : q = 3 := by omega
    subst hq3
    have hdiv : m * (3 - 1) - ((3 - 1) * m - 2) = 1 * (3 - 1) + 0 := by
      simpa using hsub
    simpa using CodingTheory.ReedMuller.qaryRMMinDist_eq_of_divMod (q := 3) (Q := 1) (R := 0)
      (by omega) hdiv

/-- Consistency of `hammingMinDist_rmCodimTwo` with
`CodingTheory.ReedMuller.hammingMinDist_reedMullerCode` and the Kasami–Lin–Peterson formula `(2)`
(Section 2, Proposition 1, p. 2). -/
theorem hammingMinDist_rmCodimTwo_eq_qaryRMMinDist [DecidableEq F] {m : ℕ}
    (hq : 3 ≤ Fintype.card F) (hm : 1 ≤ m) :
    (rmCodimTwo F m : Set ((Fin m → F) → F)).hammingMinDist =
      CodingTheory.ReedMuller.qaryRMMinDist (Fintype.card F) ((Fintype.card F - 1) * m - 2) m := by
  rw [hammingMinDist_rmCodimTwo F hq hm, qaryRMMinDist_rmCodimTwo hq hm]

/-- **Binary extended Hamming code case** (Section 2, p. 2): when $q = |F| = 2$ and $m \ge 2$,
${RM}_2(m - 2, m)$ has dimension $2^m - m - 1$ and minimum distance $4$. -/
theorem binary_rmCodimTwo_params [DecidableEq F] {m : ℕ}
    (hq : Fintype.card F = 2) (hm : 2 ≤ m) :
    Module.finrank F (rmCodimTwo F m) = 2 ^ m - m - 1 ∧
      (rmCodimTwo F m : Set ((Fin m → F) → F)).hammingMinDist = 4 := by
  refine ⟨by rw [finrank_rmCodimTwo, hq], ?_⟩
  have hcast : rmCodimTwo F m = reedMullerCode F ((m - 2 : ℕ) : ℤ) m := by
    rw [rmCodimTwo_def, hq]
    congr 1
    omega
  rw [hcast, CodingTheory.ReedMuller.hammingMinDist_reedMullerCode F (by rw [hq]; omega), hq,
    CodingTheory.ReedMuller.qaryRMMinDist_two (by omega)]
  have hpow : m - (m - 2) = 2 := by omega
  rw [hpow]
  decide

/-- **Proposition 1** (``): for $q \ge 3$, $m \ge 1$, and $n = q^m$, the generalized
Reed–Muller code ${RM}_q((q - 1)m - 2, m)$ has dimension $n - m - 1$ and minimum distance $3$. -/
theorem proposition_1 [DecidableEq F] {m : ℕ} (hq : 3 ≤ Fintype.card F) (hm : 1 ≤ m) :
    Module.finrank F (rmCodimTwo F m) = Fintype.card F ^ m - m - 1 ∧
      (rmCodimTwo F m : Set ((Fin m → F) → F)).hammingMinDist = 3 :=
  ⟨finrank_rmCodimTwo F m, hammingMinDist_rmCodimTwo F hq hm⟩

/-- The packing radius of ${RM}_q((q - 1)m - 2, m)$ is $1$ for $q \ge 3$ and $m \ge 1$. -/
@[simp]
theorem packingRadius_rmCodimTwo [DecidableEq F] {m : ℕ}
    (hq : 3 ≤ Fintype.card F) (hm : 1 ≤ m) :
    packingRadius (rmCodimTwo F m : Set ((Fin m → F) → F)) = 1 := by
  rw [packingRadius_def, hammingMinDist_rmCodimTwo F hq hm]

/-- Any word `y : (Fin m → F) → F` with nonzero coordinate sum `∑ P, y P ≠ 0` has exact Hamming
distance `1` to `rmCodimTwo F m`: specifically, subtracting `(∑ P, y P) • Pi.single P₀ 1` at
`P₀ = (∑ P, y P)⁻¹ • (∑ P, y P • P)` yields a codeword in `rmCodimTwo F m`. -/
theorem hammingDistInf_rmCodimTwo_eq_one_of_sum_ne_zero [DecidableEq F] {m : ℕ}
    {y : (Fin m → F) → F} (hsum : ∑ P : Fin m → F, y P ≠ 0) :
    hammingDistInf y (rmCodimTwo F m : Set ((Fin m → F) → F)) = 1 := by
  let s₀ : F := ∑ P : Fin m → F, y P
  have hs₀ : s₀ ≠ 0 := hsum
  let s : Fin m → F := ∑ P : Fin m → F, y P • P
  let P₀ : Fin m → F := s₀⁻¹ • s
  let c : (Fin m → F) → F := y - s₀ • (Pi.single P₀ (1 : F) : (Fin m → F) → F)
  have hc : c ∈ rmCodimTwo F m := by
    rw [mem_rmCodimTwo_iff]
    constructor
    · simp [c, s₀, Finset.sum_sub_distrib, ← Finset.mul_sum]
    · simp [c, P₀, s, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, sum_smul_piSingle_one,
        smul_smul, mul_inv_cancel₀ hs₀]
  have hdist : hammingDist y c = 1 := by
    rw [hammingDist_eq_hammingNorm]
    have hdiff : -y + c = -(s₀ • (Pi.single P₀ (1 : F) : (Fin m → F) → F)) := by
      dsimp [c]; abel
    rw [hdiff, hammingNorm_neg]
    have hfilter : Finset.univ.filter
        (fun P ↦ (s₀ • (Pi.single P₀ (1 : F) : (Fin m → F) → F)) P ≠ 0) = {P₀} := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply, smul_eq_mul,
        Finset.mem_singleton]
      by_cases hP : P = P₀
      · subst hP; simp [s₀, hsum]
      · simp [hP]
    rw [hammingNorm, hfilter, Finset.card_singleton]
  have hle : hammingDistInf y (rmCodimTwo F m : Set ((Fin m → F) → F)) ≤ 1 :=
    (hammingDistInf_le hc).trans_eq hdist
  have hne0 : hammingDistInf y (rmCodimTwo F m : Set ((Fin m → F) → F)) ≠ 0 := by
    intro h0
    obtain ⟨c', hc', hdist'⟩ :=
      exists_mem_hammingDist_eq_hammingDistInf y ⟨0, Submodule.zero_mem (rmCodimTwo F m)⟩
    have hyc' : y = c' := hammingDist_eq_zero.mp (hdist'.trans h0)
    subst hyc'
    exact hsum ((mem_rmCodimTwo_iff F).mp hc').1
  omega

/-- For any word `y : (Fin m → F) → F` with `∑ P, y P = 0` and `∑ P, y P • P ≠ 0`, and for any
basepoint `P_i : Fin m → F` and nonzero scalar `α : F`, there exists a codeword
`c ∈ rmCodimTwo F m` such that `y - c = α • Pi.single P_i 1 - α • Pi.single P_k 1` with
`P_k = P_i - α⁻¹ • (∑ P, y P • P) ≠ P_i` (so `hammingDist y c = 2` and
`P_i ∈ wordSupport (y - c)`). -/
theorem exists_mem_rmCodimTwo_sub_eq_pair [DecidableEq F] {m : ℕ}
    {y : (Fin m → F) → F} (hsum0 : ∑ P : Fin m → F, y P = 0)
    (hsumP : ∑ P : Fin m → F, y P • P ≠ 0) (P_i : Fin m → F) {α : F} (hα : α ≠ 0) :
    ∃ (P_k : Fin m → F) (c : (Fin m → F) → F),
      P_k ≠ P_i ∧ c ∈ rmCodimTwo F m ∧
        y - c = α • (Pi.single P_i (1 : F) : (Fin m → F) → F) -
          α • (Pi.single P_k (1 : F) : (Fin m → F) → F) := by
  let v : Fin m → F := ∑ P : Fin m → F, y P • P
  let P_k : Fin m → F := P_i - α⁻¹ • v
  have hPk_ne : P_k ≠ P_i := by
    intro h
    have : α⁻¹ • v = 0 := sub_eq_self.mp h
    rcases smul_eq_zero.mp this with h0 | hv0
    · exact inv_ne_zero hα h0
    · exact hsumP hv0
  let w : (Fin m → F) → F :=
    α • (Pi.single P_i (1 : F) : (Fin m → F) → F) -
      α • (Pi.single P_k (1 : F) : (Fin m → F) → F)
  let c : (Fin m → F) → F := y - w
  refine ⟨P_k, c, hPk_ne, ?_, sub_sub_cancel y w⟩
  rw [mem_rmCodimTwo_iff]
  constructor
  · simp [c, w, hsum0, Finset.sum_sub_distrib, ← Finset.mul_sum]
  · have hwP : (∑ P : Fin m → F, w P • P) = v := by
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, Finset.sum_sub_distrib,
        sum_smul_piSingle_one, P_k, smul_sub, smul_smul, mul_inv_cancel₀ hα, one_smul,
        sub_sub_cancel]
    simp only [c, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hwP, v, sub_self]

/-- Any word `y : (Fin m → F) → F` with `∑ P, y P = 0` and `∑ P, y P • P ≠ 0` has exact Hamming
distance `2` to `rmCodimTwo F m`. -/
theorem hammingDistInf_rmCodimTwo_eq_two_of_sum_eq_zero [DecidableEq F] {m : ℕ}
    {y : (Fin m → F) → F} (hsum0 : ∑ P : Fin m → F, y P = 0)
    (hsumP : ∑ P : Fin m → F, y P • P ≠ 0) :
    hammingDistInf y (rmCodimTwo F m : Set ((Fin m → F) → F)) = 2 := by
  obtain ⟨P_k, c, hPk_ne, hc, hyc⟩ :=
    exists_mem_rmCodimTwo_sub_eq_pair F hsum0 hsumP (0 : Fin m → F) one_ne_zero
  have hdist : hammingDist y c = 2 := by
    rw [hammingDist_comm, hammingDist_eq_hammingNorm, ← sub_eq_neg_add, hyc]
    have hfilter :
        Finset.univ.filter (fun P ↦
          ((1 : F) • (Pi.single (0 : Fin m → F) (1 : F) : (Fin m → F) → F) -
            (1 : F) • (Pi.single P_k (1 : F) : (Fin m → F) → F)) P ≠ 0) =
          {0, P_k} := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_smul, Pi.sub_apply,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases hP0 : P = 0
      · subst hP0; simp [hPk_ne.symm]
      · by_cases hPk : P = P_k
        · subst hPk; simp [hP0]
        · simp [hP0, hPk]
    rw [hammingNorm, hfilter, Finset.card_pair hPk_ne.symm]
  have hle : hammingDistInf y (rmCodimTwo F m : Set ((Fin m → F) → F)) ≤ 2 :=
    (hammingDistInf_le hc).trans_eq hdist
  have hnot_le_one : ¬hammingDistInf y (rmCodimTwo F m : Set ((Fin m → F) → F)) ≤ 1 := by
    intro h1
    obtain ⟨c', hc', hdist'⟩ :=
      (hammingDistInf_le_iff ⟨0, Submodule.zero_mem (rmCodimTwo F m)⟩).mp h1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdist' with h0 | h1'
    · have hyc' : y = c' := hammingDist_eq_zero.mp h0
      subst hyc'
      exact hsumP ((mem_rmCodimTwo_iff F).mp hc').2
    · rw [hammingDist_comm, hammingDist_eq_hammingNorm, ← sub_eq_neg_add] at h1'
      obtain ⟨P₀, hP₀⟩ := Finset.card_eq_one.mp h1'
      have hMem : P₀ ∈ Finset.univ.filter (fun P ↦ (y - c') P ≠ 0) := by rw [hP₀]; simp
      have hne0 : (y - c') P₀ ≠ 0 := (Finset.mem_filter.mp hMem).2
      have hsum_diff : ∑ P : Fin m → F, (y - c') P = (y - c') P₀ := by
        rw [← Finset.sum_filter_ne_zero, hP₀, Finset.sum_singleton]
      have hsum_zero : ∑ P : Fin m → F, (y - c') P = 0 := by
        simp [Finset.sum_sub_distrib, hsum0, ((mem_rmCodimTwo_iff F).mp hc').1]
      exact hne0 (hsum_diff.symm.trans hsum_zero)
  omega

/-- Every word `y : (Fin m → F) → F` has Hamming distance at most `2` to `rmCodimTwo F m`. -/
theorem hammingDistInf_rmCodimTwo_le_two [DecidableEq F] (m : ℕ) (y : (Fin m → F) → F) :
    hammingDistInf y (rmCodimTwo F m : Set ((Fin m → F) → F)) ≤ 2 := by
  by_cases hsum0 : ∑ P : Fin m → F, y P = 0
  · by_cases hsumP : ∑ P : Fin m → F, y P • P = 0
    · have hy : y ∈ rmCodimTwo F m := (mem_rmCodimTwo_iff F).mpr ⟨hsum0, hsumP⟩
      rw [hammingDistInf_eq_zero_of_mem hy]
      omega
    · rw [hammingDistInf_rmCodimTwo_eq_two_of_sum_eq_zero F hsum0 hsumP]
  · rw [hammingDistInf_rmCodimTwo_eq_one_of_sum_ne_zero F hsum0]
    omega

/-- **Proposition 2 (Covering radius)** (``): for $m \ge 1$, the covering radius of
${RM}_q((q - 1)m - 2, m)$ is $\rho = 2$. -/
@[simp]
theorem coveringRadius_rmCodimTwo [DecidableEq F] {m : ℕ} (hm : 1 ≤ m) :
    coveringRadius (rmCodimTwo F m : Set ((Fin m → F) → F)) = 2 := by
  classical
  have hne : (rmCodimTwo F m : Set ((Fin m → F) → F)).Nonempty :=
    ⟨0, Submodule.zero_mem (rmCodimTwo F m)⟩
  refine le_antisymm ?_ ?_
  · rw [coveringRadius_def, ite_eq_left hne]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    exact hammingDistInf_rmCodimTwo_le_two F m y
  · let i₀ : Fin m := ⟨0, hm⟩
    let P₁ : Fin m → F := Pi.single i₀ (1 : F)
    have hP₁ : P₁ ≠ 0 := fun h ↦ one_ne_zero (α := F) (by simpa [P₁] using congrFun h i₀)
    let y : (Fin m → F) → F :=
      (Pi.single P₁ (1 : F) : (Fin m → F) → F) -
        (Pi.single (0 : Fin m → F) (1 : F) : (Fin m → F) → F)
    have hy0 : ∑ P : Fin m → F, y P = 0 := by simp [y]
    have hyP : ∑ P : Fin m → F, y P • P ≠ 0 := by
      simp only [y, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Fintype.sum_single_smul,
        one_smul, sub_zero]
      exact hP₁
    have hdist2 : hammingDistInf y (rmCodimTwo F m : Set ((Fin m → F) → F)) = 2 :=
      hammingDistInf_rmCodimTwo_eq_two_of_sum_eq_zero F hy0 hyP
    rw [← hdist2]
    exact hammingDistInf_le_coveringRadius hne y

/-- **Proposition 2 (Quasi-perfectness)** (``): for $q \ge 3$ and $m \ge 1$, the
generalized Reed–Muller code ${RM}_q((q - 1)m - 2, m)$ is a $q$-ary quasi-perfect code. -/
theorem isQuasiPerfectCode_rmCodimTwo [DecidableEq F] {m : ℕ}
    (hq : 3 ≤ Fintype.card F) (hm : 1 ≤ m) :
    IsQuasiPerfectCode (rmCodimTwo F m : Set ((Fin m → F) → F)) := by
  rw [isQuasiPerfectCode_iff, coveringRadius_rmCodimTwo F hm, packingRadius_rmCodimTwo F hq hm]

/-- **Proposition 2** (``): for $q \ge 3$ and $m \ge 1$, the generalized Reed–Muller
code ${RM}_q((q - 1)m - 2, m)$ is a $q$-ary quasi-perfect code with covering radius $\rho = 2$ and
parameters $(q^m, q^{q^m - m - 1}, 3; 2)_q$. -/
theorem proposition_2 [DecidableEq F] {m : ℕ} (hq : 3 ≤ Fintype.card F) (hm : 1 ≤ m) :
    IsQuasiPerfectCode (rmCodimTwo F m : Set ((Fin m → F) → F)) ∧
      HasCodeParameters F (rmCodimTwo F m : Set ((Fin m → F) → F))
        (Fintype.card F ^ m) (Fintype.card F ^ (Fintype.card F ^ m - m - 1)) 3 2 := by
  refine ⟨isQuasiPerfectCode_rmCodimTwo F hq hm, ?_⟩
  refine ⟨by simp, ncard_rmCodimTwo F m, hammingMinDist_rmCodimTwo F hq hm,
    coveringRadius_rmCodimTwo F hm⟩

end Papers.arxiv_2111_00774
