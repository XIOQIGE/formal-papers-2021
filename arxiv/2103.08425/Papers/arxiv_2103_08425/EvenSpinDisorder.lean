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

public import Papers.arxiv_2103_08425.DisorderGeneral

/-!
# Spin-Reversal Symmetric Disorder Solutions (Section 2.3)

This module formalizes Section 2.3 (``) of `arXiv:2103.08425v1`:
1. Central symmetry of the elementary transfer matrix $\Theta$ (`transferMatrix_flip`) and
   profile weights $w$ (`IsCentSymmProfile`) under global spin reversal `flipSpinTuple`.
2. Even-spin interactions (`IsEvenSpinCoupling`, `IsEvenFreeCoupling`) and central symmetry
   of the right-hand side vector $A_{-\sigma} = A_{\sigma}$ (`rhsVec_flip`).
3. Vanishing of all odd-size derived couplings (`disorderDerivedCoupling_odd_eq_zero`,
   `combinedCoupling_isEven`) and the halved formula
   (`disorderDerivedCoupling_even_eq_half_sum`).

## Main declarations

- `Papers.arxiv_2103_08425.flipSpinTuple`: global spin flip `fun i ↦ !(s i)` on any index type.
- `Papers.arxiv_2103_08425.IsCentSymmProfile`,
  `Papers.arxiv_2103_08425.IsEvenSpinCoupling`,
  `Papers.arxiv_2103_08425.IsEvenFreeCoupling`: spin-reversal symmetry predicates.
- `Papers.arxiv_2103_08425.transferMatrix_flip`,
  `Papers.arxiv_2103_08425.rhsVec_flip`,
  `Papers.arxiv_2103_08425.disorderDerivedCoupling_odd_eq_zero`,
  `Papers.arxiv_2103_08425.combinedCoupling_isEven`,
  `Papers.arxiv_2103_08425.disorderDerivedCoupling_even_eq_half_sum`: Section 2.3 even-spin
  disorder reductions.

## Source correspondence

In `main.tex` (`arXiv:2103.08425v1`):
- ``--``: `IsCentSymmProfile`, `IsEvenSpinCoupling`,
  `IsEvenFreeCoupling`, `transferMatrix_flip`, `rhsVec_flip`,
  `disorderDerivedCoupling_odd_eq_zero`, `combinedCoupling_isEven`,
  `disorderDerivedCoupling_even_eq_half_sum`.

## Formalization Notes

None for this module.
-/

public section

namespace Papers.arxiv_2103_08425

open Finset Filter Matrix ProbabilityTheory
open scoped BigOperators Topology

/-! ### 1. Spin-reversal utilities and central symmetry predicates (``) -/

section EvenSpinDisorder

/-- Flip every spin in a configuration (`!s i`). -/
def flipSpinTuple {α : Type*} (s : α → Bool) : α → Bool :=
  fun i ↦ !(s i)

lemma flipSpinTuple_def {α : Type*} (s : α → Bool) :
    flipSpinTuple s = fun i ↦ !(s i) := by
  unfold flipSpinTuple; rfl

@[simp]
lemma flipSpinTuple_apply {α : Type*} (s : α → Bool) (i : α) :
    flipSpinTuple s i = !(s i) := by
  rw [flipSpinTuple_def]

lemma flipSpinTuple_involutive (α : Type*) :
    Function.Involutive (@flipSpinTuple α) := by
  intro s
  ext i
  simp

private lemma isingSpinProd_flipSpinTuple {n : ℕ} (S : Finset (Fin n)) (s : Fin n → Bool) :
    isingSpinProd S (flipSpinTuple s) = (-1 : ℝ) ^ S.card * isingSpinProd S s := by
  simp only [isingSpinProd_def]
  have hterm : ∀ i ∈ S, isingSpin (flipSpinTuple s i) = (-1 : ℝ) * isingSpin (s i) := by
    intro i _
    rw [flipSpinTuple_apply, isingSpin_not]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]

/-- Central symmetry condition on the eigenvector weights $W$:
$w_{-\sigma} = w_{\sigma}$ (``). -/
def IsCentSymmProfile {r : ℕ} {ω : Support r} (W : (ω.phiSubtype → Bool) → ℝ) : Prop :=
  ∀ τ : ω.phiSubtype → Bool, W (flipSpinTuple τ) = W τ

lemma IsCentSymmProfile_def {r : ℕ} {ω : Support r} (W : (ω.phiSubtype → Bool) → ℝ) :
    IsCentSymmProfile W ↔ ∀ τ : ω.phiSubtype → Bool, W (flipSpinTuple τ) = W τ := by
  rw [IsCentSymmProfile]

/-- Even-spin Hamiltonian condition (``): every interaction coefficient involving an
odd number of spins vanishes ($K_S = 0$ when `Odd S.card`). -/
def IsEvenSpinCoupling {r : ℕ} (K : Finset (Fin (r + 1)) → ℝ) : Prop :=
  ∀ S : Finset (Fin (r + 1)), Odd S.card → K S = 0

lemma IsEvenSpinCoupling_def {r : ℕ} (K : Finset (Fin (r + 1)) → ℝ) :
    IsEvenSpinCoupling K ↔ ∀ S : Finset (Fin (r + 1)), Odd S.card → K S = 0 := by
  rw [IsEvenSpinCoupling]

/-- For boundary couplings `K_free` (representing $K_{T \cup \{\omega^r\}}$), even-spin
invariance means `K_free T = 0` whenever `T.card` is even (`|T ∪ {r}|` is odd). -/
def IsEvenFreeCoupling {r : ℕ} (K_free : Finset (Fin r) → ℝ) : Prop :=
  ∀ T : Finset (Fin r), Even T.card → K_free T = 0

lemma IsEvenFreeCoupling_def {r : ℕ} (K_free : Finset (Fin r) → ℝ) :
    IsEvenFreeCoupling K_free ↔ ∀ T : Finset (Fin r), Even T.card → K_free T = 0 := by
  rw [IsEvenFreeCoupling]

/-- Central symmetry of the elementary transfer matrix $\Theta$ under spin reversal when all
interactions involve an even number of spins (``). -/
theorem transferMatrix_flip {r : ℕ} (ω : Support r) {K : Finset (Fin (r + 1)) → ℝ}
    (hK : IsEvenSpinCoupling K) (p q : Fin ω.iMax → Bool) :
    transferMatrix ω K (flipSpinTuple p) (flipSpinTuple q) = transferMatrix ω K p q := by
  have hloc_flip : ∀ w : Fin (ω.iMax + 1) → Bool,
      localEnergy ω K (flipSpinTuple w) = localEnergy ω K w := by
    intro w
    simp only [localEnergy_def]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hodd : Odd S.card
    · simp [hK S hodd]
    · have heven : Even S.card := Nat.not_odd_iff_even.mp hodd
      have hprod :
          (∏ j ∈ S, isingSpin (flipSpinTuple w ⟨ω.pos j, Nat.lt_succ_of_le (ω.pos_le_iMax j)⟩)) =
            ∏ j ∈ S, isingSpin (w ⟨ω.pos j, Nat.lt_succ_of_le (ω.pos_le_iMax j)⟩) := by
        have hterm : ∀ j ∈ S,
            isingSpin (flipSpinTuple w ⟨ω.pos j, Nat.lt_succ_of_le (ω.pos_le_iMax j)⟩) =
              (-1 : ℝ) * isingSpin (w ⟨ω.pos j, Nat.lt_succ_of_le (ω.pos_le_iMax j)⟩) := by
          intro j _
          rw [flipSpinTuple_apply, isingSpin_not]; ring
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]
        obtain ⟨k, hk⟩ := heven
        rw [hk, ← two_mul, pow_mul]
        norm_num
      rw [hprod]
  by_cases hM : 0 < ω.iMax
  · rw [transferMatrix_apply_of_pos ω hM, transferMatrix_apply_of_pos ω hM]
    have hov_iff : (∀ k : Fin (ω.iMax - 1),
        flipSpinTuple p ⟨k.1 + 1, by omega⟩ = flipSpinTuple q ⟨k.1, by omega⟩) ↔
        ∀ k : Fin (ω.iMax - 1), p ⟨k.1 + 1, by omega⟩ = q ⟨k.1, by omega⟩ := by
      simp [flipSpinTuple_apply]
    by_cases hov : ∀ k : Fin (ω.iMax - 1), p ⟨k.1 + 1, by omega⟩ = q ⟨k.1, by omega⟩
    · rw [ite_eq_left (hov_iff.mpr hov), ite_eq_left hov]
      have hjoin : joinWindow hM (flipSpinTuple p) (flipSpinTuple q) =
          flipSpinTuple (joinWindow hM p q) := by
        ext j
        refine Fin.cases ?_ (fun i ↦ ?_) j
        · simp [joinWindow_zero, flipSpinTuple_apply]
        · simp [joinWindow_succ, flipSpinTuple_apply]
      rw [hjoin, hloc_flip]
    · rw [ite_eq_right (fun hc ↦ hov (hov_iff.mp hc)), ite_eq_right (fun hc ↦ hov hc)]
  · have hM0 : ω.iMax = 0 := Nat.eq_zero_of_not_pos hM
    rw [transferMatrix_apply_of_zero ω hM0, transferMatrix_apply_of_zero ω hM0]

/-- Central symmetry of `rhsVec`: $A_{-\sigma} = A_\sigma$ (``). -/
theorem rhsVec_flip {r : ℕ} (ω : Support r) {W : (ω.phiSubtype → Bool) → ℝ}
    (hW_sym : IsCentSymmProfile W) {K_free : Finset (Fin r) → ℝ}
    (hK_free : IsEvenFreeCoupling K_free) (σ : Fin r → Bool) :
    rhsVec ω W K_free (flipSpinTuple σ) = rhsVec ω W K_free σ := by
  have hfree_flip : ∀ σr : Bool,
      freeBoundaryEnergy K_free (flipSpinTuple σ) (!σr) =
        freeBoundaryEnergy K_free σ σr := by
    intro σr
    simp only [freeBoundaryEnergy_def]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases hev : Even T.card
    · simp [hK_free T hev]
    · have hodd : Odd T.card := Nat.not_even_iff_odd.mp hev
      rw [isingSpinProd_flipSpinTuple, isingSpin_not]
      obtain ⟨k, hk⟩ := hodd
      have hpow : (-1 : ℝ) ^ T.card = -1 := by
        rw [hk, pow_add, pow_mul]; norm_num
      rw [hpow]
      ring
  have hshift_flip : ∀ σr : Bool,
      shiftedProfileVec ω W
          (fun k : Fin r ↦ if hk : k.1 + 1 < r then flipSpinTuple σ ⟨k.1 + 1, hk⟩ else !σr) =
        shiftedProfileVec ω W
          (fun k : Fin r ↦ if hk : k.1 + 1 < r then σ ⟨k.1 + 1, hk⟩ else σr) := by
    intro σr
    rw [shiftedProfileVec_def, shiftedProfileVec_def]
    have hfun :
        (fun φ : ω.phiSubtype ↦
          if hk : φ.1.1 + 1 < r then flipSpinTuple σ ⟨φ.1.1 + 1, hk⟩ else !σr) =
          flipSpinTuple (fun φ : ω.phiSubtype ↦
            if hk : φ.1.1 + 1 < r then σ ⟨φ.1.1 + 1, hk⟩ else σr) := by
      ext φ
      rw [flipSpinTuple_apply]
      by_cases hk : φ.1.1 + 1 < r
      · rw [dite_eq_left hk, dite_eq_left hk, flipSpinTuple_apply]
      · rw [dite_eq_right hk, dite_eq_right hk]
    change W (fun φ : ω.phiSubtype ↦
        if hk : φ.1.1 + 1 < r then flipSpinTuple σ ⟨φ.1.1 + 1, hk⟩ else !σr) = _
    rw [hfun]
    exact hW_sym _
  let e_not : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  have hsum_flip :
      (∑ σr : Bool,
        Real.exp (freeBoundaryEnergy K_free (flipSpinTuple σ) σr) *
          shiftedProfileVec ω W
            (fun k : Fin r ↦
              if hk : k.1 + 1 < r then flipSpinTuple σ ⟨k.1 + 1, hk⟩ else σr)) =
        ∑ σr : Bool,
          Real.exp (freeBoundaryEnergy K_free σ σr) *
            shiftedProfileVec ω W
              (fun k : Fin r ↦ if hk : k.1 + 1 < r then σ ⟨k.1 + 1, hk⟩ else σr) := by
    refine (Fintype.sum_equiv e_not _ _ (fun σr ↦ ?_)).symm
    have henot : e_not σr = !σr := rfl
    rw [henot, hfree_flip, hshift_flip]
  have hred_flip : reducedProfileVec ω W (flipSpinTuple σ) = reducedProfileVec ω W σ := by
    rw [reducedProfileVec_def, reducedProfileVec_def]
    change W (flipSpinTuple (fun φ : ω.phiSubtype ↦ σ φ.1)) = _
    exact hW_sym _
  rw [rhsVec_def, rhsVec_def, hsum_flip, hred_flip]

/-- Vanishing of odd-size derived couplings under spin-reversal invariance (``):
if $W$ is centrally symmetric and `IsEvenFreeCoupling K_free`, then every nonempty odd-size
subset $S \subseteq \Omega'$ has `disorderDerivedCoupling ω W K_free S = 0`. -/
theorem disorderDerivedCoupling_odd_eq_zero {r : ℕ} (ω : Support r)
    {W : (ω.phiSubtype → Bool) → ℝ} (hW_sym : IsCentSymmProfile W)
    {K_free : Finset (Fin r) → ℝ} (hK_free : IsEvenFreeCoupling K_free)
    {S : NonemptySubset r} (hodd : Odd S.1.card) :
    disorderDerivedCoupling ω W K_free S = 0 := by
  rw [disorderDerivedCoupling_def]
  have hfull :
      ∑ σ : NonAllTrueBool r, isingSpinProd S.1 σ.1 * rhsVec ω W K_free σ.1 =
        ∑ σ : Fin r → Bool, isingSpinProd S.1 σ * rhsVec ω W K_free σ := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun σ : Fin r → Bool ↦ σ ≠ fun _ ↦ true)
      (fun σ ↦ isingSpinProd S.1 σ * rhsVec ω W K_free σ)]
    have hzero :
        ∑ σ : { σ : Fin r → Bool // ¬ (σ ≠ fun _ ↦ true) },
          isingSpinProd S.1 σ.1 * rhsVec ω W K_free σ.1 = 0 := by
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have hσ : σ.1 = fun _ ↦ true := not_not.mp σ.2
      rw [hσ, rhsVec_all_true, mul_zero]
    rw [hzero, add_zero]
  have hneg :
      ∑ σ : Fin r → Bool, isingSpinProd S.1 σ * rhsVec ω W K_free σ =
        -(∑ σ : Fin r → Bool, isingSpinProd S.1 σ * rhsVec ω W K_free σ) := by
    have hflip_sum :
        ∑ σ : Fin r → Bool, isingSpinProd S.1 (flipSpinTuple σ) *
            rhsVec ω W K_free (flipSpinTuple σ) =
          ∑ σ : Fin r → Bool, isingSpinProd S.1 σ * rhsVec ω W K_free σ :=
      Fintype.sum_equiv (flipSpinTuple_involutive (Fin r)).toPerm _ _ fun _ ↦ rfl
    have hterm_neg : ∀ σ : Fin r → Bool,
        isingSpinProd S.1 (flipSpinTuple σ) * rhsVec ω W K_free (flipSpinTuple σ) =
          -(isingSpinProd S.1 σ * rhsVec ω W K_free σ) := by
      intro σ
      rw [isingSpinProd_flipSpinTuple, rhsVec_flip ω hW_sym hK_free σ]
      obtain ⟨k, hk⟩ := hodd
      have hpow : (-1 : ℝ) ^ S.1.card = -1 := by
        rw [hk, pow_add, pow_mul]; norm_num
      rw [hpow]
      ring
    simp_rw [hterm_neg, Finset.sum_neg_distrib] at hflip_sum
    exact hflip_sum.symm
  have hsum0 : ∑ σ : Fin r → Bool, isingSpinProd S.1 σ * rhsVec ω W K_free σ = 0 := by
    linarith
  rw [hfull, hsum0, neg_zero, zero_div]

/-- Full combined coupling satisfies `IsEvenSpinCoupling` when `W` is centrally symmetric and
`K_free` is even-free (``). -/
theorem combinedCoupling_isEven {r : ℕ} (ω : Support r)
    {W : (ω.phiSubtype → Bool) → ℝ} (hW_sym : IsCentSymmProfile W)
    {K_free : Finset (Fin r) → ℝ} (hK_free : IsEvenFreeCoupling K_free) :
    IsEvenSpinCoupling (combinedCoupling K_free (disorderDerivedCoupling ω W K_free)) := by
  intro S hodd
  rw [combinedCoupling_def]
  split_ifs with hlast hne
  · let T := (S.erase (Fin.last r)).preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn
    have hS_eq : S = insert (Fin.last r) (T.map Fin.castSuccEmb) := by
      ext x
      rw [mem_insert, Finset.mem_map]
      constructor
      · intro hx
        by_cases hx_last : x = Fin.last r
        · exact Or.inl hx_last
        · right
          have hlt : x.1 < r := lt_of_le_of_ne (Fin.is_le x) (Fin.val_ne_of_ne hx_last)
          have heq : Fin.castSuccEmb ⟨x.1, hlt⟩ = x := Fin.ext rfl
          refine ⟨⟨x.1, hlt⟩, Finset.mem_preimage.mpr (Finset.mem_erase.mpr ?_), heq⟩
          exact ⟨hx_last, heq.symm ▸ hx⟩
      · rintro (rfl | ⟨y, hy, rfl⟩)
        · exact hlast
        · exact (Finset.mem_erase.mp (Finset.mem_preimage.mp hy)).2
    have hnot : Fin.last r ∉ T.map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
      rintro ⟨x, _, hx⟩
      exact x.isLt.ne hx
    have hcard : S.card = T.card + 1 := by
      calc S.card = (insert (Fin.last r) (T.map Fin.castSuccEmb)).card := by rw [← hS_eq]
        _ = (T.map Fin.castSuccEmb).card + 1 := Finset.card_insert_of_notMem hnot
        _ = T.card + 1 := by rw [Finset.card_map]
    have hTeven : Even T.card := Nat.not_odd_iff_even.mp (by
      rw [hcard] at hodd
      exact Nat.odd_add_one.mp hodd)
    exact hK_free T hTeven
  · let T := S.preimage Fin.castSuccEmb Fin.castSuccEmb.injective.injOn
    have hS_eq : S = T.map Fin.castSuccEmb := by
      ext x
      rw [Finset.mem_map]
      constructor
      · intro hx
        have hx_last : x ≠ Fin.last r := fun h ↦ hlast (h ▸ hx)
        have hlt : x.1 < r := lt_of_le_of_ne (Fin.is_le x) (Fin.val_ne_of_ne hx_last)
        have heq : Fin.castSuccEmb ⟨x.1, hlt⟩ = x := Fin.ext rfl
        exact ⟨⟨x.1, hlt⟩, Finset.mem_preimage.mpr (heq.symm ▸ hx), heq⟩
      · rintro ⟨y, hy, rfl⟩
        exact Finset.mem_preimage.mp hy
    have hTodd : Odd T.card := by
      rw [hS_eq, Finset.card_map] at hodd
      exact hodd
    exact disorderDerivedCoupling_odd_eq_zero ω hW_sym hK_free hTodd
  · rfl

/-- Halved even-spin disorder formula (``): for $1 \le r$, centrally symmetric $W$,
and `IsEvenFreeCoupling K_free`, every nonempty even-size subset $S \subseteq \Omega'$ satisfies
$K_S = -2^{-(r-1)} \sum_{\sigma \in \{\pm 1\}^{r-1}} \bigl(\prod_{j \in S} \sigma_j\bigr)
A_{\sigma, +1}$. -/
theorem disorderDerivedCoupling_even_eq_half_sum {r : ℕ} (hr : 1 ≤ r) (ω : Support r)
    {W : (ω.phiSubtype → Bool) → ℝ} (hW_sym : IsCentSymmProfile W)
    {K_free : Finset (Fin r) → ℝ} (hK_free : IsEvenFreeCoupling K_free)
    {S : NonemptySubset r} (heven : Even S.1.card) :
    disorderDerivedCoupling ω W K_free S =
      -(∑ τ : Fin (r - 1) → Bool,
          let στ : Fin r → Bool := fun i ↦ if h : i.1 < r - 1 then τ ⟨i.1, h⟩ else true
          isingSpinProd S.1 στ * rhsVec ω W K_free στ) /
        (2 : ℝ) ^ (r - 1) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, r = m + 1 := ⟨r - 1, by omega⟩
  subst hm
  have hr_sub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  simp only [hr_sub]
  let f : (Fin (m + 1) → Bool) → ℝ := fun σ ↦ isingSpinProd S.1 σ * rhsVec ω W K_free σ
  have hfull :
      ∑ σ : NonAllTrueBool (m + 1), f σ.1 = ∑ σ : Fin (m + 1) → Bool, f σ := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun σ : Fin (m + 1) → Bool ↦ σ ≠ fun _ ↦ true) f]
    have hzero : ∑ σ : { σ : Fin (m + 1) → Bool // ¬ (σ ≠ fun _ ↦ true) }, f σ.1 = 0 := by
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have hσ : σ.1 = fun _ ↦ true := not_not.mp σ.2
      dsimp [f]; rw [hσ, rhsVec_all_true, mul_zero]
    rw [hzero, add_zero]
  have hf_even : ∀ σ : Fin (m + 1) → Bool, f (flipSpinTuple σ) = f σ := by
    intro σ
    dsimp [f]
    rw [isingSpinProd_flipSpinTuple, rhsVec_flip ω hW_sym hK_free σ]
    obtain ⟨k, hk⟩ := heven
    have hpow : (-1 : ℝ) ^ S.1.card = 1 := by
      rw [hk, ← two_mul, pow_mul]; norm_num
    rw [hpow, one_mul]
  let e_split : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) :=
    { toFun := fun ⟨τ, b⟩ ↦ Fin.snoc (α := fun _ ↦ Bool) τ b
      invFun := fun σ ↦ (Fin.init σ, σ (Fin.last m))
      left_inv := fun ⟨τ, b⟩ ↦ by
        ext <;> simp [Fin.init]
      right_inv := fun σ ↦ by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp
        · simp [Fin.init] }
  have hsum_split :
      (∑ σ : Fin (m + 1) → Bool, f σ) =
        2 * ∑ τ : Fin m → Bool, f (Fin.snoc (α := fun _ ↦ Bool) τ true) := by
    rw [← Fintype.sum_equiv e_split _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hsum_bool : ∀ τ : Fin m → Bool,
        (∑ b : Bool, f (e_split (τ, b))) =
          f (Fin.snoc (α := fun _ ↦ Bool) τ true) +
            f (Fin.snoc (α := fun _ ↦ Bool) τ false) := by
      intro τ
      rw [Fintype.sum_bool]
      rfl
    simp_rw [hsum_bool, Finset.sum_add_distrib]
    have hfalse_eq_true :
        (∑ τ : Fin m → Bool, f (Fin.snoc (α := fun _ ↦ Bool) τ false)) =
          ∑ τ : Fin m → Bool, f (Fin.snoc (α := fun _ ↦ Bool) τ true) := by
      let pFlip := (flipSpinTuple_involutive (Fin m)).toPerm
      refine (Fintype.sum_equiv pFlip _ _ (fun τ ↦ ?_)).symm
      have hperm : pFlip τ = flipSpinTuple τ := rfl
      rw [hperm]
      have hsnoc : Fin.snoc (α := fun _ ↦ Bool) (flipSpinTuple τ) false =
          flipSpinTuple (Fin.snoc (α := fun _ ↦ Bool) τ true) := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [flipSpinTuple_apply]
        · simp [flipSpinTuple_apply]
      rw [hsnoc, hf_even]
    rw [hfalse_eq_true, two_mul]
  rw [disorderDerivedCoupling_def]
  change -(∑ σ : NonAllTrueBool (m + 1), f σ.1) / (2 : ℝ) ^ (m + 1) = _
  rw [hfull, hsum_split, pow_succ']
  have hsnoc_eq : ∀ (τ : Fin m → Bool) (i : Fin (m + 1)),
      (if h : i.1 < m then τ ⟨i.1, h⟩ else true) = Fin.snoc (α := fun _ ↦ Bool) τ true i := by
    intro τ i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp [j.isLt]
  have hsum_congr :
      ∑ τ : Fin m → Bool, f (Fin.snoc (α := fun _ ↦ Bool) τ true) =
        ∑ τ : Fin m → Bool,
          let στ : Fin (m + 1) → Bool := fun i ↦ if h : i.1 < m then τ ⟨i.1, h⟩ else true
          isingSpinProd S.1 στ * rhsVec ω W K_free στ := by
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have heq : Fin.snoc (α := fun _ ↦ Bool) τ true =
        fun i : Fin (m + 1) ↦ if h : i.1 < m then τ ⟨i.1, h⟩ else true :=
      funext (fun i ↦ (hsnoc_eq τ i).symm)
    dsimp [f]
    rw [heq]
  rw [hsum_congr]
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hpow2 : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [← neg_mul]
  field_simp [h2, hpow2]
  rfl

end EvenSpinDisorder

end Papers.arxiv_2103_08425

end
