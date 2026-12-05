module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianqi Feng, Jun Zhao, Liangyun Chen,
   "Conformal $(\si,\t)$-Derivations on Lie conformal superalgebras", arXiv:2105.09292,
   https://arxiv.org/abs/2105.09292. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09292.Counterexamples
public import PaperLib.Algebra.LieSuperalgebra.ConformalEndomorphismBracket

/-!
# Lie Conformal Superalgebra Counterexamples and Odd-Parity Witnesses

Constructs the general `ZMod 2`-graded current Lie conformal superalgebra `curSuperLieConformal`,
the centerless 3-dimensional Lie conformal superalgebra `Cur(S₃)` (`ℛ 1 ≠ ⊥`), odd-parity
non-vacuity witnesses (`θ = 1` derivations and `koszulSign 1 1 = -1`), the `σ = 1`
non-homogeneous counterexample `prop_4_4_counterexample_one` to Proposition 4.4, and compiling
disproofs for Theorem 4.9(iv) at `δ = 0` and Proposition 4.12
non-automorphisms.
-/

namespace Papers.arxiv_2105_09292

open scoped Polynomial
open LieConformalSuperalgebra Superalgebra
open LieSuperalgebra (LieConformalSuperalgebra)
open LieSuperalgebra.LieConformalSuperalgebra

public section

noncomputable section

/-! ### `ZMod 2`-graded current Lie conformal superalgebras -/

/-- `ZMod 2`-grading on `CurSpace ι` determined by basis parities `par : ι → ZMod 2`. -/
def curSuperGrading {ι : Type*} (par : ι → ZMod 2) (θ : ZMod 2) :
    Submodule ℚ (CurSpace ι) where
  carrier := {x : CurSpace ι | ∀ pi : ℕ × ι, par pi.2 ≠ θ → x pi = 0}
  add_mem' hx hy pi hpi := by simp [hx pi hpi, hy pi hpi]
  zero_mem' _ _ := rfl
  smul_mem' c _ hx pi hpi := by simp [hx pi hpi]

@[simp] theorem mem_curSuperGrading_iff {ι : Type*} {par : ι → ZMod 2} {θ : ZMod 2}
    {x : CurSpace ι} :
    x ∈ curSuperGrading par θ ↔ ∀ pi : ℕ × ι, par pi.2 ≠ θ → x pi = 0 := Iff.rfl

theorem curBasis_mem_curSuperGrading {ι : Type*} (par : ι → ZMod 2) (p : ℕ) (i : ι) :
    curBasis p i ∈ curSuperGrading par (par i) := by
  classical
  intro ⟨q, j⟩ hne; simp only [curBasis_apply]
  split_ifs with h
  · exact absurd (h.2 ▸ rfl) hne
  · rfl

/-- Homogeneous projection onto the parity-`θ` component of `curSuperGrading par`. -/
def curSuperProj {ι : Type*} (par : ι → ZMod 2) (θ : ZMod 2) :
    CurSpace ι →ₗ[ℚ] CurSpace ι :=
  CurSpace.lsum fun pi ↦
    LinearMap.toSpanSingleton ℚ (CurSpace ι) (if par pi.2 = θ then curBasis pi.1 pi.2 else 0)

@[simp] private theorem curSuperProj_curBasis {ι : Type*} (par : ι → ZMod 2) (θ : ZMod 2)
    (p : ℕ) (i : ι) :
    curSuperProj par θ (curBasis p i) = if par i = θ then curBasis p i else 0 := by
  simp [curSuperProj]

/-- `curSuperProj par θ x` belongs to the parity-`θ` graded piece `curSuperGrading par θ`. -/
theorem curSuperProj_mem {ι : Type*} (par : ι → ZMod 2) (θ : ZMod 2) (x : CurSpace ι) :
    curSuperProj par θ x ∈ curSuperGrading par θ := by
  induction x using CurSpace.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact (curSuperGrading par θ).add_mem ha hb
  | single pi r =>
    simp only [map_smul, curSuperProj_curBasis]
    split_ifs with h
    · exact (curSuperGrading par θ).smul_mem r (h ▸ curBasis_mem_curSuperGrading par pi.1 pi.2)
    · simp

private theorem curSuperProj_add {ι : Type*} (par : ι → ZMod 2) (x : CurSpace ι) :
    curSuperProj par 0 x + curSuperProj par 1 x = x := by
  induction x using CurSpace.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, add_add_add_comm, ha, hb]
  | single pi r =>
    simp only [map_smul, curSuperProj_curBasis]
    rcases eq_zero_or_eq_one (par pi.2) with h | h <;> simp [h]

private theorem curSuperProj_of_mem_same {ι : Type*} {par : ι → ZMod 2} {θ : ZMod 2}
    {x : CurSpace ι} (hx : x ∈ curSuperGrading par θ) :
    curSuperProj par θ x = x := by
  conv_lhs => rw [← CurSpace.sum_single x]
  conv_rhs => rw [← CurSpace.sum_single x]
  rw [map_sum]; refine Finset.sum_congr rfl fun pi hpi ↦ ?_
  have hp : par pi.2 = θ := by
    by_contra hne; exact (CurSpace.mem_support_iff.mp hpi) (hx pi hne)
  simp [curSuperProj_curBasis, hp]

private theorem curSuperProj_of_mem_ne {ι : Type*} {par : ι → ZMod 2} {θ η : ZMod 2}
    {x : CurSpace ι} (hx : x ∈ curSuperGrading par θ) (hne : η ≠ θ) :
    curSuperProj par η x = 0 := by
  conv_lhs => rw [← CurSpace.sum_single x]
  rw [map_sum]; apply Finset.sum_eq_zero; intro pi hpi
  have hp : par pi.2 = θ := by
    by_contra h0; exact (CurSpace.mem_support_iff.mp hpi) (hx pi h0)
  simp [curSuperProj_curBasis, hp, hne.symm]

instance {ι : Type*} (par : ι → ZMod 2) : DirectSum.Decomposition (curSuperGrading par) where
  decompose' x :=
    DirectSum.of (fun θ ↦ ↥(curSuperGrading par θ)) 0
        ⟨curSuperProj par 0 x, curSuperProj_mem par 0 x⟩ +
      DirectSum.of (fun θ ↦ ↥(curSuperGrading par θ)) 1
        ⟨curSuperProj par 1 x, curSuperProj_mem par 1 x⟩
  left_inv x := by simp [curSuperProj_add]
  right_inv d := by
    have hd_eq : d = DirectSum.of (fun θ ↦ ↥(curSuperGrading par θ)) 0 (d 0) +
        DirectSum.of (fun θ ↦ ↥(curSuperGrading par θ)) 1 (d 1) := by
      ext θ : 1; rcases eq_zero_or_eq_one θ with rfl | rfl
      · simp [DirectSum.of_eq_of_ne (1 : ZMod 2) (0 : ZMod 2) _ (by decide)]
      · simp [DirectSum.of_eq_of_ne (0 : ZMod 2) (1 : ZMod 2) _ (by decide)]
    have hcoe : (DirectSum.coeAddMonoidHom (curSuperGrading par)) d =
        (d 0 : CurSpace ι) + (d 1 : CurSpace ι) := by
      conv_lhs => rw [hd_eq]
      rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
    ext θ : 1; rcases eq_zero_or_eq_one θ with rfl | rfl
    · simp only [DirectSum.add_apply, DirectSum.of_eq_same,
        DirectSum.of_eq_of_ne (1 : ZMod 2) (0 : ZMod 2) _ (by decide), add_zero]
      apply Subtype.ext
      change curSuperProj par 0 ((DirectSum.coeAddMonoidHom (curSuperGrading par)) d) =
        (d 0 : CurSpace ι)
      rw [hcoe, map_add, curSuperProj_of_mem_same (d 0).2,
        curSuperProj_of_mem_ne (d 1).2 (by decide : (0 : ZMod 2) ≠ 1), add_zero]
    · simp only [DirectSum.add_apply, DirectSum.of_eq_same,
        DirectSum.of_eq_of_ne (0 : ZMod 2) (1 : ZMod 2) _ (by decide), zero_add]
      apply Subtype.ext
      change curSuperProj par 1 ((DirectSum.coeAddMonoidHom (curSuperGrading par)) d) =
        (d 1 : CurSpace ι)
      rw [hcoe, map_add, curSuperProj_of_mem_ne (d 0).2 (by decide : (1 : ZMod 2) ≠ 0),
        curSuperProj_of_mem_same (d 1).2, zero_add]

instance {ι : Type*} (par : ι → ZMod 2) : IsEvenTranslation ℚ (curSuperGrading par) where
  partial_mem_grading {θ x} hx := by
    rw [curX_smul_eq, ← CurSpace.sum_single x, map_sum]
    refine (curSuperGrading par θ).sum_mem fun pi hpi ↦ ?_
    have hp : par pi.2 = θ := by
      by_contra hne; exact (CurSpace.mem_support_iff.mp hpi) (hx pi hne)
    rw [map_smul, curPartial_curBasis]
    exact (curSuperGrading par θ).smul_mem _ (hp ▸ curBasis_mem_curSuperGrading par _ _)

private theorem curBasisNProd_super_skew {ι : Type*} [Fintype ι] (par : ι → ZMod 2)
    (c : ι → ι → ι → ℚ)
    (hc_skew : ∀ i j k, c i j k = -((koszulSign (par i) (par j) : ℤ) : ℚ) * c j i k)
    (n p q : ℕ) (i j : ι) :
    curBasisNProd c n (p, i) (q, j) = -(koszulSign (par i) (par j) •
      ∑ k ∈ Finset.range (p + q + 1), ((-1 : ℚ) ^ (k + n) * (k.factorial : ℚ)⁻¹) •
        ((Polynomial.X ^ k : ℚ[X]) • curBasisNProd c (n + k) (q, j) (p, i))) := by
  let H : ℕ → ι → ℚ := fun k r ↦ if q ≤ n + k ∧ n + k ≤ p + q then -((n.factorial : ℚ) *
    ((-1 : ℚ) ^ (n + k - q) * ((n + k).choose n : ℚ) * (p.choose (n + k - q) : ℚ)) * c i j r)
    else 0
  have hks : ∀ x : CurSpace ι, koszulSign (par i) (par j) • x =
      ((koszulSign (par i) (par j) : ℤ) : ℚ) • x := fun x ↦ by
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ]
  have hterm : ∀ k : ℕ, koszulSign (par i) (par j) • (((-1 : ℚ) ^ (k + n) * (k.factorial : ℚ)⁻¹) •
      ((Polynomial.X ^ k : ℚ[X]) • curBasisNProd c (n + k) (q, j) (p, i))) =
      ∑ r : ι, H k r • curBasis (p + q - n) r := by
    intro k; dsimp only [H]; rw [hks]; by_cases hk : q ≤ n + k ∧ n + k ≤ p + q
    · have hk' : q ≤ n + k ∧ n + k ≤ q + p := ⟨hk.1, by omega⟩
      have hexp : q + p - (n + k) + k = p + q - n := by omega
      simp only [curBasisNProd_def, hk', and_self, ↓reduceIte, hk, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [smul_comm (Polynomial.X ^ k : ℚ[X]), smul_comm (Polynomial.X ^ k : ℚ[X]),
        curX_pow_smul_curBasis, hexp, smul_smul, smul_smul, smul_smul]
      refine congrArg (fun a : ℚ ↦ a • curBasis (p + q - n) r) ?_
      have hfac : ((n + k).factorial : ℚ) =
          (k.factorial : ℚ) * (n.factorial : ℚ) * ((n + k).choose n : ℚ) := by
        have h := mul_choose_eq_factorial (a := n + k) (b := n)
        have hle : n ≤ n + k := Nat.le_add_right n k
        simp only [hle, ↓reduceIte, Nat.add_sub_cancel_left] at h; rw [← h]; ring
      have hkne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hpow : (-1 : ℚ) ^ (k + n) * (-1 : ℚ) ^ q = (-1 : ℚ) ^ (n + k - q) := by
        have h := neg_one_pow_sub_eq (a := k + n + q) (b := 2 * q) (by omega)
        have h2 : (-1 : ℚ) ^ (2 * q) = 1 := by rw [pow_mul]; norm_num
        have heq1 : k + n + q - 2 * q = n + k - q := by omega
        rw [heq1, h2, mul_one, pow_add] at h; exact h.symm
      have hc_eq : ((koszulSign (par i) (par j) : ℤ) : ℚ) * c j i r = -c i j r := by
        rw [hc_skew i j r]; ring
      rw [hfac]
      calc _ = ((-1 : ℚ) ^ (k + n) * (-1 : ℚ) ^ q) * ((k.factorial : ℚ)⁻¹ * (k.factorial : ℚ)) *
              (n.factorial : ℚ) * ((n + k).choose n : ℚ) * (p.choose (n + k - q) : ℚ) *
              (((koszulSign (par i) (par j) : ℤ) : ℚ) * c j i r) := by ring
        _ = _ := by rw [hpow, inv_mul_cancel₀ hkne, hc_eq]; ring
    · have hk' : ¬ (q ≤ n + k ∧ n + k ≤ q + p) := fun h ↦ hk ⟨h.1, by omega⟩
      simp [curBasisNProd_def, hk, hk']
  rw [Finset.smul_sum]; simp_rw [hterm]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  simp only [curBasisNProd_def, ← Finset.sum_smul, Finset.smul_sum]
  have hsum_all : ∀ r : ι, -(∑ k ∈ Finset.range (p + q + 1), H k r) = ((n.factorial : ℚ) *
      c i j r) * ∑ s ∈ Finset.range (p + 1), (-1 : ℚ) ^ s * (p.choose s : ℚ) *
        ((q + s).choose n : ℚ) := by
    intro r; dsimp only [H]; rw [← Finset.sum_filter, ← Finset.sum_neg_distrib]
    have hsplit : (∑ s ∈ Finset.range (p + 1),
        (-1 : ℚ) ^ s * (p.choose s : ℚ) * ((q + s).choose n : ℚ)) =
        ∑ s ∈ (Finset.range (p + 1)).filter (fun s ↦ n ≤ q + s),
          (-1 : ℚ) ^ s * (p.choose s : ℚ) * ((q + s).choose n : ℚ) := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _); intro s _ hs
      simp only [Finset.mem_filter, not_and, not_le] at hs
      have hch0 : ((q + s).choose n : ℚ) = 0 := by
        exact_mod_cast Nat.choose_eq_zero_of_lt (hs (by assumption))
      simp [hch0]
    rw [hsplit, Finset.mul_sum]; refine Finset.sum_nbij' (fun k ↦ n + k - q) (fun s ↦ q + s - n)
      (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega)
      (fun s hs ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢; omega)
      (fun k hk ↦ by simp only [Finset.mem_filter] at hk; omega)
      (fun s hs ↦ by simp only [Finset.mem_filter] at hs; omega) (fun k hk ↦ by
        simp only [Finset.mem_filter] at hk
        have hqs : q + (n + k - q) = n + k := by omega
        rw [neg_neg, hqs]; ring)
  split_ifs with hpn
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_smul, ← neg_smul]; refine congrArg (fun a : ℚ ↦ a • curBasis (p + q - n) r) ?_
    rw [hsum_all r, ← skew_binomial_id p q n]; simp only [hpn, and_self, ↓reduceIte]; ring
  · symm; apply Finset.sum_eq_zero; intro r _
    rw [← neg_smul, hsum_all r, ← skew_binomial_id p q n]; simp [hpn]

private theorem curBasisNProd_super_jacobi {ι : Type*} [Fintype ι] (par : ι → ZMod 2)
    (c : ι → ι → ι → ℚ) (hc_jacobi : ∀ i j k l, ∑ r : ι, (c j k r * c i r l -
      ((koszulSign (par i) (par j) : ℤ) : ℚ) * c i k r * c j r l - c i j r * c r k l) = 0)
    (m n p q s : ℕ) (i j l : ι) :
    curNProd c m (curBasis p i) (curBasisNProd c n (q, j) (s, l)) =
      (∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) •
        curNProd c (m + n - k) (curBasisNProd c k (p, i) (q, j)) (curBasis s l)) +
      koszulSign (par i) (par j) •
        curNProd c n (curBasis q j) (curBasisNProd c m (p, i) (s, l)) := by
  let G : ℕ → ι → ι → ℚ := fun k u r ↦
    if p + q ≤ m + n ∧ m + n ≤ p + q + s ∧ p ≤ k ∧ k ≤ p + q then
      (-1 : ℚ) ^ (p + q) * (m.factorial : ℚ) * (n.factorial : ℚ) *
        (s.choose (m + n - p - q) : ℚ) *
        ((-1 : ℚ) ^ (k - p) * (q.choose (k - p) : ℚ) * ((m + n - k).choose n : ℚ)) *
        (c i j r * c r l u) else 0
  have ht2 : (∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) •
        curNProd c (m + n - k) (curBasisNProd c k (p, i) (q, j)) (curBasis s l)) =
      ∑ u : ι, (∑ r : ι, if p ≤ m ∧ q ≤ n ∧ m + n ≤ p + q + s then
          (-1 : ℚ) ^ (p + q) * (m.factorial : ℚ) * (n.factorial : ℚ) *
            ((s.choose (m + n - p - q) : ℚ) * ((m + n - p - q).choose (n - q) : ℚ)) *
            (c i j r * c r l u) else 0) • curBasis (p + q + s - m - n) u := by
    have hk_term : ∀ k ∈ Finset.range (m + 1), (m.choose k : ℚ) •
          curNProd c (m + n - k) (curBasisNProd c k (p, i) (q, j)) (curBasis s l) =
        ∑ u : ι, (∑ r : ι, G k u r) • curBasis (p + q + s - m - n) u := by
      intro k hk; dsimp only [G]; have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      conv_lhs => rw [curBasisNProd_def]; dsimp only
      by_cases hpk : p ≤ k ∧ k ≤ p + q
      · simp only [hpk, and_self, ↓reduceIte, map_smul, map_sum, LinearMap.smul_apply,
          LinearMap.sum_apply, curNProd_curBasis]
        by_cases hmnk : p + q - k ≤ m + n - k ∧ m + n - k ≤ p + q - k + s
        · have hexp1 : m + n - k - (p + q - k) = m + n - p - q := by omega
          have hexp2 : p + q - k + s - (m + n - k) = p + q + s - m - n := by omega
          have hcond : p + q ≤ m + n ∧ m + n ≤ p + q + s ∧ p ≤ k ∧ k ≤ p + q :=
            ⟨by omega, by omega, hpk.1, hpk.2⟩
          simp only [curBasisNProd_def, hmnk, and_self, ↓reduceIte, Finset.smul_sum, smul_smul,
            hexp1, hexp2, hcond]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [← Finset.sum_smul]
          refine congrArg (fun a : ℚ ↦ a • curBasis (p + q + s - m - n) u)
            (Finset.sum_congr rfl fun r _ ↦ ?_)
          have hfac1 : (m.choose k : ℚ) * (k.factorial : ℚ) * ((m - k).factorial : ℚ) =
              (m.factorial : ℚ) := by simpa [hk_le] using mul_choose_eq_factorial (a := m) (b := k)
          have hfac2 : ((m + n - k).factorial : ℚ) =
              (n.factorial : ℚ) * ((m - k).factorial : ℚ) * ((m + n - k).choose n : ℚ) := by
            have h := mul_choose_eq_factorial (a := m + n - k) (b := n)
            have heq : m + n - k - n = m - k := by omega
            have hle : n ≤ m + n - k := by omega
            simp only [hle, ↓reduceIte, heq] at h; rw [← h]; ring
          have hpow : (-1 : ℚ) ^ p * (-1 : ℚ) ^ (p + q - k) =
              (-1 : ℚ) ^ (p + q) * (-1 : ℚ) ^ (k - p) := by
            have h := neg_one_pow_sub_eq (a := p + q) (b := k - p) (by omega)
            have heq1 : p + q - (k - p) = p + (p + q - k) := by omega
            rw [heq1, pow_add] at h; exact h
          rw [hfac2, ← hfac1]
          calc _ = ((-1 : ℚ) ^ p * (-1 : ℚ) ^ (p + q - k)) * ((m.choose k : ℚ) *
                  (k.factorial : ℚ) * ((m - k).factorial : ℚ)) * (n.factorial : ℚ) *
                  (s.choose (m + n - p - q) : ℚ) * ((q.choose (k - p) : ℚ) *
                  ((m + n - k).choose n : ℚ)) * (c i j r * c r l u) := by ring
            _ = _ := by rw [hpow]; ring
        · simp only [curBasisNProd_def, hmnk, ↓reduceIte, Finset.sum_const_zero, smul_zero]
          symm; refine Finset.sum_eq_zero fun _ _ ↦ ?_
          rw [Finset.sum_eq_zero, zero_smul]; intro _ _; split_ifs <;> first | omega | rfl
      · simp only [hpk, ↓reduceIte, map_zero, LinearMap.zero_apply, smul_zero]
        symm; refine Finset.sum_eq_zero fun _ _ ↦ ?_
        rw [Finset.sum_eq_zero, zero_smul]; intro _ _; split_ifs <;> tauto
    rw [Finset.sum_congr rfl hk_term, Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp_rw [← Finset.sum_smul]; rw [Finset.sum_comm]
    refine congrArg (fun a : ℚ ↦ a • curBasis (p + q + s - m - n) u)
      (Finset.sum_congr rfl fun r _ ↦ ?_)
    dsimp only [G]; by_cases hpqmn : p + q ≤ m + n ∧ m + n ≤ p + q + s
    · have hsum_k : (∑ k ∈ Finset.range (m + 1),
          if p + q ≤ m + n ∧ m + n ≤ p + q + s ∧ p ≤ k ∧ k ≤ p + q then
            (-1 : ℚ) ^ (p + q) * (m.factorial : ℚ) * (n.factorial : ℚ) *
              (s.choose (m + n - p - q) : ℚ) *
              ((-1 : ℚ) ^ (k - p) * (q.choose (k - p) : ℚ) * ((m + n - k).choose n : ℚ)) *
              (c i j r * c r l u) else 0) =
          ((-1 : ℚ) ^ (p + q) * (m.factorial : ℚ) * (n.factorial : ℚ) *
            (s.choose (m + n - p - q) : ℚ) * (c i j r * c r l u)) * ∑ t ∈ Finset.range (q + 1),
              (-1 : ℚ) ^ t * (q.choose t : ℚ) * ((m + n - p - t).choose n : ℚ) := by
        rw [← Finset.sum_filter]; have hsplit : (∑ t ∈ Finset.range (q + 1),
            (-1 : ℚ) ^ t * (q.choose t : ℚ) * ((m + n - p - t).choose n : ℚ)) =
            ∑ t ∈ (Finset.range (q + 1)).filter (fun t ↦ p + t ≤ m),
              (-1 : ℚ) ^ t * (q.choose t : ℚ) * ((m + n - p - t).choose n : ℚ) := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _); intro t ht_mem hs
          have ht_le : t ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_mem)
          simp only [Finset.mem_filter, ht_mem, true_and, not_le] at hs
          have hch0 : ((m + n - p - t).choose n : ℚ) = 0 := by
            exact_mod_cast Nat.choose_eq_zero_of_lt (by omega : m + n - p - t < n)
          simp [hch0]
        rw [hsplit, Finset.mul_sum]; refine Finset.sum_nbij' (fun k ↦ k - p) (fun t ↦ p + t)
          (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega)
          (fun t ht ↦ by simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega)
          (fun k hk ↦ by simp only [Finset.mem_filter] at hk; omega)
          (fun t ht ↦ by simp only [Finset.mem_filter] at ht; omega) (fun k hk ↦ by
            simp only [Finset.mem_filter] at hk
            have hmnk : m + n - k = m + n - p - (k - p) := by omega
            rw [hmnk]; ring)
      rw [hsum_k, ← jacobi_binomial_id p q m n hpqmn.1]
      by_cases hqn : q ≤ n
      · by_cases hpm : p ≤ m
        · have hcond : p ≤ m ∧ q ≤ n ∧ m + n ≤ p + q + s := ⟨hpm, hqn, hpqmn.2⟩
          simp only [hqn, hcond, and_self, ↓reduceIte]; ring
        · have hch0 : ((m + n - p - q).choose (n - q) : ℚ) = 0 := by
            exact_mod_cast Nat.choose_eq_zero_of_lt (by omega : m + n - p - q < n - q)
          simp only [hqn, hpm, false_and, ↓reduceIte, hch0, mul_zero]
      · simp only [hqn, and_false, false_and, ↓reduceIte, mul_zero]
    · have hcond : ¬ (p ≤ m ∧ q ≤ n ∧ m + n ≤ p + q + s) := by omega
      simp only [hcond, ↓reduceIte]; apply Finset.sum_eq_zero; intro x _
      have hkx : ¬ (p + q ≤ m + n ∧ m + n ≤ p + q + s ∧ p ≤ x ∧ x ≤ p + q) := by tauto
      simp [hkx]
  have hks : ∀ x : CurSpace ι, koszulSign (par i) (par j) • x =
      ((koszulSign (par i) (par j) : ℤ) : ℚ) • x := fun x ↦ by
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ]
  rw [curBasisNProd_left_right c m n p q s i j l, ht2,
    curBasisNProd_left_right c n m q p s j i l, hks, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hexp : q + p + s - n - m = p + q + s - m - n := by omega
  rw [hexp, smul_smul, ← add_smul]
  refine congrArg (fun a : ℚ ↦ a • curBasis (p + q + s - m - n) u) ?_
  split_ifs with h1 h2
  · have hpow : (-1 : ℚ) ^ (q + p) = (-1 : ℚ) ^ (p + q) := by rw [add_comm]
    obtain ⟨hb1, hb2⟩ := binom_triple_eq p q s m n h1.1 h1.2.1 h1.2.2
    simp only [hpow, ← hb1, ← hb2, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hjac := congrArg (fun x ↦ ((-1 : ℚ) ^ (p + q) * (m.factorial : ℚ) * (n.factorial : ℚ) *
      ((s.choose (n - q) : ℚ) * ((q + s - n).choose (m - p) : ℚ))) * x) (hc_jacobi i j l u)
    rw [Finset.mul_sum, mul_zero] at hjac
    have hdiff : (∑ r : ι, (-1 : ℚ) ^ (p + q) * (m.factorial : ℚ) * (n.factorial : ℚ) *
        ((s.choose (n - q) : ℚ) * ((q + s - n).choose (m - p) : ℚ)) *
        (c j l r * c i r u)) -
      (∑ r : ι, ((-1 : ℚ) ^ (p + q) * (m.factorial : ℚ) * (n.factorial : ℚ) *
          ((s.choose (n - q) : ℚ) * ((q + s - n).choose (m - p) : ℚ)) *
          (c i j r * c r l u) +
        ((koszulSign (par i) (par j) : ℤ) : ℚ) * ((-1 : ℚ) ^ (p + q) * (n.factorial : ℚ) *
          (m.factorial : ℚ) * ((s.choose (n - q) : ℚ) * ((q + s - n).choose (m - p) : ℚ)) *
          (c i l r * c j r u)))) = 0 := by
      rw [← Finset.sum_sub_distrib, ← hjac]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    exact sub_eq_zero.mp hdiff
  · omega
  · omega
  · simp [Finset.sum_const_zero]

private theorem curNProd_super_jacobi_basis {ι : Type*} [Fintype ι] (par : ι → ZMod 2)
    (c : ι → ι → ι → ℚ) (hc_jacobi : ∀ i j k l, ∑ r : ι, (c j k r * c i r l -
      ((koszulSign (par i) (par j) : ℤ) : ℚ) * c i k r * c j r l - c i j r * c r k l) = 0)
    (m n p q : ℕ) (i j : ι) (d : CurSpace ι) :
    curNProd c m (curBasis p i) (curNProd c n (curBasis q j) d) =
      (∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) •
        curNProd c (m + n - k) (curBasisNProd c k (p, i) (q, j)) d) +
      koszulSign (par i) (par j) •
        curNProd c n (curBasis q j) (curNProd c m (curBasis p i) d) := by
  induction d using CurSpace.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]
    abel
  | single ul t =>
    simp only [map_smul, curNProd_curBasis]
    rw [curBasisNProd_super_jacobi par c hc_jacobi m n p q ul.1 i j ul.2,
      smul_add, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_comm]
    · rw [smul_comm]

/-- Constructs a `ZMod 2`-graded current Lie conformal superalgebra on `CurSpace ι`. -/
@[instance_reducible] def curSuperLieConformal {ι : Type*} [Fintype ι] (par : ι → ZMod 2)
    (c : ι → ι → ι → ℚ) (hc_grad : ∀ i j k, c i j k ≠ 0 → par k = par i + par j)
    (hc_skew : ∀ i j k, c i j k = -((koszulSign (par i) (par j) : ℤ) : ℚ) * c j i k)
    (hc_jacobi : ∀ i j k l, ∑ r : ι, (c j k r * c i r l -
      ((koszulSign (par i) (par j) : ℤ) : ℚ) * c i k r * c j r l - c i j r * c r k l) = 0) :
    LieConformalSuperalgebra ℚ (curSuperGrading par) where
  nProd := curNProd c
  nProd_eventually_zero a b :=
    ⟨a.support.sup Prod.fst + b.support.sup Prod.fst + 1,
      fun _ hn ↦ curNProd_eq_zero_of_sup_lt c a b hn⟩
  nProd_mem_grading n i j a b ha hb := by
    rw [← CurSpace.sum_single a, ← CurSpace.sum_single b]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, curNProd_curBasis]
    refine (curSuperGrading par (i + j)).sum_mem fun qj hqj ↦
      (curSuperGrading par (i + j)).smul_mem _
        ((curSuperGrading par (i + j)).sum_mem fun pi hpi ↦
          (curSuperGrading par (i + j)).smul_mem _ ?_)
    have hpi_par : par pi.2 = i := by
      by_contra hne; exact (CurSpace.mem_support_iff.mp hpi) (ha pi hne)
    have hqj_par : par qj.2 = j := by
      by_contra hne; exact (CurSpace.mem_support_iff.mp hqj) (hb qj hne)
    simp only [curBasisNProd_def]; split_ifs
    · refine (curSuperGrading par (i + j)).smul_mem _
        ((curSuperGrading par (i + j)).sum_mem fun k _ ↦ ?_)
      by_cases hck : c pi.2 qj.2 k = 0
      · simp [hck]
      · have hk : par k = i + j := (hc_grad pi.2 qj.2 k hck).trans (by rw [hpi_par, hqj_par])
        exact (curSuperGrading par (i + j)).smul_mem _
          (hk ▸ curBasis_mem_curSuperGrading par _ k)
    · exact (curSuperGrading par (i + j)).zero_mem
  partial_nProd n a b := by rw [curX_smul_eq]; exact curNProd_partial_left c n a b
  nProd_skew n i j a b ha hb := by
    refine ⟨a.support.sup Prod.fst + b.support.sup Prod.fst + 1,
      fun k hk ↦ curNProd_eq_zero_of_sup_lt c b a (by omega), ?_⟩
    set N := a.support.sup Prod.fst + b.support.sup Prod.fst + 1
    have hlhs : curNProd c n a b = ∑ qj ∈ b.support, ∑ pi ∈ a.support,
        (a pi * b qj) • curBasisNProd c n pi qj := by
      conv_lhs => rw [← CurSpace.sum_single a, ← CurSpace.sum_single b]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, curNProd_curBasis,
        Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun qj _ ↦ Finset.sum_congr rfl fun pi _ ↦ ?_
      rw [mul_comm]
    have hrhs : -(koszulSign i j • ∑ k ∈ Finset.range N,
          ((-1 : ℚ) ^ (k + n) * (k.factorial : ℚ)⁻¹) •
            ((Polynomial.X ^ k : ℚ[X]) • curNProd c (n + k) b a)) =
        ∑ qj ∈ b.support, ∑ pi ∈ a.support, (a pi * b qj) • (-(koszulSign i j •
          ∑ k ∈ Finset.range N, ((-1 : ℚ) ^ (k + n) * (k.factorial : ℚ)⁻¹) •
            ((Polynomial.X ^ k : ℚ[X]) • curBasisNProd c (n + k) qj pi))) := by
      conv_lhs => rw [← CurSpace.sum_single a, ← CurSpace.sum_single b]
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, curNProd_curBasis,
        Finset.smul_sum, smul_neg, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_comm (s := Finset.range N)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun qj _ ↦ Finset.sum_congr rfl fun pi _ ↦
        Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Units.smul_def, Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ,
        ← Int.cast_smul_eq_zsmul ℚ, smul_comm (Polynomial.X ^ k : ℚ[X]) (a pi),
        smul_comm (Polynomial.X ^ k : ℚ[X]) (b qj), smul_smul, smul_smul, smul_smul, smul_smul,
        smul_smul, neg_inj]
      exact congrArg (fun s : ℚ ↦ s • ((Polynomial.X ^ k : ℚ[X]) •
        curBasisNProd c (n + k) qj pi)) (by ring)
    rw [hlhs, hrhs]; refine Finset.sum_congr rfl fun qj hqj ↦ Finset.sum_congr rfl fun pi hpi ↦ ?_
    have hpi_par : par pi.2 = i := by
      by_contra hne; exact (CurSpace.mem_support_iff.mp hpi) (ha pi hne)
    have hqj_par : par qj.2 = j := by
      by_contra hne; exact (CurSpace.mem_support_iff.mp hqj) (hb qj hne)
    have hpi_le : pi.1 ≤ a.support.sup Prod.fst := Finset.le_sup hpi
    have hqj_le : qj.1 ≤ b.support.sup Prod.fst := Finset.le_sup hqj
    congr 1; rw [← hpi_par, ← hqj_par, curBasisNProd_super_skew par c hc_skew n pi.1 qj.1]
    congr 2; exact Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk_not ↦ by
      rw [Finset.mem_range, not_lt] at hk_not
      have hnot : ¬ (qj.1 ≤ n + k ∧ n + k ≤ qj.1 + pi.1) := by omega
      simp [curBasisNProd_def, hnot]
  nProd_jacobi m n i j a b d ha hb := by
    conv_lhs => rw [← CurSpace.sum_single a, ← CurSpace.sum_single b]
    conv_rhs => rw [← CurSpace.sum_single a, ← CurSpace.sum_single b]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum]
    rw [Finset.sum_comm (s := Finset.range (m + 1))]
    simp_rw [Finset.sum_comm (s := Finset.range (m + 1))]
    conv_rhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun qj hqj ↦ ?_
    have hqj_par : par qj.2 = j := by
      by_contra hne; exact (CurSpace.mem_support_iff.mp hqj) (hb qj hne)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun pi hpi ↦ ?_
    have hpi_par : par pi.2 = i := by
      by_contra hne; exact (CurSpace.mem_support_iff.mp hpi) (ha pi hne)
    have hbasis := congrArg (fun x : CurSpace ι ↦ (a pi * b qj) • x)
      (curNProd_super_jacobi_basis par c hc_jacobi m n pi.1 qj.1 pi.2 qj.2 d)
    simp only [smul_add, Finset.smul_sum, smul_smul] at hbasis
    refine Eq.trans ?_ (hbasis.trans ?_)
    · rw [smul_comm (b qj) (a pi), ← smul_smul]
    · rw [hpi_par, hqj_par]; congr 1
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [curNProd_curBasis, smul_smul, smul_smul]
        congr 1; ring
      · simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
        congr 1; ring

/-! ### Centerless Lie conformal superalgebra `Cur(S₃)` (`ℛ 1 ≠ ⊥`) and odd-parity witnesses -/

/-- Parities on `S₃ = span {e₀, e₁, ψ}`: `e₀, e₁` are even (`0`), `ψ` is odd (`1`). -/
@[expose] def s3Par (i : Fin 3) : ZMod 2 := if i = 2 then 1 else 0

/-- Structure constants of the 3-dimensional simple Lie superalgebra `S₃`
(`[e₀, e₁] = 2e₁`, `[e₀, ψ] = ψ`, `[ψ, ψ] = e₁`). -/
@[expose] def s3Coeff (i j k : Fin 3) : ℚ :=
  if i = 0 ∧ j = 1 ∧ k = 1 then 2
  else if i = 1 ∧ j = 0 ∧ k = 1 then -2
  else if i = 0 ∧ j = 2 ∧ k = 2 then 1
  else if i = 2 ∧ j = 0 ∧ k = 2 then -1
  else if i = 2 ∧ j = 2 ∧ k = 1 then 1
  else 0

theorem s3Coeff_def (i j k : Fin 3) :
    s3Coeff i j k =
      if i = 0 ∧ j = 1 ∧ k = 1 then 2
      else if i = 1 ∧ j = 0 ∧ k = 1 then -2
      else if i = 0 ∧ j = 2 ∧ k = 2 then 1
      else if i = 2 ∧ j = 0 ∧ k = 2 then -1
      else if i = 2 ∧ j = 2 ∧ k = 1 then 1
      else 0 := rfl

theorem s3Coeff_grad (i j k : Fin 3) (h : s3Coeff i j k ≠ 0) :
    s3Par k = s3Par i + s3Par j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [s3Coeff, s3Par] at h ⊢ <;>
    first | contradiction | decide

theorem s3Coeff_skew (i j k : Fin 3) :
    s3Coeff i j k = -((koszulSign (s3Par i) (s3Par j) : ℤ) : ℚ) * s3Coeff j i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [s3Coeff, s3Par, koszulSign_eq_ite]

theorem s3Coeff_jacobi (i j k l : Fin 3) :
    ∑ r : Fin 3, (s3Coeff j k r * s3Coeff i r l -
      ((koszulSign (s3Par i) (s3Par j) : ℤ) : ℚ) * s3Coeff i k r * s3Coeff j r l -
      s3Coeff i j r * s3Coeff r k l) = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [s3Coeff, s3Par, koszulSign_eq_ite] <;> norm_num

/-- The 3-dimensional Lie conformal superalgebra `Cur(S₃)` over `ℚ` (`ℛ 1 ≠ ⊥`). -/
@[instance_reducible] def curS3 : LieConformalSuperalgebra ℚ (curSuperGrading s3Par) :=
  curSuperLieConformal s3Par s3Coeff s3Coeff_grad s3Coeff_skew s3Coeff_jacobi

theorem curS3_odd_nontrivial :
    curSuperGrading s3Par 1 ≠ ⊥ := by
  intro h
  have hmem : curBasis 0 (2 : Fin 3) ∈ curSuperGrading s3Par 1 :=
    show curBasis 0 (2 : Fin 3) ∈ curSuperGrading s3Par (s3Par 2) from
      curBasis_mem_curSuperGrading s3Par 0 (2 : Fin 3)
  rw [h, Submodule.mem_bot] at hmem
  have h0 := DFunLike.congr_fun hmem (0, (2 : Fin 3))
  simp [curBasis_apply] at h0

theorem curS3_center_eq_bot :
    let _ := curS3; center (curSuperGrading s3Par) = ⊥ := by
  dsimp only; rw [eq_bot_iff]; intro a ha; rw [mem_center_iff] at ha; ext ⟨p, i⟩
  have haux : ∀ (j₀ k₀ : Fin 3) (s₀ : ℚ),
      (∀ q j, (curBasisNProd s3Coeff p (q, j) (0, j₀)) (0, k₀) =
        if (q, j) = (p, i) then s₀ else 0) → s₀ ≠ 0 → a (p, i) = 0 := by
    intro j₀ k₀ s₀ hspec hs₀
    have ha_pj : curNProd s3Coeff p a (curBasis 0 j₀) = 0 := ha p (curBasis 0 j₀)
    have hsum : curNProd s3Coeff p a (curBasis 0 j₀) =
        ∑ qj ∈ a.support, curNProd s3Coeff p (a qj • curBasis qj.1 qj.2) (curBasis 0 j₀) := by
      conv_lhs => rw [← CurSpace.sum_single a]; rw [map_sum, LinearMap.sum_apply]
    have h0 := DFunLike.congr_fun (hsum.symm.trans ha_pj) (0, k₀); rw [cur_finset_sum_apply] at h0
    have hterm : ∀ qj ∈ a.support,
        (curNProd s3Coeff p (a qj • curBasis qj.1 qj.2) (curBasis 0 j₀)) (0, k₀) =
          if qj = (p, i) then s₀ * a (p, i) else 0 := by
      intro qj _; simp only [map_smul, LinearMap.smul_apply, curNProd_curBasis, CurSpace.smul_apply,
        hspec qj.1 qj.2, mul_ite, mul_zero]
      split_ifs with hq
      · rcases qj with ⟨q1, q2⟩; rw [hq, mul_comm]
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0; split_ifs at h0 with hmem
    · exact (mul_eq_zero.mp h0).resolve_left hs₀
    · exact CurSpace.notMem_support_iff.mp hmem
  have hpne : (-1 : ℚ) ^ p * (p.factorial : ℚ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero p (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))
  fin_cases i
  · refine haux 1 1 (2 * ((-1 : ℚ) ^ p * (p.factorial : ℚ))) (fun q j ↦ ?_)
      (mul_ne_zero (by norm_num) hpne)
    by_cases hqp : q = p
    · subst hqp; fin_cases j <;> simp [curBasisNProd_def, s3Coeff, curBasis_apply]; ring
    · have h0 : ¬ (q ≤ p ∧ p ≤ q + 0) := by omega
      have h1 : (q, j) ≠ (p, (0 : Fin 3)) := fun h ↦ hqp (congrArg Prod.fst h)
      rw [curBasisNProd_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc h0)]; simp [h1]
  · refine haux 0 1 (-2 * ((-1 : ℚ) ^ p * (p.factorial : ℚ))) (fun q j ↦ ?_)
      (mul_ne_zero (by norm_num) hpne)
    by_cases hqp : q = p
    · subst hqp; fin_cases j <;> simp [curBasisNProd_def, s3Coeff, curBasis_apply]; ring
    · have h0 : ¬ (q ≤ p ∧ p ≤ q + 0) := by omega
      have h1 : (q, j) ≠ (p, (1 : Fin 3)) := fun h ↦ hqp (congrArg Prod.fst h)
      rw [curBasisNProd_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc h0)]; simp [h1]
  · refine haux 0 2 (-((-1 : ℚ) ^ p * (p.factorial : ℚ))) (fun q j ↦ ?_)
      (neg_ne_zero.mpr hpne)
    by_cases hqp : q = p
    · subst hqp; fin_cases j <;> simp [curBasisNProd_def, s3Coeff, curBasis_apply]
    · have h0 : ¬ (q ≤ p ∧ p ≤ q + 0) := by omega
      have h1 : (q, j) ≠ (p, (2 : Fin 3)) := fun h ↦ hqp (congrArg Prod.fst h)
      rw [curBasisNProd_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc h0)]; simp [h1]

private theorem ad_mem_isConformalDerivationAt {K R : Type*} [Field K] [CharZero K]
    [AddCommGroup R] [Module K R] [Module K[X] R] [IsScalarTower K K[X] R]
    (ℛ : ZMod 2 → Submodule K R) [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ]
    {θ : ZMod 2} {a : R} (ha : a ∈ ℛ θ) :
    ad ℛ a ∈ isConformalDerivationAtSubmodule ℛ θ := by
  refine ⟨fun n j x hx ↦ ?_, fun i x y hx ↦ ?_⟩
  · rw [ad_nMap, add_comm j θ]
    exact nProd_mem_grading (K := K) (ℛ := ℛ) n ha hx
  · simp only [ad_evalLambda]
    have hj := lambdaBracket_jacobi ℛ y ha hx
    ext ⟨m, n⟩
    have hmn := DFunLike.congr_fun hj (m, n)
    simpa [ConformalLinearMap.evalOnConfPolyRight_apply, ad_nMap, ad_evalLambda] using hmn

/-- Odd-parity non-vacuity witness on `Cur(S₃)`: the odd grading component `ℛ 1` is nontrivial,
`ad(ψ) ∈ CDer(Cur(S₃))₁` is a nonzero odd conformal derivation, and its self-bracket
`[ad(ψ)_{(0)} ad(ψ)]` is nonzero because `koszulSign 1 1 = -1`. -/
theorem nonvacuity_super_odd :
    let _ := curS3
    curSuperGrading s3Par 1 ≠ ⊥ ∧
      ad (curSuperGrading s3Par) (curBasis 0 2) ∈
        isConformalDerivationAtSubmodule (curSuperGrading s3Par) 1 ∧
      ad (curSuperGrading s3Par) (curBasis 0 2) ≠ 0 ∧
      koszulSign (1 : ZMod 2) 1 = -1 ∧
      ConformalLinearMap.gcBracketMode (curSuperGrading s3Par)
        (ad (curSuperGrading s3Par) (curBasis 0 2))
        (ad (curSuperGrading s3Par) (curBasis 0 2)) 0 ≠ 0 := by
  let _ := curS3
  have hψ : curBasis 0 (2 : Fin 3) ∈ curSuperGrading s3Par 1 :=
    show curBasis 0 (2 : Fin 3) ∈ curSuperGrading s3Par (s3Par 2) from
      curBasis_mem_curSuperGrading s3Par 0 (2 : Fin 3)
  have had_mem : ad (curSuperGrading s3Par) (curBasis 0 2) ∈
      isConformalDerivationAtSubmodule (curSuperGrading s3Par) 1 :=
    ad_mem_isConformalDerivationAt (curSuperGrading s3Par) hψ
  have had_ne : ad (curSuperGrading s3Par) (curBasis 0 2) ≠ 0 := by
    intro h
    have h0 := DFunLike.congr_fun
      (ConformalLinearMap.ext_iff.mp h 0 (curBasis 0 2)) (0, 1)
    rw [ad_nMap, ConformalLinearMap.zero_nMap, CurSpace.zero_apply] at h0
    change (curNProd s3Coeff 0 (curBasis 0 2) (curBasis 0 2)) (0, 1) = 0 at h0
    simp [curNProd_curBasis, curBasisNProd_zero_zero, s3Coeff, curBasis_apply] at h0
  have hbr_ne : ConformalLinearMap.gcBracketMode (curSuperGrading s3Par)
      (ad (curSuperGrading s3Par) (curBasis 0 2))
      (ad (curSuperGrading s3Par) (curBasis 0 2)) 0 ≠ 0 := by
    intro h
    have h0 := DFunLike.congr_fun (ConformalLinearMap.ext_iff.mp h 0 (curBasis 0 0)) (0, 1)
    have hks11 : koszulSign (1 : ZMod 2) 1 = -1 := by decide
    rw [ConformalLinearMap.gcBracketMode_of_mem (curSuperGrading s3Par) had_mem.1 had_mem.1 0,
      hks11, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul, sub_neg_eq_add] at h0
    simp only [ConformalLinearMap.add_nMap, ConformalLinearMap.leftCompMode_nMap,
      ConformalLinearMap.rightCompMode_nMap, Finset.range_one, Finset.sum_singleton,
      Nat.sub_zero, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_smul, zero_add,
      ad_nMap, ConformalLinearMap.zero_nMap, CurSpace.add_apply, CurSpace.zero_apply] at h0
    change (curNProd s3Coeff 0 (curBasis 0 2)
          (curNProd s3Coeff 0 (curBasis 0 2) (curBasis 0 0))) (0, 1) +
        (curNProd s3Coeff 0 (curBasis 0 2)
          (curNProd s3Coeff 0 (curBasis 0 2) (curBasis 0 0))) (0, 1) = 0 at h0
    have he0 : curNProd s3Coeff 0 (curBasis 0 2) (curBasis 0 0) = -curBasis 0 2 := by
      rw [curNProd_curBasis, curBasisNProd_zero_zero, Fin.sum_univ_three]
      simp [s3Coeff]
    rw [he0, map_neg, curNProd_curBasis, curBasisNProd_zero_zero, Fin.sum_univ_three] at h0
    simp [s3Coeff, curBasis_apply] at h0
  exact ⟨curS3_odd_nontrivial, had_mem, had_ne, by decide, hbr_ne⟩

/-! ### Proposition 4.4 (`σ = 1`) non-homogeneous counterexample -/

/-- **Erratum 2 (`σ = 1` non-homogeneous witness, Proposition 4.4 `\label{prop:4.4}`)**:
Even when `σ = 1` (so `CDer_1(R) = CDer(R)` is closed under `gcBracketMode`), omitting the
homogeneity assumption on `a` (and `f`) violates Proposition 4.4. On `Cur(S₃)` (`center = ⊥`,
`ℛ 1 ≠ ⊥`) with `a = -2 e₀ + e₁ - 2 ψ` and `f = ad(e₀) + ad(ψ)`, we have `f ∈ ker(φ_a^1)`
(`∀ m, f_{(m)}(a) = 0`), yet `[f_{(0)} f]_{(0)}(a) = 4 e₁ ∉ Z(Cur(S₃))`, so
`[f_{(0)} f] ∉ ker(φ_a^1)`. -/
theorem prop_4_4_counterexample_one :
    let _ := curS3
    ∃ (a : CurSpace (Fin 3)) (f : cderSigmaSubmodule (curSuperGrading s3Par) 1),
      center (curSuperGrading s3Par) = ⊥ ∧
      f ∈ LinearMap.ker (phiMap (curSuperGrading s3Par) a 1) ∧
      ∃ g : cderSigmaSubmodule (curSuperGrading s3Par) 1,
        g.1 = ConformalLinearMap.gcBracketMode (curSuperGrading s3Par) f.1 f.1 0 ∧
        (g.1.nMap 0 a) ∉ center (curSuperGrading s3Par) ∧
        g ∉ LinearMap.ker (phiMap (curSuperGrading s3Par) a 1) := by
  let _ := curS3
  let e0 : CurSpace (Fin 3) := curBasis 0 0
  let e1 : CurSpace (Fin 3) := curBasis 0 1
  let ψ : CurSpace (Fin 3) := curBasis 0 2
  let a : CurSpace (Fin 3) := (-2 : ℚ) • e0 + e1 + (-2 : ℚ) • ψ
  have he0_mem : e0 ∈ curSuperGrading s3Par 0 :=
    show e0 ∈ curSuperGrading s3Par (s3Par 0) from curBasis_mem_curSuperGrading s3Par 0 0
  have hψ_mem : ψ ∈ curSuperGrading s3Par 1 :=
    show ψ ∈ curSuperGrading s3Par (s3Par 2) from curBasis_mem_curSuperGrading s3Par 0 2
  have hf0_at : ad (curSuperGrading s3Par) e0 ∈
      isConformalDerivationAtSubmodule (curSuperGrading s3Par) 0 :=
    ad_mem_isConformalDerivationAt (curSuperGrading s3Par) he0_mem
  have hf1_at : ad (curSuperGrading s3Par) ψ ∈
      isConformalDerivationAtSubmodule (curSuperGrading s3Par) 1 :=
    ad_mem_isConformalDerivationAt (curSuperGrading s3Par) hψ_mem
  let f0 : ConformalLinearMap ℚ (curSuperGrading s3Par) (curSuperGrading s3Par) :=
    ad (curSuperGrading s3Par) e0
  let f1 : ConformalLinearMap ℚ (curSuperGrading s3Par) (curSuperGrading s3Par) :=
    ad (curSuperGrading s3Par) ψ
  have hf_mem : f0 + f1 ∈ cderSigmaSubmodule (curSuperGrading s3Par) 1 := by
    rw [cderSigmaSubmodule_one_eq_cder]
    exact Submodule.add_mem_sup hf0_at hf1_at
  let f : cderSigmaSubmodule (curSuperGrading s3Par) 1 := ⟨f0 + f1, hf_mem⟩
  have hbr_00 : curNProd s3Coeff 0 e0 e0 = 0 := by
    rw [curNProd_curBasis, curBasisNProd_zero_zero, Fin.sum_univ_three]; simp [s3Coeff]
  have hbr_01 : curNProd s3Coeff 0 e0 e1 = (2 : ℚ) • e1 := by
    rw [curNProd_curBasis, curBasisNProd_zero_zero, Fin.sum_univ_three]; simp [s3Coeff, e1]
  have hbr_02 : curNProd s3Coeff 0 e0 ψ = ψ := by
    rw [curNProd_curBasis, curBasisNProd_zero_zero, Fin.sum_univ_three]; simp [s3Coeff, ψ]
  have hbr_20 : curNProd s3Coeff 0 ψ e0 = -ψ := by
    rw [curNProd_curBasis, curBasisNProd_zero_zero, Fin.sum_univ_three]; simp [s3Coeff, ψ]
  have hbr_21 : curNProd s3Coeff 0 ψ e1 = 0 := by
    rw [curNProd_curBasis, curBasisNProd_zero_zero, Fin.sum_univ_three]; simp [s3Coeff]
  have hbr_22 : curNProd s3Coeff 0 ψ ψ = e1 := by
    rw [curNProd_curBasis, curBasisNProd_zero_zero, Fin.sum_univ_three]; simp [s3Coeff, e1]
  have hf_van : ∀ m : ℕ, (f0 + f1).nMap m a = 0 := by
    intro m; cases m with
    | zero =>
      simp only [f0, f1, ConformalLinearMap.add_nMap, ad_nMap]
      change curNProd s3Coeff 0 e0 a + curNProd s3Coeff 0 ψ a = 0
      dsimp only [a]
      simp only [map_add, map_smul, hbr_00, hbr_01, hbr_02, hbr_20, hbr_21, hbr_22,
        smul_zero, zero_add, smul_neg]
      module
    | succ m' =>
      have hvan_00 : ∀ i j : Fin 3, curNProd s3Coeff (m' + 1) (curBasis 0 i) (curBasis 0 j) = 0 :=
        fun i j ↦ by rw [curNProd_curBasis, curBasisNProd_def]; simp
      simp only [f0, f1, ConformalLinearMap.add_nMap, ad_nMap]
      change curNProd s3Coeff (m' + 1) e0 a + curNProd s3Coeff (m' + 1) ψ a = 0
      dsimp only [a, e0, e1, ψ]
      simp only [map_add, map_smul, hvan_00, smul_zero, add_zero]
  have hf_ker : f ∈ LinearMap.ker (phiMap (curSuperGrading s3Par) a 1) := by
    rw [prop_4_4_mem_ker_phiMap]
    intro m; rw [hf_van m]; exact (center _).zero_mem
  let g : cderSigmaSubmodule (curSuperGrading s3Par) 1 :=
    ⟨ConformalLinearMap.gcBracketMode (curSuperGrading s3Par) f.1 f.1 0,
      prop_4_4_bracket_mem_one (curSuperGrading s3Par) 0⟩
  have hgc_00 : ConformalLinearMap.gcBracketMode (curSuperGrading s3Par) f0 f0 0 = 0 := by
    rw [ConformalLinearMap.gcBracketMode_of_mem (curSuperGrading s3Par) hf0_at.1 hf0_at.1 0,
      koszulSign_zero_left, one_smul]
    apply ConformalLinearMap.ext; intro n x
    simp only [ConformalLinearMap.sub_nMap, ConformalLinearMap.leftCompMode_nMap,
      ConformalLinearMap.rightCompMode_nMap, Finset.range_one, Finset.sum_singleton,
      Nat.sub_zero, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_smul, zero_add,
      ad_nMap, ConformalLinearMap.zero_nMap]
    have hj := nProd_jacobi (K := ℚ) (ℛ := curSuperGrading s3Par) 0 n x he0_mem he0_mem
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.choose_self,
      Nat.cast_one, one_smul, zero_add, koszulSign_zero_left] at hj
    have h00' : nProd (curSuperGrading s3Par) 0 e0 e0 = 0 := hbr_00
    rw [h00', map_zero, LinearMap.zero_apply, zero_add] at hj
    change nProd (curSuperGrading s3Par) 0 e0 (nProd (curSuperGrading s3Par) n e0 x) -
      nProd (curSuperGrading s3Par) n e0 (nProd (curSuperGrading s3Par) 0 e0 x) = 0
    rw [hj, sub_self]
  have hgc_01_10 :
      ConformalLinearMap.gcBracketMode (curSuperGrading s3Par) f0 f1 0 +
        ConformalLinearMap.gcBracketMode (curSuperGrading s3Par) f1 f0 0 = 0 := by
    have hk01 : koszulSign (0 : ZMod 2) 1 = 1 := by decide
    have hk10 : koszulSign (1 : ZMod 2) 0 = 1 := by decide
    rw [ConformalLinearMap.gcBracketMode_of_mem (curSuperGrading s3Par) hf0_at.1 hf1_at.1 0,
      ConformalLinearMap.gcBracketMode_of_mem (curSuperGrading s3Par) hf1_at.1 hf0_at.1 0,
      hk01, hk10, one_smul, one_smul]
    apply ConformalLinearMap.ext; intro n x
    simp only [ConformalLinearMap.add_nMap, ConformalLinearMap.sub_nMap,
      ConformalLinearMap.leftCompMode_nMap, ConformalLinearMap.rightCompMode_nMap,
      Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_zero, Nat.choose_self,
      Nat.cast_one, mul_one, one_smul, zero_add, ad_nMap, ConformalLinearMap.zero_nMap]
    have hj1 := nProd_jacobi (K := ℚ) (ℛ := curSuperGrading s3Par) 0 n x he0_mem hψ_mem
    have hj2 := nProd_jacobi (K := ℚ) (ℛ := curSuperGrading s3Par) 0 n x hψ_mem he0_mem
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.choose_self,
      Nat.cast_one, one_smul, zero_add, hk01, hk10] at hj1 hj2
    have h02' : nProd (curSuperGrading s3Par) 0 e0 ψ = ψ := hbr_02
    have h20' : nProd (curSuperGrading s3Par) 0 ψ e0 = -ψ := hbr_20
    rw [h02'] at hj1
    rw [h20', map_neg, LinearMap.neg_apply] at hj2
    change (nProd (curSuperGrading s3Par) 0 e0 (nProd (curSuperGrading s3Par) n ψ x) -
        nProd (curSuperGrading s3Par) n ψ (nProd (curSuperGrading s3Par) 0 e0 x)) +
      (nProd (curSuperGrading s3Par) 0 ψ (nProd (curSuperGrading s3Par) n e0 x) -
        nProd (curSuperGrading s3Par) n e0 (nProd (curSuperGrading s3Par) 0 ψ x)) = 0
    rw [hj1, hj2]
    abel
  have hbr_f : ConformalLinearMap.gcBracketMode (curSuperGrading s3Par) f.1 f.1 0 =
      ConformalLinearMap.gcBracketMode (curSuperGrading s3Par) f1 f1 0 := by
    change ConformalLinearMap.gcBracketMode (curSuperGrading s3Par) (f0 + f1) (f0 + f1) 0 = _
    rw [ConformalLinearMap.gcBracketMode_add_left, ConformalLinearMap.gcBracketMode_add_right,
      ConformalLinearMap.gcBracketMode_add_right, hgc_00, zero_add]
    calc (ConformalLinearMap.gcBracketMode (curSuperGrading s3Par) f0 f1 0) +
          (ConformalLinearMap.gcBracketMode (curSuperGrading s3Par) f1 f0 0 +
            ConformalLinearMap.gcBracketMode (curSuperGrading s3Par) f1 f1 0)
        = (ConformalLinearMap.gcBracketMode (curSuperGrading s3Par) f0 f1 0 +
            ConformalLinearMap.gcBracketMode (curSuperGrading s3Par) f1 f0 0) +
          ConformalLinearMap.gcBracketMode (curSuperGrading s3Par) f1 f1 0 :=
            (add_assoc _ _ _).symm
      _ = ConformalLinearMap.gcBracketMode (curSuperGrading s3Par) f1 f1 0 := by
            rw [hgc_01_10, zero_add]
  have hg_eval : g.1.nMap 0 a = (4 : ℚ) • e1 := by
    change (ConformalLinearMap.gcBracketMode (curSuperGrading s3Par) f.1 f.1 0).nMap 0 a = _
    have hk11 : koszulSign (1 : ZMod 2) 1 = -1 := by decide
    rw [hbr_f, ConformalLinearMap.gcBracketMode_of_mem (curSuperGrading s3Par) hf1_at.1 hf1_at.1 0,
      hk11, Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul, sub_neg_eq_add]
    simp only [ConformalLinearMap.add_nMap, ConformalLinearMap.leftCompMode_nMap,
      ConformalLinearMap.rightCompMode_nMap, Finset.range_one, Finset.sum_singleton,
      Nat.sub_zero, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_smul, zero_add,
      ad_nMap]
    change (curNProd s3Coeff 0 ψ (curNProd s3Coeff 0 ψ a)) +
      (curNProd s3Coeff 0 ψ (curNProd s3Coeff 0 ψ a)) = (4 : ℚ) • e1
    have hψa : curNProd s3Coeff 0 ψ a = (2 : ℚ) • ψ + (-2 : ℚ) • e1 := by
      dsimp only [a]
      rw [map_add, map_add, map_smul, map_smul, hbr_20, hbr_21, hbr_22]
      module
    have hψψa : curNProd s3Coeff 0 ψ (curNProd s3Coeff 0 ψ a) = (2 : ℚ) • e1 := by
      rw [hψa, map_add, map_smul, map_smul, hbr_22, hbr_21, smul_zero, add_zero]
    rw [hψψa]; module
  have hg_not_center : g.1.nMap 0 a ∉ center (curSuperGrading s3Par) := by
    rw [hg_eval, curS3_center_eq_bot, Submodule.mem_bot]
    intro h
    have h0 := DFunLike.congr_fun h (0, 1)
    simp [e1, curBasis_apply] at h0
  have hg_not_ker : g ∉ LinearMap.ker (phiMap (curSuperGrading s3Par) a 1) := by
    rw [prop_4_4_mem_ker_phiMap]
    intro hall
    exact hg_not_center (hall 0)
  exact ⟨a, f, curS3_center_eq_bot, hf_ker, g, rfl, hg_not_center, hg_not_ker⟩

/-! ### Theorem 4.9(iv) at `δ = 0` and Proposition 4.12 non-automorphism disproofs -/

/-- **Erratum 6 / Theorem 4.9(iv) boundary disproof (`main.tex:883`)**:
When `δ = 0`, Theorem 4.9(iv) claims `CDer_{(0,1,-1)}(R) = CDer_{(0,1,-1)}(R) ∩ CDer_{(1,0,0)}(R)`,
which fails on the non-abelian current algebra `Cur(h₃)` because `id ∈ CDer_{(0,1,-1)}(Cur(h₃))`
does not annihilate `[e₀ {}_{(0)} e₁] = c`. Hence `δ ≠ 0` is strictly necessary in
`prop_4_9_delta_one_neg_one`. -/
theorem theorem_4_9_iv_zero_counterexample :
    let _ := curH3
    cderAlphaBetaGammaSubmodule (curGrading (Fin 3)) (0 : ℚ) 1 (-1) ≠
      cderAlphaBetaGammaSubmodule (curGrading (Fin 3)) 0 1 (-1) ⊓
        cderAlphaBetaGammaSubmodule (curGrading (Fin 3)) 1 0 0 := by
  dsimp only
  let _ := curH3
  let T : Fin 3 → Fin 3 → ℚ := fun i j ↦ if i = j then 1 else 0
  have hmem : curZeroModeMap T ∈ cderAlphaBetaGammaSubmodule (curGrading (Fin 3)) 0 1 (-1) :=
    (curZeroModeMap_mem_cderAlphaBetaGamma h3Coeff h3Coeff_skew h3Coeff_jacobi 0 1 (-1) T).mpr
      fun i j k ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          norm_num [Fin.sum_univ_three, h3Coeff_def, T]
  have hnot : curZeroModeMap T ∉ cderAlphaBetaGammaSubmodule (curGrading (Fin 3)) 1 0 0 := by
    intro h100
    have h := (curZeroModeMap_mem_cderAlphaBetaGamma
      h3Coeff h3Coeff_skew h3Coeff_jacobi 1 0 0 T).mp h100 0 1 2
    norm_num [Fin.sum_univ_three, h3Coeff_def, T] at h
  intro heq
  have hmem' : curZeroModeMap T ∈
      cderAlphaBetaGammaSubmodule (curGrading (Fin 3)) 0 1 (-1) ⊓
        cderAlphaBetaGammaSubmodule (curGrading (Fin 3)) 1 0 0 := by
    rw [← heq]; exact hmem
  exact hnot hmem'.2

/-- **Proposition 4.12 non-automorphism witness (`main.tex:922–927`)**:
On the non-abelian current algebra `Cur(h₃)`, no scalar multiple `c • id` with `c ≠ 0, 1`
(and in particular neither `-id` nor `δ⁻¹ id` for `δ = 2`) is a conformal automorphism
(`ConformalAut`). This proves that Proposition 4.12 (`prop_4_12_part1`, `prop_4_12_part2`) must
use general `K[∂]`-linear `(σ,τ)`-derivations (`cderLinearSigmaTauSubmodule`) rather than
automorphisms (`cderSigmaTauSubmodule`). -/
theorem prop_4_12_not_conformalAut :
    let _ := curH3
    (∀ c : ℚ, c ≠ 0 → c ≠ 1 →
      ¬ ∃ σ : ConformalAut ℚ (curGrading (Fin 3)),
        ∀ x : CurSpace (Fin 3), σ x = c • x) ∧
    (¬ ∃ σ : ConformalAut ℚ (curGrading (Fin 3)),
      ∀ x : CurSpace (Fin 3),
        σ x = (-LinearMap.id : CurSpace (Fin 3) →ₗ[ℚ[X]] CurSpace (Fin 3)) x) ∧
    (¬ ∃ σ : ConformalAut ℚ (curGrading (Fin 3)),
      ∀ x : CurSpace (Fin 3),
        σ x = ((Polynomial.C (2 : ℚ)⁻¹ : ℚ[X]) • LinearMap.id :
          CurSpace (Fin 3) →ₗ[ℚ[X]] CurSpace (Fin 3)) x) := by
  let _ := curH3
  have hgen : ∀ c : ℚ, c ≠ 0 → c ≠ 1 →
      ¬ ∃ σ : ConformalAut ℚ (curGrading (Fin 3)),
        ∀ x : CurSpace (Fin 3), σ x = c • x := by
    intro c hc0 hc1 ⟨σ, hσ⟩
    have hmul := σ.map_nProd 0 (curBasis 0 0) (curBasis 0 1)
    have he01 : curNProd h3Coeff 0 (curBasis 0 0) (curBasis 0 1) = curBasis 0 2 := by
      rw [curNProd_curBasis, curBasisNProd_zero_zero, Fin.sum_univ_three]
      simp [h3Coeff_def]
    change σ.toLinearEquiv (curNProd h3Coeff 0 (curBasis 0 0) (curBasis 0 1)) =
      curNProd h3Coeff 0 (σ.toLinearEquiv (curBasis 0 0))
        (σ.toLinearEquiv (curBasis 0 1)) at hmul
    change σ (curNProd h3Coeff 0 (curBasis 0 0) (curBasis 0 1)) =
      curNProd h3Coeff 0 (σ (curBasis 0 0)) (σ (curBasis 0 1)) at hmul
    rw [he01, hσ (curBasis 0 2), hσ (curBasis 0 0), hσ (curBasis 0 1)] at hmul
    simp only [map_smul, LinearMap.smul_apply, he01, smul_smul] at hmul
    have hcoeff := DFunLike.congr_fun hmul (0, 2)
    simp only [CurSpace.smul_apply, curBasis_apply, and_self, ↓reduceIte, mul_one] at hcoeff
    have hfac : c * (c - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with rfl | h1
    · exact hc0 rfl
    · exact hc1 (sub_eq_zero.mp h1)
  refine ⟨hgen, ?_, ?_⟩
  · rintro ⟨σ, hσ⟩
    refine hgen (-1) (by norm_num) (by norm_num) ⟨σ, fun x ↦ ?_⟩
    rw [hσ x]
    simp only [LinearMap.neg_apply, LinearMap.id_apply, neg_one_smul]
  · rintro ⟨σ, hσ⟩
    refine hgen (2 : ℚ)⁻¹ (by norm_num) (by norm_num) ⟨σ, fun x ↦ ?_⟩
    rw [hσ x]
    simp only [LinearMap.smul_apply, LinearMap.id_apply, Polynomial.C_eq_algebraMap,
      algebraMap_smul]

end
end
end Papers.arxiv_2105_09292
