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


public import Papers.arxiv_2112_00792.DetIMMABP
public import Papers.arxiv_2112_00792.LayeredABP

import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projecting Determinantal Ideal Elements to ABPs, Determinants, and IMM

This module formalizes Section 3.2 of Andrews and Forbes (arXiv:2112.00792): `proj_to_small_abp`
(`thm:proj to small abp`), `proj_to_det` (`cor:proj to det`), and `proj_to_imm`
(`cor:proj to imm`).
-/

public section

namespace Papers.arxiv_2112_00792

open MvPolynomial Cslib.Circuits.Arithmetic
open scoped Matrix LaurentSeries LaurentPolynomial

section ProjToSmallABP

/-- Helper: scaling all variables of a homogeneous degree-`d` polynomial by `c` multiplies it by
`c^d`. -/
private theorem aeval_C_mul_X_of_isHomogeneous {A : Type*} [CommRing A] {τ : Type*}
    {p : MvPolynomial τ A} {d : ℕ} (hp : p.IsHomogeneous d) (c : A) :
    MvPolynomial.aeval (fun i : τ => MvPolynomial.C c * MvPolynomial.X i) p =
      MvPolynomial.C (c ^ d) * p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hw : e.sum (fun _ k => k) = d := by
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using
      hp (MvPolynomial.mem_support_iff.1 he)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    map_finsuppProd]
  have hprod : (e.prod fun i k => (MvPolynomial.aeval
      (fun j : τ => MvPolynomial.C c * MvPolynomial.X j))
        (MvPolynomial.X i : MvPolynomial τ A) ^ k) =
      MvPolynomial.C (c ^ d) * (e.prod fun i k => (MvPolynomial.X i : MvPolynomial τ A) ^ k) := by
    simp only [MvPolynomial.aeval_X, mul_pow, ← map_pow]
    rw [Finsupp.prod, Finset.prod_mul_distrib, ← map_prod]
    have hpow : (∏ i ∈ e.support, c ^ e i) = c ^ d := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact congrArg (c ^ ·) hw
    rw [hpow]; rfl
  have hprod' : (e.prod fun i k => (MvPolynomial.aeval
      (fun j : τ => MvPolynomial.C c * MvPolynomial.X j))
        ((MvPolynomial.X i : MvPolynomial τ A) ^ k)) =
      MvPolynomial.C (c ^ d) * (e.prod fun i k => (MvPolynomial.X i : MvPolynomial τ A) ^ k) := by
    simpa only [map_pow] using hprod
  rw [hprod']
  ring

/-- Exact-oracle core of `thm:proj to small abp` over any field `F` with characteristic `p`
(`p = 0` or `p` prime): returns `k : ℕ` (with `k = 0` when `p = 0`) and a depth-three `f`-oracle
circuit computing `g ^ (p^k)` in the border (`g` when `ringChar F = 0`). -/
theorem proj_to_small_abp_exact {F : Type*} [Field F] {σ : Type*} {n m r : ℕ}
    {f : MvPolynomial (Fin n × Fin m) F}
    (hf_mem : f ∈ determinantalIdeal F n m r) (hf_ne : f ≠ 0)
    {g : MvPolynomial σ F} (hg : InBorderLayeredABP F σ r g) :
    ∃ (k : ℕ) (Φ : DepthThreeOracleCircuit F⸨X⸩ (Fin n × Fin m) σ),
      (CharZero F → k = 0) ∧
      Approximates (Φ.eval (MvPolynomial.map HahnSeries.C f))
        (if ringChar F = 0 then g else g ^ ((ringChar F) ^ k)) := by
  classical
  rcases hg with ⟨m₀, hm₀r, P₀, hP₀⟩
  have hr_pos : 1 ≤ r := le_trans P₀.hm hm₀r
  let P : LayeredABP F⸨X⸩ σ r := P₀.pad hm₀r
  have hP_approx : Approximates P.eval g := by
    simpa [P, P₀.pad_eval hm₀r] using hP₀
  -- Handle the degree-0 (constant) case directly with a constant circuit.
  let d : ℕ := P.layer ⟨r - 1, Nat.sub_lt hr_pos Nat.zero_lt_one⟩
  by_cases hd0 : d = 0
  · have hhom0 : P.hom.eval.IsHomogeneous 0 := by
      have := (P.abp_to_hom_abp).1
      simpa [d, hd0] using this
    have hP_const : P.eval = MvPolynomial.C (P.eval.coeff 0) := by
      have h1 : P.hom.eval = MvPolynomial.C (P.hom.eval.coeff 0) := by
        apply MvPolynomial.ext
        intro e
        by_cases he : e = 0
        · subst he; simp
        · rw [MvPolynomial.coeff_C]
          simp only [Ne.symm he, ↓reduceIte]
          by_contra hne
          have hw : e.sum (fun _ k => k) = 0 := by
            simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using hhom0 hne
          apply he
          ext i
          rw [Finsupp.zero_apply]
          by_contra hi
          have hmem : i ∈ e.support := Finsupp.mem_support_iff.2 hi
          have hle : e i ≤ e.sum (fun _ k => k) :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
          omega
      have h2 := (P.abp_to_hom_abp).2
      rw [h1, MvPolynomial.eval₂_C] at h2
      rw [← h2, MvPolynomial.coeff_C]
      simp
    have hg_const : g = MvPolynomial.C (g.coeff 0) := by
      ext e
      by_cases he : e = 0
      · subst he; simp
      · have h0 := hP_approx e 0 le_rfl
        simp only [↓reduceIte] at h0
        rw [hP_const, MvPolynomial.coeff_C] at h0
        simp only [Ne.symm he, ↓reduceIte] at h0
        rw [MvPolynomial.coeff_C]
        simp only [Ne.symm he, ↓reduceIte]
        simpa using h0.symm
    refine ⟨0, ⟨fun _ => 0, fun _ => by simp, 0, HahnSeries.C (g.coeff 0)⟩, fun _ => rfl, ?_⟩
    have heval : (DepthThreeOracleCircuit.mk (fun _ : Fin n × Fin m => (0 : MvPolynomial σ F⸨X⸩))
        (fun _ => by simp) 0 (HahnSeries.C (g.coeff 0))).eval
        (MvPolynomial.map HahnSeries.C f) = MvPolynomial.map HahnSeries.C g := by
      simp only [DepthThreeOracleCircuit.eval_def, map_zero, zero_mul, add_zero]
      conv_rhs => rw [hg_const, MvPolynomial.map_C]
    rw [heval]
    split_ifs
    · exact approximates_of_orderGe_sub (by rw [sub_self]; exact orderGe_zero 1)
    · rw [pow_zero, pow_one]
      exact approximates_of_orderGe_sub (by rw [sub_self]; exact orderGe_zero 1)
  -- Main case: `1 ≤ d`.
  have hd_pos : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd0
  -- Apply `reduction_to_single_bideterminant` to `f`.
  obtain ⟨Lmat, Rmat, q, α, σp, _, _, hα_ne, _, hσ_le, hσ_head, hf_red⟩ :=
    reduction_to_single_bideterminant hf_mem hf_ne
  -- Count rows of `σp` with length ≥ `r`; at least the first row qualifies.
  let t : ℕ := (σp.filter (fun x => decide (r ≤ x))).length
  have ht_pos : 1 ≤ t := by
    cases σp with
    | nil => simp at hσ_head; omega
    | cons s σ' =>
      have hrs : r ≤ s := by simpa using hσ_head
      simp [t, hrs]
  -- Determine exponent `k` and non-vanishing multiplicity `b` uniformly across characteristics.
  let p : ℕ := ringChar F
  let k : ℕ := if p = 0 then 0 else t.factorization p
  let qpow : ℕ := if p = 0 then 1 else p ^ k
  let b : ℕ := t / qpow
  have hchar0_k : CharZero F → k = 0 := fun h0 => by
    have hp0 : p = 0 := ringChar.eq_zero
    simp [k, hp0]
  have hqpow_pos : 1 ≤ qpow := by
    dsimp only [qpow]
    split_ifs with hp0
    · exact le_rfl
    · exact Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hp0)
  have ht_eq : qpow * b = t := by
    dsimp only [b, qpow, k]
    split_ifs with hp0
    · simp
    · exact Nat.mul_div_cancel' (Nat.ordProj_dvd t p)
  have hb_ne : (b : F) ≠ 0 := by
    by_cases hp0 : p = 0
    · have : CharP F 0 := hp0 ▸ ringChar.charP F
      have hcz : CharZero F := CharP.charP_to_charZero F
      have hb_pos : 0 < b := by
        have hq1 : qpow = 1 := by simp [qpow, hp0]
        rw [hq1, one_mul] at ht_eq
        omega
      exact Nat.cast_ne_zero.2 (Nat.ne_of_gt hb_pos)
    · have hp_prime : Nat.Prime p := (CharP.char_is_prime_or_zero F p).resolve_right hp0
      have hndvd : ¬ p ∣ b := by
        have := Nat.ordCompl_pos p (Nat.ne_of_gt ht_pos)
        simpa [b, qpow, k, hp0] using Nat.not_dvd_ordCompl hp_prime (Nat.ne_of_gt ht_pos)
      intro hb0
      exact hndvd ((ringChar.spec F b).1 hb0)
  have hrn : r ≤ n := by
    cases σp with
    | nil => simp at hσ_head; omega
    | cons s _ =>
      have hrs : r ≤ s := by simpa using hσ_head
      exact le_trans hrs (le_trans (hσ_le s (List.mem_cons_self ..)) (min_le_left n m))
  have hrm : r ≤ m := by
    cases σp with
    | nil => simp at hσ_head; omega
    | cons s _ =>
      have hrs : r ≤ s := by simpa using hσ_head
      exact le_trans hrs (le_trans (hσ_le s (List.mem_cons_self ..)) (min_le_right n m))
  -- Step 1: Construct scaled matrix `A` over `MvPolynomial σ F⸨X⸩` with affine-linear entries.
  let M : ℕ := d * qpow + 1
  have hM : 1 ≤ M := by omega
  let A₀ : Matrix (Fin r) (Fin r) (MvPolynomial (Option σ) F⸨X⸩) := P.hom.toDetMat
  let φ_scale : MvPolynomial (Option σ) F⸨X⸩ →+* MvPolynomial σ F⸨X⸩ :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (scaleLaurentSeries F M hM))
      (fun o => match o with
        | none => MvPolynomial.C (HahnSeries.single (1 : ℤ) (1 : F))
        | some v => MvPolynomial.C (HahnSeries.single (1 : ℤ) (1 : F)) * MvPolynomial.X v)
  let A : Matrix (Fin r) (Fin r) (MvPolynomial σ F⸨X⸩) := φ_scale.mapMatrix A₀
  have hA_deg : ∀ i j, (A i j).totalDegree ≤ 1 := fun i j => by
    have hdeg₀ : (A₀ i j).totalDegree ≤ 1 := P.hom.toDetMat_deg i j
    change (φ_scale (A₀ i j)).totalDegree ≤ 1
    rw [(A₀ i j).as_sum, map_sum]
    refine MvPolynomial.totalDegree_finsetSum_le fun e he => ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hCdeg : (φ_scale (MvPolynomial.C ((A₀ i j).coeff e))).totalDegree = 0 := by
      simp [φ_scale]
    rw [hCdeg, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simp only [map_pow]
    calc ∑ o ∈ e.support, (φ_scale (MvPolynomial.X o) ^ e o).totalDegree
        ≤ ∑ o ∈ e.support, e o * 1 := by
          refine Finset.sum_le_sum fun o _ => ?_
          refine (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
          cases o with
          | none => simp [φ_scale]
          | some v =>
            simp only [φ_scale, MvPolynomial.eval₂Hom_X']
            exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
      _ = e.sum (fun _ c => c) := by simp [Finsupp.sum]
      _ ≤ (A₀ i j).totalDegree := MvPolynomial.le_totalDegree he
      _ ≤ 1 := hdeg₀
  -- Compute `φ_scale P.hom.eval = ε^d * scale_M(P.eval)`.
  let U : MvPolynomial σ F⸨X⸩ :=
    MvPolynomial.C (HahnSeries.single (d : ℤ) (1 : F)) *
      MvPolynomial.map (scaleLaurentSeries F M hM) P.eval
  have hφ_eval : φ_scale P.hom.eval = U := by
    have hfact : φ_scale =
        (MvPolynomial.eval₂Hom MvPolynomial.C (Option.elim · 1 MvPolynomial.X)).comp
          ((MvPolynomial.aeval (fun o : Option σ =>
            MvPolynomial.C (HahnSeries.single (1 : ℤ) (1 : F)) * MvPolynomial.X o)).toRingHom.comp
            (MvPolynomial.map (scaleLaurentSeries F M hM))) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [φ_scale]
      · intro o
        cases o <;> simp [φ_scale]
    rw [hfact, RingHom.comp_apply, RingHom.comp_apply]
    have hhom_map : (MvPolynomial.map (scaleLaurentSeries F M hM) P.hom.eval).IsHomogeneous d :=
      (P.abp_to_hom_abp).1.map (scaleLaurentSeries F M hM)
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      aeval_C_mul_X_of_isHomogeneous hhom_map (HahnSeries.single (1 : ℤ) (1 : F)),
      map_mul, MvPolynomial.eval₂Hom_C]
    have hpow : (HahnSeries.single (1 : ℤ) (1 : F)) ^ d = HahnSeries.single (d : ℤ) (1 : F) := by
      rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
    rw [hpow]
    congr 1
    have hcomm_hom :
        (MvPolynomial.eval₂Hom (MvPolynomial.C : F⸨X⸩ →+* MvPolynomial σ F⸨X⸩)
            (Option.elim · 1 MvPolynomial.X)).comp
          (MvPolynomial.map (scaleLaurentSeries F M hM)) =
        (MvPolynomial.map (scaleLaurentSeries F M hM)).comp
          (MvPolynomial.eval₂Hom (MvPolynomial.C : F⸨X⸩ →+* MvPolynomial σ F⸨X⸩)
            (Option.elim · 1 MvPolynomial.X)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro o; cases o <;> simp
    have hcomm := congrArg (fun φ => φ P.hom.eval) hcomm_hom
    change MvPolynomial.eval₂Hom MvPolynomial.C (Option.elim · 1 MvPolynomial.X)
        (MvPolynomial.map (scaleLaurentSeries F M hM) P.hom.eval) =
      MvPolynomial.map (scaleLaurentSeries F M hM)
        (MvPolynomial.eval₂ MvPolynomial.C (Option.elim · 1 MvPolynomial.X) P.hom.eval) at hcomm
    rw [hcomm, (P.abp_to_hom_abp).2]
  have hA_det : A.det = 1 + U := by
    rw [← RingHom.map_det φ_scale, P.hom.toDetMat_det, map_add, map_one, hφ_eval]
  have hA_lt : ∀ (j : ℕ) (hj : j < r),
      (A.submatrix (Fin.castLE hj.le) (Fin.castLE hj.le)).det = 1 := fun j hj => by
    have hsub : A.submatrix (Fin.castLE hj.le) (Fin.castLE hj.le) =
        φ_scale.mapMatrix (A₀.submatrix (Fin.castLE hj.le) (Fin.castLE hj.le)) := rfl
    rw [hsub, ← RingHom.map_det φ_scale, P.hom.toDetMat_leadingPrincipal_det hj, map_one]
  -- Step 2: Evaluate `bidet` at `extendMat A` and compute its Laurent expansion up to `ε^{d*qpow}`.
  let Xmat : Matrix (Fin n) (Fin m) (MvPolynomial σ F⸨X⸩) := extendMat (n := n) (m := m) A
  have hbidet_eval :
      MvPolynomial.aeval (fun idx : Fin n × Fin m => Xmat idx.1 idx.2)
        (bidet F (canonTab n σp) (canonTab m σp)) = (1 + U) ^ t := by
    rw [aeval_extendMat_canonBidet A hA_lt
      (fun x hx => le_trans (hσ_le x hx) (min_le_left n m))
      (fun x hx => le_trans (hσ_le x hx) (min_le_right n m)), hA_det]
  let gC : MvPolynomial σ F⸨X⸩ := MvPolynomial.map HahnSeries.C g
  let V : MvPolynomial σ F⸨X⸩ := MvPolynomial.C (HahnSeries.single (d : ℤ) (1 : F)) * gC
  have hU_sub_V : OrderGe ((d : ℤ) + M) (U - V) := by
    have h1 : U - V = MvPolynomial.C (HahnSeries.single (d : ℤ) (1 : F)) *
        (MvPolynomial.map (scaleLaurentSeries F M hM) P.eval - gC) := by
      dsimp only [U, V]; ring
    rw [h1]
    exact orderGe_mul (orderGe_C_single (d : ℤ) 1) (orderGe_scale_sub_of_approximates hP_approx hM)
  have hV_ord : OrderGe (d : ℤ) V := by
    simpa [add_zero] using orderGe_mul (orderGe_C_single (d : ℤ) 1) (orderGe_map_C g)
  have hU_ord : OrderGe (d : ℤ) U := by
    have hUV : U = V + (U - V) := by ring
    rw [hUV]
    exact orderGe_add hV_ord (orderGe_mono (by omega) hU_sub_V)
  have hUpow_sub : OrderGe ((d * qpow : ℕ) + (1 : ℤ)) (U ^ qpow - V ^ qpow) := by
    have h1 : U = V + (U - V) := by ring
    rw [h1]
    have h2 := orderGe_pow_sub_pow hV_ord hU_sub_V (by omega) qpow
    refine orderGe_mono ?_ h2
    have hcast : ((d * qpow : ℕ) : ℤ) = (qpow : ℤ) * (d : ℤ) := by push_cast; ring
    omega
  have hUpow_ord : OrderGe ((d * qpow : ℕ) : ℤ) (U ^ qpow) := by
    have hcast : ((d * qpow : ℕ) : ℤ) = (qpow : ℤ) * (d : ℤ) := by push_cast; ring
    rw [hcast]
    exact orderGe_pow hU_ord qpow
  have hpow_frob : (1 + U) ^ t = (1 + U ^ qpow) ^ b := by
    rw [← ht_eq, pow_mul]
    congr 1
    dsimp only [qpow, k]
    split_ifs with hp0
    · simp
    · have hp_prime : Nat.Prime p := (CharP.char_is_prime_or_zero F p).resolve_right hp0
      have : Fact p.Prime := ⟨hp_prime⟩
      have : CharP (MvPolynomial σ F⸨X⸩) p := by
        have : CharP F p := ringChar.charP F
        have : CharP F⸨X⸩ p :=
          charP_of_injective_ringHom (HahnSeries.C_injective (Γ := ℤ) (R := F)) p
        exact charP_of_injective_ringHom (MvPolynomial.C_injective σ F⸨X⸩) p
      rw [add_pow_char_pow, one_pow]
  have hVpow_eq : V ^ qpow =
      MvPolynomial.C (HahnSeries.single ((d * qpow : ℕ) : ℤ) (1 : F)) * gC ^ qpow := by
    dsimp only [V]
    rw [mul_pow, ← map_pow, HahnSeries.single_pow, one_pow, nsmul_eq_mul]
    have hexp : (qpow : ℤ) * (d : ℤ) = ((d * qpow : ℕ) : ℤ) := by push_cast; ring
    rw [hexp]
  have hbin_err : OrderGe (((d * qpow : ℕ) : ℤ) + 1)
      ((1 + U) ^ t - (1 + MvPolynomial.C (HahnSeries.single ((d * qpow : ℕ) : ℤ) (b : F)) *
        gC ^ qpow)) := by
    rw [hpow_frob, add_pow]
    have hb_ge1 : 1 ≤ b := Nat.one_le_iff_ne_zero.2 fun hb0 => hb_ne (by simp [hb0])
    have hsplit : (∑ i ∈ Finset.range (b + 1), (1 : MvPolynomial σ F⸨X⸩) ^ i *
        (U ^ qpow) ^ (b - i) * (b.choose i : MvPolynomial σ F⸨X⸩)) =
        1 + (b : MvPolynomial σ F⸨X⸩) * U ^ qpow +
          ∑ i ∈ Finset.range (b - 1), (U ^ qpow) ^ (b - i) *
            (b.choose i : MvPolynomial σ F⸨X⸩) := by
      have hb_eq : b + 1 = (b - 1) + 2 := by omega
      rw [hb_eq, Finset.sum_range_succ, Finset.sum_range_succ]
      have h2 : b - (b - 1) = 1 := by omega
      have h3 : b - 1 + 1 = b := by omega
      have hch1 : b.choose (b - 1) = b := by
        rw [← Nat.choose_symm (Nat.sub_le b 1), h2, Nat.choose_one_right]
      simp only [one_pow, one_mul, h2, h3, Nat.sub_self, pow_zero, pow_one, Nat.choose_self,
        Nat.cast_one, mul_one, hch1]
      ring
    rw [hsplit]
    have hdecomp : 1 + (b : MvPolynomial σ F⸨X⸩) * U ^ qpow +
        (∑ i ∈ Finset.range (b - 1), (U ^ qpow) ^ (b - i) *
          (b.choose i : MvPolynomial σ F⸨X⸩)) -
        (1 + MvPolynomial.C (HahnSeries.single ((d * qpow : ℕ) : ℤ) (b : F)) * gC ^ qpow) =
        (b : MvPolynomial σ F⸨X⸩) * (U ^ qpow - V ^ qpow) +
        ∑ i ∈ Finset.range (b - 1), (U ^ qpow) ^ (b - i) *
          (b.choose i : MvPolynomial σ F⸨X⸩) := by
      rw [hVpow_eq]
      have hcb : (b : MvPolynomial σ F⸨X⸩) *
          MvPolynomial.C (HahnSeries.single ((d * qpow : ℕ) : ℤ) (1 : F)) =
          MvPolynomial.C (HahnSeries.single ((d * qpow : ℕ) : ℤ) (b : F)) := by
        rw [show (b : MvPolynomial σ F⸨X⸩) = MvPolynomial.C (HahnSeries.C (b : F)) by simp,
          ← map_mul, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
      linear_combination (gC ^ qpow) * hcb
    rw [hdecomp]
    refine orderGe_add ?_ ?_
    · simpa [zero_add] using orderGe_mul (orderGe_C_of_natCast b) hUpow_sub
    · refine orderGe_sum fun i hi => ?_
      have hi_lt : i < b - 1 := Finset.mem_range.1 hi
      have hbi_ge2 : (2 : ℤ) ≤ ((b - i : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 ≤ b - i)
      have hpow_ord := orderGe_pow hUpow_ord (b - i)
      have hmul_ord := orderGe_mul hpow_ord (orderGe_C_of_natCast (b.choose i))
      refine orderGe_mono ?_ hmul_ord
      have hdp_pos : (1 : ℤ) ≤ ((d * qpow : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_pos hd_pos hqpow_pos
      nlinarith
  -- Step 3: Specialize `T ↦ ε^N` in `evalMatLaurent Lmat Rmat f` for sufficiently large `N`.
  let s : (MvPolynomial (Fin n × Fin m) F)[T;T⁻¹] := evalMatLaurent Lmat Rmat f
  let evX : MvPolynomial (Fin n × Fin m) F →+* MvPolynomial σ F⸨X⸩ :=
    (MvPolynomial.aeval (fun idx : Fin n × Fin m => Xmat idx.1 idx.2)).toRingHom
  let tailTerms : Finset ℤ := s.coeff.support.filter (fun j => q < j)
  choose tailB htailB using fun j : ℤ => exists_orderGe (evX (s.coeff j))
  let Bmin : ℤ := if hne : tailTerms.Nonempty then tailTerms.inf' hne tailB else 0
  let N : ℕ := Int.toNat (max 1 (((d * qpow : ℕ) : ℤ) + 1 - Bmin))
  have hN_pos : 1 ≤ N := by
    have : (1 : ℤ) ≤ max 1 (((d * qpow : ℕ) : ℤ) + 1 - Bmin) := le_max_left _ _
    omega
  have hN_ge : ((d * qpow : ℕ) : ℤ) + 1 ≤ (N : ℤ) + Bmin := by
    have : ((d * qpow : ℕ) : ℤ) + 1 - Bmin ≤ max 1 (((d * qpow : ℕ) : ℤ) + 1 - Bmin) :=
      le_max_right _ _
    omega
  let specT : F[T;T⁻¹] →+* F⸨X⸩ :=
    (scaleLaurentSeries F N hN_pos).comp LaurentPolynomial.toLaurentSeries
  have hspecT_T : ∀ z : ℤ, specT (LaurentPolynomial.T z) = HahnSeries.single ((N : ℤ) * z) 1 := by
    intro z
    ext t
    simp only [specT, RingHom.comp_apply, scaleLaurentSeries_coeff,
      LaurentPolynomial.coeff_toLaurentSeries]
    by_cases ht : t = (N : ℤ) * z
    · subst ht
      have hN0 : (N : ℤ) ≠ 0 := by positivity
      have hdvd : (N : ℤ) ∣ (N : ℤ) * z := ⟨z, rfl⟩
      simp only [hdvd, ↓reduceIte, Int.mul_ediv_cancel_left z hN0, HahnSeries.coeff_single_same]
      change (Finsupp.single z (1 : F)) z = 1
      exact Finsupp.single_eq_same
    · rw [HahnSeries.coeff_single_of_ne ht]
      split_ifs with hd
      · rcases hd with ⟨k, rfl⟩
        have hN0 : (N : ℤ) ≠ 0 := by positivity
        rw [Int.mul_ediv_cancel_left k hN0]
        have hne : z ≠ k := fun h => ht (by rw [h])
        change (Finsupp.single z (1 : F)) k = 0
        exact Finsupp.single_eq_of_ne hne.symm
      · rfl
  let L_ev : Matrix (Fin n) (Fin n) F⸨X⸩ := specT.mapMatrix Lmat
  let R_ev : Matrix (Fin m) (Fin m) F⸨X⸩ := specT.mapMatrix Rmat
  -- Build the depth-three oracle circuit `Φ`.
  let bottom : Fin n × Fin m → MvPolynomial σ F⸨X⸩ := fun idx =>
    ∑ k : Fin n, ∑ l : Fin m,
      MvPolynomial.C (L_ev idx.1 k * R_ev l idx.2) * Xmat k l
  have hbottom_deg : ∀ idx, (bottom idx).totalDegree ≤ 1 := fun idx => by
    refine MvPolynomial.totalDegree_finsetSum_le fun k _ => ?_
    refine MvPolynomial.totalDegree_finsetSum_le fun l _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp only [MvPolynomial.totalDegree_C, zero_add]
    by_cases hk : k.1 < r
    · by_cases hl : l.1 < r
      · simp [Xmat, extendMat_def, hk, hl, hA_deg]
      · simp [Xmat, extendMat_def, hk, hl]
    · simp only [Xmat, extendMat_def, Matrix.of_apply, hk, ↓reduceDIte]
      split_ifs <;> simp
  -- Identity: evaluating `f` on `bottom` equals specializing `T ↦ ε^N` in `evX` applied to `s`.
  have heval_bottom :
      MvPolynomial.aeval bottom (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f) =
        ∑ j ∈ s.coeff.support, MvPolynomial.C (HahnSeries.single ((N : ℤ) * j) (1 : F)) *
          evX (s.coeff j) := by
    let ψ : (MvPolynomial (Fin n × Fin m) F)[T;T⁻¹] →+* MvPolynomial σ F⸨X⸩ :=
      AddMonoidAlgebra.liftNCRingHom evX
        { toFun := fun z : Multiplicative ℤ =>
            MvPolynomial.C (HahnSeries.single ((N : ℤ) * Multiplicative.toAdd z) (1 : F))
          map_one' := by
            rw [toAdd_one, mul_zero, ← HahnSeries.C_apply, map_one, map_one]
          map_mul' := fun a b => by
            simp only [toAdd_mul, mul_add, ← map_mul, HahnSeries.single_mul_single, one_mul] }
        (fun _ _ => Commute.all _ _)
    have hψ_eval : ∀ w : (MvPolynomial (Fin n × Fin m) F)[T;T⁻¹],
        ψ w = ∑ j ∈ w.coeff.support, MvPolynomial.C (HahnSeries.single ((N : ℤ) * j) (1 : F)) *
          evX (w.coeff j) := fun w => by
      change (w.coeff.sum fun j a => evX a *
          MvPolynomial.C (HahnSeries.single ((N : ℤ) * j) (1 : F))) = _
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hψ_C : ∀ p : MvPolynomial (Fin n × Fin m) F, ψ (LaurentPolynomial.C p) = evX p :=
      fun p => by
        dsimp only [ψ]
        change AddMonoidAlgebra.liftNCRingHom evX _ _ (AddMonoidAlgebra.single (0 : ℤ) p) = evX p
        rw [AddMonoidAlgebra.liftNCRingHom_single]
        simp
    have halg_C : ∀ x : F, algebraMap F F⸨X⸩ x = HahnSeries.C x := fun x =>
      HahnSeries.ofPowerSeries_C x
    have hψ_mapC : ∀ u : F[T;T⁻¹],
        ψ (AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.C (σ := Fin n × Fin m)) u) =
          MvPolynomial.C (specT u) := fun u => by
      induction u using LaurentPolynomial.induction_on' with
      | C_mul_T z r =>
        have hCT : LaurentPolynomial.C r * LaurentPolynomial.T z =
            AddMonoidAlgebra.single z r := by
          change AddMonoidAlgebra.single (0 : ℤ) r * AddMonoidAlgebra.single z 1 = _
          rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
        have hs1 : AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.C (σ := Fin n × Fin m))
            (LaurentPolynomial.C r * LaurentPolynomial.T z) =
            AddMonoidAlgebra.single z (MvPolynomial.C r) := by
          rw [hCT, AddMonoidAlgebra.mapRingHom_single]
        rw [hs1]
        dsimp only [ψ]
        rw [AddMonoidAlgebra.liftNCRingHom_single]
        simp only [MonoidHom.coe_mk, OneHom.coe_mk, evX,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C,
          map_mul, hspecT_T]
        have htoC : LaurentPolynomial.toLaurentSeries (LaurentPolynomial.C r) = HahnSeries.C r := by
          ext t
          rw [LaurentPolynomial.coeff_toLaurentSeries, HahnSeries.C_apply, HahnSeries.coeff_single]
          change (Finsupp.single (0 : ℤ) r) t = _
          by_cases ht : t = 0
          · subst ht; simp
          · rw [Finsupp.single_eq_of_ne ht]; simp [ht]
        have hspecC : specT (LaurentPolynomial.C r) = HahnSeries.C r := by
          change (scaleLaurentSeries F N hN_pos)
            (LaurentPolynomial.toLaurentSeries (LaurentPolynomial.C r)) = HahnSeries.C r
          rw [htoC, scaleLaurentSeries_C]
        rw [IsScalarTower.algebraMap_apply F F⸨X⸩ (MvPolynomial σ F⸨X⸩),
          MvPolynomial.algebraMap_eq, hspecC, halg_C]
        rfl
      | add u₁ u₂ h₁ h₂ =>
        rw [map_add, map_add, map_add, map_add, h₁, h₂]
    rw [← hψ_eval s]
    have hhom_eq : (MvPolynomial.aeval bottom).toRingHom.comp
        (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)) =
        ψ.comp (evalMatLaurent Lmat Rmat) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C, evalMatLaurent_def, MvPolynomial.eval₂Hom_C,
          hψ_C, evX]
        rw [IsScalarTower.algebraMap_apply F F⸨X⸩ (MvPolynomial σ F⸨X⸩),
          MvPolynomial.algebraMap_eq, halg_C]
      · intro ⟨a, b⟩
        simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X, evalMatLaurent_def, MvPolynomial.eval₂Hom_X',
          map_sum, map_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hψ_C, hψ_mapC, hψ_mapC]
        simp only [L_ev, R_ev, RingHom.mapMatrix_apply, Matrix.map_apply, evX,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, map_mul]
        ring
    exact congrArg (fun φ => φ f) hhom_eq
  -- Split the sum over `s.coeff.support` into `j = q` and `j > q`.
  have hsum_split :
      (∑ j ∈ s.coeff.support, MvPolynomial.C (HahnSeries.single ((N : ℤ) * j) (1 : F)) *
        evX (s.coeff j)) =
      MvPolynomial.C (HahnSeries.single ((N : ℤ) * q) α) * (1 + U) ^ t +
        ∑ j ∈ tailTerms, MvPolynomial.C (HahnSeries.single ((N : ℤ) * j) (1 : F)) *
          evX (s.coeff j) := by
    have hq_mem : q ∈ s.coeff.support := by
      rw [Finsupp.mem_support_iff, hf_red q le_rfl]
      simp only [↓reduceIte]
      intro h0
      have hd := congrArg (diagEval F n m (min n m)) h0
      rw [map_zero, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        MvPolynomial.algebraMap_eq, diagEval_canonBidet (min_le_left n m) (min_le_right n m) hσ_le,
        MvPolynomial.C_mul_monomial, mul_one] at hd
      have hcoeff := congrArg
        (fun w : MvPolynomial (Fin (min n m)) F => w.coeff (conjVec (min n m) σp)) hd
      exact hα_ne (by simpa using hcoeff)
    have hsupp_eq : s.coeff.support = insert q tailTerms := by
      ext j
      simp only [Finset.mem_insert, tailTerms, Finset.mem_filter]
      constructor
      · intro hj
        rcases lt_trichotomy j q with hlt | rfl | hgt
        · exfalso
          have h0 := hf_red j (le_of_lt hlt)
          simp only [ne_of_lt hlt, ↓reduceIte] at h0
          exact (Finsupp.mem_support_iff.1 hj) h0
        · exact Or.inl rfl
        · exact Or.inr ⟨hj, hgt⟩
      · rintro (rfl | ⟨hj, _⟩)
        · exact hq_mem
        · exact hj
    have hq_not : q ∉ tailTerms := by simp [tailTerms]
    rw [hsupp_eq, Finset.sum_insert hq_not]
    congr 1
    rw [hf_red q le_rfl]
    simp only [↓reduceIte, map_mul]
    have hev_C : evX (MvPolynomial.C α) = MvPolynomial.C (HahnSeries.C α) := by
      simp only [evX, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      rw [IsScalarTower.algebraMap_apply F F⸨X⸩ (MvPolynomial σ F⸨X⸩), MvPolynomial.algebraMap_eq]
      exact congrArg MvPolynomial.C (HahnSeries.ofPowerSeries_C α)
    have hev_b : evX (bidet F (canonTab n σp) (canonTab m σp)) = (1 + U) ^ t := hbidet_eval
    rw [hev_C, hev_b, ← mul_assoc, ← map_mul, HahnSeries.C_apply,
      HahnSeries.single_mul_single, add_zero, one_mul]
  -- Define top gate constants `topCoeff` and `topConst`.
  let cTop : F⸨X⸩ := HahnSeries.single (-((N : ℤ) * q + ((d * qpow : ℕ) : ℤ))) ((α * (b : F))⁻¹)
  let cConst : F⸨X⸩ := HahnSeries.single (-((d * qpow : ℕ) : ℤ)) (-((b : F)⁻¹))
  let Φ : DepthThreeOracleCircuit F⸨X⸩ (Fin n × Fin m) σ :=
    { bottomForms := bottom
      bottomForms_deg := hbottom_deg
      topCoeff := cTop
      topConst := cConst }
  refine ⟨k, Φ, hchar0_k, ?_⟩
  have htarget : (if ringChar F = 0 then g else g ^ ((ringChar F) ^ k)) = g ^ qpow := by
    split_ifs with hp0
    · simp [qpow, p, hp0]
    · simp [qpow, p, hp0]
  rw [htarget]
  apply approximates_of_orderGe_sub
  have htotal : OrderGe ((N : ℤ) * q + ((d * qpow : ℕ) : ℤ) + 1)
      (MvPolynomial.aeval bottom (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f) -
        (MvPolynomial.C (HahnSeries.single ((N : ℤ) * q) α) +
          MvPolynomial.C (HahnSeries.single ((N : ℤ) * q + ((d * qpow : ℕ) : ℤ))
            (α * (b : F))) * gC ^ qpow)) := by
    rw [heval_bottom, hsum_split]
    have hrew :
        MvPolynomial.C (HahnSeries.single ((N : ℤ) * q) α) * (1 + U) ^ t +
          (∑ j ∈ tailTerms, MvPolynomial.C (HahnSeries.single ((N : ℤ) * j) (1 : F)) *
            evX (s.coeff j)) -
        (MvPolynomial.C (HahnSeries.single ((N : ℤ) * q) α) +
          MvPolynomial.C (HahnSeries.single ((N : ℤ) * q + ((d * qpow : ℕ) : ℤ))
            (α * (b : F))) * gC ^ qpow) =
        MvPolynomial.C (HahnSeries.single ((N : ℤ) * q) α) *
          ((1 + U) ^ t -
            (1 + MvPolynomial.C (HahnSeries.single ((d * qpow : ℕ) : ℤ) (b : F)) * gC ^ qpow)) +
        ∑ j ∈ tailTerms, MvPolynomial.C (HahnSeries.single ((N : ℤ) * j) (1 : F)) *
          evX (s.coeff j) := by
      have hmul_s :
          (MvPolynomial.C (HahnSeries.single ((N : ℤ) * q) α) : MvPolynomial σ F⸨X⸩) *
          MvPolynomial.C (HahnSeries.single ((d * qpow : ℕ) : ℤ) (b : F)) =
          MvPolynomial.C
            (HahnSeries.single ((N : ℤ) * q + ((d * qpow : ℕ) : ℤ)) (α * (b : F))) := by
        rw [← map_mul, HahnSeries.single_mul_single]
      linear_combination (gC ^ qpow) * hmul_s
    rw [hrew]
    refine orderGe_add ?_ ?_
    · have := orderGe_mul (orderGe_C_single ((N : ℤ) * q) α) hbin_err
      refine orderGe_mono ?_ this
      omega
    · refine orderGe_sum fun j hj => ?_
      have hj_gt : q < j := (Finset.mem_filter.1 hj).2
      have hne : tailTerms.Nonempty := ⟨j, hj⟩
      have hB_le : Bmin ≤ tailB j := by
        simp only [Bmin, hne, ↓reduceDIte]
        exact Finset.inf'_le tailB hj
      have hord := orderGe_mul (orderGe_C_single ((N : ℤ) * j) (1 : F)) (htailB j)
      refine orderGe_mono ?_ hord
      have hq1 : q + 1 ≤ j := by omega
      have : (N : ℤ) * (q + 1) ≤ (N : ℤ) * j :=
        mul_le_mul_of_nonneg_left hq1 (by positivity)
      linarith
  have hΦ_sub :
      Φ.eval (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f) -
        MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) (g ^ qpow) =
      MvPolynomial.C cTop *
        (MvPolynomial.aeval bottom (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f) -
          (MvPolynomial.C (HahnSeries.single ((N : ℤ) * q) α) +
            MvPolynomial.C (HahnSeries.single ((N : ℤ) * q + ((d * qpow : ℕ) : ℤ))
              (α * (b : F))) * gC ^ qpow)) := by
    simp only [Φ, DepthThreeOracleCircuit.eval_def, map_pow, gC]
    have h1 : (MvPolynomial.C cTop : MvPolynomial σ F⸨X⸩) *
        MvPolynomial.C (HahnSeries.single ((N : ℤ) * q) α) =
        -MvPolynomial.C cConst := by
      rw [← map_mul, ← map_neg]
      congr 1
      dsimp only [cTop, cConst]
      rw [HahnSeries.single_mul_single, ← HahnSeries.single_neg, neg_neg]
      refine congrArg₂ (fun a x => HahnSeries.single a x) ?_ ?_
      · ring
      · field_simp [hα_ne, hb_ne]
    have h2 : (MvPolynomial.C cTop : MvPolynomial σ F⸨X⸩) *
        MvPolynomial.C
          (HahnSeries.single ((N : ℤ) * q + ((d * qpow : ℕ) : ℤ)) (α * (b : F))) = 1 := by
      rw [← map_mul]
      dsimp only [cTop]
      rw [HahnSeries.single_mul_single, neg_add_cancel, inv_mul_cancel₀ (mul_ne_zero hα_ne hb_ne)]
      simp
    linear_combination h1 + (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) g ^ qpow) * h2
  rw [hΦ_sub]
  have hres := orderGe_mul (orderGe_C_single (-((N : ℤ) * q + ((d * qpow : ℕ) : ℤ)))
    ((α * (b : F))⁻¹)) htotal
  refine orderGe_mono ?_ hres
  omega

/-- **Theorem `thm:proj to small abp`**: Given a nonzero `f ∈ I^det_{n,m,r}` and an approximate
oracle `h(X, δ) = f(X) + O(δ)`, any polynomial `g` in the border of `r`-vertex layered ABPs
admits a depth-three single-`h`-oracle border circuit computing `g` (in characteristic `0`) or
`g ^ (p^k)` (in characteristic `p > 0`). -/
theorem proj_to_small_abp {F : Type*} [Field F] {σ : Type*} {n m r : ℕ}
    {f : MvPolynomial (Fin n × Fin m) F}
    (hf_mem : f ∈ determinantalIdeal F n m r) (hf_ne : f ≠ 0)
    {h : MvPolynomial (Fin n × Fin m) (PowerSeries F)}
    (hh : PowerSeriesApproximates h f)
    {g : MvPolynomial σ F} (hg : InBorderLayeredABP F σ r g) :
    ∃ (k : ℕ) (Φ : DepthThreeOracleCircuit F⸨X⸩ (Fin n × Fin m) σ)
      (N : ℕ) (hN : 1 ≤ N),
      (CharZero F → k = 0) ∧
      Approximates
        (Φ.eval (MvPolynomial.map ((substDeltaPow F N hN).comp HahnSeries.C) h))
        (if ringChar F = 0 then g else g ^ ((ringChar F) ^ k)) := by
  obtain ⟨k, Φ, hk, hΦ⟩ := proj_to_small_abp_exact hf_mem hf_ne hg
  obtain ⟨N, hN, happrox⟩ := DepthThreeOracleCircuit.exact_to_approx hh Φ hΦ
  exact ⟨k, Φ, N, hN, hk, happrox⟩

end ProjToSmallABP

/-! ### Bird's `O(t^3)`-vertex layered ABP for `det_t` and Corollary `cor:proj to det` -/

/-- **Corollary `cor:proj to det`**: For any nonzero `f ∈ I^det_{n,m,r}` and approximate oracle
`h(X, δ) = f(X) + O(δ)`, if `t^3 + 2 ≤ r` then there is a depth-three single-`h`-oracle border
circuit computing `det_t(Y)` (in characteristic `0`) or `det_t(Y)^(p^k)` (in characteristic
`p > 0`). -/
theorem proj_to_det {F : Type*} [Field F] {n m r t : ℕ}
    {f : MvPolynomial (Fin n × Fin m) F}
    (hf_mem : f ∈ determinantalIdeal F n m r) (hf_ne : f ≠ 0)
    {h : MvPolynomial (Fin n × Fin m) (PowerSeries F)}
    (hh : PowerSeriesApproximates h f)
    (htr : t ^ 3 + 2 ≤ r) :
    ∃ (k : ℕ) (Φ : DepthThreeOracleCircuit F⸨X⸩ (Fin n × Fin m) (Fin (t * t)))
      (N : ℕ) (hN : 1 ≤ N),
      (CharZero F → k = 0) ∧
      Approximates
        (Φ.eval (MvPolynomial.map ((substDeltaPow F N hN).comp HahnSeries.C) h))
        (if ringChar F = 0 then (genericMatrix F t).det
          else (genericMatrix F t).det ^ ((ringChar F) ^ k)) := by
  obtain ⟨m₀, P, hm₀, hP_eval⟩ := det_layeredABP F⸨X⸩ t
  refine proj_to_small_abp hf_mem hf_ne hh ⟨m₀, le_trans hm₀ htr, P, ?_⟩
  rw [hP_eval]
  have hmap : (genericMatrix F⸨X⸩ t).det =
      MvPolynomial.map HahnSeries.C (genericMatrix F t).det := by
    rw [← map_genericMatrix (HahnSeries.C : F →+* F⸨X⸩) t, RingHom.map_det]
    rfl
  rw [hmap]
  exact approximates_of_orderGe_sub (by rw [sub_self]; exact orderGe_zero 1)

/-! ### Corollary `cor:proj to imm` -/

/-- **Corollary `cor:proj to imm`**: For any nonzero `f ∈ I^det_{n,m,r}` and approximate oracle
`h(X, δ) = f(X) + O(δ)`, if `w * (d - 1) + 2 ≤ r` then there is a depth-three single-`h`-oracle
border circuit computing `IMM_{w,d}` (in characteristic `0`) or `IMM_{w,d}^(p^k)` (in
characteristic `p > 0`). -/
theorem proj_to_imm {F : Type*} [Field F] {n m r w d : ℕ} [NeZero w]
    {f : MvPolynomial (Fin n × Fin m) F}
    (hf_mem : f ∈ determinantalIdeal F n m r) (hf_ne : f ≠ 0)
    {h : MvPolynomial (Fin n × Fin m) (PowerSeries F)}
    (hh : PowerSeriesApproximates h f)
    (hwdr : w * (d - 1) + 2 ≤ r) :
    ∃ (k : ℕ) (Φ : DepthThreeOracleCircuit F⸨X⸩ (Fin n × Fin m) (Fin d × Fin w × Fin w))
      (N : ℕ) (hN : 1 ≤ N),
      (CharZero F → k = 0) ∧
      Approximates
        (Φ.eval (MvPolynomial.map ((substDeltaPow F N hN).comp HahnSeries.C) h))
        (if ringChar F = 0 then imm F w d else imm F w d ^ ((ringChar F) ^ k)) := by
  obtain ⟨m₀, P, hm₀, hP_eval⟩ := imm_layeredABP F⸨X⸩ w d
  refine proj_to_small_abp hf_mem hf_ne hh ⟨m₀, le_trans hm₀ hwdr, P, ?_⟩
  rw [hP_eval]
  have hmap : imm F⸨X⸩ w d = MvPolynomial.map HahnSeries.C (imm F w d) := by
    unfold imm
    change _ = (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)).mapMatrix
      (List.ofFn (immMatrix F w d)).prod 0 0
    rw [map_list_prod, List.map_ofFn]
    have hlist : List.ofFn (immMatrix F⸨X⸩ w d) =
        List.ofFn ((MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)).mapMatrix ∘
          immMatrix F w d) := by
      congr 1; funext i; ext a b; simp [immMatrix]
    rw [hlist]
  rw [hmap]
  exact approximates_of_orderGe_sub (by rw [sub_self]; exact orderGe_zero 1)

end Papers.arxiv_2112_00792
