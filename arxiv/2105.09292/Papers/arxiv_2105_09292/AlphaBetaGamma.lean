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

public import Papers.arxiv_2105_09292.Defs

/-!
# Section 4.2: Relation with Conformal $(\alpha,\beta,\gamma)$-Derivations

Formalizes Section 4.2 of `arXiv:2105.09292` on a Lie conformal superalgebra $\mathcal{R}$ over a
characteristic-zero field $K$:

- Proposition 4.6 (`prop_4_6_one_one_one`, `prop_4_6_zero_one_neg_one`, `prop_4_6_zder`,
  `prop_4_6_scale`): $\mathrm{CDer}_{(1,1,1)}(\mathcal{R}) = \mathrm{CDer}(\mathcal{R})$,
  $\mathrm{CDer}_{(0,1,-1)}(\mathcal{R}) = \mathrm{QC}(\mathcal{R})$,
  $\mathrm{CDer}_{(1,0,0)}(\mathcal{R}) \cap \mathrm{CDer}_{(0,1,0)}(\mathcal{R})
  = \mathrm{ZDer}(\mathcal{R})$, and nonzero scalar invariance
  $\mathrm{CDer}_{(\triangle\alpha,\triangle\beta,\triangle\gamma)}(\mathcal{R})
  = \mathrm{CDer}_{(\alpha,\beta,\gamma)}(\mathcal{R})$.
- Proposition 4.7 (`prop_4_7_decomp`): skew-supersymmetry decomposition
  $\mathrm{CDer}_{(\alpha,\beta,\gamma)}(\mathcal{R}) =
  \mathrm{CDer}_{(0,\beta-\gamma,\gamma-\beta)}(\mathcal{R}) \cap
  \mathrm{CDer}_{(2\alpha,\beta+\gamma,\beta+\gamma)}(\mathcal{R})$.
- Theorem 4.8 (`theorem_4_8_four_cases`) and Theorem 4.9 (`prop_4_9_zero_zero_zero`,
  `prop_4_9_one_zero_zero`, `prop_4_9_delta_one_neg_one`, `prop_4_9_delta_one_zero`,
  `theorem_4_9_six_cases`): classification of $\mathrm{CDer}_{(\alpha,\beta,\gamma)}(\mathcal{R})$
  into four parametric families and six canonical subspaces.
- Lemma 4.10 (`lemma_4_10_reduction`, sharp repair): for $\beta + \gamma \neq 0$ and
  $\beta \neq \gamma$, $\mathrm{CDer}_{(\alpha,\beta,\gamma)}(\mathcal{R}) =
  \mathrm{CDer}_{(\alpha/(\beta+\gamma),1,0)}(\mathcal{R})$.
- Proposition 4.11 (`prop_4_11_eq_alphaBetaGamma`, `prop_4_11_ne_one_ne_neg_one`,
  `prop_4_11_eq_neg_one`, `prop_4_11_eq_one`, sharp repair): when
  $(\sigma - \alpha\,\mathrm{id})(\mathcal{R}) \subseteq \mathrm{Z}(\mathcal{R})$,
  $\mathrm{CDer}_\sigma(\mathcal{R}) = \mathrm{CDer}_{(1,\alpha,1)}(\mathcal{R})$, reducing to
  $\mathrm{CDer}_{(1/(\alpha+1),1,0)}(\mathcal{R})$ for $\alpha \notin \{1, -1\}$,
  $\mathrm{CDer}_{(0,1,-1)}(\mathcal{R}) \cap \mathrm{CDer}_{(1,0,0)}(\mathcal{R})$ for
  $\alpha = -1$, and $\mathrm{CDer}(\mathcal{R})$ for $\alpha = 1$.
- Proposition 4.12 (`prop_4_12_part1`, `prop_4_12_part2`): for $\delta \neq 0$,
  $\mathrm{CDer}_{(\delta,1,-1)}(\mathcal{R}) =
  \mathrm{CDer}_{\mathrm{id},-\mathrm{id}}(\mathcal{R})$ and
  $\mathrm{CDer}_{(\delta,1,1)}(\mathcal{R}) =
  \mathrm{CDer}_{\delta^{-1}\mathrm{id},\delta^{-1}\mathrm{id}}(\mathcal{R})$ as
  $K[\partial]$-submodules via `cderLinearSigmaTauSubmodule`.
-/

namespace Papers.arxiv_2105_09292

open scoped Polynomial
open Superalgebra LieConformalSuperalgebra
open LieSuperalgebra (LieConformalSuperalgebra)
open LieSuperalgebra.LieConformalSuperalgebra

public section

section Helpers

variable {K R : Type*} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
  [Module K[X] R] [IsScalarTower K K[X] R]
  (ℛ : ZMod 2 → Submodule K R) [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ]

private theorem eq_zero_of_mem_chomGrading_both {f : ConformalLinearMap K ℛ ℛ}
    (h0 : f ∈ ConformalLinearMap.chomGrading ℛ ℛ 0)
    (h1 : f ∈ ConformalLinearMap.chomGrading ℛ ℛ 1) : f = 0 := by
  have hp0 : proj (ConformalLinearMap.chomGrading ℛ ℛ) 0 f = f :=
    proj_of_mem_same (ConformalLinearMap.chomGrading ℛ ℛ) h0
  have hp1 : proj (ConformalLinearMap.chomGrading ℛ ℛ) 0 f = 0 :=
    proj_of_mem_ne (ConformalLinearMap.chomGrading ℛ ℛ) h1 (by decide)
  exact hp0.symm.trans hp1

private theorem sup_inf_sup_of_le_chomGrading
    {A₀ A₁ B₀ B₁ : Submodule K[X] (ConformalLinearMap K ℛ ℛ)}
    (hA₀ : ∀ d ∈ A₀, d ∈ ConformalLinearMap.chomGrading ℛ ℛ 0)
    (hA₁ : ∀ d ∈ A₁, d ∈ ConformalLinearMap.chomGrading ℛ ℛ 1)
    (hB₀ : ∀ d ∈ B₀, d ∈ ConformalLinearMap.chomGrading ℛ ℛ 0)
    (hB₁ : ∀ d ∈ B₁, d ∈ ConformalLinearMap.chomGrading ℛ ℛ 1) :
    (A₀ ⊔ A₁) ⊓ (B₀ ⊔ B₁) = (A₀ ⊓ B₀) ⊔ (A₁ ⊓ B₁) := by
  apply le_antisymm
  · intro d ⟨hdA, hdB⟩
    change d ∈ A₀ ⊔ A₁ at hdA
    change d ∈ B₀ ⊔ B₁ at hdB
    rw [Submodule.mem_sup] at hdA hdB ⊢
    obtain ⟨a₀, ha₀, a₁, ha₁, rfl⟩ := hdA
    obtain ⟨b₀, hb₀, b₁, hb₁, hsum⟩ := hdB
    have hdiff : a₀ - b₀ = b₁ - a₁ :=
      sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm b₁]; exact hsum.symm)
    have hm0 : a₀ - b₀ ∈ ConformalLinearMap.chomGrading ℛ ℛ 0 :=
      (ConformalLinearMap.chomGrading ℛ ℛ 0).sub_mem (hA₀ a₀ ha₀) (hB₀ b₀ hb₀)
    have hm1 : b₁ - a₁ ∈ ConformalLinearMap.chomGrading ℛ ℛ 1 :=
      (ConformalLinearMap.chomGrading ℛ ℛ 1).sub_mem (hB₁ b₁ hb₁) (hA₁ a₁ ha₁)
    rw [← hdiff] at hm1
    have h0eq : a₀ = b₀ := sub_eq_zero.mp (eq_zero_of_mem_chomGrading_both ℛ hm0 hm1)
    have h1eq : a₁ = b₁ := by
      rw [h0eq] at hsum
      exact add_left_cancel hsum.symm
    exact ⟨a₀, ⟨ha₀, h0eq ▸ hb₀⟩, a₁, ⟨ha₁, h1eq ▸ hb₁⟩, rfl⟩
  · refine sup_le ?_ ?_
    · exact le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans le_sup_left)
    · exact le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)

private theorem cderAlphaBetaGammaAt_le_chomGrading (α β γ : K) (θ : ZMod 2) :
    ∀ d ∈ cderAlphaBetaGammaAtSubmodule ℛ α β γ θ,
      d ∈ ConformalLinearMap.chomGrading ℛ ℛ θ :=
  fun _ hd ↦ hd.1

private theorem cderAlphaBetaGammaAt_mem_iff_nProd (α β γ : K) (θ : ZMod 2)
    (d : ConformalLinearMap K ℛ ℛ) :
    d ∈ cderAlphaBetaGammaAtSubmodule ℛ α β γ θ ↔
      d ∈ ConformalLinearMap.chomGrading ℛ ℛ θ ∧
        ∀ (m n : ℕ) ⦃i : ZMod 2⦄ ⦃a : R⦄ (b : R), a ∈ ℛ i →
          α • d.nMap m (nProd ℛ n a b) =
            (∑ k ∈ Finset.range (m + 1),
              (β * (m.choose k : K)) • nProd ℛ (k + n) (d.nMap (m - k) a) b) +
              (γ * (Superalgebra.koszulSign θ i : K)) • nProd ℛ n a (d.nMap m b) := by
  have hfac : ∀ (m n k : ℕ) (hk : k ≤ m),
      ((m.factorial : K) * (n.factorial : K)) *
        ((k.factorial : K)⁻¹ * (n.factorial : K)⁻¹ * ((m - k).factorial : K)⁻¹) =
      (m.choose k : K) := by
    intro m n k hk
    have hm_fac : (m.factorial : K) =
        ((m - k).factorial : K) * (k.factorial : K) * (m.choose k : K) := by
      exact_mod_cast (by
        have h1 := Nat.choose_mul_factorial_mul_factorial hk
        linarith : (m - k).factorial * k.factorial * m.choose k = m.factorial).symm
    have hne1 : ((m - k).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : (m.choose k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
    have hn_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hm_fac]
    field_simp [hne1, hne2, hne3, hn_ne]
  refine ⟨fun ⟨hd0, hd⟩ ↦ ⟨hd0, fun m n i a b ha ↦ ?_⟩,
    fun ⟨hd0, hd⟩ ↦ ⟨hd0, fun i a b ha ↦ ?_⟩⟩
  · have h := DFunLike.congr_fun (hd b ha) (m, n)
    simp only [Finsupp.coe_smul, Pi.smul_apply, ConformalLinearMap.evalOnConfPolyRight_apply,
      lambdaBracket_apply, Finsupp.coe_add, Pi.add_apply, bracketRightPoly_apply,
      ConformalLinearMap.evalLambda_apply, bracketRightVarPoly_apply] at h
    have h' := congrArg (fun x : R ↦ ((m.factorial : K) * (n.factorial : K)) • x) h
    have hm_ne : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hn_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp only [smul_add, Finset.smul_sum, map_smul, LinearMap.smul_apply, smul_smul] at h'
    convert h' using 2
    · field_simp [hm_ne, hn_ne]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      congr 1
      calc
        β * (m.choose k : K) = β * (((m.factorial : K) * (n.factorial : K)) *
            ((k.factorial : K)⁻¹ * (n.factorial : K)⁻¹ * ((m - k).factorial : K)⁻¹)) := by
          rw [hfac m n k hk_le]
        _ = (m.factorial : K) * (n.factorial : K) *
            (β * ((k.factorial : K)⁻¹ * (n.factorial : K)⁻¹ * ((m - k).factorial : K)⁻¹)) := by
          ring
    · congr 1
      field_simp [hm_ne, hn_ne]
  · ext ⟨m, n⟩
    have h := congrArg
      (fun x : R ↦ ((m.factorial : K)⁻¹ * (n.factorial : K)⁻¹) • x) (hd m n b ha)
    have hm_ne : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hn_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simp only [Finsupp.coe_smul, Pi.smul_apply, ConformalLinearMap.evalOnConfPolyRight_apply,
      lambdaBracket_apply, Finsupp.coe_add, Pi.add_apply, bracketRightPoly_apply,
      ConformalLinearMap.evalLambda_apply, bracketRightVarPoly_apply, smul_add,
      Finset.smul_sum, map_smul, LinearMap.smul_apply, smul_smul] at h ⊢
    convert h using 2
    · field_simp [hm_ne, hn_ne]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      congr 1
      have hinv := congrArg (fun x : K ↦ ((m.factorial : K)⁻¹ * (n.factorial : K)⁻¹) * x)
        (hfac m n k hk_le)
      have h1 : ((m.factorial : K)⁻¹ * (n.factorial : K)⁻¹) *
          ((m.factorial : K) * (n.factorial : K)) = 1 := by field_simp [hm_ne, hn_ne]
      calc
        β * ((k.factorial : K)⁻¹ * (n.factorial : K)⁻¹ * ((m - k).factorial : K)⁻¹)
          = (1 * ((k.factorial : K)⁻¹ * (n.factorial : K)⁻¹ * ((m - k).factorial : K)⁻¹)) * β := by
            ring
        _ = (((m.factorial : K)⁻¹ * (n.factorial : K)⁻¹) * ((m.factorial : K) * (n.factorial : K)) *
              ((k.factorial : K)⁻¹ * (n.factorial : K)⁻¹ * ((m - k).factorial : K)⁻¹)) * β := by
            rw [h1]
        _ = ((m.factorial : K)⁻¹ * (n.factorial : K)⁻¹ * (m.choose k : K)) * β := by
            rw [mul_assoc ((m.factorial : K)⁻¹ * _), hinv]
        _ = (m.factorial : K)⁻¹ * (n.factorial : K)⁻¹ * (β * (m.choose k : K)) := by ring
    · congr 1
      field_simp [hm_ne, hn_ne]

omit [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ] in
private theorem nMap_X_smul (d : ConformalLinearMap K ℛ ℛ) (m : ℕ) (z : R) :
    d.nMap m ((Polynomial.X : K[X]) • z) =
      (Polynomial.X : K[X]) • d.nMap m z + (m : K) • d.nMap (m - 1) z := by
  have h := d.partial_comm m z
  cases m with
  | zero =>
    simp only [↓reduceIte, CharP.cast_eq_zero, zero_smul, add_zero] at h ⊢
    exact (sub_eq_zero.mp h).symm
  | succ m' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at h ⊢
    have hneg : d.nMap (m' + 1) ((Polynomial.X : K[X]) • z) -
        (Polynomial.X : K[X]) • d.nMap (m' + 1) z =
        ((m' + 1 : ℕ) : K) • d.nMap m' z := by
      calc _ = -((Polynomial.X : K[X]) • d.nMap (m' + 1) z -
              d.nMap (m' + 1) ((Polynomial.X : K[X]) • z)) := by abel
        _ = ((m' + 1 : ℕ) : K) • d.nMap m' z := by rw [h, neg_neg]
    exact (eq_add_of_sub_eq hneg).trans (add_comm _ _)

omit [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ] in
private theorem nMap_X_pow_smul (d : ConformalLinearMap K ℛ ℛ) (s m : ℕ) (z : R) :
    d.nMap m ((Polynomial.X ^ s : K[X]) • z) =
      ∑ t ∈ Finset.range (s + 1),
        if t ≤ m then
          ((s.choose t : K) * (m.descFactorial t : K)) •
            ((Polynomial.X ^ (s - t) : K[X]) • d.nMap (m - t) z)
        else 0 := by
  induction s generalizing m with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', mul_smul, nMap_X_smul, ih m, ih (m - 1)]
    simp only [Finset.smul_sum, smul_ite, smul_zero]
    have h1 :
        ∑ t ∈ Finset.range (s + 1),
          (if t ≤ m then
            (Polynomial.X : K[X]) •
              (((s.choose t : K) * (m.descFactorial t : K)) •
                ((Polynomial.X ^ (s - t) : K[X]) • d.nMap (m - t) z))
          else 0) =
        ∑ t ∈ Finset.range (s + 2),
          (if t ≤ m then
            ((s.choose t : K) * (m.descFactorial t : K)) •
              ((Polynomial.X ^ (s + 1 - t) : K[X]) • d.nMap (m - t) z)
          else 0) := by
      have hlast : s.choose (s + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self s)
      rw [Finset.sum_range_succ _ (s + 1), hlast, Nat.cast_zero, zero_mul,
        zero_smul, ite_self, add_zero]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hts : t ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      split_ifs with htm
      · have hsub : s + 1 - t = (s - t) + 1 := by omega
        rw [hsub, smul_comm (Polynomial.X : K[X]), pow_succ', mul_smul (Polynomial.X : K[X])]
      · rfl
    have h2 :
        ∑ t ∈ Finset.range (s + 1),
          (if t ≤ m - 1 then
            (m : K) •
              (((s.choose t : K) * ((m - 1).descFactorial t : K)) •
                ((Polynomial.X ^ (s - t) : K[X]) • d.nMap (m - 1 - t) z))
          else 0) =
        ∑ t ∈ Finset.range (s + 2),
          if t = 0 then 0 else
          if t ≤ m then
            ((s.choose (t - 1) : K) * (m.descFactorial t : K)) •
              ((Polynomial.X ^ (s + 1 - t) : K[X]) • d.nMap (m - t) z)
          else 0 := by
      rw [Finset.sum_range_succ' _ (s + 1)]
      simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
        add_zero]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hts : t ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      cases m with
      | zero => simp
      | succ m' =>
        simp only [Nat.add_sub_cancel, Nat.add_le_add_iff_right]
        split_ifs with htm
        · have hs1 : s + 1 - (t + 1) = s - t := by omega
          have hm1 : m' + 1 - (t + 1) = m' - t := by omega
          rw [hs1, hm1, smul_smul, Nat.succ_descFactorial_succ, Nat.cast_mul]
          congr 1; ring
        · rfl
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    cases t with
    | zero => simp
    | succ t' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      split_ifs with htm
      · rw [← add_smul, ← add_mul]
        congr 2
        rw [add_comm (s.choose (t' + 1) : K)]
        exact_mod_cast Nat.choose_succ_succ s t'
      · simp

private theorem nProd_skew_of_ge_zero {n N : ℕ} {i j : ZMod 2} {a b : R}
    (ha : a ∈ ℛ i) (hb : b ∈ ℛ j)
    (hzero : ∀ k : ℕ, N ≤ k → nProd ℛ (n + k) b a = 0) :
    nProd ℛ n a b =
      -(Superalgebra.koszulSign i j •
        ∑ k ∈ Finset.range N,
          ((-1 : K) ^ (k + n) * (k.factorial : K)⁻¹) •
            ((Polynomial.X ^ k : K[X]) • nProd ℛ (n + k) b a)) := by
  obtain ⟨M, hM_zero, hM_eq⟩ := nProd_skew (K := K) (ℛ := ℛ) n ha hb
  rw [hM_eq]
  congr 2
  let L := max M N
  have h1 : ∀ {B : ℕ}, (∀ k : ℕ, B ≤ k → nProd ℛ (n + k) b a = 0) → B ≤ L →
      (∑ k ∈ Finset.range B, ((-1 : K) ^ (k + n) * (k.factorial : K)⁻¹) •
        ((Polynomial.X ^ k : K[X]) • nProd ℛ (n + k) b a)) =
      ∑ k ∈ Finset.range L, ((-1 : K) ^ (k + n) * (k.factorial : K)⁻¹) •
        ((Polynomial.X ^ k : K[X]) • nProd ℛ (n + k) b a) := by
    intro B hB hBL
    refine Finset.sum_subset (Finset.range_mono hBL) fun k _ hk ↦ ?_
    simp only [Finset.mem_range, not_lt] at hk
    rw [hB k hk, smul_zero, smul_zero]
  rw [h1 hM_zero (le_max_left M N), h1 hzero (le_max_right M N)]

private theorem sum_triangular_pad {M : Type*} [AddCommMonoid M]
    (m N : ℕ) (f : ℕ → ℕ → ℕ → M) (hf : ∀ t ≤ m, ∀ u : ℕ, N ≤ u → f t u (t + u) = 0) :
    (∑ s ∈ Finset.range (N + m), ∑ t ∈ Finset.range (s + 1),
      if t ≤ m then f t (s - t) s else 0) =
      ∑ t ∈ Finset.range (m + 1), ∑ u ∈ Finset.range N, f t u (t + u) := by
  have h1 : ∀ s ∈ Finset.range (N + m),
      (∑ t ∈ Finset.range (s + 1), if t ≤ m then f t (s - t) s else 0) =
        ∑ t ∈ Finset.range (N + m),
          if t ≤ s then (if t ≤ m then f t (s - t) (t + (s - t)) else 0) else 0 := by
    intro s hs
    have hs_lt : s < N + m := Finset.mem_range.mp hs
    rw [← Finset.sum_subset (Finset.range_mono (by omega : s + 1 ≤ N + m))]
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hts : t ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      simp [hts, Nat.add_sub_of_le hts]
    · intro t _ ht
      have hts : ¬ t ≤ s := fun h ↦ ht (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      simp [hts]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · suffices h0 : ∀ t s : ℕ,
        (if t ≤ s then if t ≤ m then f t (s - t) (t + (s - t)) else 0 else 0) = 0 by
      simp [h0]
    intro t s
    split_ifs with _ htm
    · exact hf t htm (s - t) (Nat.zero_le _)
    · rfl
    · rfl
  rw [← Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ N + m))]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun s ↦ if t ≤ s then (if t ≤ m then f t (s - t) (t + (s - t)) else 0) else 0)
      (by omega : t ≤ N + m)
    have hzero : ∑ s ∈ Finset.range t,
        (if t ≤ s then (if t ≤ m then f t (s - t) (t + (s - t)) else 0) else 0) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by simp [not_le.mpr (Finset.mem_range.mp hs)]
    rw [← hsplit, hzero, zero_add, Finset.sum_Ico_eq_sum_range]
    have hinner :
        (∑ u ∈ Finset.range (N + m - t),
          if t ≤ t + u then (if t ≤ m then f t (t + u - t) (t + (t + u - t)) else 0) else 0) =
        ∑ u ∈ Finset.range (N + m - t), f t u (t + u) :=
      Finset.sum_congr rfl fun u _ ↦ by simp [htm]
    rw [hinner, ← Finset.sum_subset (Finset.range_mono (by omega : N ≤ N + m - t))]
    · intro u _ hu
      exact hf t htm u (not_lt.mp (Finset.mem_range.not.mp hu))
  · intro t _ ht
    have htm : ¬ t ≤ m := fun h ↦ ht (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    exact Finset.sum_eq_zero fun s _ ↦ by simp [htm]

private theorem sum_square_by_diag {M : Type*} [AddCommMonoid M]
    (N : ℕ) (g : ℕ → ℕ → M) :
    (∑ u ∈ Finset.range N, ∑ v ∈ Finset.range N, g u v) =
      ∑ w ∈ Finset.range (2 * N), ∑ u ∈ Finset.range (w + 1),
        if u < N ∧ w - u < N then g u (w - u) else 0 := by
  have h1 : ∀ w ∈ Finset.range (2 * N),
      (∑ u ∈ Finset.range (w + 1), if u < N ∧ w - u < N then g u (w - u) else 0) =
        ∑ u ∈ Finset.range N, if u ≤ w ∧ w - u < N then g u (w - u) else 0 := by
    intro w _
    let L := max (w + 1) N
    have hL1 :
        (∑ u ∈ Finset.range (w + 1), if u < N ∧ w - u < N then g u (w - u) else 0) =
          ∑ u ∈ Finset.range L, if u ≤ w ∧ u < N ∧ w - u < N then g u (w - u) else 0 := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_left _ _))]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        have huw : u ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        by_cases hc : u < N ∧ w - u < N <;> simp [huw, hc]
      · intro u _ hu
        have huw : ¬ u ≤ w := fun h ↦ hu (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
        simp [huw]
    have hL2 :
        (∑ u ∈ Finset.range N, if u ≤ w ∧ w - u < N then g u (w - u) else 0) =
          ∑ u ∈ Finset.range L, if u ≤ w ∧ u < N ∧ w - u < N then g u (w - u) else 0 := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_right _ _))]
      · exact Finset.sum_congr rfl fun u hu ↦ by simp [Finset.mem_range.mp hu]
      · intro u _ hu
        simp [Finset.mem_range.not.mp hu]
    rw [hL1, hL2]
  rw [Finset.sum_congr rfl h1]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have huN : u < N := Finset.mem_range.mp hu
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun w ↦ if u ≤ w ∧ w - u < N then g u (w - u) else 0) (by omega : u ≤ 2 * N)
  have hzero1 : ∑ w ∈ Finset.range u,
      (if u ≤ w ∧ w - u < N then g u (w - u) else 0) = 0 :=
    Finset.sum_eq_zero fun w hw ↦ by simp [not_le.mpr (Finset.mem_range.mp hw)]
  rw [← hsplit, hzero1, zero_add, Finset.sum_Ico_eq_sum_range]
  have hsplit2 := Finset.sum_range_add_sum_Ico
    (fun v ↦ if u ≤ u + v ∧ u + v - u < N then g u (u + v - u) else 0) (by omega : N ≤ 2 * N - u)
  have hzero2 : ∑ v ∈ Finset.Ico N (2 * N - u),
      (if u ≤ u + v ∧ u + v - u < N then g u (u + v - u) else 0) = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      simp [Nat.not_lt_of_ge (Finset.mem_Ico.mp hv).1]
  rw [← hsplit2, hzero2, add_zero]
  exact Finset.sum_congr rfl fun v hv ↦ by simp [Finset.mem_range.mp hv]

private theorem sum_triangle_by_diag {M : Type*} [AddCommMonoid M]
    (m : ℕ) (g : ℕ → ℕ → M) :
    (∑ t ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m - t + 1), g t k) =
      ∑ r ∈ Finset.range (m + 1), ∑ t ∈ Finset.range (r + 1), g t (r - t) := by
  have h1 : ∀ t ∈ Finset.range (m + 1),
      (∑ k ∈ Finset.range (m - t + 1), g t k) =
        ∑ r ∈ Finset.range (m + 1), if t ≤ r then g t (r - t) else 0 := by
    intro t ht
    have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hico : ∑ k ∈ Finset.range (m - t + 1), g t k =
        ∑ r ∈ Finset.Ico t (m + 1), g t (r - t) := by
      rw [Finset.sum_Ico_eq_sum_range, show m + 1 - t = m - t + 1 by omega]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_sub_cancel_left]
    rw [hico, ← Finset.sum_range_add_sum_Ico (fun r ↦ if t ≤ r then g t (r - t) else 0)
      (Nat.le_succ_of_le htm)]
    have hzero : ∑ r ∈ Finset.range t, (if t ≤ r then g t (r - t) else 0) = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by simp [not_le.mpr (Finset.mem_range.mp hr)]
    rw [hzero, zero_add]
    exact Finset.sum_congr rfl fun r hr ↦ by simp [(Finset.mem_Ico.mp hr).1]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [← Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ m + 1))]
  · exact Finset.sum_congr rfl fun t ht ↦ by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)]
  · intro t _ ht
    have htr : ¬ t ≤ r := fun h ↦ ht (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simp [htr]

omit [CharZero K] in
private theorem alternating_choose_sum (r : ℕ) :
    ∑ t ∈ Finset.range (r + 1), (-1 : K) ^ t * (r.choose t : K) =
      if r = 0 then 1 else 0 := by
  have h := add_pow (-1 : K) (1 : K) r
  simp only [neg_add_cancel, one_pow, mul_one] at h
  rw [zero_pow_eq] at h
  exact h.symm

private theorem choose_add_inv_factorial (t u : ℕ) :
    (((t + u).factorial : K)⁻¹ * ((t + u).choose t : K)) =
      (t.factorial : K)⁻¹ * (u.factorial : K)⁻¹ := by
  have hcast : ((t + u).factorial : K) =
      (t.factorial : K) * (u.factorial : K) * ((t + u).choose t : K) := by
    exact_mod_cast (by
      have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right t u)
      rw [Nat.add_sub_cancel_left] at h1
      linarith : t.factorial * u.factorial * (t + u).choose t = (t + u).factorial).symm
  have hne1 : (t.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  have hne2 : (u.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
  have hne3 : ((t + u).choose t : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right t u)).ne'
  rw [hcast]
  field_simp [hne1, hne2, hne3]

private theorem inv_fac_mul_descFactorial (t m : ℕ) :
    (t.factorial : K)⁻¹ * (m.descFactorial t : K) = (m.choose t : K) := by
  have hcast : (m.descFactorial t : K) = (t.factorial : K) * (m.choose t : K) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m t
  have hne : (t.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  rw [hcast]
  field_simp [hne]

private theorem choose_mul_choose_split {t k m : ℕ} :
    (m.choose t : K) * ((m - t).choose k : K) =
      (m.choose (t + k) : K) * ((t + k).choose t : K) := by
  have hnat : m.choose (t + k) * (t + k).choose t = m.choose t * (m - t).choose k := by
    simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (n := m) (k := t + k) (s := t)
      (Nat.le_add_right t k)
  exact_mod_cast hnat.symm

private theorem koszulSign_skew_gamma (i j θ : ZMod 2) :
    -(Superalgebra.koszulSign i j * Superalgebra.koszulSign θ j) =
      -Superalgebra.koszulSign (i + θ) j := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;>
    rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one θ with rfl | rfl <;> decide

private theorem koszulSign_skew_beta (i j θ : ZMod 2) :
    -(Superalgebra.koszulSign i j * -Superalgebra.koszulSign (j + θ) i) =
      Superalgebra.koszulSign θ i := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;>
    rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one θ with rfl | rfl <;> decide

omit [CharZero K] in
private theorem neg_one_pow_skew_collapse (t u n k v : ℕ) :
    (-1 : K) ^ (t + u + n) * (-1 : K) ^ (v + (k + (n + (t + u)))) =
      (-1 : K) ^ u * (-1 : K) ^ (u + v) * (-1 : K) ^ k := by
  have hev : ∀ s : ℕ, (-1 : K) ^ (2 * s) = 1 := fun s ↦ by rw [pow_mul]; norm_num
  have h1 : (-1 : K) ^ (t + u + n) * (-1 : K) ^ (v + (k + (n + (t + u)))) =
      (-1 : K) ^ (2 * (t + u + n) + (v + k)) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (-1 : K) ^ u * (-1 : K) ^ (u + v) * (-1 : K) ^ k =
      (-1 : K) ^ (2 * u + (v + k)) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [h1, h2, pow_add (-1 : K) (2 * (t + u + n)), pow_add (-1 : K) (2 * u), hev, hev]

omit [CharZero K] in
private theorem neg_one_pow_sub_split {t r : ℕ} (htr : t ≤ r) :
    (-1 : K) ^ (r - t) = (-1 : K) ^ t * (-1 : K) ^ r := by
  have h1 : (-1 : K) ^ (r - t) * ((-1 : K) ^ t * (-1 : K) ^ t) =
      (-1 : K) ^ (r - t + t) * (-1 : K) ^ t := by rw [← pow_add]; ring
  have hinv : (-1 : K) ^ t * (-1 : K) ^ t = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [hinv, mul_one, Nat.sub_add_cancel htr] at h1
  rw [h1, mul_comm]

private theorem alphaBetaGamma_swap_of_mem {α β γ : K} {θ : ZMod 2}
    {d : ConformalLinearMap K ℛ ℛ}
    (hd : d ∈ cderAlphaBetaGammaAtSubmodule ℛ α β γ θ) :
    d ∈ cderAlphaBetaGammaAtSubmodule ℛ α γ β θ := by
  rw [cderAlphaBetaGammaAt_mem_iff_nProd] at hd ⊢
  obtain ⟨hd0, hd_eq⟩ := hd
  refine ⟨hd0, fun m n i a b ha ↦ ?_⟩
  have hb_decomp : proj ℛ 0 b + proj ℛ 1 b = b := proj_zero_add_proj_one ℛ b
  suffices hhom : ∀ ⦃j : ZMod 2⦄ ⦃b' : R⦄, b' ∈ ℛ j →
      α • d.nMap m (nProd ℛ n a b') =
        (∑ k ∈ Finset.range (m + 1),
          (γ * (m.choose k : K)) • nProd ℛ (k + n) (d.nMap (m - k) a) b') +
          (β * (Superalgebra.koszulSign θ i : K)) • nProd ℛ n a (d.nMap m b') by
    have hadd := congrArg₂ (· + ·) (hhom (proj_mem ℛ 0 b)) (hhom (proj_mem ℛ 1 b))
    simp only [← smul_add, ← map_add, hb_decomp] at hadd
    rw [hadd, add_add_add_comm, ← Finset.sum_add_distrib, ← smul_add, ← map_add, ← map_add,
      hb_decomp]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_add, ← map_add, hb_decomp]
  intro j b' hb'
  obtain ⟨N₀, hN₀⟩ := nProd_eventually_zero (K := K) (ℛ := ℛ) b' a
  let f₁ : ℕ → ℕ := fun r ↦
    Classical.choose (nProd_eventually_zero (K := K) (ℛ := ℛ) b' (d.nMap r a))
  let f₂ : ℕ → ℕ := fun r ↦
    Classical.choose (nProd_eventually_zero (K := K) (ℛ := ℛ) a (d.nMap r b'))
  let N₁ := Finset.sup (Finset.range (m + 1)) f₁
  let N₂ := Finset.sup (Finset.range (m + 1)) f₂
  let M₀ := max N₀ (max N₁ N₂)
  let N := M₀ + n + m + 1
  have hM₀_le : M₀ ≤ N := Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _) |>.trans
    (Nat.le_add_right _ _)
  have hzero_ba : ∀ s : ℕ, N ≤ s → nProd ℛ (n + s) b' a = 0 := fun s hs ↦
    hN₀ (n + s) (le_trans (le_max_left N₀ _) (le_trans hM₀_le (le_trans hs (Nat.le_add_left s n))))
  have hzero_bda : ∀ r ≤ m, ∀ u : ℕ, N ≤ u → nProd ℛ (m - r + n + u) b' (d.nMap r a) = 0 := by
    intro r hr u hu
    have h1 : f₁ r ≤ M₀ := le_trans (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
      (le_trans (le_max_left _ _) (le_max_right _ _))
    exact Classical.choose_spec (nProd_eventually_zero (K := K) (ℛ := ℛ) b' (d.nMap r a))
      (m - r + n + u) (le_trans h1 (le_trans hM₀_le (le_trans hu (Nat.le_add_left u _))))
  have hzero_adb : ∀ r ≤ m, ∀ k : ℕ, N ≤ k → nProd ℛ (n + r + k) a (d.nMap (m - r) b') = 0 := by
    intro r hr k hk
    have h1 : f₂ (m - r) ≤ M₀ :=
      le_trans (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le m r))))
        (le_trans (le_max_right _ _) (le_max_right _ _))
    exact Classical.choose_spec (nProd_eventually_zero (K := K) (ℛ := ℛ) a (d.nMap (m - r) b'))
      (n + r + k) (le_trans h1 (le_trans hM₀_le (le_trans hk (Nat.le_add_left k _))))
  have hzero_adb_all : ∀ r ≤ m, ∀ q : ℕ, N ≤ q → nProd ℛ q a (d.nMap r b') = 0 := by
    intro r hr q hq
    have h1 : f₂ r ≤ M₀ :=
      le_trans (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
        (le_trans (le_max_right _ _) (le_max_right _ _))
    exact Classical.choose_spec (nProd_eventually_zero (K := K) (ℛ := ℛ) a (d.nMap r b'))
      q (le_trans h1 (le_trans hM₀_le hq))
  have hzero_bdk : ∀ r ≤ m, ∀ k ≤ m - r, ∀ s : ℕ, N ≤ s →
      nProd ℛ (k + (n + s)) (d.nMap (m - r - k) b') a = 0 := by
    intro r hr k hk s hs
    have hdb_mem : d.nMap (m - r - k) b' ∈ ℛ (j + θ) :=
      (ConformalLinearMap.mem_chomGrading_iff ℛ ℛ).mp hd0 (m - r - k) hb'
    have hvan : ∀ v : ℕ, nProd ℛ (k + (n + s) + v) a (d.nMap (m - r - k) b') = 0 := fun v ↦
      hzero_adb_all (m - r - k) (by omega) (k + (n + s) + v) (by omega)
    rw [nProd_skew_of_ge_zero ℛ (N := N) hdb_mem ha (fun v _ ↦ hvan v)]
    simp [hvan]
  rw [nProd_skew_of_ge_zero ℛ (N := N + m) ha hb' (fun s hs ↦ hzero_ba s (by omega)),
    Units.smul_def, ← Int.cast_smul_eq_zsmul K, map_neg, map_smul, smul_neg, smul_comm α,
    map_sum, Finset.smul_sum]
  have hterm_eq :
      (∑ s ∈ Finset.range (N + m),
        α • d.nMap m (((-1 : K) ^ (s + n) * (s.factorial : K)⁻¹) •
          ((Polynomial.X ^ s : K[X]) • nProd ℛ (n + s) b' a))) =
      (∑ s ∈ Finset.range (N + m), ∑ t ∈ Finset.range (s + 1),
        if t ≤ m then
          (((-1 : K) ^ (s + n) * (s.factorial : K)⁻¹ *
            ((s.choose t : K) * (m.descFactorial t : K))) •
            ((Polynomial.X ^ (s - t) : K[X]) •
              (∑ k ∈ Finset.range (m - t + 1),
                (β * ((m - t).choose k : K)) •
                  nProd ℛ (k + (n + s)) (d.nMap (m - t - k) b') a)))
        else 0) +
      (∑ s ∈ Finset.range (N + m), ∑ t ∈ Finset.range (s + 1),
        if t ≤ m then
          (((-1 : K) ^ (s + n) * (s.factorial : K)⁻¹ *
            ((s.choose t : K) * (m.descFactorial t : K))) •
            ((Polynomial.X ^ (s - t) : K[X]) •
              ((γ * (Superalgebra.koszulSign θ j : K)) •
                nProd ℛ (n + s) b' (d.nMap (m - t) a))))
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, smul_comm α, nMap_X_pow_smul, Finset.smul_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with htm
    · rw [smul_comm α ((s.choose t : K) * (m.descFactorial t : K)),
        smul_comm α (Polynomial.X ^ (s - t) : K[X]), hd_eq (m - t) (n + s) a hb',
        smul_add, smul_add, smul_add, smul_smul, smul_smul]
    · simp
  rw [hterm_eq, smul_add, neg_add, add_comm]
  congr 1
  · -- First part: `γ` terms assemble to `∑ t ≤ m, (γ * m.choose t) • nProd (t+n) (d_{(m-t)} a) b'`
    have hgamma_tri := sum_triangular_pad m N
      (fun t u s ↦
        (((-1 : K) ^ (s + n) * (s.factorial : K)⁻¹ *
          ((s.choose t : K) * (m.descFactorial t : K))) •
          ((Polynomial.X ^ u : K[X]) •
            ((γ * (Superalgebra.koszulSign θ j : K)) •
              nProd ℛ (n + s) b' (d.nMap (m - t) a)))))
      (fun t htm u hu ↦ by
        rw [show n + (t + u) = m - (m - t) + n + u by omega,
          hzero_bda (m - t) (Nat.sub_le m t) u hu, smul_zero, smul_zero, smul_zero])
    rw [hgamma_tri, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hda_mem : d.nMap (m - t) a ∈ ℛ (i + θ) :=
      (ConformalLinearMap.mem_chomGrading_iff ℛ ℛ).mp hd0 (m - t) ha
    rw [nProd_skew_of_ge_zero ℛ hda_mem hb' (fun u hu ↦ by
      rw [show t + n + u = m - (m - t) + n + u by omega]
      exact hzero_bda (m - t) (Nat.sub_le m t) u hu),
      Units.smul_def, ← Int.cast_smul_eq_zsmul K, smul_neg,
      Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show n + (t + u) = t + n + u by omega, show t + u + n = u + (t + n) by omega,
      smul_comm (Polynomial.X ^ u : K[X]) (γ * (Superalgebra.koszulSign θ j : K))]
    simp only [smul_smul]
    congr 1
    have hks : (Superalgebra.koszulSign i j * Superalgebra.koszulSign θ j : K) =
        (Superalgebra.koszulSign (i + θ) j : K) := by
      have h : -(Superalgebra.koszulSign i j * Superalgebra.koszulSign θ j : K) =
          -(Superalgebra.koszulSign (i + θ) j : K) := by
        exact_mod_cast koszulSign_skew_gamma i j θ
      exact neg_inj.mp h
    calc
      ((Superalgebra.koszulSign i j : ℤ) : K) *
          (((-1 : K) ^ (u + (t + n)) * ((t + u).factorial : K)⁻¹ *
            (((t + u).choose t : K) * (m.descFactorial t : K))) *
            (γ * ((Superalgebra.koszulSign θ j : ℤ) : K)))
        = (Superalgebra.koszulSign i j * Superalgebra.koszulSign θ j : K) *
            ((-1 : K) ^ (u + (t + n)) *
              (((t + u).factorial : K)⁻¹ * ((t + u).choose t : K)) *
              (m.descFactorial t : K) * γ) := by ring
      _ = (Superalgebra.koszulSign (i + θ) j : K) *
            ((-1 : K) ^ (u + (t + n)) * (u.factorial : K)⁻¹ *
              ((t.factorial : K)⁻¹ * (m.descFactorial t : K)) * γ) := by
          rw [hks, choose_add_inv_factorial]; ring
      _ = (γ * (m.choose t : K)) *
            (((Superalgebra.koszulSign (i + θ) j : ℤ) : K) *
              ((-1 : K) ^ (u + (t + n)) * (u.factorial : K)⁻¹)) := by
          rw [inv_fac_mul_descFactorial t m]; ring
  · -- Second part: `β` terms collapse to `(β * koszulSign θ i) • nProd n a (d_{(m)} b')`
    have hbeta_tri := sum_triangular_pad m N
      (fun t u s ↦
        (((-1 : K) ^ (s + n) * (s.factorial : K)⁻¹ *
          ((s.choose t : K) * (m.descFactorial t : K))) •
          ((Polynomial.X ^ u : K[X]) •
            (∑ k ∈ Finset.range (m - t + 1),
              (β * ((m - t).choose k : K)) •
                nProd ℛ (k + (n + s)) (d.nMap (m - t - k) b') a))))
      (fun t htm u hu ↦ by
        have hsum0 : (∑ k ∈ Finset.range (m - t + 1), (β * ((m - t).choose k : K)) •
            nProd ℛ (k + (n + (t + u))) (d.nMap (m - t - k) b') a) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            rw [hzero_bdk t htm k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) (t + u)
              (le_trans hu (Nat.le_add_left u t)), smul_zero]
        rw [hsum0, smul_zero, smul_zero])
    rw [hbeta_tri]
    have hskew_inner : ∀ t ∈ Finset.range (m + 1), ∀ u ∈ Finset.range N,
        (((-1 : K) ^ (t + u + n) * ((t + u).factorial : K)⁻¹ *
          (((t + u).choose t : K) * (m.descFactorial t : K))) •
          ((Polynomial.X ^ u : K[X]) •
            (∑ k ∈ Finset.range (m - t + 1),
              (β * ((m - t).choose k : K)) •
                nProd ℛ (k + (n + (t + u))) (d.nMap (m - t - k) b') a))) =
        ∑ k ∈ Finset.range (m - t + 1), ∑ v ∈ Finset.range N,
          (((-1 : K) ^ (t + u + n) * ((t + u).factorial : K)⁻¹ *
            (((t + u).choose t : K) * (m.descFactorial t : K)) *
            (β * ((m - t).choose k : K)) *
            (-Superalgebra.koszulSign (j + θ) i) *
            ((-1 : K) ^ (v + (k + (n + (t + u)))) * (v.factorial : K)⁻¹)) •
            ((Polynomial.X ^ (u + v) : K[X]) •
              nProd ℛ (n + (t + k) + (u + v)) a (d.nMap (m - (t + k)) b'))) := by
      intro t ht u _
      have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hrk : t + k ≤ m :=
        Nat.add_comm k t ▸ Nat.add_le_of_le_sub htm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      have hdb_mem : d.nMap (m - t - k) b' ∈ ℛ (j + θ) :=
        (ConformalLinearMap.mem_chomGrading_iff ℛ ℛ).mp hd0 (m - t - k) hb'
      rw [nProd_skew_of_ge_zero ℛ (N := N) hdb_mem ha (fun v hv ↦ by
        rw [show k + (n + (t + u)) + v = n + (t + k) + (u + v) by omega,
          show m - t - k = m - (t + k) by omega]
        exact hzero_adb (t + k) hrk (u + v) (le_trans hv (Nat.le_add_left v u))),
        Units.smul_def, ← Int.cast_smul_eq_zsmul K, smul_neg, smul_neg, smul_neg,
        smul_smul, smul_comm (Polynomial.X ^ u : K[X]), smul_smul, ← neg_smul,
        Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [show k + (n + (t + u)) + v = n + (t + k) + (u + v) by omega,
        show m - t - k = m - (t + k) by omega, smul_comm (Polynomial.X ^ u : K[X]),
        smul_smul, smul_smul, ← pow_add]
      congr 1; ring
    simp_rw [Finset.sum_congr rfl fun t ht ↦ Finset.sum_congr rfl (hskew_inner t ht)]
    have huv_collapse : ∀ t ∈ Finset.range (m + 1), ∀ k ∈ Finset.range (m - t + 1),
        (∑ u ∈ Finset.range N, ∑ v ∈ Finset.range N,
          (((-1 : K) ^ (t + u + n) * ((t + u).factorial : K)⁻¹ *
            (((t + u).choose t : K) * (m.descFactorial t : K)) *
            (β * ((m - t).choose k : K)) *
            (-Superalgebra.koszulSign (j + θ) i) *
            ((-1 : K) ^ (v + (k + (n + (t + u)))) * (v.factorial : K)⁻¹)) •
            ((Polynomial.X ^ (u + v) : K[X]) •
              nProd ℛ (n + (t + k) + (u + v)) a (d.nMap (m - (t + k)) b')))) =
        (((t.factorial : K)⁻¹ * (m.descFactorial t : K)) *
          (β * ((m - t).choose k : K)) *
          (-Superalgebra.koszulSign (j + θ) i) * (-1 : K) ^ k) •
          nProd ℛ (n + (t + k)) a (d.nMap (m - (t + k)) b') := by
      intro t ht k hk
      have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hrk : t + k ≤ m :=
        Nat.add_comm k t ▸ Nat.add_le_of_le_sub htm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      rw [sum_square_by_diag N, Finset.sum_eq_single 0]
      · have hNpos : 0 < N := by omega
        simp only [Finset.range_one, Finset.sum_singleton, add_zero, tsub_zero,
          hNpos, and_self, ↓reduceIte, Nat.choose_self, Nat.cast_one, mul_one,
          Nat.factorial_zero, inv_one, zero_add, pow_zero, one_smul]
        congr 1
        have hpow_even : (-1 : K) ^ (t + n) * (-1 : K) ^ (k + (n + t)) = (-1 : K) ^ k := by
          rw [← pow_add, show t + n + (k + (n + t)) = 2 * (t + n) + k by omega, pow_add, pow_mul]
          norm_num
        calc
          (-1 : K) ^ (t + n) * (t.factorial : K)⁻¹ * (1 * (m.descFactorial t : K)) *
              (β * ((m - t).choose k : K)) * (-Superalgebra.koszulSign (j + θ) i) *
              (-1 : K) ^ (k + (n + t))
            = ((-1 : K) ^ (t + n) * (-1 : K) ^ (k + (n + t))) *
                ((t.factorial : K)⁻¹ * (m.descFactorial t : K) *
                  (β * ((m - t).choose k : K)) * (-Superalgebra.koszulSign (j + θ) i)) := by ring
          _ = _ := by rw [hpow_even]; ring
      · intro w _ hw0
        by_cases hwN : N ≤ w
        · refine Finset.sum_eq_zero fun u hu ↦ ?_
          have huw : u ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
          split_ifs
          · rw [Nat.add_sub_of_le huw, hzero_adb (t + k) hrk w hwN, smul_zero, smul_zero]
          · rfl
        · push Not at hwN
          have hinner_w :
              (∑ u ∈ Finset.range (w + 1),
                if u < N ∧ w - u < N then
                  (((-1 : K) ^ (t + u + n) * ((t + u).factorial : K)⁻¹ *
                    (((t + u).choose t : K) * (m.descFactorial t : K)) *
                    (β * ((m - t).choose k : K)) *
                    (-Superalgebra.koszulSign (j + θ) i) *
                    ((-1 : K) ^ (w - u + (k + (n + (t + u)))) * ((w - u).factorial : K)⁻¹)) •
                    ((Polynomial.X ^ (u + (w - u)) : K[X]) •
                      nProd ℛ (n + (t + k) + (u + (w - u))) a (d.nMap (m - (t + k)) b')))
                else 0) =
              ((∑ u ∈ Finset.range (w + 1), (-1 : K) ^ u * (w.choose u : K)) *
                ((w.factorial : K)⁻¹ * (-1 : K) ^ w *
                  ((t.factorial : K)⁻¹ * (m.descFactorial t : K)) *
                  (β * ((m - t).choose k : K)) *
                  (-Superalgebra.koszulSign (j + θ) i) * (-1 : K) ^ k)) •
                ((Polynomial.X ^ w : K[X]) •
                  nProd ℛ (n + (t + k) + w) a (d.nMap (m - (t + k)) b')) := by
            rw [Finset.sum_mul, Finset.sum_smul]
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            have huw : u ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
            have hcnd : u < N ∧ w - u < N := ⟨by omega, by omega⟩
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcnd h), Nat.add_sub_of_le huw]
            congr 1
            have hsign := neg_one_pow_skew_collapse (K := K) t u n k (w - u)
            rw [Nat.add_sub_of_le huw] at hsign
            have hfac_w : (u.factorial : K)⁻¹ * ((w - u).factorial : K)⁻¹ =
                (w.factorial : K)⁻¹ * (w.choose u : K) := by
              have h := choose_add_inv_factorial (K := K) u (w - u)
              rw [Nat.add_sub_of_le huw] at h
              exact h.symm
            calc
              (-1 : K) ^ (t + u + n) * ((t + u).factorial : K)⁻¹ *
                (((t + u).choose t : K) * (m.descFactorial t : K)) *
                (β * ((m - t).choose k : K)) *
                (-Superalgebra.koszulSign (j + θ) i) *
                ((-1 : K) ^ (w - u + (k + (n + (t + u)))) * ((w - u).factorial : K)⁻¹)
                = ((-1 : K) ^ (t + u + n) * (-1 : K) ^ (w - u + (k + (n + (t + u))))) *
                    (((t + u).factorial : K)⁻¹ * ((t + u).choose t : K)) *
                    (m.descFactorial t : K) * (β * ((m - t).choose k : K)) *
                    (-Superalgebra.koszulSign (j + θ) i) * ((w - u).factorial : K)⁻¹ := by ring
              _ = ((-1 : K) ^ u * (-1 : K) ^ w * (-1 : K) ^ k) *
                    ((t.factorial : K)⁻¹ * (u.factorial : K)⁻¹) *
                    (m.descFactorial t : K) * (β * ((m - t).choose k : K)) *
                    (-Superalgebra.koszulSign (j + θ) i) * ((w - u).factorial : K)⁻¹ := by
                  rw [hsign, choose_add_inv_factorial]
              _ = ((-1 : K) ^ u * ((u.factorial : K)⁻¹ * ((w - u).factorial : K)⁻¹)) *
                    ((-1 : K) ^ w * ((t.factorial : K)⁻¹ * (m.descFactorial t : K)) *
                      (β * ((m - t).choose k : K)) *
                      (-Superalgebra.koszulSign (j + θ) i) * (-1 : K) ^ k) := by ring
              _ = _ := by rw [hfac_w]; ring
          rw [hinner_w, alternating_choose_sum, ite_eq_right_iff.mpr (fun h ↦ absurd h hw0),
            zero_mul, zero_smul]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (by omega))
    rw [Finset.sum_congr rfl fun t ht ↦
      Finset.sum_comm.trans (Finset.sum_congr rfl fun k hk ↦ huv_collapse t ht k hk)]
    rw [sum_triangle_by_diag m, Finset.smul_sum, ← Finset.sum_neg_distrib, Finset.sum_eq_single 0]
    · simp only [zero_add, Finset.range_one, Finset.sum_singleton, tsub_zero,
        Nat.choose_zero_right, Nat.descFactorial_zero, Nat.factorial_zero, Nat.cast_one,
        inv_one, mul_one, one_mul, pow_zero, add_zero, smul_smul, ← neg_smul]
      congr 1
      have hsign_beta :
          -((Superalgebra.koszulSign i j : K) * -(Superalgebra.koszulSign (j + θ) i : K)) =
            (Superalgebra.koszulSign θ i : K) := by
        exact_mod_cast koszulSign_skew_beta i j θ
      rw [← hsign_beta]
      ring
    · intro r hr hr0
      have hinner_r :
          -((Superalgebra.koszulSign i j : K) •
            ∑ t ∈ Finset.range (r + 1),
              (((t.factorial : K)⁻¹ * (m.descFactorial t : K)) *
                (β * ((m - t).choose (r - t) : K)) *
                (-Superalgebra.koszulSign (j + θ) i) * (-1 : K) ^ (r - t)) •
                nProd ℛ (n + (t + (r - t))) a (d.nMap (m - (t + (r - t))) b')) =
          ((∑ t ∈ Finset.range (r + 1), (-1 : K) ^ t * (r.choose t : K)) *
            (-(Superalgebra.koszulSign i j *
              ((m.choose r : K) * β * (-Superalgebra.koszulSign (j + θ) i) * (-1 : K) ^ r)))) •
            nProd ℛ (n + r) a (d.nMap (m - r) b') := by
        rw [Finset.smul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_smul]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htr : t ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        rw [Nat.add_sub_of_le htr, smul_smul, ← neg_smul]
        congr 1
        have hsplit := choose_mul_choose_split (K := K) (t := t) (k := r - t) (m := m)
        rw [Nat.add_sub_of_le htr] at hsplit
        rw [inv_fac_mul_descFactorial t m]
        calc
          -((Superalgebra.koszulSign i j : K) *
              ((m.choose t : K) * (β * ((m - t).choose (r - t) : K)) *
                (-Superalgebra.koszulSign (j + θ) i) * (-1 : K) ^ (r - t)))
            = -((Superalgebra.koszulSign i j : K) *
                (((m.choose t : K) * ((m - t).choose (r - t) : K)) *
                  β * (-Superalgebra.koszulSign (j + θ) i) * (-1 : K) ^ (r - t))) := by ring
          _ = -((Superalgebra.koszulSign i j : K) *
                (((m.choose r : K) * (r.choose t : K)) *
                  β * (-Superalgebra.koszulSign (j + θ) i) * ((-1 : K) ^ t * (-1 : K) ^ r))) := by
              rw [hsplit, neg_one_pow_sub_split htr]
          _ = _ := by ring
      rw [hinner_r, alternating_choose_sum, ite_eq_right_iff.mpr (fun h ↦ absurd h hr0),
        zero_mul, zero_smul]
    · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.zero_lt_succ m))

private theorem nProd_center_right {z : R} (hz : z ∈ center ℛ) (n : ℕ) (a : R) :
    nProd ℛ n a z = 0 := by
  have ha_decomp : proj ℛ 0 a + proj ℛ 1 a = a := proj_zero_add_proj_one ℛ a
  have hz_decomp : proj ℛ 0 z + proj ℛ 1 z = z := proj_zero_add_proj_one ℛ z
  suffices hhom : ∀ ⦃i j : ZMod 2⦄ ⦃a' z' : R⦄, a' ∈ ℛ i → z' ∈ ℛ j →
      (∀ (m : ℕ) (b : R), nProd ℛ m z' b = 0) → nProd ℛ n a' z' = 0 by
    have hz_proj : ∀ j : ZMod 2, ∀ (m : ℕ) (b : R), nProd ℛ m (proj ℛ j z) b = 0 := by
      intro j m b
      have hb_decomp : proj ℛ 0 b + proj ℛ 1 b = b := proj_zero_add_proj_one ℛ b
      suffices hhom_b : ∀ ⦃p : ZMod 2⦄ ⦃b' : R⦄, b' ∈ ℛ p → nProd ℛ m (proj ℛ j z) b' = 0 by
        rw [← hb_decomp, map_add, hhom_b (proj_mem ℛ 0 b), hhom_b (proj_mem ℛ 1 b), add_zero]
      intro p b' hb'
      have hall : nProd ℛ m (proj ℛ 0 z) b' + nProd ℛ m (proj ℛ 1 z) b' = 0 := by
        rw [← LinearMap.add_apply, ← map_add, hz_decomp]
        exact (mem_center_iff (K := K) (ℛ := ℛ)).mp hz m b'
      have hm0 : nProd ℛ m (proj ℛ 0 z) b' ∈ ℛ (0 + p) :=
        nProd_mem_grading (K := K) (ℛ := ℛ) m (proj_mem ℛ 0 z) hb'
      have hm1 : nProd ℛ m (proj ℛ 1 z) b' ∈ ℛ (1 + p) :=
        nProd_mem_grading (K := K) (ℛ := ℛ) m (proj_mem ℛ 1 z) hb'
      rw [show (1 : ZMod 2) + p = (0 + p) + 1 by ring] at hm1
      have hm1' : nProd ℛ m (proj ℛ 0 z) b' ∈ ℛ ((0 + p) + 1) := by
        rw [eq_neg_of_add_eq_zero_left hall]; exact (ℛ _).neg_mem hm1
      have hzero0 : nProd ℛ m (proj ℛ 0 z) b' = 0 :=
        (proj_of_mem_same ℛ hm0).symm.trans
          (proj_of_mem_ne ℛ hm1' (by rcases eq_zero_or_eq_one p with rfl | rfl <;> decide))
      rcases eq_zero_or_eq_one j with rfl | rfl
      · exact hzero0
      · rwa [hzero0, zero_add] at hall
    rw [← ha_decomp, ← hz_decomp]
    simp only [map_add, LinearMap.add_apply,
      hhom (proj_mem ℛ 0 a) (proj_mem ℛ 0 z) (hz_proj 0),
      hhom (proj_mem ℛ 1 a) (proj_mem ℛ 0 z) (hz_proj 0),
      hhom (proj_mem ℛ 0 a) (proj_mem ℛ 1 z) (hz_proj 1),
      hhom (proj_mem ℛ 1 a) (proj_mem ℛ 1 z) (hz_proj 1), add_zero]
  intro i j a' z' ha' hz' hz'0
  obtain ⟨N, _, hskew⟩ := nProd_skew (K := K) (ℛ := ℛ) n ha' hz'
  rw [hskew, Finset.sum_eq_zero (fun k _ ↦ by rw [hz'0 (n + k) a', smul_zero, smul_zero]),
    smul_zero, neg_zero]

private theorem nProd_eq_smul_of_sub_mem_center {σ : ConformalAut K ℛ} {α : K}
    (hσ : ∀ a : R, σ a - α • a ∈ center ℛ) (n : ℕ) (a b : R) :
    nProd ℛ n a (σ b) = α • nProd ℛ n a b := by
  have h0 : nProd ℛ n a (σ b - α • b) = 0 := nProd_center_right ℛ (hσ b) n a
  rwa [map_sub, map_smul, sub_eq_zero] at h0

omit [CharZero K] in
private theorem koszulSign_cast_smul {M : Type*} [AddCommGroup M] [Module K M]
    (θ i : ZMod 2) (x : M) :
    ((Superalgebra.koszulSign θ i : K)) • x = Superalgebra.koszulSign θ i • x := by
  rw [Units.smul_def, Int.cast_smul_eq_zsmul]

private theorem cderAlphaBetaGammaSubmodule_eq_sup (α β γ : K) :
    cderAlphaBetaGammaSubmodule ℛ α β γ =
      cderAlphaBetaGammaAtSubmodule ℛ α β γ 0 ⊔ cderAlphaBetaGammaAtSubmodule ℛ α β γ 1 := rfl

private theorem cderSigmaTauSubmodule_eq_sup (σ τ : ConformalAut K ℛ) :
    cderSigmaTauSubmodule ℛ σ τ =
      cderSigmaTauAtSubmodule ℛ σ τ 0 ⊔ cderSigmaTauAtSubmodule ℛ σ τ 1 := rfl

private theorem cderSigmaSubmodule_eq_sigmaTau (σ : ConformalAut K ℛ) :
    cderSigmaSubmodule ℛ σ = cderSigmaTauSubmodule ℛ σ 1 := rfl

private theorem cderSubmodule_eq_sup :
    cderSubmodule ℛ =
      isConformalDerivationAtSubmodule ℛ 0 ⊔ isConformalDerivationAtSubmodule ℛ 1 := rfl

private theorem mem_isConformalDerivationAtSubmodule_iff (θ : ZMod 2)
    (d : ConformalLinearMap K ℛ ℛ) :
    d ∈ isConformalDerivationAtSubmodule ℛ θ ↔ IsConformalDerivationAt ℛ θ d := Iff.rfl

private theorem isConformalAlphaBetaGammaDerivationAt_iff (α β γ : K) (θ : ZMod 2)
    (d : ConformalLinearMap K ℛ ℛ) :
    IsConformalAlphaBetaGammaDerivationAt ℛ α β γ θ d ↔
      d ∈ ConformalLinearMap.chomGrading ℛ ℛ θ ∧
        ∀ ⦃i : ZMod 2⦄ ⦃a : R⦄ (b : R), a ∈ ℛ i →
          α • d.evalOnConfPolyRight ℛ (lambdaBracket ℛ a b) =
            β • bracketRightPoly ℛ (d.evalLambda a) b +
              (γ * (Superalgebra.koszulSign θ i : K)) •
                bracketRightVarPoly ℛ a (d.evalLambda b) := Iff.rfl

private theorem isConformalSigmaTauDerivationAt_iff (σ τ : ConformalAut K ℛ) (θ : ZMod 2)
    (d : ConformalLinearMap K ℛ ℛ) :
    IsConformalSigmaTauDerivationAt ℛ σ τ θ d ↔
      d ∈ ConformalLinearMap.chomGrading ℛ ℛ θ ∧
        ∀ ⦃i : ZMod 2⦄ ⦃a : R⦄ (b : R), a ∈ ℛ i →
          d.evalOnConfPolyRight ℛ (lambdaBracket ℛ a b) =
            bracketRightPoly ℛ (d.evalLambda a) (σ b) +
              Superalgebra.koszulSign θ i • bracketRightVarPoly ℛ (τ a) (d.evalLambda b) := Iff.rfl

private theorem isConformalDerivationAt_iff (θ : ZMod 2) (d : ConformalLinearMap K ℛ ℛ) :
    IsConformalDerivationAt ℛ θ d ↔
      d ∈ ConformalLinearMap.chomGrading ℛ ℛ θ ∧
        ∀ ⦃i : ZMod 2⦄ ⦃a : R⦄ (b : R), a ∈ ℛ i →
          d.evalOnConfPolyRight ℛ (lambdaBracket ℛ a b) =
            bracketRightPoly ℛ (d.evalLambda a) b +
              Superalgebra.koszulSign θ i • bracketRightVarPoly ℛ a (d.evalLambda b) := Iff.rfl

private theorem mem_quasicentroidAt_iff (θ : ZMod 2) (d : ConformalLinearMap K ℛ ℛ) :
    d ∈ quasicentroidAt ℛ θ ↔
      d ∈ ConformalLinearMap.chomGrading ℛ ℛ θ ∧
        ∀ ⦃i : ZMod 2⦄ ⦃a : R⦄ (b : R), a ∈ ℛ i →
          bracketRightPoly ℛ (d.evalLambda a) b =
            Superalgebra.koszulSign θ i • bracketRightVarPoly ℛ a (d.evalLambda b) := Iff.rfl

private theorem mem_zderAt_iff (θ : ZMod 2) (d : ConformalLinearMap K ℛ ℛ) :
    d ∈ zderAt ℛ θ ↔
      d ∈ ConformalLinearMap.chomGrading ℛ ℛ θ ∧
        ∀ (a b : R),
          bracketRightPoly ℛ (d.evalLambda a) b = 0 ∧
            d.evalOnConfPolyRight ℛ (lambdaBracket ℛ a b) = 0 := Iff.rfl

private theorem mem_quasicentroidSet_iff (f : ConformalLinearMap K ℛ ℛ) :
    f ∈ quasicentroidSet ℛ ↔
      ∃ f0 ∈ quasicentroidAt ℛ 0, ∃ f1 ∈ quasicentroidAt ℛ 1, f = f0 + f1 := Iff.rfl

private theorem mem_zderSet_iff (f : ConformalLinearMap K ℛ ℛ) :
    f ∈ zderSet ℛ ↔
      ∃ f0 ∈ zderAt ℛ 0, ∃ f1 ∈ zderAt ℛ 1, f = f0 + f1 := Iff.rfl

private theorem chomComponent_nMap (θ : ZMod 2) (f : ConformalLinearMap K ℛ ℛ)
    (n : ℕ) (x : R) :
    (f.chomComponent θ).nMap n x =
      proj ℛ 0 (f.nMap n (proj ℛ (0 - θ) x)) + proj ℛ 1 (f.nMap n (proj ℛ (1 - θ) x)) := rfl

private theorem prop_4_6_one_one_one_at (θ : ZMod 2) :
    cderAlphaBetaGammaAtSubmodule ℛ 1 1 1 θ = isConformalDerivationAtSubmodule ℛ θ := by
  ext d
  simp only [mem_cderAlphaBetaGammaAtSubmodule, isConformalAlphaBetaGammaDerivationAt_iff,
    mem_isConformalDerivationAtSubmodule_iff, isConformalDerivationAt_iff, one_smul, one_mul,
    koszulSign_cast_smul]

private theorem prop_4_6_zero_one_neg_one_at (θ : ZMod 2) :
    (cderAlphaBetaGammaAtSubmodule ℛ 0 1 (-1) θ : Set (ConformalLinearMap K ℛ ℛ)) =
      quasicentroidAt ℛ θ := by
  ext d
  simp only [SetLike.mem_coe, mem_cderAlphaBetaGammaAtSubmodule,
    isConformalAlphaBetaGammaDerivationAt_iff, zero_smul, one_smul, neg_one_mul, neg_smul,
    koszulSign_cast_smul, mem_quasicentroidAt_iff]
  refine and_congr_right fun _ ↦ forall₄_congr fun i a b ha ↦ ?_
  rw [eq_comm, add_neg_eq_zero]

private theorem prop_4_6_zder_at (θ : ZMod 2) :
    ((cderAlphaBetaGammaAtSubmodule ℛ 1 0 0 θ ⊓
      cderAlphaBetaGammaAtSubmodule ℛ 0 1 0 θ : Submodule K[X] _) :
      Set (ConformalLinearMap K ℛ ℛ)) = zderAt ℛ θ := by
  ext d
  simp only [SetLike.mem_coe, Submodule.mem_inf, mem_cderAlphaBetaGammaAtSubmodule,
    isConformalAlphaBetaGammaDerivationAt_iff, one_smul, zero_smul, zero_mul, add_zero,
    mem_zderAt_iff]
  constructor
  · rintro ⟨⟨hd0, h1⟩, ⟨_, h2⟩⟩
    refine ⟨hd0, fun a b ↦ ?_⟩
    have ha_decomp : proj ℛ 0 a + proj ℛ 1 a = a := proj_zero_add_proj_one ℛ a
    have hbr0 := h2 b (proj_mem ℛ 0 a)
    have hbr1 := h2 b (proj_mem ℛ 1 a)
    have hev0 := h1 b (proj_mem ℛ 0 a)
    have hev1 := h1 b (proj_mem ℛ 1 a)
    constructor
    · ext ⟨m, n⟩
      have c0 := DFunLike.congr_fun hbr0 (m, n)
      have c1 := DFunLike.congr_fun hbr1 (m, n)
      simp only [Finsupp.coe_zero, Pi.zero_apply] at c0 c1
      have hbr_add : bracketRightPoly ℛ (d.evalLambda (proj ℛ 0 a + proj ℛ 1 a)) b =
          bracketRightPoly ℛ (d.evalLambda (proj ℛ 0 a)) b +
            bracketRightPoly ℛ (d.evalLambda (proj ℛ 1 a)) b := by
        ext ⟨p, q⟩
        simp only [bracketRightPoly_apply, ConformalLinearMap.evalLambda_apply,
          Finsupp.coe_add, Pi.add_apply, map_add, LinearMap.add_apply, smul_add,
          Finset.sum_add_distrib]
      have hbr_mn := DFunLike.congr_fun hbr_add (m, n)
      simp only [Finsupp.coe_add, Pi.add_apply] at hbr_mn
      change (bracketRightPoly ℛ (d.evalLambda a) b) (m, n) = 0
      rw [← ha_decomp, hbr_mn, ← c0, ← c1, add_zero]
    · ext ⟨m, n⟩
      have c0 := DFunLike.congr_fun hev0 (m, n)
      have c1 := DFunLike.congr_fun hev1 (m, n)
      simp only [Finsupp.coe_zero, Pi.zero_apply] at c0 c1
      have hev_add : d.evalOnConfPolyRight ℛ (lambdaBracket ℛ (proj ℛ 0 a + proj ℛ 1 a) b) =
          d.evalOnConfPolyRight ℛ (lambdaBracket ℛ (proj ℛ 0 a) b) +
            d.evalOnConfPolyRight ℛ (lambdaBracket ℛ (proj ℛ 1 a) b) := by
        ext ⟨p, q⟩
        simp only [ConformalLinearMap.evalOnConfPolyRight_apply, lambdaBracket_apply,
          Finsupp.coe_add, Pi.add_apply, map_add, LinearMap.add_apply, smul_add]
      have hev_mn := DFunLike.congr_fun hev_add (m, n)
      simp only [Finsupp.coe_add, Pi.add_apply] at hev_mn
      change (d.evalOnConfPolyRight ℛ (lambdaBracket ℛ a b)) (m, n) = 0
      rw [← ha_decomp, hev_mn, c0, c1, add_zero]
  · rintro ⟨hd0, hall⟩
    exact ⟨⟨hd0, fun _ a b _ ↦ (hall a b).2⟩, ⟨hd0, fun _ a b _ ↦ (hall a b).1.symm⟩⟩

private theorem prop_4_6_scale_at (α β γ c : K) (hc : c ≠ 0) (θ : ZMod 2) :
    cderAlphaBetaGammaAtSubmodule ℛ (c * α) (c * β) (c * γ) θ =
      cderAlphaBetaGammaAtSubmodule ℛ α β γ θ := by
  ext d
  simp only [mem_cderAlphaBetaGammaAtSubmodule, isConformalAlphaBetaGammaDerivationAt_iff]
  refine and_congr_right fun _ ↦ forall₄_congr fun i a b ha ↦ ?_
  have hrw :
      (c * β) • bracketRightPoly ℛ (d.evalLambda a) b +
        ((c * γ) * (Superalgebra.koszulSign θ i : K)) • bracketRightVarPoly ℛ a (d.evalLambda b) =
      c • (β • bracketRightPoly ℛ (d.evalLambda a) b +
        (γ * (Superalgebra.koszulSign θ i : K)) • bracketRightVarPoly ℛ a (d.evalLambda b)) := by
    rw [smul_add, mul_smul, mul_assoc, mul_smul]
  rw [mul_smul, hrw, smul_right_inj hc]

private theorem prop_4_7_decomp_at (α β γ : K) (θ : ZMod 2) :
    cderAlphaBetaGammaAtSubmodule ℛ α β γ θ =
      cderAlphaBetaGammaAtSubmodule ℛ 0 (β - γ) (γ - β) θ ⊓
        cderAlphaBetaGammaAtSubmodule ℛ (2 * α) (β + γ) (β + γ) θ := by
  apply le_antisymm
  · intro d hd
    have hd_swap := alphaBetaGamma_swap_of_mem ℛ hd
    refine ⟨⟨hd.1, fun i a b ha ↦ ?_⟩, ⟨hd.1, fun i a b ha ↦ ?_⟩⟩
    · have hsub := congrArg₂ (· - ·) (hd.2 b ha) (hd_swap.2 b ha)
      simp only [sub_self] at hsub
      rw [zero_smul, hsub, add_sub_add_comm, ← sub_smul, ← sub_smul, ← sub_mul]
    · have hadd := congrArg₂ (· + ·) (hd.2 b ha) (hd_swap.2 b ha)
      rw [← add_smul, ← two_mul] at hadd
      rw [hadd, add_add_add_comm, ← add_smul, ← add_smul, ← add_mul, add_comm γ β]
  · intro d ⟨hd_sub, hd_add⟩
    refine ⟨hd_sub.1, fun i a b ha ↦ ?_⟩
    have hsum := congrArg₂ (· + ·) (hd_sub.2 b ha) (hd_add.2 b ha)
    simp only [zero_smul, zero_add] at hsum
    have h2ne : (2 : K) ≠ 0 := two_ne_zero
    rw [← smul_right_inj h2ne]
    calc
      (2 : K) • (α • d.evalOnConfPolyRight ℛ (lambdaBracket ℛ a b))
        = (2 * α) • d.evalOnConfPolyRight ℛ (lambdaBracket ℛ a b) := by rw [mul_smul]
      _ = ((β - γ) • bracketRightPoly ℛ (d.evalLambda a) b +
            ((γ - β) * (Superalgebra.koszulSign θ i : K)) •
              bracketRightVarPoly ℛ a (d.evalLambda b)) +
          ((β + γ) • bracketRightPoly ℛ (d.evalLambda a) b +
            ((β + γ) * (Superalgebra.koszulSign θ i : K)) •
              bracketRightVarPoly ℛ a (d.evalLambda b)) := hsum
      _ = (2 : K) • (β • bracketRightPoly ℛ (d.evalLambda a) b +
            (γ * (Superalgebra.koszulSign θ i : K)) •
              bracketRightVarPoly ℛ a (d.evalLambda b)) := by
          rw [add_add_add_comm, ← add_smul, ← add_smul, ← add_mul, smul_add,
            ← mul_smul, ← mul_smul]
          congr 1
          · congr 1; ring
          · congr 1; ring

end Helpers

/-! ### Proposition 4.6 -/

section Prop46

variable {K R : Type*} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
  [Module K[X] R] [IsScalarTower K K[X] R]
  (ℛ : ZMod 2 → Submodule K R) [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ]

/-- Conformal `(1,1,1)`-derivations coincide with conformal derivations `CDer(R)`. -/
theorem prop_4_6_one_one_one :
    cderAlphaBetaGammaSubmodule ℛ 1 1 1 = cderSubmodule ℛ := by
  rw [cderAlphaBetaGammaSubmodule_eq_sup, cderSubmodule_eq_sup,
    prop_4_6_one_one_one_at ℛ 0, prop_4_6_one_one_one_at ℛ 1]

/-- Conformal `(0,1,-1)`-derivations coincide with conformal quasicentroids `QC(R)`. -/
theorem prop_4_6_zero_one_neg_one :
    (cderAlphaBetaGammaSubmodule ℛ 0 1 (-1) : Set (ConformalLinearMap K ℛ ℛ)) =
      quasicentroidSet ℛ := by
  ext d
  simp only [SetLike.mem_coe, cderAlphaBetaGammaSubmodule_eq_sup, Submodule.mem_sup,
    mem_quasicentroidSet_iff, ← prop_4_6_zero_one_neg_one_at ℛ 0,
    ← prop_4_6_zero_one_neg_one_at ℛ 1]
  simp_rw [eq_comm (a := d)]

/-- The intersection `CDer_{(1,0,0)}(R) ∩ CDer_{(0,1,0)}(R)` coincides with central conformal
derivations `ZDer(R)`. -/
theorem prop_4_6_zder :
    ((cderAlphaBetaGammaSubmodule ℛ 1 0 0 ⊓
      cderAlphaBetaGammaSubmodule ℛ 0 1 0 : Submodule K[X] _) :
      Set (ConformalLinearMap K ℛ ℛ)) = zderSet ℛ := by
  have hinf : cderAlphaBetaGammaSubmodule ℛ 1 0 0 ⊓ cderAlphaBetaGammaSubmodule ℛ 0 1 0 =
      (cderAlphaBetaGammaAtSubmodule ℛ 1 0 0 0 ⊓ cderAlphaBetaGammaAtSubmodule ℛ 0 1 0 0) ⊔
        (cderAlphaBetaGammaAtSubmodule ℛ 1 0 0 1 ⊓ cderAlphaBetaGammaAtSubmodule ℛ 0 1 0 1) :=
    sup_inf_sup_of_le_chomGrading ℛ
      (cderAlphaBetaGammaAt_le_chomGrading ℛ 1 0 0 0)
      (cderAlphaBetaGammaAt_le_chomGrading ℛ 1 0 0 1)
      (cderAlphaBetaGammaAt_le_chomGrading ℛ 0 1 0 0)
      (cderAlphaBetaGammaAt_le_chomGrading ℛ 0 1 0 1)
  rw [hinf]
  ext d
  simp only [SetLike.mem_coe, Submodule.mem_sup, mem_zderSet_iff,
    ← prop_4_6_zder_at ℛ 0, ← prop_4_6_zder_at ℛ 1]
  simp_rw [eq_comm (a := d)]

/-- Scaling the parameters `(α, β, γ)` by a nonzero scalar `c : K` preserves
`CDer_{(α,β,γ)}(R)`. -/
theorem prop_4_6_scale (α β γ c : K) (hc : c ≠ 0) :
    cderAlphaBetaGammaSubmodule ℛ (c * α) (c * β) (c * γ) =
      cderAlphaBetaGammaSubmodule ℛ α β γ := by
  rw [cderAlphaBetaGammaSubmodule_eq_sup, cderAlphaBetaGammaSubmodule_eq_sup,
    prop_4_6_scale_at ℛ α β γ c hc 0, prop_4_6_scale_at ℛ α β γ c hc 1]

end Prop46

/-! ### Proposition 4.7 -/

section Prop47

variable {K R : Type*} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
  [Module K[X] R] [IsScalarTower K K[X] R]
  (ℛ : ZMod 2 → Submodule K R) [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ]

/-- Skew-supersymmetry decomposition
`CDer_{(α,β,γ)}(R) = CDer_{(0,β-γ,γ-β)}(R) ∩ CDer_{(2α,β+γ,β+γ)}(R)`. -/
theorem prop_4_7_decomp (α β γ : K) :
    cderAlphaBetaGammaSubmodule ℛ α β γ =
      cderAlphaBetaGammaSubmodule ℛ 0 (β - γ) (γ - β) ⊓
        cderAlphaBetaGammaSubmodule ℛ (2 * α) (β + γ) (β + γ) := by
  have hinf := sup_inf_sup_of_le_chomGrading ℛ
    (cderAlphaBetaGammaAt_le_chomGrading ℛ 0 (β - γ) (γ - β) 0)
    (cderAlphaBetaGammaAt_le_chomGrading ℛ 0 (β - γ) (γ - β) 1)
    (cderAlphaBetaGammaAt_le_chomGrading ℛ (2 * α) (β + γ) (β + γ) 0)
    (cderAlphaBetaGammaAt_le_chomGrading ℛ (2 * α) (β + γ) (β + γ) 1)
  rw [cderAlphaBetaGammaSubmodule_eq_sup, cderAlphaBetaGammaSubmodule_eq_sup,
    cderAlphaBetaGammaSubmodule_eq_sup, hinf,
    prop_4_7_decomp_at ℛ α β γ 0, prop_4_7_decomp_at ℛ α β γ 1]

end Prop47

/-! ### Theorem 4.8, Theorem 4.9, and Lemma 4.10 -/

section Classification

variable {K R : Type*} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
  [Module K[X] R] [IsScalarTower K K[X] R]
  (ℛ : ZMod 2 → Submodule K R) [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ]

/-- Conformal `(0,0,0)`-derivations fill the entire conformal endomorphism algebra `Cend(R)`. -/
theorem prop_4_9_zero_zero_zero :
    cderAlphaBetaGammaSubmodule ℛ 0 0 0 = ⊤ := by
  rw [eq_top_iff]
  intro d _
  rw [← d.chomComponent_zero_add_one]
  refine Submodule.add_mem_sup ?_ ?_
  · exact ⟨d.chomComponent_mem 0, fun _ _ _ _ ↦ by simp⟩
  · exact ⟨d.chomComponent_mem 1, fun _ _ _ _ ↦ by simp⟩

/-- Conformal `(1,0,0)`-derivations are precisely the conformal linear maps annihilating all
`n`-products `a_{(n)} b`. -/
theorem prop_4_9_one_zero_zero (d : ConformalLinearMap K ℛ ℛ) :
    d ∈ cderAlphaBetaGammaSubmodule ℛ 1 0 0 ↔
      ∀ (n m : ℕ) (a b : R), d.nMap m (nProd ℛ n a b) = 0 := by
  constructor
  · intro hd n m a b
    rw [cderAlphaBetaGammaSubmodule_eq_sup, Submodule.mem_sup] at hd
    obtain ⟨d0, hd0, d1, hd1, rfl⟩ := hd
    have hcomp : ∀ {θ : ZMod 2} {f : ConformalLinearMap K ℛ ℛ},
        f ∈ cderAlphaBetaGammaAtSubmodule ℛ 1 0 0 θ → f.nMap m (nProd ℛ n a b) = 0 := by
      intro θ f hf
      rw [cderAlphaBetaGammaAt_mem_iff_nProd] at hf
      have ha_decomp : proj ℛ 0 a + proj ℛ 1 a = a := proj_zero_add_proj_one ℛ a
      have h0 := hf.2 m n b (proj_mem ℛ 0 a)
      have h1 := hf.2 m n b (proj_mem ℛ 1 a)
      simp only [one_smul, zero_mul, zero_smul, Finset.sum_const_zero, add_zero] at h0 h1
      rw [← ha_decomp, map_add, LinearMap.add_apply, map_add, h0, h1, add_zero]
    rw [ConformalLinearMap.add_nMap, hcomp hd0, hcomp hd1, add_zero]
  · intro hall
    rw [← d.chomComponent_zero_add_one]
    have hcomp : ∀ θ : ZMod 2,
        d.chomComponent θ ∈ cderAlphaBetaGammaAtSubmodule ℛ 1 0 0 θ := by
      intro θ
      rw [cderAlphaBetaGammaAt_mem_iff_nProd]
      refine ⟨d.chomComponent_mem θ, fun m n i a b _ ↦ ?_⟩
      simp only [one_smul, zero_mul, zero_smul, Finset.sum_const_zero, add_zero]
      have hproj_zero : ∀ (r : ZMod 2) (x y : R), d.nMap m (proj ℛ r (nProd ℛ n x y)) = 0 := by
        intro r x y
        have hx_decomp : proj ℛ 0 x + proj ℛ 1 x = x := proj_zero_add_proj_one ℛ x
        have hy_decomp : proj ℛ 0 y + proj ℛ 1 y = y := proj_zero_add_proj_one ℛ y
        have hhom : ∀ ⦃p q : ZMod 2⦄ ⦃x' y' : R⦄, x' ∈ ℛ p → y' ∈ ℛ q →
            d.nMap m (proj ℛ r (nProd ℛ n x' y')) = 0 := by
          intro p q x' y' hx' hy'
          have hm := nProd_mem_grading (K := K) (ℛ := ℛ) n hx' hy'
          by_cases hpqr : p + q = r
          · rw [hpqr] at hm
            rw [proj_of_mem_same ℛ hm]
            exact hall n m x' y'
          · rw [proj_of_mem_ne ℛ hm hpqr, map_zero]
        rw [← hx_decomp, ← hy_decomp]
        simp only [map_add, LinearMap.add_apply,
          hhom (proj_mem ℛ 0 x) (proj_mem ℛ 0 y),
          hhom (proj_mem ℛ 1 x) (proj_mem ℛ 0 y),
          hhom (proj_mem ℛ 0 x) (proj_mem ℛ 1 y),
          hhom (proj_mem ℛ 1 x) (proj_mem ℛ 1 y), add_zero]
      rw [chomComponent_nMap, hproj_zero, hproj_zero, map_zero, map_zero, add_zero]
    exact Submodule.add_mem_sup (hcomp 0) (hcomp 1)

/-- For `δ ≠ 0`, `CDer_{(δ,1,-1)}(R) = CDer_{(0,1,-1)}(R) ∩ CDer_{(1,0,0)}(R)`. -/
theorem prop_4_9_delta_one_neg_one (δ : K) (hδ : δ ≠ 0) :
    cderAlphaBetaGammaSubmodule ℛ δ 1 (-1) =
      cderAlphaBetaGammaSubmodule ℛ 0 1 (-1) ⊓ cderAlphaBetaGammaSubmodule ℛ 1 0 0 := by
  rw [prop_4_7_decomp ℛ δ 1 (-1)]
  have h1 : cderAlphaBetaGammaSubmodule ℛ 0 (1 - (-1)) (-1 - 1) =
      cderAlphaBetaGammaSubmodule ℛ 0 1 (-1) := by
    have hs := prop_4_6_scale ℛ 0 1 (-1) 2 two_ne_zero
    convert hs using 2 <;> ring
  have h2 : cderAlphaBetaGammaSubmodule ℛ (2 * δ) (1 + (-1)) (1 + (-1)) =
      cderAlphaBetaGammaSubmodule ℛ 1 0 0 := by
    have hs := prop_4_6_scale ℛ 1 0 0 (2 * δ) (mul_ne_zero two_ne_zero hδ)
    convert hs using 2 <;> ring
  rw [h1, h2]

/-- For every `δ : K`, `CDer_{(δ,1,0)}(R) = CDer_{(0,1,-1)}(R) ∩ CDer_{(2δ,1,1)}(R)`. -/
theorem prop_4_9_delta_one_zero (δ : K) :
    cderAlphaBetaGammaSubmodule ℛ δ 1 0 =
      cderAlphaBetaGammaSubmodule ℛ 0 1 (-1) ⊓ cderAlphaBetaGammaSubmodule ℛ (2 * δ) 1 1 := by
  rw [prop_4_7_decomp ℛ δ 1 0]
  congr 1 <;> congr 1 <;> ring

/-- Sharp parameter reduction: whenever `β + γ ≠ 0` and `β ≠ γ`,
`CDer_{(α,β,γ)}(R) = CDer_{(α/(β+γ), 1, 0)}(R)`. -/
theorem lemma_4_10_reduction (α β γ : K) (hsum : β + γ ≠ 0) (hne : β ≠ γ) :
    cderAlphaBetaGammaSubmodule ℛ α β γ =
      cderAlphaBetaGammaSubmodule ℛ (α / (β + γ)) 1 0 := by
  rw [prop_4_7_decomp ℛ α β γ, prop_4_9_delta_one_zero ℛ (α / (β + γ))]
  have h1 : cderAlphaBetaGammaSubmodule ℛ 0 (β - γ) (γ - β) =
      cderAlphaBetaGammaSubmodule ℛ 0 1 (-1) := by
    have hs := prop_4_6_scale ℛ 0 1 (-1) (β - γ) (sub_ne_zero.mpr hne)
    convert hs using 2 <;> ring
  have h2 : cderAlphaBetaGammaSubmodule ℛ (2 * α) (β + γ) (β + γ) =
      cderAlphaBetaGammaSubmodule ℛ (2 * (α / (β + γ))) 1 1 := by
    have hs := prop_4_6_scale ℛ (2 * (α / (β + γ))) 1 1 (β + γ) hsum
    convert hs using 2
    · field_simp [hsum]
    · ring
    · ring
  rw [h1, h2]

/-- Four-family classification of conformal `(α,β,γ)`-derivations: for any `α, β, γ : K`,
`CDer_{(α,β,γ)}(R)` equals `CDer_{(δ,0,0)}(R)`, `CDer_{(δ,1,-1)}(R)`, `CDer_{(δ,1,0)}(R)`, or
`CDer_{(δ,1,1)}(R)` for some `δ : K`. -/
theorem theorem_4_8_four_cases (α β γ : K) :
    ∃ δ : K,
      cderAlphaBetaGammaSubmodule ℛ α β γ = cderAlphaBetaGammaSubmodule ℛ δ 0 0 ∨
      cderAlphaBetaGammaSubmodule ℛ α β γ = cderAlphaBetaGammaSubmodule ℛ δ 1 (-1) ∨
      cderAlphaBetaGammaSubmodule ℛ α β γ = cderAlphaBetaGammaSubmodule ℛ δ 1 0 ∨
      cderAlphaBetaGammaSubmodule ℛ α β γ = cderAlphaBetaGammaSubmodule ℛ δ 1 1 := by
  by_cases hsum : β + γ = 0
  · by_cases hβ : β = 0
    · refine ⟨α, Or.inl ?_⟩
      have hγ : γ = 0 := by
        rw [hβ, zero_add] at hsum
        exact hsum
      rw [hβ, hγ]
    · refine ⟨β⁻¹ * α, Or.inr (Or.inl ?_)⟩
      have hγ : γ = -β := eq_neg_of_add_eq_zero_right hsum
      have hs := prop_4_6_scale ℛ (β⁻¹ * α) 1 (-1) β hβ
      convert hs using 2
      · field_simp [hβ]
      · field_simp [hβ]
      · rw [hγ]; field_simp [hβ]
  · by_cases hdiff : β = γ
    · have hβ : β ≠ 0 := fun h0 ↦ hsum (by rw [← hdiff, h0, add_zero])
      refine ⟨β⁻¹ * α, Or.inr (Or.inr (Or.inr ?_))⟩
      have hs := prop_4_6_scale ℛ (β⁻¹ * α) 1 1 β hβ
      convert hs using 2
      · field_simp [hβ]
      · field_simp [hβ]
      · rw [hdiff]; field_simp [hβ]
    · exact ⟨α / (β + γ), Or.inr (Or.inr (Or.inl (lemma_4_10_reduction ℛ α β γ hsum hdiff)))⟩

/-- Six-subspace classification of conformal `(α,β,γ)`-derivations. -/
theorem theorem_4_9_six_cases (α β γ : K) :
    cderAlphaBetaGammaSubmodule ℛ α β γ = cderAlphaBetaGammaSubmodule ℛ 0 0 0 ∨
    cderAlphaBetaGammaSubmodule ℛ α β γ = cderAlphaBetaGammaSubmodule ℛ 1 0 0 ∨
    cderAlphaBetaGammaSubmodule ℛ α β γ = cderAlphaBetaGammaSubmodule ℛ 0 1 (-1) ∨
    cderAlphaBetaGammaSubmodule ℛ α β γ = cderAlphaBetaGammaSubmodule ℛ 1 1 (-1) ∨
    (∃ δ : K, cderAlphaBetaGammaSubmodule ℛ α β γ = cderAlphaBetaGammaSubmodule ℛ δ 1 1) ∨
    (∃ δ : K, cderAlphaBetaGammaSubmodule ℛ α β γ = cderAlphaBetaGammaSubmodule ℛ δ 1 0) := by
  obtain ⟨δ, h1 | h2 | h3 | h4⟩ := theorem_4_8_four_cases ℛ α β γ
  · by_cases hδ : δ = 0
    · left; rw [h1, hδ]
    · right; left
      have hs := prop_4_6_scale ℛ 1 0 0 δ hδ
      rw [h1, ← hs]; ring_nf
  · by_cases hδ : δ = 0
    · right; right; left; rw [h2, hδ]
    · right; right; right; left
      rw [h2, prop_4_9_delta_one_neg_one ℛ δ hδ, ← prop_4_9_delta_one_neg_one ℛ 1 one_ne_zero]
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨δ, h3⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨δ, h4⟩))))

end Classification

/-! ### Propositions 4.11 and 4.12 -/

section SigmaTauComparison

variable {K R : Type*} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
  [Module K[X] R] [IsScalarTower K K[X] R]
  (ℛ : ZMod 2 → Submodule K R) [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ]

private theorem prop_4_11_eq_alphaBetaGamma_at (σ : ConformalAut K ℛ) (α : K)
    (hσ : ∀ a : R, σ a - α • a ∈ center ℛ) (θ : ZMod 2) :
    cderSigmaTauAtSubmodule ℛ σ 1 θ = cderAlphaBetaGammaAtSubmodule ℛ 1 α 1 θ := by
  ext d
  simp only [mem_cderSigmaTauAtSubmodule, isConformalSigmaTauDerivationAt_iff,
    ConformalAut.one_apply, mem_cderAlphaBetaGammaAtSubmodule,
    isConformalAlphaBetaGammaDerivationAt_iff, one_smul, one_mul, koszulSign_cast_smul]
  refine and_congr_right fun _ ↦ forall₄_congr fun i a b ha ↦ ?_
  have hbr : bracketRightPoly ℛ (d.evalLambda a) (σ b) =
      α • bracketRightPoly ℛ (d.evalLambda a) b := by
    ext ⟨m, n⟩
    simp only [bracketRightPoly_apply, Finsupp.coe_smul, Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [nProd_eq_smul_of_sub_mem_center ℛ hσ, smul_comm]
  rw [hbr]

/-- If `(σ - α id)(R) ⊆ Z(R)`, then `CDer_σ(R) = CDer_{(1,α,1)}(R)`. -/
theorem prop_4_11_eq_alphaBetaGamma (σ : ConformalAut K ℛ) (α : K)
    (hσ : ∀ a : R, σ a - α • a ∈ center ℛ) :
    cderSigmaSubmodule ℛ σ = cderAlphaBetaGammaSubmodule ℛ 1 α 1 := by
  rw [cderSigmaSubmodule_eq_sigmaTau, cderSigmaTauSubmodule_eq_sup,
    cderAlphaBetaGammaSubmodule_eq_sup,
    prop_4_11_eq_alphaBetaGamma_at ℛ σ α hσ 0, prop_4_11_eq_alphaBetaGamma_at ℛ σ α hσ 1]

/-- Regular case of Proposition 4.11: if `(σ - α id)(R) ⊆ Z(R)` with `α ≠ 1` and `α ≠ -1`, then
`CDer_σ(R) = CDer_{(1/(α+1), 1, 0)}(R)`. -/
theorem prop_4_11_ne_one_ne_neg_one (σ : ConformalAut K ℛ) (α : K)
    (hσ : ∀ a : R, σ a - α • a ∈ center ℛ) (hα1 : α ≠ 1) (hαm1 : α ≠ -1) :
    cderSigmaSubmodule ℛ σ = cderAlphaBetaGammaSubmodule ℛ ((1 : K) / (α + 1)) 1 0 := by
  have hsum : α + 1 ≠ 0 := fun h0 ↦ hαm1 (eq_neg_of_add_eq_zero_left h0)
  rw [prop_4_11_eq_alphaBetaGamma ℛ σ α hσ, lemma_4_10_reduction ℛ 1 α 1 hsum hα1]

/-- Singular case `α = -1` of Proposition 4.11: if `(σ + id)(R) ⊆ Z(R)`, then
`CDer_σ(R) = CDer_{(0,1,-1)}(R) ∩ CDer_{(1,0,0)}(R)`. -/
theorem prop_4_11_eq_neg_one (σ : ConformalAut K ℛ) (α : K)
    (hσ : ∀ a : R, σ a - α • a ∈ center ℛ) (hα : α = -1) :
    cderSigmaSubmodule ℛ σ =
      cderAlphaBetaGammaSubmodule ℛ 0 1 (-1) ⊓ cderAlphaBetaGammaSubmodule ℛ 1 0 0 := by
  rw [prop_4_11_eq_alphaBetaGamma ℛ σ α hσ, hα, prop_4_7_decomp ℛ 1 (-1) 1]
  have h1 : cderAlphaBetaGammaSubmodule ℛ 0 ((-1 : K) - 1) (1 - (-1 : K)) =
      cderAlphaBetaGammaSubmodule ℛ 0 1 (-1) := by
    have hs := prop_4_6_scale ℛ 0 1 (-1) (-2) (neg_ne_zero.mpr two_ne_zero)
    convert hs using 2 <;> ring
  have h2 : cderAlphaBetaGammaSubmodule ℛ (2 * 1) ((-1 : K) + 1) ((-1 : K) + 1) =
      cderAlphaBetaGammaSubmodule ℛ 1 0 0 := by
    have hs := prop_4_6_scale ℛ 1 0 0 2 two_ne_zero
    convert hs using 2 <;> ring
  rw [h1, h2]

/-- Scalar case `α = 1` of Proposition 4.11: if `(σ - id)(R) ⊆ Z(R)`, then
`CDer_σ(R) = CDer(R)`. -/
theorem prop_4_11_eq_one (σ : ConformalAut K ℛ) (α : K)
    (hσ : ∀ a : R, σ a - α • a ∈ center ℛ) (hα : α = 1) :
    cderSigmaSubmodule ℛ σ = cderSubmodule ℛ := by
  rw [prop_4_11_eq_alphaBetaGamma ℛ σ α hσ, hα, prop_4_6_one_one_one ℛ]

private theorem prop_4_12_part1_sigmaTau_at (θ : ZMod 2) :
    cderAlphaBetaGammaAtSubmodule ℛ 1 1 (-1) θ =
      cderLinearSigmaTauAtSubmodule ℛ LinearMap.id (-LinearMap.id) θ := by
  ext d
  rw [mem_cderAlphaBetaGammaAtSubmodule, isConformalAlphaBetaGammaDerivationAt_iff,
    mem_cderLinearSigmaTauAtSubmodule, isConformalLinearSigmaTauDerivationAt_iff]
  simp only [one_smul, LinearMap.id_apply, LinearMap.neg_apply, neg_one_mul, neg_smul,
    koszulSign_cast_smul]
  refine and_congr_right fun _ ↦ forall₄_congr fun i a b ha ↦ ?_
  have hvar : bracketRightVarPoly ℛ (-a) (d.evalLambda b) =
      -bracketRightVarPoly ℛ a (d.evalLambda b) := by
    ext ⟨m, n⟩
    simp [bracketRightVarPoly_apply]
  rw [hvar, smul_neg]

/-- **Proposition 4.12 (first identification)**: for `δ ≠ 0`,
`CDer_{(δ,1,-1)}(R) = CDer_{(1,1,-1)}(R) = CDer_{id_R, -id_R}(R)`. -/
theorem prop_4_12_part1 (δ : K) (hδ : δ ≠ 0) :
    cderAlphaBetaGammaSubmodule ℛ δ 1 (-1) = cderAlphaBetaGammaSubmodule ℛ 1 1 (-1) ∧
      cderAlphaBetaGammaSubmodule ℛ δ 1 (-1) =
        cderLinearSigmaTauSubmodule ℛ LinearMap.id (-LinearMap.id) := by
  have heq : cderAlphaBetaGammaSubmodule ℛ δ 1 (-1) = cderAlphaBetaGammaSubmodule ℛ 1 1 (-1) := by
    rw [prop_4_9_delta_one_neg_one ℛ δ hδ, ← prop_4_9_delta_one_neg_one ℛ 1 one_ne_zero]
  refine ⟨heq, ?_⟩
  rw [heq, cderAlphaBetaGammaSubmodule_eq_sup, cderLinearSigmaTauSubmodule_def,
    prop_4_12_part1_sigmaTau_at ℛ 0, prop_4_12_part1_sigmaTau_at ℛ 1]

private theorem prop_4_12_part2_sigmaTau_at (δ : K) (θ : ZMod 2) :
    cderAlphaBetaGammaAtSubmodule ℛ 1 δ⁻¹ δ⁻¹ θ =
      cderLinearSigmaTauAtSubmodule ℛ
        ((Polynomial.C δ⁻¹ : K[X]) • LinearMap.id)
        ((Polynomial.C δ⁻¹ : K[X]) • LinearMap.id) θ := by
  ext d
  rw [mem_cderAlphaBetaGammaAtSubmodule, isConformalAlphaBetaGammaDerivationAt_iff,
    mem_cderLinearSigmaTauAtSubmodule, isConformalLinearSigmaTauDerivationAt_iff]
  simp only [one_smul, LinearMap.smul_apply, LinearMap.id_apply,
    Polynomial.C_eq_algebraMap, algebraMap_smul]
  refine and_congr_right fun _ ↦ forall₄_congr fun i a b ha ↦ ?_
  have hbr : bracketRightPoly ℛ (d.evalLambda a) (δ⁻¹ • b) =
      δ⁻¹ • bracketRightPoly ℛ (d.evalLambda a) b := by
    ext ⟨m, n⟩
    simp only [bracketRightPoly_apply, Finsupp.coe_smul, Pi.smul_apply, Finset.smul_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_comm]
  have hvar : bracketRightVarPoly ℛ (δ⁻¹ • a) (d.evalLambda b) =
      δ⁻¹ • bracketRightVarPoly ℛ a (d.evalLambda b) := by
    ext ⟨m, n⟩
    simp only [bracketRightVarPoly_apply, Finsupp.coe_smul, Pi.smul_apply, map_smul,
      LinearMap.smul_apply]
    rw [smul_comm]
  rw [hbr, hvar, mul_smul, koszulSign_cast_smul, smul_comm]

/-- **Proposition 4.12 (second identification)**: for `δ ≠ 0`,
`CDer_{(δ,1,1)}(R) = CDer_{δ⁻¹ id_R, δ⁻¹ id_R}(R)`. -/
theorem prop_4_12_part2 (δ : K) (hδ : δ ≠ 0) :
    cderAlphaBetaGammaSubmodule ℛ δ 1 1 =
      cderLinearSigmaTauSubmodule ℛ
        ((Polynomial.C δ⁻¹ : K[X]) • LinearMap.id)
        ((Polynomial.C δ⁻¹ : K[X]) • LinearMap.id) := by
  have hscale : cderAlphaBetaGammaSubmodule ℛ δ 1 1 =
      cderAlphaBetaGammaSubmodule ℛ 1 δ⁻¹ δ⁻¹ := by
    have hs := prop_4_6_scale ℛ 1 δ⁻¹ δ⁻¹ δ hδ
    convert hs using 2 <;> field_simp [hδ]
  rw [hscale, cderAlphaBetaGammaSubmodule_eq_sup, cderLinearSigmaTauSubmodule_def,
    prop_4_12_part2_sigmaTau_at ℛ δ 0, prop_4_12_part2_sigmaTau_at ℛ δ 1]

end SigmaTauComparison

end

end Papers.arxiv_2105_09292
