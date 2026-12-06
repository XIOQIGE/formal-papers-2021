module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manik Dhar, "The Kakeya Set Conjecture for
   $\mathbb{Z}/N\mathbb{Z}$ for general $N$", arXiv:2110.14889 (v3),
   https://arxiv.org/abs/2110.14889, DOI: https://doi.org/10.19086/aic.2024.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2110_14889.CRTGeometry
public import Papers.arxiv_2110_14889.CrankKronecker
public import Papers.arxiv_2110_14889.CyclotomicReduction
public import Papers.arxiv_2110_14889.Defs
public import Papers.arxiv_2110_14889.HasseDecoding

import PaperLib.NumberTheory.ArithmeticFunction.DivisorAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Papers.arxiv_2110_14889.VandermondeRank

/-!
# General-Modulus Kakeya Bounds over $\mathbb{Z}/N\mathbb{Z}$ and Resolution of Conjecture 1.4

Formalizes Section 5, Theorem 1.9, Observation 1.10,
and the unconditional resolution of Conjecture 1.4 from
Manik Dhar, *"The Kakeya Set Conjecture for $\mathbb{Z}/N\mathbb{Z}$ for general $N$"*
(`arXiv:2110.14889v3`), under standard Lean axioms:

- Kronecker family upper bound in terms of $|S|$ (`claim_general_kronecker_upper`, Claim 5.2).
- Rich-line decoding and modular reduction inequality for `crank`
  (`claim_general_decoding_le`, Claim 5.3).
- Exact $\mathbb{F}_{p_0}$-rank of stacked line point-indicator matrices
  (`claim_general_indicator_rank_eq`, Claim 5.4), Vandermonde torus projective `crank` lower bound
  for $\ell \ge 2$ (`claim_general_vandermonde_crank_ge`, Claim 5.5), sharp $\ell = 1$ bound
  (`claim_general_vandermonde_crank_ell_one_ge`), and $\ell = 1, n = 1$ counterexample
  (`claim_general_vandermonde_crank_ell_one_counterexample`).
- Inductive general-modulus lower bounds (`card_isKakeya_general_ge`,
  `card_isKakeya_general_ge_of_le_primeFactors`, `card_isKakeya_primeFactorList_ge`,
  `card_isKakeya_primeFactorList_ge_of_le`, Theorem 1.9 and Theorem 1.8 composite part).
- Prime-factor and divisor asymptotics (`card_primeFactors_isBigO`,
  `prod_factorization_le_card_divisors`, `log_card_divisors_isBigO`), explicit sub-polynomial
  lower bounds (`thm_main_expr_subpoly_ge`, `card_isKakeya_general_subpoly_ge`), the
  unconditional proof of Conjecture 1.4 (`kakeyaConjectureZMod_holds`), and a composite-modulus
  non-degenerate witness (`general_kakeya_nondegenerate_witness`).

## Main declarations

- `lineHasseTorusMat`, `linePointIndicatorMat`
- `claim_general_kronecker_upper`, `claim_general_decoding_le`,
  `claim_general_indicator_rank_eq`, `claim_general_vandermonde_crank_ge`,
  `claim_general_vandermonde_crank_ell_one_ge`,
  `claim_general_vandermonde_crank_ell_one_counterexample`
- `card_isKakeya_general_ge`, `card_isKakeya_general_ge_of_le_primeFactors`,
  `card_isKakeya_primeFactorList_ge`, `card_isKakeya_primeFactorList_ge_of_le`
- `card_primeFactors_isBigO`, `prod_factorization_le_card_divisors`,
  `log_card_divisors_isBigO`, `thm_main_expr_subpoly_ge`, `card_isKakeya_general_subpoly_ge`,
  `kakeyaConjectureZMod_holds`, `general_kakeya_nondegenerate_witness`

## Source correspondence

- Claim 5.2 (`body.tex:570-575`): `claim_general_kronecker_upper`
- Claim 5.3 (`body.tex:580-607`): `claim_general_decoding_le`
- Claim 5.4 (`body.tex:611-618`): `claim_general_indicator_rank_eq`
- Claim 5.5 (unlabelled, `body.tex:620-625`): `claim_general_vandermonde_crank_ge`,
  `claim_general_vandermonde_crank_ell_one_ge`,
  `claim_general_vandermonde_crank_ell_one_counterexample`
- Theorem 1.9 (`body.tex:73-79`, `546-640`): `card_isKakeya_general_ge`,
  `card_isKakeya_general_ge_of_le_primeFactors`, `card_isKakeya_primeFactorList_ge`,
  `card_isKakeya_primeFactorList_ge_of_le`
- Observation 1.10 (`body.tex:85-86`): `card_primeFactors_isBigO`,
  `prod_factorization_le_card_divisors`, `log_card_divisors_isBigO`, `thm_main_expr_subpoly_ge`,
  `card_isKakeya_general_subpoly_ge`, `general_kakeya_nondegenerate_witness`
- Conjecture 1.4 (`body.tex:26-29`): `kakeyaConjectureZMod_holds`

## Formalization Notes

In `arXiv:2110.14889v3`, Claim 5.5 (unlabelled, `body.tex:620-625`) inherits the unstated
$\ell \ge 2$ restriction from Lemma 3.6: at $\ell = 1, n = 1$ (which arises in Section 5's
$\ell = k_0 + \lceil \log_{p_0} n \rceil$ notation at $k_0 = 1, n = 1$ per `body.tex:561`), for
every prime $p_0$, the `crank` over $\overline{T}_1$ equals $p_0 < p_0 + 1$
(`claim_general_vandermonde_crank_ell_one_counterexample`). The sharp $\ell = 1$ bound is
$\binom{p_0 - 1 + n}{n}$ (`claim_general_vandermonde_crank_ell_one_ge`), the literal binomial
bound holds for $\ell \ge 2$ (`claim_general_vandermonde_crank_ge`), and `card_isKakeya_general_ge`
avoids $\ell = 1$ by treating $n = 1$ directly via `card_isKakeya_dim_one` so every inductive step
has $n \ge 2$ and $\ell \ge 2$.
-/

public section

namespace Papers.arxiv_2110_14889

open Asymptotics Filter Finset Matrix Polynomial
open scoped Kronecker Papers.arxiv_2110_14889

section Section5Claims

/-- Line-parameterized Hasse evaluation matrix $\mathcal{U}_{L, p^\ell}$ over `TQRing p k ℓ`,
with rows indexed by $(\lambda, \alpha) \in (\mathbb{Z}/p^k\mathbb{Z}) \times
\mathrm{BoundedMultiIndex}\,n\,b$ corresponding to $a + \lambda u$. -/
@[nolint defsWithUnderscore]
noncomputable def lineHasseTorusMat (p k ℓ n b : ℕ) (a u : Fin n → ZMod (p ^ k)) :
    Matrix (ZMod (p ^ k) × BoundedMultiIndex n b) (Fin n → ZMod (p ^ ℓ)) (TQRing p k ℓ) :=
  Matrix.of fun (lam, α) v ↦
    algebraMap (ZetaField p k) (TQRing p k ℓ)
      (evalHasseTorusRow p k ℓ n α.1 (a + lam • u) () v)

@[simp]
theorem lineHasseTorusMat_apply (p k ℓ n b : ℕ) (a u : Fin n → ZMod (p ^ k))
    (lam : ZMod (p ^ k)) (α : BoundedMultiIndex n b) (v : Fin n → ZMod (p ^ ℓ)) :
    lineHasseTorusMat p k ℓ n b a u (lam, α) v =
      algebraMap (ZetaField p k) (TQRing p k ℓ)
        (evalHasseTorusRow p k ℓ n α.1 (a + lam • u) () v) := by
  rfl

/-- Natural-valued point indicator matrix $Y_{a, u}$ of the affine line $\{a + \lambda u\}$, with
rows indexed by $\lambda \in \mathbb{Z}/N\mathbb{Z}$ and columns by $y \in
(\mathbb{Z}/N\mathbb{Z})^n$. -/
@[nolint defsWithUnderscore]
noncomputable def linePointIndicatorMat {N n : ℕ} (a u : Fin n → ZMod N) :
    Matrix (ZMod N) (Fin n → ZMod N) ℕ :=
  Matrix.of fun lam y ↦ if y = a + lam • u then 1 else 0

@[simp]
theorem linePointIndicatorMat_apply {N n : ℕ} (a u : Fin n → ZMod N)
    (lam : ZMod N) (y : Fin n → ZMod N) :
    linePointIndicatorMat a u lam y = if y = a + lam • u then 1 else 0 := by
  rfl

private lemma crank_reindex_domain_le {F : Type*} [Field F] {f : F[X]}
    {ι₁ ι₂ m k : Type*} [Finite ι₁] [Finite ι₂] [Finite m] [Fintype k] (g : ι₁ → ι₂)
    (A : ι₂ → Matrix m k (PolyQuot F f)) :
    crank f (fun i ↦ A (g i)) ≤ crank f A := by
  cases nonempty_fintype ι₁
  cases nonempty_fintype ι₂
  cases nonempty_fintype m
  rw [crank_coeffMatrix, crank_coeffMatrix, Matrix.rank_eq_finrank_span_row,
    Matrix.rank_eq_finrank_span_row]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨⟨i, r⟩, rfl⟩
  refine Submodule.subset_span ⟨(g i, r), ?_⟩
  ext j
  simp

private lemma rank_le_card_of_rows_in_range {m k T F : Type*} [Field F] [Finite m] [Fintype k]
    [Fintype T] (M : Matrix m k F) (φ : T → (k → F))
    (hrows : ∀ i : m, M.row i = 0 ∨ ∃ t : T, M.row i = φ t) :
    M.rank ≤ Fintype.card T := by
  classical
  cases nonempty_fintype m
  rw [Matrix.rank_eq_finrank_span_row]
  have hsub : Submodule.span F (Set.range M.row) ≤ Submodule.span F (Set.range φ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    rcases hrows i with h0 | ⟨t, ht⟩
    · rw [h0]
      exact Submodule.zero_mem _
    · rw [ht]
      exact Submodule.subset_span ⟨t, rfl⟩
  calc
    Module.finrank F (Submodule.span F (Set.range M.row))
      ≤ Module.finrank F (Submodule.span F (Set.range φ)) := Submodule.finrank_mono hsub
    _ ≤ (Set.range φ).toFinset.card := finrank_span_le_card (Set.range φ)
    _ ≤ Fintype.card T := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le.trans_eq Finset.card_univ

/-- Claim 5.2 (`body.tex:570-575`): the `crank` over
$\mathbb{Q}(\zeta_{p_0^{k_0}})[z]/\langle z^{p_0^\ell} - 1 \rangle$ of the CRT Kronecker family
$\{\mathcal{U}_{L_0(d_0, d_1)} \otimes Y_{d_0, d_1}\}$ is at most $|S| \binom{b + n - 1}{n}$. -/
theorem claim_general_kronecker_upper {p₀ k₀ ℓ n b N₁ : ℕ} [hp : Fact p₀.Prime] [NeZero N₁]
    (hb : 1 ≤ b) (hcop : Nat.Coprime p₀ N₁)
    {S : Finset (Fin n → ZMod (p₀ ^ k₀ * N₁))}
    (a₀ : ProjectiveSpaceZMod (p₀ ^ k₀) n → ProjectiveSpaceZMod N₁ n → (Fin n → ZMod (p₀ ^ k₀)))
    (a₁ : ProjectiveSpaceZMod (p₀ ^ k₀) n → ProjectiveSpaceZMod N₁ n → (Fin n → ZMod N₁))
    (hS_sub : ∀ (d₀ : ProjectiveSpaceZMod (p₀ ^ k₀) n) (d₁ : ProjectiveSpaceZMod N₁ n),
      (projectiveLine (a₀ d₀ d₁) d₀ ×ˢ projectiveLine (a₁ d₀ d₁) d₁).image
        (crtVecEquiv (hcop.pow_left k₀) n).symm ⊆ S) :
    crank (zPowSubOne (ZetaField p₀ k₀) p₀ ℓ)
      (fun p : ProjectiveSpaceZMod (p₀ ^ k₀) n × ProjectiveSpaceZMod N₁ n ↦
        lineHasseTorusMat p₀ k₀ ℓ n b (a₀ p.1 p.2) p.1.rep ⊗ₖ
          ((linePointIndicatorMat (a₁ p.1 p.2) p.2.rep).map
            (Nat.cast : ℕ → TQRing p₀ k₀ ℓ))) ≤
      S.card * Nat.choose (b + n - 1) n := by
  classical
  have : NeZero (p₀ ^ k₀) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.out.pos)⟩
  let f := zPowSubOne (ZetaField p₀ k₀) p₀ ℓ
  have hf_deg : 0 < f.natDegree := by
    rw [natDegree_zPowSubOne _ hp.out.pos ℓ]
    exact Nat.pow_pos hp.out.pos
  let fam : ProjectiveSpaceZMod (p₀ ^ k₀) n × ProjectiveSpaceZMod N₁ n →
      Matrix ((ZMod (p₀ ^ k₀) × BoundedMultiIndex n b) × ZMod N₁)
        ((Fin n → ZMod (p₀ ^ ℓ)) × (Fin n → ZMod N₁)) (TQRing p₀ k₀ ℓ) :=
    fun p ↦ lineHasseTorusMat p₀ k₀ ℓ n b (a₀ p.1 p.2) p.1.rep ⊗ₖ
      ((linePointIndicatorMat (a₁ p.1 p.2) p.2.rep).map (Nat.cast : ℕ → TQRing p₀ k₀ ℓ))
  let crt := crtVecEquiv (hcop.pow_left k₀) n
  let φ : S × BoundedMultiIndex n b →
      ((Fin n → ZMod (p₀ ^ ℓ)) × (Fin n → ZMod N₁) → ZetaField p₀ k₀) :=
    fun (s, α) (v, y) ↦
      if y = (crt s.1).2 then
        evalHasseTorusRow p₀ k₀ ℓ n α.1 (crt s.1).1 () v
      else 0
  have hrows : ∀ i : Fin f.natDegree ×
      ((ProjectiveSpaceZMod (p₀ ^ k₀) n × ProjectiveSpaceZMod N₁ n) ×
        ((ZMod (p₀ ^ k₀) × BoundedMultiIndex n b) × ZMod N₁)),
      (coeffMatrix f (concatCols fam)).row i = 0 ∨ ∃ t : S × BoundedMultiIndex n b,
        (coeffMatrix f (concatCols fam)).row i = φ t := by
    rintro ⟨deg, ⟨⟨d₀, d₁⟩, ⟨⟨lam₀, α⟩, lam₁⟩⟩⟩
    by_cases hdeg0 : deg.1 = 0
    · right
      let x₀ : Fin n → ZMod (p₀ ^ k₀) := a₀ d₀ d₁ + lam₀ • d₀.rep
      let y₁ : Fin n → ZMod N₁ := a₁ d₀ d₁ + lam₁ • d₁.rep
      have hx₀ : x₀ ∈ projectiveLine (a₀ d₀ d₁) d₀ := by
        rw [projectiveLine_def, mem_affineLine_iff]
        exact ⟨lam₀, rfl⟩
      have hy₁ : y₁ ∈ projectiveLine (a₁ d₀ d₁) d₁ := by
        rw [projectiveLine_def, mem_affineLine_iff]
        exact ⟨lam₁, rfl⟩
      let s₀ : Fin n → ZMod (p₀ ^ k₀ * N₁) := crt.symm (x₀, y₁)
      have hs₀ : s₀ ∈ S := hS_sub d₀ d₁ (mem_image_of_mem _ (mem_product.mpr ⟨hx₀, hy₁⟩))
      have hcrt : crt s₀ = (x₀, y₁) := crt.apply_symm_apply (x₀, y₁)
      refine ⟨(⟨s₀, hs₀⟩, α), ?_⟩
      ext ⟨v, y⟩
      simp only [Matrix.row_apply, coeffMatrix_apply, concatCols_apply, fam,
        Matrix.kroneckerMap_apply, lineHasseTorusMat_apply, Matrix.map_apply,
        linePointIndicatorMat_apply, φ]
      have hfst : (crt s₀).1 = x₀ := congrArg Prod.fst hcrt
      have hsnd : (crt s₀).2 = y₁ := congrArg Prod.snd hcrt
      rw [hfst, hsnd]
      by_cases hy : y = y₁
      · simp only [hy, x₀, y₁, ↓reduceIte, Nat.cast_one, mul_one]
        rw [polyRem_algebraMap_const hf_deg]
        simp [hdeg0]
      · simp [hy, y₁]
    · left
      ext ⟨v, y⟩
      simp only [Matrix.row_apply, coeffMatrix_apply, concatCols_apply, fam,
        Matrix.kroneckerMap_apply, lineHasseTorusMat_apply, Matrix.map_apply,
        linePointIndicatorMat_apply, Pi.zero_apply]
      by_cases hy : y = a₁ d₀ d₁ + lam₁ • d₁.rep
      · simp only [hy, ↓reduceIte, Nat.cast_one, mul_one]
        rw [polyRem_algebraMap_const hf_deg]
        simp [hdeg0]
      · simp [hy]
  rw [crank_def, polyRank_coeffMatrix]
  refine (rank_le_card_of_rows_in_range (coeffMatrix f (concatCols fam)) φ hrows).trans ?_
  rw [Fintype.card_prod, Fintype.card_coe, card_boundedMultiIndex n b hb]

/-- Claim 5.3 (`body.tex:580-607`): decoding along each CRT fiber
$L_0(d_0, d_1)$ and reducing modulo $(p_0, \zeta_{p_0^{k_0}} - 1)$ yields
$\mathrm{crank}_{\mathbb{F}_{p_0}} \{M_{p_0^\ell, n}(u') \otimes Y_{d_0, d_1}\} \le
\mathrm{crank}_{\mathbb{Q}(\zeta_{p_0^{k_0}})} \{\mathcal{U}_{L_0(d_0, d_1)} \otimes
Y_{d_0, d_1}\}$. -/
theorem claim_general_decoding_le {p₀ k₀ ℓ n b N₁ : ℕ} [hp : Fact p₀.Prime] [NeZero N₁]
    (hk₀ : 1 ≤ k₀) (hkℓ : k₀ ≤ ℓ) (hpb : p₀ ^ ℓ = p₀ ^ k₀ * b)
    (a₀ : ProjectiveSpaceZMod (p₀ ^ k₀) n → ProjectiveSpaceZMod N₁ n → (Fin n → ZMod (p₀ ^ k₀)))
    (a₁ : ProjectiveSpaceZMod (p₀ ^ k₀) n → ProjectiveSpaceZMod N₁ n → (Fin n → ZMod N₁)) :
    let d₀Proj : ProjectiveSpaceZMod (p₀ ^ ℓ) n → ProjectiveSpaceZMod (p₀ ^ k₀) n :=
      ProjectiveSpaceZMod.cast (Nat.one_le_pow ℓ p₀ hp.out.pos)
        (Nat.one_le_pow k₀ p₀ hp.out.pos) (pow_dvd_pow p₀ hkℓ)
    crank (zPowSubOne (ZMod p₀) p₀ ℓ)
      (fun p : ProjectiveSpaceZMod (p₀ ^ ℓ) n × ProjectiveSpaceZMod N₁ n ↦
        vandermondeZModRow p₀ ℓ n p.1.rep ⊗ₖ
          ((linePointIndicatorMat (a₁ (d₀Proj p.1) p.2) p.2.rep).map
            (algebraMap (ZMod p₀) (TBar p₀ ℓ) ∘ Nat.cast))) ≤
      crank (zPowSubOne (ZetaField p₀ k₀) p₀ ℓ)
        (fun p : ProjectiveSpaceZMod (p₀ ^ k₀) n × ProjectiveSpaceZMod N₁ n ↦
          lineHasseTorusMat p₀ k₀ ℓ n b (a₀ p.1 p.2) p.1.rep ⊗ₖ
            ((linePointIndicatorMat (a₁ p.1 p.2) p.2.rep).map
              (Nat.cast : ℕ → TQRing p₀ k₀ ℓ))) := by
  classical
  intro d₀Proj
  have : NeZero (p₀ ^ k₀) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.out.pos)⟩
  have hℓ_pos : 1 ≤ ℓ := le_trans hk₀ hkℓ
  have hf_deg : 0 < (zPowSubOne (ZetaField p₀ k₀) p₀ ℓ).natDegree := by
    rw [natDegree_zPowSubOne _ hp.out.pos ℓ]
    exact Nat.pow_pos hp.out.pos
  have hdec : ∀ (d' : ProjectiveSpaceZMod (p₀ ^ ℓ) n) (d₁ : ProjectiveSpaceZMod N₁ n),
      ∃ (C_lam : Matrix Unit (ZMod (p₀ ^ k₀) × BoundedMultiIndex n b) (TQRing p₀ k₀ ℓ))
        (M_int : Matrix Unit (Fin n → ZMod (p₀ ^ ℓ)) (TRing p₀ k₀ ℓ)),
        C_lam * lineHasseTorusMat p₀ k₀ ℓ n b (a₀ (d₀Proj d') d₁) (d₀Proj d').rep =
          M_int.map (tRingToTQ p₀ k₀ ℓ) ∧
        M_int.map (psiTRing p₀ k₀ ℓ hk₀) = vandermondeZModRow p₀ ℓ n d'.rep := by
    intro d' d₁
    let d₀ := d₀Proj d'
    let u : Fin n → ZMod (p₀ ^ k₀) :=
      fun i ↦ ZMod.castHom (pow_dvd_pow p₀ hkℓ) (ZMod (p₀ ^ k₀)) (d'.rep i)
    have hu : IsUnimodular (p₀ ^ k₀) n u :=
      d'.rep_isUnimodular.cast (Nat.one_le_pow ℓ p₀ hp.out.pos)
        (Nat.one_le_pow k₀ p₀ hp.out.pos) (pow_dvd_pow p₀ hkℓ)
    have hmk_u : ProjectiveSpaceZMod.mk u hu = d₀ := by
      dsimp only [d₀, d₀Proj]
      conv_rhs => rw [← ProjectiveSpaceZMod.mk_rep d', ProjectiveSpaceZMod.cast_mk]
    obtain ⟨c, hc⟩ := ProjectiveSpaceZMod.exists_units_smul_rep hu hmk_u
    let L₀ := affineLine (a₀ d₀ d₁) u
    have hL₀_eq : L₀ = projectiveLine (a₀ d₀ d₁) d₀ :=
      (projectiveLine_mk (a₀ d₀ d₁) u hu).symm.trans (by rw [hmk_u])
    have hL₀_card : p₀ ^ ℓ ≤ L₀.card * b := by
      rw [hL₀_eq, card_projectiveLine, hpb]
    obtain ⟨C_sub, M_int, hCM, hMpsi⟩ := exists_decoding_subset_row_matrix hk₀ hkℓ b
      (a₀ d₀ d₁) u hu d'.rep (fun _ ↦ rfl) L₀ (Subset.refl L₀) hL₀_card
    let C_lam : Matrix Unit (ZMod (p₀ ^ k₀) × BoundedMultiIndex n b) (TQRing p₀ k₀ ℓ) :=
      Matrix.of fun r (lam, α) ↦
        C_sub r (⟨a₀ d₀ d₁ + lam • d₀.rep,
          by rw [hL₀_eq, projectiveLine_def]; exact mem_affineLine_iff.mpr ⟨lam, rfl⟩⟩, α)
    refine ⟨C_lam, M_int, ?_, hMpsi⟩
    rw [← hCM]
    ext ⟨⟩ v
    simp only [Matrix.mul_apply, C_lam, Matrix.of_apply]
    let eL : ZMod (p₀ ^ k₀) ≃ L₀ :=
      Equiv.ofBijective
        (fun lam ↦ ⟨a₀ d₀ d₁ + lam • d₀.rep,
          by rw [hL₀_eq, projectiveLine_def]; exact mem_affineLine_iff.mpr ⟨lam, rfl⟩⟩)
        ⟨fun lam₁ lam₂ h ↦ affineLine_param_injective (a₀ d₀ d₁) d₀.rep_isUnimodular
            (congrArg Subtype.val h),
          fun ⟨x, hx⟩ ↦ by
            rw [hL₀_eq, projectiveLine_def, mem_affineLine_iff] at hx
            obtain ⟨lam, rfl⟩ := hx
            exact ⟨lam, rfl⟩⟩
    let eDom : ZMod (p₀ ^ k₀) × BoundedMultiIndex n b ≃ L₀ × BoundedMultiIndex n b :=
      Equiv.prodCongr eL (Equiv.refl (BoundedMultiIndex n b))
    refine Fintype.sum_equiv eDom _ _ fun (lam, α) ↦ ?_
    change C_sub () (⟨a₀ d₀ d₁ + lam • d₀.rep, _⟩, α) *
        algebraMap (ZetaField p₀ k₀) (TQRing p₀ k₀ ℓ)
          (evalHasseTorusRow p₀ k₀ ℓ n α.1 (a₀ d₀ d₁ + lam • d₀.rep) () v) =
      C_sub () (eDom (lam, α)) *
        evalHasseTorusMat p₀ k₀ ℓ n b L₀ (eDom (lam, α)) v
    have he_pair : (⟨a₀ d₀ d₁ + lam • d₀.rep, by
        rw [hL₀_eq, projectiveLine_def]; exact mem_affineLine_iff.mpr ⟨lam, rfl⟩⟩, α) =
        eDom (lam, α) := rfl
    rw [← he_pair, evalHasseTorusMat_apply]
  choose C_lam M_int hCM hMpsi using hdec
  let famT : ProjectiveSpaceZMod (p₀ ^ ℓ) n × ProjectiveSpaceZMod N₁ n →
      Matrix (Unit × ZMod N₁) ((Fin n → ZMod (p₀ ^ ℓ)) × (Fin n → ZMod N₁)) (TRing p₀ k₀ ℓ) :=
    fun p ↦ M_int p.1 p.2 ⊗ₖ
      ((linePointIndicatorMat (a₁ (d₀Proj p.1) p.2) p.2.rep).map (Nat.cast : ℕ → TRing p₀ k₀ ℓ))
  have hfamF : (fun p ↦ (famT p).map (psiTRing p₀ k₀ ℓ hk₀)) =
      fun p : ProjectiveSpaceZMod (p₀ ^ ℓ) n × ProjectiveSpaceZMod N₁ n ↦
        vandermondeZModRow p₀ ℓ n p.1.rep ⊗ₖ
          ((linePointIndicatorMat (a₁ (d₀Proj p.1) p.2) p.2.rep).map
            (algebraMap (ZMod p₀) (TBar p₀ ℓ) ∘ Nat.cast)) := by
    funext ⟨d', d₁⟩
    ext ⟨r, lam⟩ ⟨v, y⟩
    simp only [famT, Matrix.map_apply, Matrix.kroneckerMap_apply, map_mul, Function.comp_apply]
    have h1 : psiTRing p₀ k₀ ℓ hk₀ (M_int d' d₁ r v) = vandermondeZModRow p₀ ℓ n d'.rep r v :=
      congrArg (fun M : Matrix _ _ (TBar p₀ ℓ) ↦ M r v) (hMpsi d' d₁)
    rw [h1]
    congr 1
    simp [linePointIndicatorMat_apply]
  have hfamQ : (fun p ↦ (famT p).map (tRingToTQ p₀ k₀ ℓ)) =
      fun p : ProjectiveSpaceZMod (p₀ ^ ℓ) n × ProjectiveSpaceZMod N₁ n ↦
        (C_lam p.1 p.2 ⊗ₖ (1 : Matrix (ZMod N₁) (ZMod N₁) (TQRing p₀ k₀ ℓ))) *
          (lineHasseTorusMat p₀ k₀ ℓ n b (a₀ (d₀Proj p.1) p.2) (d₀Proj p.1).rep ⊗ₖ
            ((linePointIndicatorMat (a₁ (d₀Proj p.1) p.2) p.2.rep).map
              (Nat.cast : ℕ → TQRing p₀ k₀ ℓ))) := by
    funext ⟨d', d₁⟩
    rw [← Matrix.mul_kronecker_mul, hCM d' d₁, Matrix.one_mul]
    ext ⟨r, lam⟩ ⟨v, y⟩
    simp only [famT, Matrix.map_apply, Matrix.kroneckerMap_apply, map_mul]
    congr 1
    simp [linePointIndicatorMat_apply]
  calc
    crank (zPowSubOne (ZMod p₀) p₀ ℓ)
        (fun p : ProjectiveSpaceZMod (p₀ ^ ℓ) n × ProjectiveSpaceZMod N₁ n ↦
          vandermondeZModRow p₀ ℓ n p.1.rep ⊗ₖ
            ((linePointIndicatorMat (a₁ (d₀Proj p.1) p.2) p.2.rep).map
              (algebraMap (ZMod p₀) (TBar p₀ ℓ) ∘ Nat.cast)))
      = crank (zPowSubOne (ZMod p₀) p₀ ℓ) (fun p ↦ (famT p).map (psiTRing p₀ k₀ ℓ hk₀)) := by
          rw [hfamF]
    _ ≤ crank (zPowSubOne (ZetaField p₀ k₀) p₀ ℓ) (fun p ↦ (famT p).map (tRingToTQ p₀ k₀ ℓ)) :=
          crank_psiTRing_le hk₀ famT
    _ = crank (zPowSubOne (ZetaField p₀ k₀) p₀ ℓ)
          (fun p : ProjectiveSpaceZMod (p₀ ^ ℓ) n × ProjectiveSpaceZMod N₁ n ↦
            (C_lam p.1 p.2 ⊗ₖ (1 : Matrix (ZMod N₁) (ZMod N₁) (TQRing p₀ k₀ ℓ))) *
              (lineHasseTorusMat p₀ k₀ ℓ n b (a₀ (d₀Proj p.1) p.2) (d₀Proj p.1).rep ⊗ₖ
                ((linePointIndicatorMat (a₁ (d₀Proj p.1) p.2) p.2.rep).map
                  (Nat.cast : ℕ → TQRing p₀ k₀ ℓ)))) := by
          rw [hfamQ]
    _ ≤ crank (zPowSubOne (ZetaField p₀ k₀) p₀ ℓ)
          (fun p : ProjectiveSpaceZMod (p₀ ^ ℓ) n × ProjectiveSpaceZMod N₁ n ↦
            lineHasseTorusMat p₀ k₀ ℓ n b (a₀ (d₀Proj p.1) p.2) (d₀Proj p.1).rep ⊗ₖ
              ((linePointIndicatorMat (a₁ (d₀Proj p.1) p.2) p.2.rep).map
                (Nat.cast : ℕ → TQRing p₀ k₀ ℓ))) :=
          crank_left_mul_le hf_deg _ _
    _ ≤ crank (zPowSubOne (ZetaField p₀ k₀) p₀ ℓ)
          (fun p : ProjectiveSpaceZMod (p₀ ^ k₀) n × ProjectiveSpaceZMod N₁ n ↦
            lineHasseTorusMat p₀ k₀ ℓ n b (a₀ p.1 p.2) p.1.rep ⊗ₖ
              ((linePointIndicatorMat (a₁ p.1 p.2) p.2.rep).map
                (Nat.cast : ℕ → TQRing p₀ k₀ ℓ))) :=
          crank_reindex_domain_le
            (fun p : ProjectiveSpaceZMod (p₀ ^ ℓ) n × ProjectiveSpaceZMod N₁ n ↦
              (d₀Proj p.1, p.2))
            (fun p : ProjectiveSpaceZMod (p₀ ^ k₀) n × ProjectiveSpaceZMod N₁ n ↦
              lineHasseTorusMat p₀ k₀ ℓ n b (a₀ p.1 p.2) p.1.rep ⊗ₖ
                ((linePointIndicatorMat (a₁ p.1 p.2) p.2.rep).map
                  (Nat.cast : ℕ → TQRing p₀ k₀ ℓ)))

/-- Claim 5.4 (`body.tex:611-618`): over any field `F` (in particular $\mathbb{F}_{p_0}$), the
rank of the concatenated line point-indicator matrices equals the cardinality of the union of the
lines. -/
theorem claim_general_indicator_rank_eq {F : Type*} [Field F] {N₁ n : ℕ} [NeZero N₁]
    (L_base : ProjectiveSpaceZMod N₁ n → (Fin n → ZMod N₁)) :
    (concatCols fun d₁ : ProjectiveSpaceZMod N₁ n ↦
      (linePointIndicatorMat (L_base d₁) d₁.rep).map (Nat.cast : ℕ → F)).rank =
      (Finset.univ.biUnion fun d₁ : ProjectiveSpaceZMod N₁ n ↦
        projectiveLine (L_base d₁) d₁).card := by
  classical
  let U : Finset (Fin n → ZMod N₁) :=
    Finset.univ.biUnion fun d₁ : ProjectiveSpaceZMod N₁ n ↦ projectiveLine (L_base d₁) d₁
  let M := concatCols fun d₁ : ProjectiveSpaceZMod N₁ n ↦
    (linePointIndicatorMat (L_base d₁) d₁.rep).map (Nat.cast : ℕ → F)
  let basisVec : U → ((Fin n → ZMod N₁) → F) := fun y ↦ Pi.single y.1 (1 : F)
  have hrow_eq : ∀ d₁ : ProjectiveSpaceZMod N₁ n, ∀ lam : ZMod N₁,
      M.row (d₁, lam) = Pi.single (L_base d₁ + lam • d₁.rep) (1 : F) := by
    intro d₁ lam
    ext y
    simp only [M, Matrix.row_apply, concatCols_apply, Matrix.map_apply,
      linePointIndicatorMat_apply, Pi.single_apply]
    split_ifs with h <;> simp
  have hli : LinearIndependent F basisVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc y
    have hy := congrFun hc y.1
    simpa [basisVec, Pi.single_apply] using hy
  have hspan : Submodule.span F (Set.range M.row) = Submodule.span F (Set.range basisVec) := by
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨d₁, lam⟩, rfl⟩
      have hmem : L_base d₁ + lam • d₁.rep ∈ U :=
        Finset.mem_biUnion.mpr ⟨d₁, Finset.mem_univ d₁,
          by rw [projectiveLine_def]; exact mem_affineLine_iff.mpr ⟨lam, rfl⟩⟩
      rw [hrow_eq d₁ lam]
      exact Submodule.subset_span ⟨⟨_, hmem⟩, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨y, hy⟩, rfl⟩
      obtain ⟨d₁, _, hyd⟩ := Finset.mem_biUnion.mp hy
      rw [projectiveLine_def] at hyd
      obtain ⟨lam, hlam⟩ := mem_affineLine_iff.mp hyd
      refine Submodule.subset_span ⟨(d₁, lam), ?_⟩
      rw [hrow_eq d₁ lam, hlam]
  rw [Matrix.rank_eq_finrank_span_row, hspan, finrank_span_eq_card hli, Fintype.card_coe]

private lemma crank_vandermondeZModRow_eq_polyRank (p₀ ℓ n : ℕ) [Fact p₀.Prime] (hℓ : 1 ≤ ℓ)
    (hn : 1 ≤ n) :
    crank (zPowSubOne (ZMod p₀) p₀ ℓ)
        (fun d' : ProjectiveSpaceZMod (p₀ ^ ℓ) n ↦ vandermondeZModRow p₀ ℓ n d'.rep) =
      polyRank (zPowSubOne (ZMod p₀) p₀ ℓ) (vandermondeZModMat p₀ ℓ n) := by
  let f := zPowSubOne (ZMod p₀) p₀ ℓ
  let C := concatCols fun d' : ProjectiveSpaceZMod (p₀ ^ ℓ) n ↦ vandermondeZModRow p₀ ℓ n d'.rep
  let V := vandermondeZModSubmat p₀ ℓ n (ProjectiveSpaceZMod.rep (N := p₀ ^ ℓ) (n := n))
  let eR : ProjectiveSpaceZMod (p₀ ^ ℓ) n × Unit ≃ ProjectiveSpaceZMod (p₀ ^ ℓ) n :=
    Equiv.prodPUnit _
  have hre : Matrix.reindex eR (Equiv.refl (Fin n → ZMod (p₀ ^ ℓ))) C = V := by
    ext d' v
    simp [C, V, eR]
  have hrank : polyRank f C = polyRank f V := by
    have hcoeff : coeffMatrix f (Matrix.reindex eR (Equiv.refl (Fin n → ZMod (p₀ ^ ℓ))) C) =
        Matrix.reindex (Equiv.prodCongr (Equiv.refl (Fin f.natDegree)) eR)
          (Equiv.refl (Fin n → ZMod (p₀ ^ ℓ))) (coeffMatrix f C) := by
      ext ⟨d, i⟩ v
      simp [coeffMatrix_apply, eR]
    rw [polyRank_coeffMatrix, ← hre, polyRank_coeffMatrix] at *
    rw [hcoeff, Matrix.rank_reindex]
  rw [crank_def, hrank, polyRank_vandermondeZMod_projective p₀ ℓ n hℓ hn]

/-- Claim 5.5 (unlabelled, `body.tex:620-625`): for any prime $p_0$, $\ell \ge 2$, and $n \ge 1$,
the `crank` of $\{M_{p_0^\ell, n}(u'.\mathrm{rep})\}_{u' \in
\mathbb{P}(\mathbb{Z}/p_0^\ell\mathbb{Z})^{n-1}}$ over $\overline{T}_\ell$ is at least
$\binom{\lceil p_0^\ell / \ell \rceil + n}{n}$. -/
theorem claim_general_vandermonde_crank_ge (p₀ ℓ n : ℕ) [Fact p₀.Prime] (hℓ : 2 ≤ ℓ)
    (hn : 1 ≤ n) :
    Nat.choose ((p₀ ^ ℓ + ℓ - 1) / ℓ + n) n ≤
      crank (zPowSubOne (ZMod p₀) p₀ ℓ)
        (fun d' : ProjectiveSpaceZMod (p₀ ^ ℓ) n ↦ vandermondeZModRow p₀ ℓ n d'.rep) := by
  rw [crank_vandermondeZModRow_eq_polyRank p₀ ℓ n (by omega) hn]
  exact polyRank_vandermondeZModMat_ge p₀ ℓ n hℓ

/-- Sharp $\ell = 1$ version of Claim 5.5 (unlabelled, `body.tex:620-625`): for any prime $p_0$
and $n \ge 1$, the `crank` of $\{M_{p_0, n}(u'.\mathrm{rep})\}_{u' \in
\mathbb{P}(\mathbb{Z}/p_0\mathbb{Z})^{n-1}}$ over $\overline{T}_1$ is at least
$\binom{p_0 - 1 + n}{n}$. -/
theorem claim_general_vandermonde_crank_ell_one_ge (p₀ n : ℕ) [Fact p₀.Prime] (hn : 1 ≤ n) :
    Nat.choose (p₀ - 1 + n) n ≤
      crank (zPowSubOne (ZMod p₀) p₀ 1)
        (fun d' : ProjectiveSpaceZMod (p₀ ^ 1) n ↦ vandermondeZModRow p₀ 1 n d'.rep) := by
  rw [crank_vandermondeZModRow_eq_polyRank p₀ 1 n (le_refl 1) hn]
  exact polyRank_vandermondeZModMat_ell_one_ge p₀ n

/-- Counterexample refuting the literal $\ell = 1$ case of Claim 5.5 (`body.tex:620-625`): at
$\ell = 1, n = 1$, for every prime $p_0$, the `crank` over $\overline{T}_1$ equals $p_0$, which is
strictly less than $\binom{\lceil p_0^1 / 1 \rceil + 1}{1} = p_0 + 1$ and strictly less than
$\lceil \binom{p_0 \cdot 1^{-1} + 1}{1} \rceil = p_0 + 1$. -/
theorem claim_general_vandermonde_crank_ell_one_counterexample (p₀ : ℕ) [Fact p₀.Prime] :
    crank (zPowSubOne (ZMod p₀) p₀ 1)
        (fun d' : ProjectiveSpaceZMod (p₀ ^ 1) 1 ↦ vandermondeZModRow p₀ 1 1 d'.rep) = p₀ ∧
      crank (zPowSubOne (ZMod p₀) p₀ 1)
          (fun d' : ProjectiveSpaceZMod (p₀ ^ 1) 1 ↦ vandermondeZModRow p₀ 1 1 d'.rep) <
        Nat.choose ((p₀ ^ 1 + 1 - 1) / 1 + 1) 1 ∧
      crank (zPowSubOne (ZMod p₀) p₀ 1)
          (fun d' : ProjectiveSpaceZMod (p₀ ^ 1) 1 ↦ vandermondeZModRow p₀ 1 1 d'.rep) <
        Nat.ceil (∏ i ∈ Finset.range 1,
          (((p₀ : ℝ) ^ 1 * (1 : ℝ)⁻¹ + (i + 1 : ℝ)) / (i + 1 : ℝ))) := by
  rw [crank_vandermondeZModRow_eq_polyRank p₀ 1 1 (le_refl 1) (le_refl 1)]
  obtain ⟨heq, hlt_real⟩ := vandermondeZModMat_ell_one_counterexample p₀
  have hch : Nat.choose ((p₀ ^ 1 + 1 - 1) / 1 + 1) 1 = p₀ + 1 := by simp
  refine ⟨heq, ?_, hlt_real⟩
  rw [heq, hch]
  exact Nat.lt_succ_self p₀

end Section5Claims

section GeneralModulusBounds

private lemma real_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfa_ga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfa_ga
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      hs_nn (ha_nn.trans hfa_ga)

private lemma real_prod_le_one_of_nonneg {ι : Type*} (s : Finset ι)
    {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using real_prod_le_prod_of_nonneg s (g := fun _ ↦ (1 : ℝ)) hf h1

private lemma isKakeya_eq_mod {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂] (h : M₁ = M₂)
    {T : Finset (Fin n → ZMod M₂)} (hT : IsKakeya M₂ n T) :
    ∃ T' : Finset (Fin n → ZMod M₁), IsKakeya M₁ n T' ∧ T'.card = T.card := by
  subst h
  exact ⟨T, hT, rfl⟩

private lemma real_prod_eq_natCast_choose (M : ℕ) :
    ∀ n : ℕ, (∏ i ∈ Finset.range n, (((M : ℝ) + (i + 1 : ℝ)) / (i + 1 : ℝ))) =
      ((Nat.choose (M + n) n : ℕ) : ℝ) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have hnat : (M + (n + 1)).choose (n + 1) * (n + 1) = (M + n + 1) * (M + n).choose n := by
      simpa [add_assoc] using (Nat.add_one_mul_choose_eq (M + n) n).symm
    have hreal : (((M + (n + 1)).choose (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) =
        ((M : ℝ) + (n : ℝ) + 1) * (((M + n).choose n : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [mul_div_assoc', div_eq_iff hn_ne]
    linarith [hreal]

private lemma choose_ratio_general_ge {p₀ k₀ a n : ℕ} (hp : p₀.Prime) (hk₀ : 1 ≤ k₀)
    (ha : 1 ≤ a) (hn : 1 ≤ n) (hnb : n ≤ p₀ ^ a) :
    ((p₀ ^ k₀ : ℕ) : ℝ) ^ n * (2 * ((k₀ : ℝ) + (a : ℝ))) ^ (-(n : ℝ)) *
        ((Nat.choose (p₀ ^ a + n - 1) n : ℕ) : ℝ) ≤
      ((Nat.choose ((p₀ ^ (k₀ + a) + (k₀ + a) - 1) / (k₀ + a) + n) n : ℕ) : ℝ) := by
  let ℓ := k₀ + a
  let b := p₀ ^ a
  let M := (p₀ ^ ℓ + ℓ - 1) / ℓ
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hb1 : 1 ≤ b := Nat.one_le_pow a p₀ hp.pos
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hM_nat : p₀ ^ ℓ ≤ ℓ * M := by
    have hmod := Nat.div_add_mod (p₀ ^ ℓ + ℓ - 1) ℓ
    have hlt := Nat.mod_lt (p₀ ^ ℓ + ℓ - 1) (by omega : 0 < ℓ)
    dsimp only [M]
    omega
  have hM_real : ((p₀ ^ k₀ : ℕ) : ℝ) * (b : ℝ) / (ℓ : ℝ) ≤ (M : ℝ) := by
    have hpow : p₀ ^ ℓ = p₀ ^ k₀ * b := pow_add p₀ k₀ a
    have hcast : ((p₀ ^ k₀ : ℕ) : ℝ) * (b : ℝ) ≤ (ℓ : ℝ) * (M : ℝ) := by
      exact_mod_cast (hpow ▸ hM_nat)
    rw [div_le_iff₀ hℓ_pos]
    linarith
  have hch_b : ((Nat.choose (b + n - 1) n : ℕ) : ℝ) =
      ∏ i ∈ Finset.range n, (((b : ℝ) + (i : ℝ)) / (i + 1 : ℝ)) := by
    have hsub : b + n - 1 = (b - 1) + n := by omega
    rw [hsub, ← real_prod_eq_natCast_choose (b - 1) n]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hb_cast : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by exact_mod_cast (Nat.sub_add_cancel hb1)
    rw [show ((b - 1 : ℕ) : ℝ) + (i + 1 : ℝ) = (((b - 1 : ℕ) : ℝ) + 1) + (i : ℝ) by ring, hb_cast]
  have hch_M : ((Nat.choose (M + n) n : ℕ) : ℝ) =
      ∏ i ∈ Finset.range n, (((M : ℝ) + (i + 1 : ℝ)) / (i + 1 : ℝ)) :=
    (real_prod_eq_natCast_choose M n).symm
  have hfactor : ∀ i ∈ Finset.range n,
      (((p₀ ^ k₀ : ℕ) : ℝ) * (2 * (ℓ : ℝ))⁻¹) * (((b : ℝ) + (i : ℝ)) / (i + 1 : ℝ)) ≤
        ((M : ℝ) + (i + 1 : ℝ)) / (i + 1 : ℝ) := by
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    have hbi_le : (b : ℝ) + (i : ℝ) ≤ 2 * (b : ℝ) := by
      have hi_le : (i : ℝ) ≤ (b : ℝ) := by exact_mod_cast (hin.le.trans hnb)
      linarith
    have hM_ge : ((p₀ ^ k₀ : ℕ) : ℝ) * (b : ℝ) / (ℓ : ℝ) ≤ (M : ℝ) + (i + 1 : ℝ) := by
      linarith [show (0 : ℝ) ≤ (i + 1 : ℝ) by positivity]
    have hi1_pos : (0 : ℝ) < (i + 1 : ℝ) := by positivity
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hi1_pos]
    calc
      (((p₀ ^ k₀ : ℕ) : ℝ) * (2 * (ℓ : ℝ))⁻¹) * ((b : ℝ) + (i : ℝ))
        ≤ (((p₀ ^ k₀ : ℕ) : ℝ) * (2 * (ℓ : ℝ))⁻¹) * (2 * (b : ℝ)) := by
            refine mul_le_mul_of_nonneg_left hbi_le (by positivity)
      _ = ((p₀ ^ k₀ : ℕ) : ℝ) * (b : ℝ) / (ℓ : ℝ) := by
            field_simp [hℓ_pos.ne']
      _ ≤ (M : ℝ) + (i + 1 : ℝ) := hM_ge
  have hprod_le :
      (∏ _i ∈ Finset.range n, (((p₀ ^ k₀ : ℕ) : ℝ) * (2 * (ℓ : ℝ))⁻¹)) *
          ∏ i ∈ Finset.range n, (((b : ℝ) + (i : ℝ)) / (i + 1 : ℝ)) ≤
        ∏ i ∈ Finset.range n, (((M : ℝ) + (i + 1 : ℝ)) / (i + 1 : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    exact real_prod_le_prod_of_nonneg (Finset.range n) (fun _ _ ↦ by positivity) hfactor
  rw [Finset.prod_const, Finset.card_range, mul_pow, ← hch_b, ← hch_M] at hprod_le
  have hrpow : (2 * ((k₀ : ℝ) + (a : ℝ))) ^ (-(n : ℝ)) = ((2 * (ℓ : ℝ))⁻¹) ^ n := by
    rw [show (k₀ : ℝ) + (a : ℝ) = (ℓ : ℝ) by norm_cast, Real.rpow_neg (by positivity),
      Real.rpow_natCast, inv_pow]
  rwa [← hrpow] at hprod_le

private lemma choose_ratio_le_prime_ge {p₀ k₀ n : ℕ} (hp : p₀.Prime) (hk₀ : 1 ≤ k₀)
    (hn : 1 ≤ n) :
    ((p₀ ^ k₀ : ℕ) : ℝ) ^ n * ((k₀ : ℝ) + 1) ^ (-(n : ℝ)) *
        (1 + (n : ℝ) / (p₀ : ℝ)) ^ (-(n : ℝ)) *
        ((Nat.choose (p₀ + n - 1) n : ℕ) : ℝ) ≤
      ((Nat.choose ((p₀ ^ (k₀ + 1) + (k₀ + 1) - 1) / (k₀ + 1) + n) n : ℕ) : ℝ) := by
  let ℓ := k₀ + 1
  let M := (p₀ ^ ℓ + ℓ - 1) / ℓ
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hp_pos : (0 : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp.pos
  have hp1 : 1 ≤ p₀ := hp.pos
  have hM_nat : p₀ ^ ℓ ≤ ℓ * M := by
    have hmod := Nat.div_add_mod (p₀ ^ ℓ + ℓ - 1) ℓ
    have hlt := Nat.mod_lt (p₀ ^ ℓ + ℓ - 1) (by omega : 0 < ℓ)
    dsimp only [M]
    omega
  have hM_real : ((p₀ ^ k₀ : ℕ) : ℝ) * (p₀ : ℝ) / (ℓ : ℝ) ≤ (M : ℝ) := by
    have hpow : p₀ ^ ℓ = p₀ ^ k₀ * p₀ := pow_succ p₀ k₀
    have hcast : ((p₀ ^ k₀ : ℕ) : ℝ) * (p₀ : ℝ) ≤ (ℓ : ℝ) * (M : ℝ) := by
      exact_mod_cast (hpow ▸ hM_nat)
    rw [div_le_iff₀ hℓ_pos]
    linarith
  have hch_p : ((Nat.choose (p₀ + n - 1) n : ℕ) : ℝ) =
      ∏ i ∈ Finset.range n, (((p₀ : ℝ) + (i : ℝ)) / (i + 1 : ℝ)) := by
    have hsub : p₀ + n - 1 = (p₀ - 1) + n := by omega
    rw [hsub, ← real_prod_eq_natCast_choose (p₀ - 1) n]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hp_cast : ((p₀ - 1 : ℕ) : ℝ) + 1 = (p₀ : ℝ) := by exact_mod_cast (Nat.sub_add_cancel hp1)
    rw [show ((p₀ - 1 : ℕ) : ℝ) + (i + 1 : ℝ) = (((p₀ - 1 : ℕ) : ℝ) + 1) + (i : ℝ) by ring,
      hp_cast]
  have hch_M : ((Nat.choose (M + n) n : ℕ) : ℝ) =
      ∏ i ∈ Finset.range n, (((M : ℝ) + (i + 1 : ℝ)) / (i + 1 : ℝ)) :=
    (real_prod_eq_natCast_choose M n).symm
  have hfactor : ∀ i ∈ Finset.range n,
      (((p₀ ^ k₀ : ℕ) : ℝ) * (ℓ : ℝ)⁻¹ * (1 + (n : ℝ) / (p₀ : ℝ))⁻¹) *
          (((p₀ : ℝ) + (i : ℝ)) / (i + 1 : ℝ)) ≤
        ((M : ℝ) + (i + 1 : ℝ)) / (i + 1 : ℝ) := by
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    have hpi_le : (p₀ : ℝ) + (i : ℝ) ≤ (p₀ : ℝ) * (1 + (n : ℝ) / (p₀ : ℝ)) := by
      have hi_le : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hin.le
      calc
        (p₀ : ℝ) + (i : ℝ) ≤ (p₀ : ℝ) + (n : ℝ) := by linarith
        _ = (p₀ : ℝ) * (1 + (n : ℝ) / (p₀ : ℝ)) := by field_simp [hp_pos.ne']
    have hM_ge : ((p₀ ^ k₀ : ℕ) : ℝ) * (p₀ : ℝ) / (ℓ : ℝ) ≤ (M : ℝ) + (i + 1 : ℝ) := by
      linarith [show (0 : ℝ) ≤ (i + 1 : ℝ) by positivity]
    have hi1_pos : (0 : ℝ) < (i + 1 : ℝ) := by positivity
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hi1_pos]
    calc
      (((p₀ ^ k₀ : ℕ) : ℝ) * (ℓ : ℝ)⁻¹ * (1 + (n : ℝ) / (p₀ : ℝ))⁻¹) * ((p₀ : ℝ) + (i : ℝ))
        ≤ (((p₀ ^ k₀ : ℕ) : ℝ) * (ℓ : ℝ)⁻¹ * (1 + (n : ℝ) / (p₀ : ℝ))⁻¹) *
            ((p₀ : ℝ) * (1 + (n : ℝ) / (p₀ : ℝ))) :=
            mul_le_mul_of_nonneg_left hpi_le (by positivity)
      _ = ((p₀ ^ k₀ : ℕ) : ℝ) * (p₀ : ℝ) / (ℓ : ℝ) := by
            have h1np : 1 + (n : ℝ) / (p₀ : ℝ) ≠ 0 := by positivity
            field_simp [hℓ_pos.ne', h1np]
      _ ≤ (M : ℝ) + (i + 1 : ℝ) := hM_ge
  have hprod_le :
      (∏ _i ∈ Finset.range n,
          (((p₀ ^ k₀ : ℕ) : ℝ) * (ℓ : ℝ)⁻¹ * (1 + (n : ℝ) / (p₀ : ℝ))⁻¹)) *
          ∏ i ∈ Finset.range n, (((p₀ : ℝ) + (i : ℝ)) / (i + 1 : ℝ)) ≤
        ∏ i ∈ Finset.range n, (((M : ℝ) + (i + 1 : ℝ)) / (i + 1 : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    exact real_prod_le_prod_of_nonneg (Finset.range n) (fun _ _ ↦ by positivity) hfactor
  rw [Finset.prod_const, Finset.card_range, mul_pow, mul_pow, ← hch_p, ← hch_M] at hprod_le
  have hr1 : ((k₀ : ℝ) + 1) ^ (-(n : ℝ)) = ((ℓ : ℝ)⁻¹) ^ n := by
    rw [show (k₀ : ℝ) + 1 = (ℓ : ℝ) by norm_cast, Real.rpow_neg (by positivity),
      Real.rpow_natCast, inv_pow]
  have hr2 : (1 + (n : ℝ) / (p₀ : ℝ)) ^ (-(n : ℝ)) = ((1 + (n : ℝ) / (p₀ : ℝ))⁻¹) ^ n := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
  rwa [← hr1, ← hr2] at hprod_le

private lemma card_isKakeya_dim_one {N : ℕ} [NeZero N] {S : Finset (Fin 1 → ZMod N)}
    (hS : IsKakeya N 1 S) :
    N ≤ S.card := by
  obtain ⟨d⟩ := ProjectiveSpaceZMod.nonempty_of_pos (NeZero.one_le : 1 ≤ N) (le_refl 1)
  rw [isKakeya_iff] at hS
  obtain ⟨a, ha⟩ := hS d
  simpa [card_projectiveLine a d] using Finset.card_le_card ha

private lemma card_isKakeya_step_ineq {p₀ k₀ a n N₁ : ℕ} [hp : Fact p₀.Prime] [NeZero N₁]
    (hk₀ : 1 ≤ k₀) (ha : 1 ≤ a) (hn : 2 ≤ n) (hcop : Nat.Coprime p₀ N₁)
    {S : Finset (Fin n → ZMod (p₀ ^ k₀ * N₁))} (hS : IsKakeya (p₀ ^ k₀ * N₁) n S)
    {R₁ : ℝ} (hR₁ : ∀ T : Finset (Fin n → ZMod N₁), IsKakeya N₁ n T → R₁ ≤ (T.card : ℝ)) :
    ((Nat.choose ((p₀ ^ (k₀ + a) + (k₀ + a) - 1) / (k₀ + a) + n) n : ℕ) : ℝ) * R₁ ≤
      (S.card : ℝ) * ((Nat.choose (p₀ ^ a + n - 1) n : ℕ) : ℝ) := by
  have : NeZero (p₀ ^ k₀) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.out.pos)⟩
  let ℓ := k₀ + a
  let b := p₀ ^ a
  have hb : 1 ≤ b := Nat.one_le_pow a p₀ hp.out.pos
  have hℓ : 2 ≤ ℓ := by omega
  have hpb : p₀ ^ ℓ = p₀ ^ k₀ * b := pow_add p₀ k₀ a
  obtain ⟨a₀, a₁, hS_sub, hKak₁⟩ := exists_crt_kakeya_lines (hcop.pow_left k₀) hS
  let d₀Proj : ProjectiveSpaceZMod (p₀ ^ ℓ) n → ProjectiveSpaceZMod (p₀ ^ k₀) n :=
    ProjectiveSpaceZMod.cast (Nat.one_le_pow ℓ p₀ hp.out.pos)
      (Nat.one_le_pow k₀ p₀ hp.out.pos) (pow_dvd_pow p₀ (by omega : k₀ ≤ ℓ))
  let Y : ProjectiveSpaceZMod (p₀ ^ k₀) n → ProjectiveSpaceZMod N₁ n →
      Matrix (ZMod N₁) (Fin n → ZMod N₁) (ZMod p₀) :=
    fun d₀ d₁ ↦ (linePointIndicatorMat (a₁ d₀ d₁) d₁.rep).map (Nat.cast : ℕ → ZMod p₀)
  let rks : Finset ℕ := Finset.univ.image fun d₀ : ProjectiveSpaceZMod (p₀ ^ k₀) n ↦
    (concatCols (Y d₀)).rank
  have hne : (Finset.univ : Finset (ProjectiveSpaceZMod (p₀ ^ k₀) n)).Nonempty := by
    obtain ⟨d⟩ := ProjectiveSpaceZMod.nonempty_of_pos (Nat.one_le_pow k₀ p₀ hp.out.pos)
      (by omega : 1 ≤ n)
    exact ⟨d, Finset.mem_univ d⟩
  let r₂ : ℕ := rks.min' (Finset.image_nonempty.mpr hne)
  have hr₂_le : ∀ d₀ : ProjectiveSpaceZMod (p₀ ^ k₀) n, r₂ ≤ (concatCols (Y d₀)).rank :=
    fun d₀ ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ d₀))
  obtain ⟨d₀_min, _, hd₀_min⟩ := Finset.mem_image.mp (rks.min'_mem (Finset.image_nonempty.mpr hne))
  have hR₁_le : R₁ ≤ (r₂ : ℝ) := by
    have hkak := hKak₁ d₀_min
    have hrk := claim_general_indicator_rank_eq (F := ZMod p₀) (a₁ d₀_min)
    have hle := hR₁ _ hkak
    have hcard_eq : r₂ = (Finset.univ.biUnion fun d₁ ↦ projectiveLine (a₁ d₀_min d₁) d₁).card := by
      change (concatCols (Y d₀_min)).rank = r₂ at hd₀_min
      rw [← hd₀_min, ← hrk]
    rwa [← hcard_eq] at hle
  have hC55 := claim_general_vandermonde_crank_ge p₀ ℓ n hℓ (by omega : 1 ≤ n)
  have hKron := crank_kronecker_polyQuot
    (fun d' : ProjectiveSpaceZMod (p₀ ^ ℓ) n ↦ vandermondeZModRow p₀ ℓ n d'.rep)
    (fun d' : ProjectiveSpaceZMod (p₀ ^ ℓ) n ↦ Y (d₀Proj d'))
    (Nat.choose ((p₀ ^ ℓ + ℓ - 1) / ℓ + n) n) r₂ hC55 (fun d' ↦ hr₂_le (d₀Proj d'))
  have hC53 := claim_general_decoding_le hk₀ (by omega : k₀ ≤ ℓ) hpb a₀ a₁
  have hC52 := claim_general_kronecker_upper (ℓ := ℓ) hb hcop a₀ a₁ hS_sub
  have hnat : Nat.choose ((p₀ ^ ℓ + ℓ - 1) / ℓ + n) n * r₂ ≤
      S.card * Nat.choose (b + n - 1) n := by
    calc
      Nat.choose ((p₀ ^ ℓ + ℓ - 1) / ℓ + n) n * r₂
        ≤ crank (zPowSubOne (ZMod p₀) p₀ ℓ)
            (fun p : ProjectiveSpaceZMod (p₀ ^ ℓ) n × ProjectiveSpaceZMod N₁ n ↦
              vandermondeZModRow p₀ ℓ n p.1.rep ⊗ₖ
                ((Y (d₀Proj p.1) p.2).map (algebraMap (ZMod p₀) (TBar p₀ ℓ)))) := hKron
      _ = crank (zPowSubOne (ZMod p₀) p₀ ℓ)
            (fun p : ProjectiveSpaceZMod (p₀ ^ ℓ) n × ProjectiveSpaceZMod N₁ n ↦
              vandermondeZModRow p₀ ℓ n p.1.rep ⊗ₖ
                ((linePointIndicatorMat (a₁ (d₀Proj p.1) p.2) p.2.rep).map
                  (algebraMap (ZMod p₀) (TBar p₀ ℓ) ∘ Nat.cast))) := rfl
      _ ≤ crank (zPowSubOne (ZetaField p₀ k₀) p₀ ℓ)
            (fun p : ProjectiveSpaceZMod (p₀ ^ k₀) n × ProjectiveSpaceZMod N₁ n ↦
              lineHasseTorusMat p₀ k₀ ℓ n b (a₀ p.1 p.2) p.1.rep ⊗ₖ
                ((linePointIndicatorMat (a₁ p.1 p.2) p.2.rep).map
                  (Nat.cast : ℕ → TQRing p₀ k₀ ℓ))) := hC53
      _ ≤ S.card * Nat.choose (b + n - 1) n := hC52
  have hcast : ((Nat.choose ((p₀ ^ ℓ + ℓ - 1) / ℓ + n) n : ℕ) : ℝ) * (r₂ : ℝ) ≤
      (S.card : ℝ) * ((Nat.choose (b + n - 1) n : ℕ) : ℝ) := by
    exact_mod_cast hnat
  exact (mul_le_mul_of_nonneg_left hR₁_le (by positivity)).trans hcast

private lemma ordProj_ordCompl_split {N p₀ : ℕ} (hN : 1 ≤ N) (hp₀ : p₀ ∈ N.primeFactors) :
    let k₀ := N.factorization p₀
    let N₁ := ordCompl[p₀] N
    p₀.Prime ∧ 1 ≤ k₀ ∧ 1 ≤ N₁ ∧ Nat.Coprime p₀ N₁ ∧ p₀ ^ k₀ * N₁ = N ∧
      N₁.primeFactors = N.primeFactors.erase p₀ ∧
      (∀ p ∈ N₁.primeFactors, N₁.factorization p = N.factorization p) := by
  have hp : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀
  have hN0 : N ≠ 0 := by omega
  have hdvd : p₀ ∣ N := Nat.dvd_of_mem_primeFactors hp₀
  have hk₀ : 1 ≤ N.factorization p₀ := hp.factorization_pos_of_dvd hN0 hdvd
  let N₁ := ordCompl[p₀] N
  have hN₁_pos : 1 ≤ N₁ := Nat.ordCompl_pos p₀ hN0
  have hcop : Nat.Coprime p₀ N₁ := Nat.coprime_ordCompl hp hN0
  have hsplit : p₀ ^ N.factorization p₀ * N₁ = N := Nat.ordProj_mul_ordCompl_eq_self N p₀
  have hfac_eq : ∀ p ∈ N₁.primeFactors, N₁.factorization p = N.factorization p := by
    intro p hp₁
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp₁
    have hne : p ≠ p₀ := by
      intro heq
      subst heq
      exact Nat.not_dvd_ordCompl hp hN0 (Nat.dvd_of_mem_primeFactors hp₁)
    have hN_fac : N.factorization p =
        (p₀ ^ N.factorization p₀).factorization p + N₁.factorization p := by
      conv_lhs => rw [← hsplit, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by omega)]
      rfl
    rw [hp.factorization_pow] at hN_fac
    simp [hne.symm] at hN_fac
    exact hN_fac.symm
  have hpf_eq : N₁.primeFactors = N.primeFactors.erase p₀ := by
    ext p
    simp only [Nat.mem_primeFactors, mem_erase, ne_eq]
    constructor
    · rintro ⟨hpp, hpdvd, _⟩
      have hne : p ≠ p₀ := by
        intro heq
        subst heq
        exact Nat.not_dvd_ordCompl hp hN0 hpdvd
      exact ⟨hne, hpp, hpdvd.trans (Nat.ordCompl_dvd N p₀), hN0⟩
    · rintro ⟨hne, hpp, hpdvd, _⟩
      refine ⟨hpp, ?_, by omega⟩
      rw [← hsplit] at hpdvd
      exact (hpp.coprime_iff_not_dvd.mpr fun h ↦
        hne ((Nat.prime_dvd_prime_iff_eq hpp hp).mp
          (hpp.dvd_of_dvd_pow h))).dvd_of_dvd_mul_left
        hpdvd
  exact ⟨hp, hk₀, hN₁_pos, hcop, hsplit, hpf_eq, hfac_eq⟩

/-- Theorem 1.9 (`body.tex:73-79`, `546-640`): every Kakeya set $S \subseteq
(\mathbb{Z}/N\mathbb{Z})^n$ ($1 \le n$, $1 \le N$) satisfies
$|S| \ge N^n \prod_{p \in N.\mathrm{primeFactors}} (2(v_p(N) + \lceil \log_p n \rceil))^{-n}$. -/
theorem card_isKakeya_general_ge {n N : ℕ} [NeZero N] (hn : 1 ≤ n)
    {S : Finset (Fin n → ZMod N)} (hS : IsKakeya N n S) :
    (N : ℝ) ^ n *
        ∏ p ∈ N.primeFactors,
          (2 * ((N.factorization p : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ))) ^
            (-(n : ℝ)) ≤
      (S.card : ℝ) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hS1 : (N : ℝ) ^ 1 ≤ (S.card : ℝ) := by
      rw [pow_one]
      exact_mod_cast card_isKakeya_dim_one hS
    have hprod_le : ∏ p ∈ N.primeFactors,
        (2 * ((N.factorization p : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (1 : ℝ)) : ℝ))) ^
          (-(1 : ℝ)) ≤ 1 := by
      refine real_prod_le_one_of_nonneg N.primeFactors (fun p _ ↦ by positivity) fun p hp ↦ ?_
      have hN0 : N ≠ 0 := NeZero.ne N
      have hfac1 : 1 ≤ N.factorization p :=
        (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hN0
          (Nat.dvd_of_mem_primeFactors hp)
      have hbase1 : 1 ≤ 2 * ((N.factorization p : ℝ) +
          (Nat.ceil (Real.logb (p : ℝ) (1 : ℝ)) : ℝ)) := by
        have hf1 : (1 : ℝ) ≤ (N.factorization p : ℝ) := by exact_mod_cast hfac1
        have hceil0 : 0 ≤ (Nat.ceil (Real.logb (p : ℝ) (1 : ℝ)) : ℝ) := Nat.cast_nonneg _
        linarith
      rw [Real.rpow_neg (by positivity), Real.rpow_one]
      exact inv_le_one_of_one_le₀ hbase1
    calc
      (N : ℝ) ^ 1 *
          ∏ p ∈ N.primeFactors,
            (2 * ((N.factorization p : ℝ) +
              (Nat.ceil (Real.logb (p : ℝ) ((1 : ℕ) : ℝ)) : ℝ))) ^
              (-((1 : ℕ) : ℝ))
        = (N : ℝ) ^ 1 *
            ∏ p ∈ N.primeFactors,
              (2 * ((N.factorization p : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (1 : ℝ)) : ℝ))) ^
                (-(1 : ℝ)) := by simp only [Nat.cast_one]
      _ ≤ (N : ℝ) ^ 1 * 1 := mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = (N : ℝ) ^ 1 := mul_one _
      _ ≤ (S.card : ℝ) := hS1
  · have hn2 : 2 ≤ n := by omega
    suffices hgen : ∀ (r M : ℕ) [NeZero M], M.primeFactors.card ≤ r →
        ∀ T : Finset (Fin n → ZMod M), IsKakeya M n T →
          (M : ℝ) ^ n *
            ∏ p ∈ M.primeFactors,
              (2 * ((M.factorization p : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ))) ^
                (-(n : ℝ)) ≤
            (T.card : ℝ) by
      exact hgen N.primeFactors.card N (le_refl _) S hS
    intro r
    induction r with
    | zero =>
      intro M _ hr T hT
      have hpf_empty : M.primeFactors = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hr)
      have hM1 : M = 1 := by
        by_contra hne
        have hM_gt1 : 1 < M := lt_of_le_of_ne NeZero.one_le (Ne.symm hne)
        obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hM_gt1.ne'
        have hmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, NeZero.ne M⟩
        rw [hpf_empty] at hmem
        simp at hmem
      subst hM1
      obtain ⟨d⟩ := ProjectiveSpaceZMod.nonempty_of_pos (le_refl 1) hn
      rw [isKakeya_iff] at hT
      obtain ⟨a, ha⟩ := hT d
      have hcard : 1 ≤ T.card := by
        have := Finset.card_le_card ha
        rwa [card_projectiveLine a d] at this
      simpa [hpf_empty] using (by exact_mod_cast hcard : (1 : ℝ) ≤ (T.card : ℝ))
    | succ r ih =>
      intro M _ hr T hT
      by_cases hemp : M.primeFactors = ∅
      · have hM1 : M = 1 := by
          by_contra hne
          have hM_gt1 : 1 < M := lt_of_le_of_ne NeZero.one_le (Ne.symm hne)
          obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hM_gt1.ne'
          have hmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, NeZero.ne M⟩
          rw [hemp] at hmem
          simp at hmem
        subst hM1
        obtain ⟨d⟩ := ProjectiveSpaceZMod.nonempty_of_pos (le_refl 1) hn
        rw [isKakeya_iff] at hT
        obtain ⟨a, ha⟩ := hT d
        have hcard : 1 ≤ T.card := by
          have := Finset.card_le_card ha
          rwa [card_projectiveLine a d] at this
        simpa [hemp] using (by exact_mod_cast hcard : (1 : ℝ) ≤ (T.card : ℝ))
      · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        obtain ⟨hp, hk₀, hN₁_pos, hcop, hsplit, hpf_eq, hfac_eq⟩ :=
          ordProj_ordCompl_split (NeZero.one_le : 1 ≤ M) hp₀
        let k₀ := M.factorization p₀
        let N₁ := ordCompl[p₀] M
        have : NeZero N₁ := ⟨by omega⟩
        have : Fact p₀.Prime := ⟨hp⟩
        have hr₁ : N₁.primeFactors.card ≤ r := by
          rw [hpf_eq, Finset.card_erase_of_mem hp₀]
          omega
        let a := Nat.ceil (Real.logb (p₀ : ℝ) (n : ℝ))
        have hp_gt1 : (1 : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp.one_lt
        have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
        have hlog_pos : 0 < Real.logb (p₀ : ℝ) (n : ℝ) := Real.logb_pos hp_gt1 hn_gt1
        have ha1 : 1 ≤ a := Nat.ceil_pos.mpr hlog_pos
        have hnb : n ≤ p₀ ^ a := by
          have hle_ceil : Real.logb (p₀ : ℝ) (n : ℝ) ≤ (a : ℝ) := Nat.le_ceil _
          have hrpow_le : (p₀ : ℝ) ^ Real.logb (p₀ : ℝ) (n : ℝ) ≤ (p₀ : ℝ) ^ (a : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hp_gt1.le hle_ceil
          rw [Real.rpow_logb (by positivity) hp_gt1.ne' (by positivity),
            Real.rpow_natCast] at hrpow_le
          exact_mod_cast hrpow_le
        let R₁ : ℝ := (N₁ : ℝ) ^ n *
          ∏ p ∈ N₁.primeFactors,
            (2 * ((N₁.factorization p : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ))) ^
              (-(n : ℝ))
        have hIH : ∀ T₁ : Finset (Fin n → ZMod N₁), IsKakeya N₁ n T₁ → R₁ ≤ (T₁.card : ℝ) :=
          fun T₁ hT₁ ↦ ih N₁ hr₁ T₁ hT₁
        have hR₁_nn : 0 ≤ R₁ := by
          dsimp only [R₁]
          exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
        have : NeZero (p₀ ^ k₀ * N₁) := ⟨by rw [hsplit]; exact NeZero.ne M⟩
        obtain ⟨T', hT', hTcard⟩ := isKakeya_eq_mod hsplit hT
        have hstep := card_isKakeya_step_ineq (p₀ := p₀) (k₀ := k₀) hk₀ ha1 hn2 hcop hT' hIH
        rw [hTcard] at hstep
        have hch_ratio := choose_ratio_general_ge hp hk₀ ha1 hn hnb
        have hch_pos : 0 < ((Nat.choose (p₀ ^ a + n - 1) n : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega : n ≤ p₀ ^ a + n - 1)
        have hmul_le : ((p₀ ^ k₀ : ℕ) : ℝ) ^ n * (2 * ((k₀ : ℝ) + (a : ℝ))) ^ (-(n : ℝ)) *
            ((Nat.choose (p₀ ^ a + n - 1) n : ℕ) : ℝ) * R₁ ≤
            (T.card : ℝ) * ((Nat.choose (p₀ ^ a + n - 1) n : ℕ) : ℝ) :=
          (mul_le_mul_of_nonneg_right hch_ratio hR₁_nn).trans hstep
        have hdiv_le : ((p₀ ^ k₀ : ℕ) : ℝ) ^ n * (2 * ((k₀ : ℝ) + (a : ℝ))) ^ (-(n : ℝ)) * R₁ ≤
            (T.card : ℝ) := by
          have hre : ((p₀ ^ k₀ : ℕ) : ℝ) ^ n * (2 * ((k₀ : ℝ) + (a : ℝ))) ^ (-(n : ℝ)) *
              ((Nat.choose (p₀ ^ a + n - 1) n : ℕ) : ℝ) * R₁ =
              (((p₀ ^ k₀ : ℕ) : ℝ) ^ n * (2 * ((k₀ : ℝ) + (a : ℝ))) ^ (-(n : ℝ)) * R₁) *
                ((Nat.choose (p₀ ^ a + n - 1) n : ℕ) : ℝ) := by ring
          rw [hre] at hmul_le
          exact le_of_mul_le_mul_right hmul_le hch_pos
        have hprod_split : ∏ p ∈ M.primeFactors,
            (2 * ((M.factorization p : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ))) ^
              (-(n : ℝ)) =
            (2 * ((k₀ : ℝ) + (a : ℝ))) ^ (-(n : ℝ)) *
              ∏ p ∈ N₁.primeFactors,
                (2 * ((N₁.factorization p : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ))) ^
                  (-(n : ℝ)) := by
          have hp₀_not : p₀ ∉ N₁.primeFactors := by rw [hpf_eq]; exact Finset.notMem_erase p₀ _
          have hins : insert p₀ N₁.primeFactors = M.primeFactors := by
            rw [hpf_eq, Finset.insert_erase hp₀]
          rw [← hins, Finset.prod_insert hp₀_not]
          congr 1
          refine Finset.prod_congr rfl fun p hp₁ ↦ ?_
          rw [hfac_eq p hp₁]
        have hM_pow : (M : ℝ) ^ n = ((p₀ ^ k₀ : ℕ) : ℝ) ^ n * (N₁ : ℝ) ^ n := by
          rw [← hsplit, Nat.cast_mul, mul_pow]
        rw [hM_pow, hprod_split]
        linarith [show ((p₀ ^ k₀ : ℕ) : ℝ) ^ n * (N₁ : ℝ) ^ n *
            ((2 * ((k₀ : ℝ) + (a : ℝ))) ^ (-(n : ℝ)) *
              ∏ p ∈ N₁.primeFactors,
                (2 * ((N₁.factorization p : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ))) ^
                  (-(n : ℝ))) =
            ((p₀ ^ k₀ : ℕ) : ℝ) ^ n * (2 * ((k₀ : ℝ) + (a : ℝ))) ^ (-(n : ℝ)) * R₁ by
          dsimp only [R₁]; ring]

/-- Theorem 1.9 (`body.tex:77-78`): when every prime factor $p \mid N$ satisfies
$n \le p$, every Kakeya set
$S \subseteq (\mathbb{Z}/N\mathbb{Z})^n$ ($1 \le n$, $1 \le N$) satisfies
$|S| \ge N^n \prod_{p \in N.\mathrm{primeFactors}} (v_p(N) + 1)^{-n} (1 + n/p)^{-n}$. -/
theorem card_isKakeya_general_ge_of_le_primeFactors {n N : ℕ} [NeZero N] (hn : 1 ≤ n)
    (hle : ∀ p ∈ N.primeFactors, n ≤ p)
    {S : Finset (Fin n → ZMod N)} (hS : IsKakeya N n S) :
    (N : ℝ) ^ n *
        ∏ p ∈ N.primeFactors,
          ((N.factorization p : ℝ) + 1) ^ (-(n : ℝ)) *
            (1 + (n : ℝ) / (p : ℝ)) ^ (-(n : ℝ)) ≤
      (S.card : ℝ) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hS1 : (N : ℝ) ^ 1 ≤ (S.card : ℝ) := by
      rw [pow_one]
      exact_mod_cast card_isKakeya_dim_one hS
    have hprod_le : ∏ p ∈ N.primeFactors,
        ((N.factorization p : ℝ) + 1) ^ (-(1 : ℝ)) *
          (1 + (1 : ℝ) / (p : ℝ)) ^ (-(1 : ℝ)) ≤ 1 := by
      refine real_prod_le_one_of_nonneg N.primeFactors (fun p _ ↦ by positivity) fun p hp ↦ ?_
      have hp1 : (1 : ℝ) ≤ (N.factorization p : ℝ) + 1 := by
        linarith [show (0 : ℝ) ≤ N.factorization p by positivity]
      have hp2 : (1 : ℝ) ≤ 1 + (1 : ℝ) / (p : ℝ) := le_add_of_nonneg_right (by positivity)
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
        Real.rpow_one, Real.rpow_one]
      exact (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hp1)).trans
        (inv_le_one_of_one_le₀ hp2)
    calc
      (N : ℝ) ^ 1 *
          ∏ p ∈ N.primeFactors,
            ((N.factorization p : ℝ) + 1) ^ (-((1 : ℕ) : ℝ)) *
              (1 + ((1 : ℕ) : ℝ) / (p : ℝ)) ^ (-((1 : ℕ) : ℝ))
        = (N : ℝ) ^ 1 *
            ∏ p ∈ N.primeFactors,
              ((N.factorization p : ℝ) + 1) ^ (-(1 : ℝ)) *
                (1 + (1 : ℝ) / (p : ℝ)) ^ (-(1 : ℝ)) := by simp only [Nat.cast_one]
      _ ≤ (N : ℝ) ^ 1 * 1 := mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = (N : ℝ) ^ 1 := mul_one _
      _ ≤ (S.card : ℝ) := hS1
  · have hn2 : 2 ≤ n := by omega
    suffices hgen : ∀ (r M : ℕ) [NeZero M], M.primeFactors.card ≤ r →
        (∀ p ∈ M.primeFactors, n ≤ p) →
        ∀ T : Finset (Fin n → ZMod M), IsKakeya M n T →
          (M : ℝ) ^ n *
            ∏ p ∈ M.primeFactors,
              ((M.factorization p : ℝ) + 1) ^ (-(n : ℝ)) *
                (1 + (n : ℝ) / (p : ℝ)) ^ (-(n : ℝ)) ≤
            (T.card : ℝ) by
      exact hgen N.primeFactors.card N (le_refl _) hle S hS
    intro r
    induction r with
    | zero =>
      intro M _ hr _ T hT
      have hpf_empty : M.primeFactors = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hr)
      have hM1 : M = 1 := by
        by_contra hne
        have hM_gt1 : 1 < M := lt_of_le_of_ne NeZero.one_le (Ne.symm hne)
        obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hM_gt1.ne'
        have hmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, NeZero.ne M⟩
        rw [hpf_empty] at hmem
        simp at hmem
      subst hM1
      obtain ⟨d⟩ := ProjectiveSpaceZMod.nonempty_of_pos (le_refl 1) hn
      rw [isKakeya_iff] at hT
      obtain ⟨a, ha⟩ := hT d
      have hcard : 1 ≤ T.card := by
        have := Finset.card_le_card ha
        rwa [card_projectiveLine a d] at this
      simpa [hpf_empty] using (by exact_mod_cast hcard : (1 : ℝ) ≤ (T.card : ℝ))
    | succ r ih =>
      intro M _ hr hleM T hT
      by_cases hemp : M.primeFactors = ∅
      · have hM1 : M = 1 := by
          by_contra hne
          have hM_gt1 : 1 < M := lt_of_le_of_ne NeZero.one_le (Ne.symm hne)
          obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hM_gt1.ne'
          have hmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, NeZero.ne M⟩
          rw [hemp] at hmem
          simp at hmem
        subst hM1
        obtain ⟨d⟩ := ProjectiveSpaceZMod.nonempty_of_pos (le_refl 1) hn
        rw [isKakeya_iff] at hT
        obtain ⟨a, ha⟩ := hT d
        have hcard : 1 ≤ T.card := by
          have := Finset.card_le_card ha
          rwa [card_projectiveLine a d] at this
        simpa [hemp] using (by exact_mod_cast hcard : (1 : ℝ) ≤ (T.card : ℝ))
      · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        obtain ⟨hp, hk₀, hN₁_pos, hcop, hsplit, hpf_eq, hfac_eq⟩ :=
          ordProj_ordCompl_split (NeZero.one_le : 1 ≤ M) hp₀
        let k₀ := M.factorization p₀
        let N₁ := ordCompl[p₀] M
        have : NeZero N₁ := ⟨by omega⟩
        have : Fact p₀.Prime := ⟨hp⟩
        have hr₁ : N₁.primeFactors.card ≤ r := by
          rw [hpf_eq, Finset.card_erase_of_mem hp₀]
          omega
        have hleN₁ : ∀ p ∈ N₁.primeFactors, n ≤ p := by
          intro p hp₁
          rw [hpf_eq] at hp₁
          exact hleM p (Finset.erase_subset p₀ M.primeFactors hp₁)
        let R₁ : ℝ := (N₁ : ℝ) ^ n *
          ∏ p ∈ N₁.primeFactors,
            ((N₁.factorization p : ℝ) + 1) ^ (-(n : ℝ)) *
              (1 + (n : ℝ) / (p : ℝ)) ^ (-(n : ℝ))
        have hIH : ∀ T₁ : Finset (Fin n → ZMod N₁), IsKakeya N₁ n T₁ → R₁ ≤ (T₁.card : ℝ) :=
          fun T₁ hT₁ ↦ ih N₁ hr₁ hleN₁ T₁ hT₁
        have hR₁_nn : 0 ≤ R₁ := by
          dsimp only [R₁]
          exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
        have : NeZero (p₀ ^ k₀ * N₁) := ⟨by rw [hsplit]; exact NeZero.ne M⟩
        obtain ⟨T', hT', hTcard⟩ := isKakeya_eq_mod hsplit hT
        have hstep := card_isKakeya_step_ineq (p₀ := p₀) (k₀ := k₀) (a := 1)
          hk₀ (le_refl 1) hn2 hcop hT' hIH
        rw [hTcard, pow_one] at hstep
        have hch_ratio := choose_ratio_le_prime_ge hp hk₀ hn
        have hch_pos : 0 < ((Nat.choose (p₀ + n - 1) n : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_pos (by have := hp.pos; omega : n ≤ p₀ + n - 1)
        have hmul_le : ((p₀ ^ k₀ : ℕ) : ℝ) ^ n * ((k₀ : ℝ) + 1) ^ (-(n : ℝ)) *
            (1 + (n : ℝ) / (p₀ : ℝ)) ^ (-(n : ℝ)) *
            ((Nat.choose (p₀ + n - 1) n : ℕ) : ℝ) * R₁ ≤
            (T.card : ℝ) * ((Nat.choose (p₀ + n - 1) n : ℕ) : ℝ) :=
          (mul_le_mul_of_nonneg_right hch_ratio hR₁_nn).trans hstep
        have hdiv_le : ((p₀ ^ k₀ : ℕ) : ℝ) ^ n * ((k₀ : ℝ) + 1) ^ (-(n : ℝ)) *
            (1 + (n : ℝ) / (p₀ : ℝ)) ^ (-(n : ℝ)) * R₁ ≤ (T.card : ℝ) := by
          have hre : ((p₀ ^ k₀ : ℕ) : ℝ) ^ n * ((k₀ : ℝ) + 1) ^ (-(n : ℝ)) *
              (1 + (n : ℝ) / (p₀ : ℝ)) ^ (-(n : ℝ)) *
              ((Nat.choose (p₀ + n - 1) n : ℕ) : ℝ) * R₁ =
              (((p₀ ^ k₀ : ℕ) : ℝ) ^ n * ((k₀ : ℝ) + 1) ^ (-(n : ℝ)) *
                (1 + (n : ℝ) / (p₀ : ℝ)) ^ (-(n : ℝ)) * R₁) *
                ((Nat.choose (p₀ + n - 1) n : ℕ) : ℝ) := by ring
          rw [hre] at hmul_le
          exact le_of_mul_le_mul_right hmul_le hch_pos
        have hprod_split : ∏ p ∈ M.primeFactors,
            ((M.factorization p : ℝ) + 1) ^ (-(n : ℝ)) * (1 + (n : ℝ) / (p : ℝ)) ^ (-(n : ℝ)) =
            (((k₀ : ℝ) + 1) ^ (-(n : ℝ)) * (1 + (n : ℝ) / (p₀ : ℝ)) ^ (-(n : ℝ))) *
              ∏ p ∈ N₁.primeFactors,
                ((N₁.factorization p : ℝ) + 1) ^ (-(n : ℝ)) *
                  (1 + (n : ℝ) / (p : ℝ)) ^ (-(n : ℝ)) := by
          have hp₀_not : p₀ ∉ N₁.primeFactors := by rw [hpf_eq]; exact Finset.notMem_erase p₀ _
          have hins : insert p₀ N₁.primeFactors = M.primeFactors := by
            rw [hpf_eq, Finset.insert_erase hp₀]
          rw [← hins, Finset.prod_insert hp₀_not]
          congr 1
          refine Finset.prod_congr rfl fun p hp₁ ↦ ?_
          rw [hfac_eq p hp₁]
        have hM_pow : (M : ℝ) ^ n = ((p₀ ^ k₀ : ℕ) : ℝ) ^ n * (N₁ : ℝ) ^ n := by
          rw [← hsplit, Nat.cast_mul, mul_pow]
        rw [hM_pow, hprod_split]
        linarith [show ((p₀ ^ k₀ : ℕ) : ℝ) ^ n * (N₁ : ℝ) ^ n *
            ((((k₀ : ℝ) + 1) ^ (-(n : ℝ)) * (1 + (n : ℝ) / (p₀ : ℝ)) ^ (-(n : ℝ))) *
              ∏ p ∈ N₁.primeFactors,
                ((N₁.factorization p : ℝ) + 1) ^ (-(n : ℝ)) *
                  (1 + (n : ℝ) / (p : ℝ)) ^ (-(n : ℝ))) =
            ((p₀ ^ k₀ : ℕ) : ℝ) ^ n * ((k₀ : ℝ) + 1) ^ (-(n : ℝ)) *
              (1 + (n : ℝ) / (p₀ : ℝ)) ^ (-(n : ℝ)) * R₁ by
          dsimp only [R₁]; ring]

private lemma primeFactors_and_factorization_of_prod {r : ℕ} (p k : Fin r → ℕ)
    (hp : ∀ i, (p i).Prime) (hp_inj : Function.Injective p) (hk : ∀ i, 1 ≤ k i)
    {N : ℕ} (hN : N = ∏ i : Fin r, p i ^ k i) :
    N.primeFactors = Finset.univ.image p ∧ ∀ i : Fin r, N.factorization (p i) = k i := by
  have hfac : N.factorization = ∑ i : Fin r, Finsupp.single (p i) (k i) := by
    rw [hN, Nat.factorization_prod (fun i _ ↦ pow_ne_zero _ (hp i).ne_zero)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(hp i).factorization_pow]
  have hval : ∀ i : Fin r, N.factorization (p i) = k i := by
    intro i
    rw [hfac, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hp_inj.ne hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hpf : N.primeFactors = Finset.univ.image p := by
    rw [← Nat.support_factorization]
    ext q
    simp only [Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
    rw [hfac, Finsupp.finsetSum_apply]
    constructor
    · intro hne
      have hex : ∃ i ∈ Finset.univ, Finsupp.single (p i) (k i) q ≠ 0 := by
        by_contra! hall
        exact hne (Finset.sum_eq_zero hall)
      obtain ⟨i, _, hi⟩ := hex
      rw [Finsupp.single_apply] at hi
      split_ifs at hi with heq
      · exact ⟨i, heq⟩
      · exact absurd rfl hi
    · rintro ⟨i, rfl⟩
      rw [Finset.sum_eq_single i]
      · simp only [Finsupp.single_eq_same]
        have := hk i
        omega
      · intro j _ hji
        simp [hp_inj.ne hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
  exact ⟨hpf, hval⟩

/-- Explicit $N = \prod_{i=1}^r p_i^{k_i}$ form of Theorem 1.9
(`body.tex:73-75`). -/
theorem card_isKakeya_primeFactorList_ge {r n : ℕ} (hn : 1 ≤ n) (p k : Fin r → ℕ)
    (hp : ∀ i, (p i).Prime) (hp_inj : Function.Injective p) (hk : ∀ i, 1 ≤ k i)
    {N : ℕ} (hN : N = ∏ i : Fin r, p i ^ k i) [NeZero N]
    {S : Finset (Fin n → ZMod N)} (hS : IsKakeya N n S) :
    (N : ℝ) ^ n *
        ∏ i : Fin r,
          (2 * ((k i : ℝ) + (Nat.ceil (Real.logb (p i : ℝ) (n : ℝ)) : ℝ))) ^ (-(n : ℝ)) ≤
      (S.card : ℝ) := by
  obtain ⟨hpf, hval⟩ := primeFactors_and_factorization_of_prod p k hp hp_inj hk hN
  have hbound := card_isKakeya_general_ge hn hS
  have hprod : ∏ q ∈ N.primeFactors,
      (2 * ((N.factorization q : ℝ) + (Nat.ceil (Real.logb (q : ℝ) (n : ℝ)) : ℝ))) ^ (-(n : ℝ)) =
      ∏ i : Fin r,
        (2 * ((k i : ℝ) + (Nat.ceil (Real.logb (p i : ℝ) (n : ℝ)) : ℝ))) ^ (-(n : ℝ)) := by
    rw [hpf, Finset.prod_image (fun i _ j _ h ↦ hp_inj h)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hval i]
  rwa [hprod] at hbound

/-- Explicit $N = \prod_{i=1}^r p_i^{k_i}$ form of the stronger $p_i \ge n$ bound in Theorem 1.9
(`body.tex:77-78`). -/
theorem card_isKakeya_primeFactorList_ge_of_le {r n : ℕ} (hn : 1 ≤ n) (p k : Fin r → ℕ)
    (hp : ∀ i, (p i).Prime) (hp_inj : Function.Injective p) (hk : ∀ i, 1 ≤ k i)
    (hle : ∀ i, n ≤ p i) {N : ℕ} (hN : N = ∏ i : Fin r, p i ^ k i) [NeZero N]
    {S : Finset (Fin n → ZMod N)} (hS : IsKakeya N n S) :
    (N : ℝ) ^ n *
        ∏ i : Fin r, ((k i : ℝ) + 1) ^ (-(n : ℝ)) * (1 + (n : ℝ) / (p i : ℝ)) ^ (-(n : ℝ)) ≤
      (S.card : ℝ) := by
  obtain ⟨hpf, hval⟩ := primeFactors_and_factorization_of_prod p k hp hp_inj hk hN
  have hle_pf : ∀ q ∈ N.primeFactors, n ≤ q := by
    intro q hq
    rw [hpf, Finset.mem_image] at hq
    obtain ⟨i, _, rfl⟩ := hq
    exact hle i
  have hbound := card_isKakeya_general_ge_of_le_primeFactors hn hle_pf hS
  have hprod : ∏ q ∈ N.primeFactors,
      ((N.factorization q : ℝ) + 1) ^ (-(n : ℝ)) * (1 + (n : ℝ) / (q : ℝ)) ^ (-(n : ℝ)) =
      ∏ i : Fin r, ((k i : ℝ) + 1) ^ (-(n : ℝ)) * (1 + (n : ℝ) / (p i : ℝ)) ^ (-(n : ℝ)) := by
    rw [hpf, Finset.prod_image (fun i _ j _ h ↦ hp_inj h)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hval i]
  rwa [hprod] at hbound

end GeneralModulusBounds

section AsymptoticsAndConjecture

/-- Observation 1.10 (`body.tex:85`): the number of distinct prime factors
satisfies $\omega(N) = O(\log N / \log \log N)$. -/
theorem card_primeFactors_isBigO :
    (fun N : ℕ ↦ (N.primeFactors.card : ℝ)) =O[atTop]
      fun N ↦ Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) :=
  Nat.card_primeFactors_isBigO_log_div_log_log

/-- Observation 1.10 (`body.tex:85`): $\prod_{p \in N.\mathrm{primeFactors}}
v_p(N) \le \tau(N)$ for all nonzero $N \in \mathbb{N}$. -/
theorem prod_factorization_le_card_divisors {N : ℕ} (hN : N ≠ 0) :
    ∏ p ∈ N.primeFactors, N.factorization p ≤ N.divisors.card :=
  Nat.prod_primeFactors_factorization_le_card_divisors hN

/-- Observation 1.10 (`body.tex:85`): Hardy--Wright Theorem 317 in Landau
form, $\log \tau(N) = O(\log N / \log \log N)$. -/
theorem log_card_divisors_isBigO :
    (fun N : ℕ ↦ Real.log (N.divisors.card : ℝ)) =O[atTop]
      fun N ↦ Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) :=
  Nat.log_card_divisors_isBigO_log_div_log_log

private lemma ceil_logb_le_self {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) ≤ n := by
  refine Nat.ceil_le.mpr ?_
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  rw [Real.logb, div_le_iff₀ hlogp_pos]
  have hpow : (n : ℝ) ≤ (p : ℝ) ^ n := by
    exact_mod_cast Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le n)
  simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow

private lemma prod_two_add_ceil_pos {n N : ℕ} (hN : N ≠ 0) :
    ∀ p ∈ N.primeFactors,
      0 < 2 * ((N.factorization p : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ)) := by
  intro p hp
  have hk : (1 : ℝ) ≤ (N.factorization p : ℝ) := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hN
      (Nat.dvd_of_mem_primeFactors hp)
  linarith [show (0 : ℝ) ≤ Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) from Nat.cast_nonneg _]

private lemma inv_divisor_envelope_le_prod_general {n N : ℕ} (hn : 1 ≤ n) (hN : N ≠ 0) :
    ((2 * ((n : ℝ) + 1)) ^ N.primeFactors.card * (N.divisors.card : ℝ)) ^ (-(n : ℝ)) ≤
      ∏ p ∈ N.primeFactors,
        (2 * ((N.factorization p : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ))) ^
          (-(n : ℝ)) := by
  have hnat : ∏ p ∈ N.primeFactors, 2 * (N.factorization p + Nat.ceil (Real.logb (p : ℝ) (n : ℝ))) ≤
      (2 * (n + 1)) ^ N.primeFactors.card * N.divisors.card := by
    calc
      ∏ p ∈ N.primeFactors, 2 * (N.factorization p + Nat.ceil (Real.logb (p : ℝ) (n : ℝ)))
        ≤ ∏ p ∈ N.primeFactors, 2 * (N.factorization p + n) :=
            Finset.prod_le_prod fun p hp ↦ Nat.mul_le_mul_left 2
              (Nat.add_le_add_left (ceil_logb_le_self (Nat.prime_of_mem_primeFactors hp) hn) _)
      _ = 2 ^ N.primeFactors.card * ∏ p ∈ N.primeFactors, (N.factorization p + n) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ 2 ^ N.primeFactors.card * ((n + 1) ^ N.primeFactors.card * N.divisors.card) :=
            Nat.mul_le_mul_left _
              (Nat.prod_primeFactors_factorization_add_le_pow_mul_card_divisors hN n)
      _ = (2 * (n + 1)) ^ N.primeFactors.card * N.divisors.card := by rw [← mul_assoc, ← mul_pow]
  have hreal : (∏ p ∈ N.primeFactors,
      2 * ((N.factorization p : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ))) ≤
      (2 * ((n : ℝ) + 1)) ^ N.primeFactors.card * (N.divisors.card : ℝ) := by
    simpa [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
      (Nat.cast_le (α := ℝ)).mpr hnat
  have hinv := Real.rpow_le_rpow_of_nonpos (Finset.prod_pos (prod_two_add_ceil_pos hN)) hreal
    (neg_nonpos.mpr (Nat.cast_nonneg n))
  rwa [← Real.finsetProd_rpow _ _ (fun p hp ↦ (prod_two_add_ceil_pos hN p hp).le) _] at hinv

private lemma ceil_logb_le_one_of_le {p n : ℕ} (hp : p.Prime) (hle : n ≤ p) :
    Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) ≤ 1 := by
  refine Nat.ceil_le.mpr ?_
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  rw [Nat.cast_one, Real.logb, div_le_one hlogp_pos]
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp [hlogp_pos.le]
  · exact Real.log_le_log (by positivity) (by exact_mod_cast hle)

private lemma prod_general_le_pow_mul_two_pow_mul_card_divisors {n N : ℕ} (hn : 1 ≤ n)
    (hN : N ≠ 0) :
    ∏ p ∈ N.primeFactors,
        2 * (N.factorization p + Nat.ceil (Real.logb (p : ℝ) (n : ℝ))) ≤
      n ^ n * (2 ^ N.primeFactors.card * N.divisors.card) := by
  rw [← Finset.prod_filter_mul_prod_filter_not N.primeFactors (fun p ↦ p < n)]
  have hlt : ∏ p ∈ N.primeFactors.filter (fun p ↦ p < n),
      2 * (N.factorization p + Nat.ceil (Real.logb (p : ℝ) (n : ℝ))) ≤
      ∏ p ∈ N.primeFactors.filter (fun p ↦ p < n), n * (2 * (N.factorization p + 1)) := by
    refine Finset.prod_le_prod fun p hp ↦ ?_
    have hceil := ceil_logb_le_self (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1) hn
    have hmul : N.factorization p + n ≤ n * (N.factorization p + 1) := by
      have := Nat.mul_le_mul_right (N.factorization p) hn; linarith
    nlinarith
  have hge : ∏ p ∈ N.primeFactors.filter (fun p ↦ ¬ p < n),
      2 * (N.factorization p + Nat.ceil (Real.logb (p : ℝ) (n : ℝ))) ≤
      ∏ p ∈ N.primeFactors.filter (fun p ↦ ¬ p < n), 2 * (N.factorization p + 1) := by
    refine Finset.prod_le_prod fun p hp ↦ Nat.mul_le_mul_left 2 (Nat.add_le_add_left ?_ _)
    exact ceil_logb_le_one_of_le (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      (not_lt.mp (Finset.mem_filter.mp hp).2)
  have hcard : (N.primeFactors.filter (fun p ↦ p < n)).card ≤ n :=
    (Finset.card_le_card fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2).trans_eq
      (Finset.card_range n)
  calc
    _ ≤ (∏ p ∈ N.primeFactors.filter (fun p ↦ p < n), n * (2 * (N.factorization p + 1))) *
        (∏ p ∈ N.primeFactors.filter (fun p ↦ ¬ p < n), 2 * (N.factorization p + 1)) :=
          Nat.mul_le_mul hlt hge
    _ = n ^ (N.primeFactors.filter (fun p ↦ p < n)).card *
        (2 ^ N.primeFactors.card * N.divisors.card) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc,
            Finset.prod_filter_mul_prod_filter_not, Finset.prod_mul_distrib, Finset.prod_const,
            Nat.card_divisors hN]
    _ ≤ n ^ n * (2 ^ N.primeFactors.card * N.divisors.card) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn hcard)

private lemma inv_divisor_envelope_uniform_le_prod_general {n N : ℕ} (hn : 1 ≤ n) (hN : N ≠ 0) :
    (((n : ℝ) ^ n) ^ (-(n : ℝ))) *
        ((2 : ℝ) ^ N.primeFactors.card * (N.divisors.card : ℝ)) ^ (-(n : ℝ)) ≤
      ∏ p ∈ N.primeFactors,
        (2 * ((N.factorization p : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ))) ^
          (-(n : ℝ)) := by
  have hreal : (∏ p ∈ N.primeFactors,
      2 * ((N.factorization p : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ))) ≤
      (n : ℝ) ^ n * ((2 : ℝ) ^ N.primeFactors.card * (N.divisors.card : ℝ)) := by
    simpa [Nat.cast_prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr (prod_general_le_pow_mul_two_pow_mul_card_divisors hn hN)
  have hinv := Real.rpow_le_rpow_of_nonpos (Finset.prod_pos (prod_two_add_ceil_pos hN)) hreal
    (neg_nonpos.mpr (Nat.cast_nonneg n))
  rwa [Real.mul_rpow (by positivity) (by positivity),
    ← Real.finsetProd_rpow _ _ (fun p hp ↦ (prod_two_add_ceil_pos hN p hp).le) _] at hinv

/-- Observation 1.10 (`body.tex:85-86`): uniform-$A$ lower bound
$C_n N^{n - A n / \log \log N}$ on the Theorem 1.9 right-hand side for every $n \ge 1$ and
$N \ge 3$ (with universal $A = 3 \log 2 + 8$ independent of $n$, and $C_n = n^{-n^2}$). -/
theorem thm_main_expr_subpoly_ge :
    ∃ A > (0 : ℝ), ∀ (n : ℕ), 1 ≤ n → ∃ C > (0 : ℝ),
      ∀ (N : ℕ) [NeZero N], 3 ≤ N →
        C * (N : ℝ) ^ ((n : ℝ) - A * (n : ℝ) / Real.log (Real.log (N : ℝ))) ≤
          (N : ℝ) ^ n *
            ∏ p ∈ N.primeFactors,
              (2 * ((N.factorization p : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ))) ^
                (-(n : ℝ)) := by
  let A : ℝ := 3 * Real.log 2 + 8
  have hA_pos : 0 < A := by
    have : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg one_le_two
    linarith
  refine ⟨A, hA_pos, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let C : ℝ := ((n : ℝ) ^ n) ^ (-(n : ℝ))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (pow_pos hn_pos n) _
  refine ⟨C, hC_pos, fun N _ hN3 ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have henv : (2 : ℝ) ^ N.primeFactors.card * (N.divisors.card : ℝ) ≤
      (N : ℝ) ^ (A / Real.log (Real.log (N : ℝ))) :=
    Nat.pow_card_primeFactors_mul_card_divisors_le_rpow_div_log_log one_le_two hN3
  have henv_pos : 0 < (2 : ℝ) ^ N.primeFactors.card * (N.divisors.card : ℝ) := by
    have hdiv_pos : 0 < (N.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (NeZero.ne N)⟩
    positivity
  have hrpow_env :=
    Real.rpow_le_rpow_of_nonpos henv_pos henv (neg_nonpos.mpr (Nat.cast_nonneg n))
  rw [← Real.rpow_mul hN_pos.le] at hrpow_env
  have hexp_eq : A / Real.log (Real.log (N : ℝ)) * -(n : ℝ) =
      -(A * (n : ℝ) / Real.log (Real.log (N : ℝ))) := by ring
  rw [hexp_eq] at hrpow_env
  have hsub := (mul_le_mul_of_nonneg_left hrpow_env hC_pos.le).trans
    (inv_divisor_envelope_uniform_le_prod_general hn (NeZero.ne N))
  calc
    C * (N : ℝ) ^ ((n : ℝ) - A * (n : ℝ) / Real.log (Real.log (N : ℝ)))
      = C * ((N : ℝ) ^ (n : ℝ) * (N : ℝ) ^ (-(A * (n : ℝ) / Real.log (Real.log (N : ℝ))))) := by
          rw [sub_eq_add_neg, Real.rpow_add hN_pos]
    _ = (N : ℝ) ^ n * (C * (N : ℝ) ^ (-(A * (n : ℝ) / Real.log (Real.log (N : ℝ))))) := by
          rw [Real.rpow_natCast]; ring
    _ ≤ (N : ℝ) ^ n *
          ∏ p ∈ N.primeFactors,
            (2 * ((N.factorization p : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ))) ^
              (-(n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)

/-- Observation 1.10 (`body.tex:85-86`): uniform-$A$ lower bound
$C_n N^{n - A n / \log \log N}$ on $|S|$ for every Kakeya set
$S \subseteq (\mathbb{Z}/N\mathbb{Z})^n$ with $n \ge 1$ and $N \ge 3$ (with universal
$A = 3 \log 2 + 8$ independent of $n$, and $C_n = n^{-n^2}$). -/
theorem card_isKakeya_general_subpoly_ge :
    ∃ A > (0 : ℝ), ∀ (n : ℕ), 1 ≤ n → ∃ C > (0 : ℝ),
      ∀ (N : ℕ) [NeZero N] (S : Finset (Fin n → ZMod N)),
        3 ≤ N → IsKakeya N n S →
        C * (N : ℝ) ^ ((n : ℝ) - A * (n : ℝ) / Real.log (Real.log (N : ℝ))) ≤ (S.card : ℝ) := by
  obtain ⟨A, hA, hmain⟩ := thm_main_expr_subpoly_ge
  refine ⟨A, hA, fun n hn ↦ ?_⟩
  obtain ⟨C, hC, hbound⟩ := hmain n hn
  exact ⟨C, hC, fun N _ S hN3 hS ↦ (hbound N hN3).trans (card_isKakeya_general_ge hn hS)⟩

/-- Unconditional resolution of the Hickman--Wright Kakeya set conjecture over
$\mathbb{Z}/N\mathbb{Z}$ (Conjecture 1.4, `body.tex:26-29`). -/
theorem kakeyaConjectureZMod_holds : KakeyaConjectureZMod := by
  rw [kakeyaConjectureZMod_iff]
  intro ε hε n hn
  let B : ℝ := 2 * ((n : ℝ) + 1)
  have hB_pos : 0 < B := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨C₀, hC₀_pos, hC₀⟩ :=
    Nat.exists_pos_mul_rpow_neg_le_inv_primeFactors_mul_divisors hB_pos (div_pos hε hn_pos)
  refine ⟨C₀ ^ n, pow_pos hC₀_pos n, fun N _ S hS ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (NeZero.pos N)
  have hC₀N : C₀ * (N : ℝ) ^ (-(ε / (n : ℝ))) ≤
      (B ^ N.primeFactors.card * (N.divisors.card : ℝ))⁻¹ := hC₀ N NeZero.one_le
  have hpow := Real.rpow_le_rpow (by positivity) hC₀N (by positivity : (0 : ℝ) ≤ (n : ℝ))
  have hlhs : (C₀ * (N : ℝ) ^ (-(ε / (n : ℝ)))) ^ (n : ℝ) = C₀ ^ n * (N : ℝ) ^ (-ε) := by
    rw [Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg hN_pos.le _), Real.rpow_natCast,
      ← Real.rpow_mul hN_pos.le, neg_mul, div_mul_cancel₀ _ hn_pos.ne']
  have hrhs : ((B ^ N.primeFactors.card * (N.divisors.card : ℝ))⁻¹) ^ (n : ℝ) =
      (B ^ N.primeFactors.card * (N.divisors.card : ℝ)) ^ (-(n : ℝ)) := by
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
  rw [hlhs, hrhs] at hpow
  have hsub := hpow.trans (inv_divisor_envelope_le_prod_general hn (NeZero.ne N))
  have hmain := card_isKakeya_general_ge hn hS
  have hprod_le : C₀ ^ n * (N : ℝ) ^ ((n : ℝ) - ε) ≤
      (N : ℝ) ^ n *
        ∏ p ∈ N.primeFactors,
          (2 * ((N.factorization p : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ))) ^
            (-(n : ℝ)) := by
    calc
      C₀ ^ n * (N : ℝ) ^ ((n : ℝ) - ε)
        = C₀ ^ n * ((N : ℝ) ^ (n : ℝ) * (N : ℝ) ^ (-ε)) := by
            rw [sub_eq_add_neg, Real.rpow_add hN_pos]
      _ = (N : ℝ) ^ n * (C₀ ^ n * (N : ℝ) ^ (-ε)) := by
            rw [Real.rpow_natCast]; ring
      _ ≤ (N : ℝ) ^ n *
            ∏ p ∈ N.primeFactors,
              (2 * ((N.factorization p : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ))) ^
                (-(n : ℝ)) :=
            mul_le_mul_of_nonneg_left hsub (by positivity)
  exact hprod_le.trans hmain

/-- Non-degenerate composite-modulus witness: $(\mathbb{Z}/6\mathbb{Z})^2 \setminus \{0\}$ is a
proper nonempty Kakeya set satisfying the Theorem 1.9 lower bound. -/
theorem general_kakeya_nondegenerate_witness :
    let S : Finset (Fin 2 → ZMod 6) := Finset.univ.erase 0
    IsKakeya 6 2 S ∧ S ≠ Finset.univ ∧ S.Nonempty ∧
      (6 : ℝ) ^ 2 *
          ∏ p ∈ (6 : ℕ).primeFactors,
            (2 * (((6 : ℕ).factorization p : ℝ) +
              (Nat.ceil (Real.logb (p : ℝ) (2 : ℝ)) : ℝ))) ^ (-(2 : ℝ)) ≤
        (S.card : ℝ) := by
  intro S
  obtain ⟨hKak, hne, hnonempty⟩ :=
    isKakeya_univ_erase_zero (N := 6) (n := 2) (by decide) (by decide)
  refine ⟨hKak, hne, hnonempty, ?_⟩
  simpa only [Nat.cast_ofNat] using card_isKakeya_general_ge (n := 2) (N := 6) (by decide) hKak

end AsymptoticsAndConjecture

end Papers.arxiv_2110_14889
