module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ved Prakash Gupta, Lav Kumar Singh, "On
   strong Arens irregularity of projective tensor product of Hilbert-Schmidt space",
   arXiv:2108.13946, https://arxiv.org/abs/2108.13946. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
  Authors: Ved Prakash Gupta, Lav Kumar Singh
  Title: On strong Arens irregularity of projective tensor product of Hilbert-Schmidt space
  Source: arXiv:2108.13946 (https://arxiv.org/abs/2108.13946);
    Houston J. Mathematics 48 (2) (2022), 337-351
  Copyright: Copyright (c) 2021-2022 Ved Prakash Gupta, Lav Kumar Singh (retained under CC BY 4.0)
  Source license: Creative Commons Attribution 4.0 International (CC BY 4.0)
    https://creativecommons.org/licenses/by/4.0/
    https://creativecommons.org/licenses/by/4.0/legalcode
    (provided without warranties per Section 5, Disclaimer of Warranties)
  Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source.
  Non-endorsement: No endorsement by the original authors or publisher is implied.
-/

public import Papers.arxiv_2108_13946.UltrafilterFunctionals

/-!
# Non-Arens Regularity of $S_2(\mathcal H) \otimes^\gamma S_2(\mathcal H)$

This module gives a self-contained proof (under standard Lean axioms) of Singh's theorem
(L. K. Singh, *Rocky Mountain J. Math.* 51 (2021), 1433–1441, cited in Theorem 3.9 of
`arXiv:2108.13946`): for any separable infinite-dimensional complex Hilbert space $\mathcal H$
with orthonormal basis `e : HilbertBasis ℕ ℂ H`, the projective tensor square Banach algebra
$A = S_2(\mathcal H) \otimes^\gamma S_2(\mathcal H)$ is **not** Arens regular.

## Proof overview

Consider the bounded sequences in $A$ (each element of norm $1$):
$$a_m = e_{m, 0} \otimes e_{m, 0}, \qquad b_n = e_{0, n} \otimes e_{0, n}
  \qquad (m, n \in \mathbb N),$$
whose products satisfy $a_m \cdot b_n = e_{m, n} \otimes e_{m, n}$.
Define the bounded bilinear functional $F \in B(\mathcal K, \mathcal K^*)$ in the matrix-unit
Hilbert basis $B = \{e_{ij}\}$ by
$$F(X)(Y) = \sum_{(i, j) \in \mathbb N^2} \mathbf{1}_{i \le j} \, (B.\mathrm{repr}\; X)_{i, j} \,
  (B.\mathrm{repr}\; Y)_{i, j},$$
which has norm at most $1$ by Cauchy–Schwarz (`lp.tsum_mul_le_mul_norm'`), and let
$\omega = \vartheta(F) \in A^*$. Then $\omega(a_m \cdot b_n) = 1$ if $m \le n$ and $0$ otherwise.
Choosing any non-principal ultrafilter $\mathcal U$ on $\mathbb N$ (e.g. `hyperfilter ℕ`)
and letting $\alpha = w^*\text{-}\lim_{\mathcal U} J(a_m)$ and
$\beta = w^*\text{-}\lim_{\mathcal U} J(b_n)$ in $A^{**}$, iterated evaluation via the
filter-limit formulas in `ArensRegularity` gives
$(\alpha \Box \beta)(\omega) = \lim_{m \to \mathcal U} \lim_{n \to \mathcal U} \mathbf{1}_{m \le n}
  = 1$ and
$(\alpha \diamond \beta)(\omega) = \lim_{n \to \mathcal U} \lim_{m \to \mathcal U}
  \mathbf{1}_{m \le n} = 0$,
proving $\alpha \Box \beta \ne \alpha \diamond \beta$, i.e.
`¬ IsArensRegular ℂ (ProjectiveHSSquare H)`.
-/

public section

noncomputable section

open Filter Topology ContinuousLinearMap InnerProductSpace UniformSpace PaperLib
  PaperLib.OperatorIdeal BanachAlgebra NormedSpace
open scoped ENNReal NNReal InnerProductSpace TensorProduct ComplexConjugate lp

namespace Papers.arxiv_2108_13946

section NonArensRegular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [local instance] ContinuousLinearMap.strongDualSeminormedAddCommGroup
  ContinuousLinearMap.strongDualNormedSpace
  ContinuousLinearMap.strongBidualSeminormedAddCommGroup
  ContinuousLinearMap.strongBidualNormedSpace

/-- The bounded bilinear functional $\omega \in A^*$ satisfying
$\omega(e_{i, j} \otimes e_{k, l}) = 1$ if $(i, j) = (k, l)$ and $i \le j$, and $0$ otherwise. -/
def upperTriangleFunctional (e : HilbertBasis ℕ ℂ H) : StrongDual ℂ (ProjectiveHSSquare H) :=
  let B := matrixUnitBasis e
  let chi : ℕ × ℕ → ℂ := fun p ↦ if p.1 ≤ p.2 then 1 else 0
  have hchi_norm : ∀ p, ‖chi p‖ ≤ 1 := fun p ↦ by
    dsimp only [chi]
    split_ifs <;> simp
  have hsum_norm : ∀ X Y : HSAlgebra H,
      Summable fun p : ℕ × ℕ ↦ ‖chi p * (B.repr X p * B.repr Y p)‖ := fun X Y ↦ by
    have hbase := lp.summable_mul (p := 2) (q := 2)
      (by norm_num [Real.holderConjugate_iff]) (B.repr X) (B.repr Y)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hbase
    rw [norm_mul, norm_mul]
    calc
      ‖chi p‖ * (‖B.repr X p‖ * ‖B.repr Y p‖)
          ≤ 1 * (‖B.repr X p‖ * ‖B.repr Y p‖) := by gcongr; exact hchi_norm p
      _ = ‖B.repr X p‖ * ‖B.repr Y p‖ := one_mul _
  have hsum_val : ∀ X Y : HSAlgebra H,
      Summable fun p : ℕ × ℕ ↦ chi p * (B.repr X p * B.repr Y p) := fun X Y ↦
    (hsum_norm X Y).of_norm
  let F : HSAlgebra H →L[ℂ] StrongDual ℂ (HSAlgebra H) :=
    LinearMap.mkContinuous
      { toFun X :=
          LinearMap.mkContinuous
            { toFun Y := ∑' p : ℕ × ℕ, chi p * (B.repr X p * B.repr Y p)
              map_add' Y₁ Y₂ := by
                simp only [map_add, lp.coeFn_add, Pi.add_apply, mul_add]
                exact (hsum_val X Y₁).tsum_add (hsum_val X Y₂)
              map_smul' c Y := by
                simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
                have hmul : (fun p : ℕ × ℕ ↦ chi p * (B.repr X p * (c * B.repr Y p))) =
                    fun p : ℕ × ℕ ↦ c * (chi p * (B.repr X p * B.repr Y p)) :=
                  funext fun p ↦ by ring
                rw [hmul, tsum_mul_left] }
            ‖X‖ fun Y ↦ by
              have hbase := lp.summable_mul (p := 2) (q := 2)
                (by norm_num [Real.holderConjugate_iff]) (B.repr X) (B.repr Y)
              have hle := lp.tsum_mul_le_mul_norm' (p := 2) (q := 2)
                (by norm_num [Real.holderConjugate_iff]) (B.repr X) (B.repr Y)
              calc
                ‖∑' p : ℕ × ℕ, chi p * (B.repr X p * B.repr Y p)‖
                    ≤ ∑' p : ℕ × ℕ, ‖chi p * (B.repr X p * B.repr Y p)‖ :=
                      norm_tsum_le_tsum_norm (hsum_norm X Y)
                _ ≤ ∑' p : ℕ × ℕ, ‖B.repr X p‖ * ‖B.repr Y p‖ := by
                  refine (hsum_norm X Y).tsum_le_tsum (fun p ↦ ?_) hbase
                  rw [norm_mul, norm_mul]
                  calc
                    ‖chi p‖ * (‖B.repr X p‖ * ‖B.repr Y p‖)
                        ≤ 1 * (‖B.repr X p‖ * ‖B.repr Y p‖) := by gcongr; exact hchi_norm p
                    _ = ‖B.repr X p‖ * ‖B.repr Y p‖ := one_mul _
                _ ≤ ‖B.repr X‖ * ‖B.repr Y‖ := hle
                _ = ‖X‖ * ‖Y‖ := by rw [B.repr.norm_map, B.repr.norm_map]
        map_add' X₁ X₂ := by
          ext Y
          change ∑' p, chi p * (B.repr (X₁ + X₂) p * B.repr Y p) =
            (∑' p, chi p * (B.repr X₁ p * B.repr Y p)) +
              (∑' p, chi p * (B.repr X₂ p * B.repr Y p))
          simp only [map_add, lp.coeFn_add, Pi.add_apply, add_mul, mul_add]
          exact (hsum_val X₁ Y).tsum_add (hsum_val X₂ Y)
        map_smul' c X := by
          ext Y
          change ∑' p, chi p * (B.repr (c • X) p * B.repr Y p) =
            c * ∑' p, chi p * (B.repr X p * B.repr Y p)
          simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
          have hmul : (fun p : ℕ × ℕ ↦ chi p * (c * B.repr X p * B.repr Y p)) =
              fun p : ℕ × ℕ ↦ c * (chi p * (B.repr X p * B.repr Y p)) :=
            funext fun p ↦ by ring
          rw [hmul, tsum_mul_left] }
      1 fun X ↦ by
        rw [one_mul]
        exact LinearMap.mkContinuous_norm_le _ (norm_nonneg X) fun Y ↦ by
          have hbase := lp.summable_mul (p := 2) (q := 2)
            (by norm_num [Real.holderConjugate_iff]) (B.repr X) (B.repr Y)
          have hle := lp.tsum_mul_le_mul_norm' (p := 2) (q := 2)
            (by norm_num [Real.holderConjugate_iff]) (B.repr X) (B.repr Y)
          calc
            ‖∑' p : ℕ × ℕ, chi p * (B.repr X p * B.repr Y p)‖
                ≤ ∑' p : ℕ × ℕ, ‖chi p * (B.repr X p * B.repr Y p)‖ :=
                  norm_tsum_le_tsum_norm (hsum_norm X Y)
            _ ≤ ∑' p : ℕ × ℕ, ‖B.repr X p‖ * ‖B.repr Y p‖ := by
              refine (hsum_norm X Y).tsum_le_tsum (fun p ↦ ?_) hbase
              rw [norm_mul, norm_mul]
              calc
                ‖chi p‖ * (‖B.repr X p‖ * ‖B.repr Y p‖)
                    ≤ 1 * (‖B.repr X p‖ * ‖B.repr Y p‖) := by gcongr; exact hchi_norm p
                _ = ‖B.repr X p‖ * ‖B.repr Y p‖ := one_mul _
            _ ≤ ‖B.repr X‖ * ‖B.repr Y‖ := hle
            _ = ‖X‖ * ‖Y‖ := by rw [B.repr.norm_map, B.repr.norm_map]
  vartheta H F

theorem upperTriangleFunctional_matrixUnit (e : HilbertBasis ℕ ℂ H) (m n : ℕ) :
    upperTriangleFunctional e (pureTensor (matrixUnit e m n) (matrixUnit e m n)) =
      if m ≤ n then 1 else 0 := by
  classical
  simp only [upperTriangleFunctional, vartheta_apply_pureTensor, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  have hrep : ∀ p : ℕ × ℕ, (matrixUnitBasis e).repr (matrixUnit e m n) p =
      if p = (m, n) then 1 else 0 := fun p ↦ by
    have hr := (matrixUnitBasis e).repr_self (m, n)
    have hp := congrArg (fun v : ℓ²(ℕ × ℕ, ℂ) ↦ v p) hr
    simpa [HilbertSchmidtOp.matrixUnitHilbertBasis_apply, lp.single_apply, Pi.single_apply,
      eq_comm] using hp
  simp_rw [hrep]
  rw [tsum_eq_single (m, n)]
  · simp
  · intro p hp
    simp [hp]

/-- **Singh (2021) (cited in Theorem 3.9 of `arXiv:2108.13946`)**: For any separable
infinite-dimensional complex Hilbert space `H` with Hilbert basis `e : HilbertBasis ℕ ℂ H`, the
Banach algebra `ProjectiveHSSquare H = S₂(H) ⊗^γ S₂(H)` is **not** Arens regular. -/
theorem not_isArensRegular_projectiveHSSquare (e : HilbertBasis ℕ ℂ H) :
    ¬ IsArensRegular ℂ (ProjectiveHSSquare H) := by
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  let a : ℕ → ProjectiveHSSquare H := fun m ↦ pureTensor (matrixUnit e m 0) (matrixUnit e m 0)
  let b : ℕ → ProjectiveHSSquare H := fun n ↦ pureTensor (matrixUnit e 0 n) (matrixUnit e 0 n)
  have ha_norm : ∀ m, ‖inclusionInDoubleDual ℂ (ProjectiveHSSquare H) (a m)‖ ≤ 1 := fun m ↦ by
    calc
      ‖inclusionInDoubleDual ℂ (ProjectiveHSSquare H) (a m)‖
          ≤ ‖inclusionInDoubleDual ℂ (ProjectiveHSSquare H)‖ * ‖a m‖ :=
            (inclusionInDoubleDual ℂ (ProjectiveHSSquare H)).le_opNorm (a m)
      _ ≤ 1 * 1 := by
            gcongr
            · exact inclusionInDoubleDual_norm_le ℂ (ProjectiveHSSquare H)
            · exact le_of_eq (norm_pureTensor_matrixUnit e m 0 m 0)
      _ = 1 := one_mul 1
  have hb_norm : ∀ n, ‖inclusionInDoubleDual ℂ (ProjectiveHSSquare H) (b n)‖ ≤ 1 := fun n ↦ by
    calc
      ‖inclusionInDoubleDual ℂ (ProjectiveHSSquare H) (b n)‖
          ≤ ‖inclusionInDoubleDual ℂ (ProjectiveHSSquare H)‖ * ‖b n‖ :=
            (inclusionInDoubleDual ℂ (ProjectiveHSSquare H)).le_opNorm (b n)
      _ ≤ 1 * 1 := by
            gcongr
            · exact inclusionInDoubleDual_norm_le ℂ (ProjectiveHSSquare H)
            · exact le_of_eq (norm_pureTensor_matrixUnit e 0 n 0 n)
      _ = 1 := one_mul 1
  obtain ⟨α, ⟨-, hα⟩, -⟩ := exists_unique_weakDual_limit_of_norm_le U
    (fun m ↦ inclusionInDoubleDual ℂ (ProjectiveHSSquare H) (a m)) 1 ha_norm
  obtain ⟨β, ⟨-, hβ⟩, -⟩ := exists_unique_weakDual_limit_of_norm_le U
    (fun n ↦ inclusionInDoubleDual ℂ (ProjectiveHSSquare H) (b n)) 1 hb_norm
  let ω := upperTriangleFunctional e
  have hmul_val (m n : ℕ) : ω (a m * b n) = if m ≤ n then 1 else 0 := by
    have hprod : a m * b n = pureTensor (matrixUnit e m n) (matrixUnit e m n) := by
      simp [a, b]
    rw [hprod]
    exact upperTriangleFunctional_matrixUnit e m n
  -- First Arens product: (α □ β)(ω) = lim_{m → U} β(ω_{a m}) = 1.
  have hinner_box (m : ℕ) : β (dualRightAction ℂ (ProjectiveHSSquare H) ω (a m)) = 1 := by
    have h1 : Tendsto (fun n ↦ ω (a m * b n)) U
        (𝓝 (β (dualRightAction ℂ (ProjectiveHSSquare H) ω (a m)))) := by
      have hev :=
        ((WeakDual.eval_continuous (dualRightAction ℂ (ProjectiveHSSquare H) ω (a m))).tendsto
          (StrongDual.toWeakDual β)).comp hβ
      simpa [Function.comp_def, dual_def] using hev
    have h2 : Tendsto (fun n ↦ ω (a m * b n)) U (𝓝 1) := by
      refine (tendsto_const_nhds (x := (1 : ℂ))).congr' ?_
      have hev : ∀ᶠ n in (atTop : Filter ℕ), m ≤ n := Filter.eventually_ge_atTop m
      filter_upwards [hU hev] with n hn
      simp [hmul_val, hn]
    exact tendsto_nhds_unique h1 h2
  have hbox : TauCeti.arensMul ℂ (ProjectiveHSSquare H) α β ω = 1 := by
    have h1 := tendsto_eval_arensMul_of_tendsto_weakDual hα β ω
    simp_rw [hinner_box] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  -- Second Arens product: (α ◇ β)(ω) = lim_{n → U} α(_{b n} ω) = 0.
  have hinner_diamond (n : ℕ) : α (dualLeftAction ℂ (ProjectiveHSSquare H) (b n) ω) = 0 := by
    have h1 : Tendsto (fun m ↦ ω (a m * b n)) U
        (𝓝 (α (dualLeftAction ℂ (ProjectiveHSSquare H) (b n) ω))) := by
      have hev :=
        ((WeakDual.eval_continuous (dualLeftAction ℂ (ProjectiveHSSquare H) (b n) ω)).tendsto
          (StrongDual.toWeakDual α)).comp hα
      simpa [Function.comp_def, dual_def] using hev
    have h2 : Tendsto (fun m ↦ ω (a m * b n)) U (𝓝 0) := by
      refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
      have hev : ∀ᶠ m in (atTop : Filter ℕ), n + 1 ≤ m := Filter.eventually_ge_atTop (n + 1)
      filter_upwards [hU hev] with m hm
      have hnot : ¬ m ≤ n := by omega
      simp [hmul_val, hnot]
    exact tendsto_nhds_unique h1 h2
  have hdiamond : TauCeti.arensMulRev ℂ (ProjectiveHSSquare H) α β ω = 0 := by
    have h1 := tendsto_eval_arensMulRev_right_of_tendsto_weakDual hβ α ω
    simp_rw [hinner_diamond] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  intro hreg
  have heq := congrArg (fun φ ↦ φ ω) (hreg α β)
  rw [hbox, hdiamond] at heq
  exact one_ne_zero heq

end NonArensRegular

end Papers.arxiv_2108_13946
