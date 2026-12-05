module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Ryba,
   "Kronecker Comultiplication of Stable Characters and Restriction From S_{mn} to S_m x S_n",
   arXiv:2112.01456, https://arxiv.org/abs/2112.01456. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Papers.arxiv_2112_01456.KroneckerRestriction
public import Papers.arxiv_2112_01456.MurnaghanStability
public import Papers.arxiv_2112_01456.SchurRowTransition

import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

/-!
# Two-Row Stability of Kronecker Comultiplication and Restriction Multiplicities

Formalization of Theorem 5.3 and Corollary 5.4 from Section 5 of
Christopher Ryba, *Kronecker Comultiplication of Stable Characters and Restriction From $S_{mn}$
to $S_m \times S_n$* (`arXiv:2112.01456`):

1. **Two-row prepended partitions** (`kron_comult.tex`, lines 86, 482, 588):
   `twoRowPrepend`, `twoRowPrependPartition` formalize $\rho[r][s] = (s - r, r - |\rho|, \rho)$.
2. **Theorem 5.3 (`kron_comult.tex`, lines 543–580)**:
   `kronComulPrependRowCoeff lam mu nu a b n` ($R_{\mu[n-a], \nu[n-b]}^{\lambda[n]}$) stabilizes
   for $n \ge \mathrm{twoRowStabilityThreshold}(\lambda, \mu, \nu, a, b)$ to the explicit finite sum
   `twoRowKronComulLimit lam mu nu a b` (`kronComulPrependRowCoeff_eq_limit_of_le`,
   `tendsto_kronComulPrependRowCoeff`).
3. **Corollary 5.4 (`kron_comult.tex`, lines 583–589)**:
   `twoRowRestrictionMult` formalizes the restriction multiplicity
   $\dim_{\mathbb{C}} \mathrm{Hom}_{S_p \times S_q}(S^{\mu[n-a][p]} \boxtimes S^{\nu[n-b][q]},
   \mathrm{Res}_{S_p \times S_q}^{S_{pq}}(S^{\lambda[n][pq]}))$, proving eventual constancy for
   $p, q \ge 2n$ and iterated convergence as $p, q \to \infty$ followed by $n \to \infty$
   (`twoRowRestrictionMult_eq_limit_of_le`, `tendsto_twoRowRestrictionMult_inner`,
   `tendsto_twoRowRestrictionMult_iterated`).
4. **Intended-domain sanity checks**: concrete evaluations on $\lambda = \mu = \nu = \emptyset$,
   $a = b = 0$, $p = q = 2$ (`twoRowKronComulLimit_bot_bot_bot_zero_zero`,
   `twoRowRestrictionMult_bot_bot_bot_two_two`).

## Main declarations

- `Papers.arxiv_2112_01456.twoRowPrepend`,
  `Papers.arxiv_2112_01456.twoRowPrependPartition`: iterated two-row prepending $\rho[r][s]$.
- `Papers.arxiv_2112_01456.kronComulPrependRowCoeff`,
  `Papers.arxiv_2112_01456.twoRowKronComulLimit`,
  `Papers.arxiv_2112_01456.twoRowStabilityThreshold`,
  `Papers.arxiv_2112_01456.kronComulPrependRowCoeff_eq_limit_of_le`,
  `Papers.arxiv_2112_01456.tendsto_kronComulPrependRowCoeff`,
  `Papers.arxiv_2112_01456.exists_tendsto_kronComulPrependRowCoeff` (Theorem 5.3).
- `Papers.arxiv_2112_01456.twoRowRestrictionMult`,
  `Papers.arxiv_2112_01456.twoRowRestrictionMult_eq_kronComulPrependRowCoeff_of_le`,
  `Papers.arxiv_2112_01456.twoRowRestrictionMult_eq_limit_of_le`,
  `Papers.arxiv_2112_01456.tendsto_twoRowRestrictionMult_inner`,
  `Papers.arxiv_2112_01456.tendsto_twoRowRestrictionMult_iterated`,
  `Papers.arxiv_2112_01456.exists_iterated_limit_twoRowRestrictionMult` (Corollary 5.4).

## Source correspondence

- Section 1 & Section 5 two-row notation (`kron_comult.tex`, lines 86, 482, 588):
  `twoRowPrepend`, `twoRowPrependPartition`, `rowLen_zero_twoRowPrepend`,
  `rowLen_one_twoRowPrepend`, `rowLen_add_two_twoRowPrepend`.
- Theorem 5.3 (`kron_comult.tex`, lines 543–580):
  `kronComulPrependRowCoeff`, `twoRowKronComulLimit`, `twoRowStabilityThreshold`,
  `kronComulPrependRowCoeff_eq_sum`, `kronComulPrependRowCoeff_eq_limit_of_le`,
  `tendsto_kronComulPrependRowCoeff`, `exists_tendsto_kronComulPrependRowCoeff`.
- Corollary 5.4 (`kron_comult.tex`, lines 583–589):
  `twoRowRestrictionMult`, `twoRowRestrictionMult_eq_kronComulPrependRowCoeff_of_le`,
  `twoRowRestrictionMult_eq_limit_of_le`, `tendsto_twoRowRestrictionMult_inner`,
  `tendsto_twoRowRestrictionMult_iterated`, `exists_iterated_limit_twoRowRestrictionMult`.

## Formalization Notes

- In `kron_comult.tex` line 566 (proof of Theorem 5.3), the sum writes $\sum_\mu$ and $\sum_\nu$
  inside the right-hand side for fixed outer partitions $\mu, \nu$; those inner summation symbols
  are redundant (`kronComulPrependRowCoeff_eq_sum`).
-/

public section

namespace Papers.arxiv_2112_01456

open CategoryTheory DirectSum Filter Finset MvPolynomial TauCeti TauCeti.SymmetricFunction
open TensorProduct YoungDiagram

/-! ### 1. Two-row prepended partitions $\rho[r][s] = (s - r, r - |\rho|, \rho)$ -/

section TwoRowPrepend

/-- Iterated two-row prepended Young diagram $\rho[r][s] = (s - r, r - |\rho|, \rho)$
(`kron_comult.tex`, line 86). -/
def twoRowPrepend (ρ : YoungDiagram) (r s : ℕ) (hr : CanPrependRow ρ r)
    (hs : CanPrependRow (prependRow ρ r hr) s) : YoungDiagram :=
  prependRow (prependRow ρ r hr) s hs

/-- Iterated two-row prepended partition $\rho[r][s] \vdash s$ (`kron_comult.tex`, line 588). -/
def twoRowPrependPartition (ρ : YoungDiagram) (r s : ℕ) (hr : CanPrependRow ρ r)
    (hs : CanPrependRow (prependRow ρ r hr) s) : s.Partition :=
  prependRowPartition (prependRow ρ r hr) s hs

/-- Row $0$ of $\rho[r][s]$ has length $s - r$. -/
@[simp, grind =] theorem rowLen_zero_twoRowPrepend (ρ : YoungDiagram) (r s : ℕ)
    (hr : CanPrependRow ρ r) (hs : CanPrependRow (prependRow ρ r hr) s) :
    (twoRowPrepend ρ r s hr hs).rowLen 0 = s - r := by
  rw [twoRowPrepend, rowLen_zero_prependRow, card_prependRow]

/-- Row $1$ of $\rho[r][s]$ has length $r - |\rho|$. -/
@[simp, grind =] theorem rowLen_one_twoRowPrepend (ρ : YoungDiagram) (r s : ℕ)
    (hr : CanPrependRow ρ r) (hs : CanPrependRow (prependRow ρ r hr) s) :
    (twoRowPrepend ρ r s hr hs).rowLen 1 = r - ρ.card := by
  rw [twoRowPrepend, rowLen_succ_prependRow, rowLen_zero_prependRow]

/-- Row $i + 2$ of $\rho[r][s]$ has length $\rho_i$. -/
@[simp, grind =] theorem rowLen_add_two_twoRowPrepend (ρ : YoungDiagram) (r s : ℕ)
    (hr : CanPrependRow ρ r) (hs : CanPrependRow (prependRow ρ r hr) s) (i : ℕ) :
    (twoRowPrepend ρ r s hr hs).rowLen (i + 2) = ρ.rowLen i := by
  rw [twoRowPrepend, rowLen_succ_prependRow, rowLen_succ_prependRow]

/-- If $2|\rho| \le r$ and $2r \le s$, then $\rho[r][s]$ is a valid Young diagram of size $s$. -/
theorem canPrependRow_prependRow_of_two_mul_le {ρ : YoungDiagram} {r s : ℕ}
    (hr : 2 * ρ.card ≤ r) (hs : 2 * r ≤ s) :
    CanPrependRow (prependRow ρ r (canPrependRow_of_two_mul_le hr)) s := by
  rw [canPrependRow_def, card_prependRow, rowLen_zero_prependRow]; omega

end TwoRowPrepend

/-! ### 2. Theorem 5.3: Two-row stability of $R_{\mu[n - a], \nu[n - b]}^{\lambda[n]}$ -/

section RStabilityTheorem

/-- Row-prepended Kronecker comultiplication structure constant
$R_{\mu[n - a], \nu[n - b]}^{\lambda[n]}$ (`kron_comult.tex`, line 546), defined as `0` when any
of $\lambda[n]$, $\mu[n - a]$, or $\nu[n - b]$ is undefined. -/
noncomputable def kronComulPrependRowCoeff (lam mu nu : YoungDiagram) (a b : ℤ) (n : ℕ) : ℤ :=
  if hlam : CanPrependRow lam n then
    if _ : 0 ≤ (n : ℤ) - a then
      if hmu : CanPrependRow mu ((n : ℤ) - a).toNat then
        if _ : 0 ≤ (n : ℤ) - b then
          if hnu : CanPrependRow nu ((n : ℤ) - b).toNat then
            kronComulCoeff
              (prependRowPartition lam n hlam)
              (prependRowPartition mu ((n : ℤ) - a).toNat hmu)
              (prependRowPartition nu ((n : ℤ) - b).toNat hnu)
          else 0
        else 0
      else 0
    else 0
  else 0

/-- Definitional expansion of `kronComulPrependRowCoeff`. -/
theorem kronComulPrependRowCoeff_def (lam mu nu : YoungDiagram) (a b : ℤ) (n : ℕ) :
    kronComulPrependRowCoeff lam mu nu a b n =
      if hlam : CanPrependRow lam n then
        if _ : 0 ≤ (n : ℤ) - a then
          if hmu : CanPrependRow mu ((n : ℤ) - a).toNat then
            if _ : 0 ≤ (n : ℤ) - b then
              if hnu : CanPrependRow nu ((n : ℤ) - b).toNat then
                kronComulCoeff
                  (prependRowPartition lam n hlam)
                  (prependRowPartition mu ((n : ℤ) - a).toNat hmu)
                  (prependRowPartition nu ((n : ℤ) - b).toNat hnu)
              else 0
            else 0
          else 0
        else 0
      else 0 := (rfl)

/-- Explicit stabilization threshold $N_0(\lambda, \mu, \nu, a, b)$ beyond which
$R_{\mu[n - a], \nu[n - b]}^{\lambda[n]}$ attains its limiting value (`kron_comult.tex`,
lines 568–579). -/
def twoRowStabilityThreshold (lam mu nu : YoungDiagram) (a b : ℤ) : ℕ :=
  let rMax := lam.card + 2 * min a.toNat b.toNat
  let sMax := mu.card + 2 * a.toNat
  let tMax := nu.card + 2 * b.toNat
  2 * (rMax + sMax + tMax) + 7 * (a.natAbs + b.natAbs) + 1

/-- Limiting value $\lim_{n \to \infty} R_{\mu[n - a], \nu[n - b]}^{\lambda[n]} \in \mathbb{Z}$
(`kron_comult.tex`, line 577). -/
noncomputable def twoRowKronComulLimit (lam mu nu : YoungDiagram) (a b : ℤ) : ℤ :=
  if _ : 0 ≤ a ∧ 0 ≤ b then
    ∑ i ∈ Finset.range (min a.toNat b.toNat + 1),
      ∑ rho ∈ diagramsOfCardLE (lam.card + 2 * i),
        ∑ sigma ∈ diagramsOfCardLE (mu.card + 2 * (a.toNat - i)),
          ∑ tau ∈ diagramsOfCardLE (nu.card + 2 * (b.toNat - i)),
            stableToSchurRowLimitInt lam rho (i : ℤ) *
              reducedKroneckerCoeff (shapePartition sigma) (shapePartition tau)
                (shapePartition rho) *
              schurToStableRowLimitInt sigma mu (a - (i : ℤ)) *
              schurToStableRowLimitInt tau nu (b - (i : ℤ))
  else 0

/-- Definitional expansion of `twoRowKronComulLimit`. -/
theorem twoRowKronComulLimit_def (lam mu nu : YoungDiagram) (a b : ℤ) :
    twoRowKronComulLimit lam mu nu a b =
      if _ : 0 ≤ a ∧ 0 ≤ b then
        ∑ i ∈ Finset.range (min a.toNat b.toNat + 1),
          ∑ rho ∈ diagramsOfCardLE (lam.card + 2 * i),
            ∑ sigma ∈ diagramsOfCardLE (mu.card + 2 * (a.toNat - i)),
              ∑ tau ∈ diagramsOfCardLE (nu.card + 2 * (b.toNat - i)),
                stableToSchurRowLimitInt lam rho (i : ℤ) *
                  reducedKroneckerCoeff (shapePartition sigma) (shapePartition tau)
                    (shapePartition rho) *
                  schurToStableRowLimitInt sigma mu (a - (i : ℤ)) *
                  schurToStableRowLimitInt tau nu (b - (i : ℤ))
      else 0 := (rfl)

private theorem sum_partition_eq_diagramsOfCardLE {m : ℕ} {M : Type*} [AddCommMonoid M]
    (f : m.Partition → M) :
    (∑ p : m.Partition, f p) = ∑ γ ∈ diagramsOfCardLE m,
      if hγ : CanPrependRow γ m then f (prependRowPartition γ m hγ) else 0 := by
  classical
  have hf : ∑ γ ∈ diagramsOfCardLE m,
      (if hγ : CanPrependRow γ m then f (prependRowPartition γ m hγ) else 0) =
      ∑ γ ∈ (diagramsOfCardLE m).filter (fun γ ↦ CanPrependRow γ m),
        if hγ : CanPrependRow γ m then f (prependRowPartition γ m hγ) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    split_ifs <;> rfl
  rw [hf]
  refine Finset.sum_bij (fun p _ ↦ dropTopRow (ofPartition p))
    (fun p _ ↦ Finset.mem_filter.mpr ⟨mem_diagramsOfCardLE.mpr (by
      have h := card_dropTopRow_add_rowLen_zero (ofPartition p)
      rw [card_ofPartition] at h; omega),
      by have h := canPrependRow_dropTopRow (ofPartition p); rwa [card_ofPartition] at h⟩)
    (fun p₁ _ p₂ _ heq ↦ by
      have hc₁ : (ofPartition p₁).card = m := card_ofPartition p₁
      have hc₂ : (ofPartition p₂).card = m := card_ofPartition p₂
      exact YoungDiagram.ofPartition_injective (rowLen_injective (funext fun k ↦ by
        cases k with
        | zero =>
          have h1 := card_dropTopRow_add_rowLen_zero (ofPartition p₁)
          have h2 := card_dropTopRow_add_rowLen_zero (ofPartition p₂)
          have hcard := congrArg YoungDiagram.card heq
          omega
        | succ i =>
          have hrow := congrArg (fun γ ↦ γ.rowLen i) heq
          simpa only [rowLen_dropTopRow] using hrow)))
    (fun γ hγ ↦ by
      obtain ⟨_, hprep⟩ := Finset.mem_filter.mp hγ
      refine ⟨prependRowPartition γ m hprep, Finset.mem_univ _, ?_⟩
      rw [ofPartition_prependRowPartition, dropTopRow_prependRow])
    (fun p _ ↦ by
      have hprep : CanPrependRow (dropTopRow (ofPartition p)) m := by
        have h := canPrependRow_dropTopRow (ofPartition p); rwa [card_ofPartition] at h
      rw [dite_eq_left hprep]
      congr 1; apply YoungDiagram.ofPartition_injective
      rw [ofPartition_prependRowPartition]
      have hcard : (ofPartition p).card = m := card_ofPartition p
      exact rowLen_injective (funext fun k ↦ by
        cases k with
        | zero =>
          rw [rowLen_zero_prependRow]
          have h := card_dropTopRow_add_rowLen_zero (ofPartition p)
          rw [card_ofPartition] at h; omega
        | succ i => rw [rowLen_succ_prependRow, rowLen_dropTopRow]))

private theorem repr_kronComul_stableCharSymm_tmul_stableCharSymm
    {d a b : ℕ} (lam : d.Partition) (mu : a.Partition) (nu : b.Partition) :
    (((stableCharSymmBasis ℚ).tensorProduct (stableCharSymmBasis ℚ)).repr
      (kroneckerComul ℚ (stableCharSymm ℚ lam))) (⟨a, mu⟩, ⟨b, nu⟩) =
      (kronComulCoeff lam mu nu : ℚ) := by
  classical
  have h1 := congrArg (fun w : SymmetricFunction ℚ ⊗[ℚ] SymmetricFunction ℚ ↦
    (((stableCharSymmBasis ℚ).tensorProduct (stableCharSymmBasis ℚ)).repr w) (⟨a, mu⟩, ⟨b, nu⟩))
    (kroneckerComul_stableCharSymm_eq_sum lam)
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at h1
  rw [h1]
  by_cases ha : a ≤ d
  · by_cases hb : b ≤ d
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single mu]
          · rw [Finset.sum_eq_single nu]
            · have hbasis : stableCharSymm ℚ mu ⊗ₜ[ℚ] stableCharSymm ℚ nu =
                  ((stableCharSymmBasis ℚ).tensorProduct (stableCharSymmBasis ℚ))
                    (⟨a, mu⟩, ⟨b, nu⟩) := by
                simp [Module.Basis.tensorProduct_apply, stableCharSymmBasis_apply]
              rw [hbasis, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
            · intro nu' _ hne
              have hbasis : stableCharSymm ℚ mu ⊗ₜ[ℚ] stableCharSymm ℚ nu' =
                  ((stableCharSymmBasis ℚ).tensorProduct (stableCharSymmBasis ℚ))
                    (⟨a, mu⟩, ⟨b, nu'⟩) := by
                simp [Module.Basis.tensorProduct_apply, stableCharSymmBasis_apply]
              rw [hbasis, Module.Basis.repr_self, Finsupp.single_eq_of_ne
                (by simp [hne.symm]), mul_zero]
            · intro hnot; exact absurd (Finset.mem_univ nu) hnot
          · intro mu' _ hne; refine Finset.sum_eq_zero fun nu' _ ↦ ?_
            have hbasis : stableCharSymm ℚ mu' ⊗ₜ[ℚ] stableCharSymm ℚ nu' =
                ((stableCharSymmBasis ℚ).tensorProduct (stableCharSymmBasis ℚ))
                  (⟨a, mu'⟩, ⟨b, nu'⟩) := by
              simp [Module.Basis.tensorProduct_apply, stableCharSymmBasis_apply]
            rw [hbasis, Module.Basis.repr_self, Finsupp.single_eq_of_ne
              (by simp [hne.symm]), mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ mu) hnot
        · intro b' _ hb'; refine Finset.sum_eq_zero fun mu' _ ↦ Finset.sum_eq_zero fun nu' _ ↦ ?_
          have hbasis : stableCharSymm ℚ mu' ⊗ₜ[ℚ] stableCharSymm ℚ nu' =
              ((stableCharSymmBasis ℚ).tensorProduct (stableCharSymmBasis ℚ))
                (⟨a, mu'⟩, ⟨b', nu'⟩) := by
            simp [Module.Basis.tensorProduct_apply, stableCharSymmBasis_apply]
          rw [hbasis, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne (by simp [hb'.symm]), mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hb)) hnot
      · intro a' _ ha'; refine Finset.sum_eq_zero fun b' _ ↦
          Finset.sum_eq_zero fun mu' _ ↦ Finset.sum_eq_zero fun nu' _ ↦ ?_
        have hbasis : stableCharSymm ℚ mu' ⊗ₜ[ℚ] stableCharSymm ℚ nu' =
            ((stableCharSymmBasis ℚ).tensorProduct (stableCharSymmBasis ℚ))
              (⟨a', mu'⟩, ⟨b', nu'⟩) := by
          simp [Module.Basis.tensorProduct_apply, stableCharSymmBasis_apply]
        rw [hbasis, Module.Basis.repr_self, Finsupp.single_eq_of_ne (by simp [ha'.symm]), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)) hnot
    · rw [kronComulCoeff_eq_zero_of_lt_right lam mu nu (not_le.mp hb), Int.cast_zero]
      refine Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun b' hb' ↦
        Finset.sum_eq_zero fun mu' _ ↦ Finset.sum_eq_zero fun nu' _ ↦ ?_
      have hb'_le : b' ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb')
      have hbasis : stableCharSymm ℚ mu' ⊗ₜ[ℚ] stableCharSymm ℚ nu' =
          ((stableCharSymmBasis ℚ).tensorProduct (stableCharSymmBasis ℚ))
            (⟨a', mu'⟩, ⟨b', nu'⟩) := by
        simp [Module.Basis.tensorProduct_apply, stableCharSymmBasis_apply]
      rw [hbasis, Module.Basis.repr_self, Finsupp.single_eq_of_ne (by
        intro hpair; simp only [Prod.mk.injEq, Sigma.mk.injEq] at hpair; omega), mul_zero]
  · rw [kronComulCoeff_eq_zero_of_lt_left lam mu nu (not_le.mp ha), Int.cast_zero]
    refine Finset.sum_eq_zero fun a' ha' ↦ Finset.sum_eq_zero fun b' _ ↦
      Finset.sum_eq_zero fun mu' _ ↦ Finset.sum_eq_zero fun nu' _ ↦ ?_
    have ha'_le : a' ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha')
    have hbasis : stableCharSymm ℚ mu' ⊗ₜ[ℚ] stableCharSymm ℚ nu' =
        ((stableCharSymmBasis ℚ).tensorProduct (stableCharSymmBasis ℚ))
          (⟨a', mu'⟩, ⟨b', nu'⟩) := by
      simp [Module.Basis.tensorProduct_apply, stableCharSymmBasis_apply]
    rw [hbasis, Module.Basis.repr_self, Finsupp.single_eq_of_ne (by
      intro hpair; simp only [Prod.mk.injEq, Sigma.mk.injEq] at hpair; omega), mul_zero]

/-- **Basis-transition expansion of $R_{\mu[n - a], \nu[n - b]}^{\lambda[n]}$**
(`kron_comult.tex`, line 566): whenever $\lambda[n]$, $\mu[n - a]$, and $\nu[n - b]$ are
defined, $R_{\mu[n - a], \nu[n - b]}^{\lambda[n]}$ expands as a sum over $i, \rho, \sigma, \tau$
of $M_{\lambda, \rho}^{(i)}(n) \, k_{\sigma[n - i], \tau[n - i]}^{\rho[n - i]} \,
N_{\sigma, \mu}^{(a - i)}(n - i) \, N_{\tau, \nu}^{(b - i)}(n - i)$. -/
theorem kronComulPrependRowCoeff_eq_sum (lam mu nu : YoungDiagram) (a b : ℤ) (n : ℕ)
    (hlam : CanPrependRow lam n) (hna : 0 ≤ (n : ℤ) - a)
    (hmu : CanPrependRow mu ((n : ℤ) - a).toNat) (hnb : 0 ≤ (n : ℤ) - b)
    (hnu : CanPrependRow nu ((n : ℤ) - b).toNat) :
    (kronComulPrependRowCoeff lam mu nu a b n : ℚ) =
      if _ : 0 ≤ a ∧ 0 ≤ b then
        ∑ i ∈ Finset.range (min a.toNat b.toNat + 1),
          if _ : i ≤ n then
            ∑ rho ∈ diagramsOfCardLE (n - i), ∑ sigma ∈ diagramsOfCardLE (n - i),
              ∑ tau ∈ diagramsOfCardLE (n - i),
                if hrho : CanPrependRow rho (n - i) then
                  if hsigma : CanPrependRow sigma (n - i) then
                    if htau : CanPrependRow tau (n - i) then
                      stableToSchurRowCoeff lam rho (i : ℤ) n *
                        (spechtKroneckerCoeff
                          (prependRowPartition sigma (n - i) hsigma)
                          (prependRowPartition tau (n - i) htau)
                          (prependRowPartition rho (n - i) hrho) : ℚ) *
                        schurToStableRowCoeff sigma mu (a - (i : ℤ)) (n - i) *
                        schurToStableRowCoeff tau nu (b - (i : ℤ)) (n - i)
                    else 0
                  else 0
                else 0
          else 0
      else 0 := by
  classical
  rw [kronComulPrependRowCoeff_def, dite_eq_left hlam, dite_eq_left hna, dite_eq_left hmu,
    dite_eq_left hnb, dite_eq_left hnu,
    ← repr_kronComul_stableCharSymm_tmul_stableCharSymm]
  let B2 := (stableCharSymmBasis ℚ).tensorProduct (stableCharSymmBasis ℚ)
  let n₁ := ((n : ℤ) - a).toNat
  let n₂ := ((n : ℤ) - b).toNat
  change (B2.repr (kroneckerComul ℚ (stableCharSymm ℚ (prependRowPartition lam n hlam))))
      (⟨n₁, prependRowPartition mu n₁ hmu⟩, ⟨n₂, prependRowPartition nu n₂ hnu⟩) = _
  have hn₁_eq : (n₁ : ℤ) = (n : ℤ) - a := Int.toNat_of_nonneg hna
  have hn₂_eq : (n₂ : ℤ) = (n : ℤ) - b := Int.toNat_of_nonneg hnb
  rw [stableCharSymm_prependRowPartition_eq_sum hlam, map_sum]
  simp only [map_sum, Finsupp.finsetSum_apply]
  have hterm_i : ∀ i ∈ Finset.range (n + 1),
      (∑ rho ∈ diagramsOfCardLE (n - i),
        (B2.repr (kroneckerComul ℚ (if hrho : CanPrependRow rho (n - i) then
          stableToSchurRowCoeff lam rho (i : ℤ) n •
            DirectSum.of _ (n - i) (stableSchur ℚ (prependRowPartition rho (n - i) hrho))
        else 0)))
        (⟨n₁, prependRowPartition mu n₁ hmu⟩, ⟨n₂, prependRowPartition nu n₂ hnu⟩)) =
      if 0 ≤ a - (i : ℤ) ∧ 0 ≤ b - (i : ℤ) then
        ∑ rho ∈ diagramsOfCardLE (n - i), ∑ sigma ∈ diagramsOfCardLE (n - i),
          ∑ tau ∈ diagramsOfCardLE (n - i),
            if hrho : CanPrependRow rho (n - i) then
              if hsigma : CanPrependRow sigma (n - i) then
                if htau : CanPrependRow tau (n - i) then
                  stableToSchurRowCoeff lam rho (i : ℤ) n *
                    (spechtKroneckerCoeff
                      (prependRowPartition sigma (n - i) hsigma)
                      (prependRowPartition tau (n - i) htau)
                      (prependRowPartition rho (n - i) hrho) : ℚ) *
                    schurToStableRowCoeff sigma mu (a - (i : ℤ)) (n - i) *
                    schurToStableRowCoeff tau nu (b - (i : ℤ)) (n - i)
                else 0
              else 0
            else 0
      else 0 := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hrho_step : ∀ rho ∈ diagramsOfCardLE (n - i),
        (B2.repr (kroneckerComul ℚ (if hrho : CanPrependRow rho (n - i) then
          stableToSchurRowCoeff lam rho (i : ℤ) n •
            DirectSum.of _ (n - i) (stableSchur ℚ (prependRowPartition rho (n - i) hrho))
        else 0)))
          (⟨n₁, prependRowPartition mu n₁ hmu⟩, ⟨n₂, prependRowPartition nu n₂ hnu⟩) =
        if 0 ≤ a - (i : ℤ) ∧ 0 ≤ b - (i : ℤ) then
          ∑ sigma ∈ diagramsOfCardLE (n - i), ∑ tau ∈ diagramsOfCardLE (n - i),
            if hrho : CanPrependRow rho (n - i) then
              if hsigma : CanPrependRow sigma (n - i) then
                if htau : CanPrependRow tau (n - i) then
                  stableToSchurRowCoeff lam rho (i : ℤ) n *
                    (spechtKroneckerCoeff
                      (prependRowPartition sigma (n - i) hsigma)
                      (prependRowPartition tau (n - i) htau)
                      (prependRowPartition rho (n - i) hrho) : ℚ) *
                    schurToStableRowCoeff sigma mu (a - (i : ℤ)) (n - i) *
                    schurToStableRowCoeff tau nu (b - (i : ℤ)) (n - i)
                else 0
              else 0
            else 0
        else 0 := by
      intro rho _
      by_cases hrho : CanPrependRow rho (n - i)
      · simp only [hrho, ↓reduceDIte, map_smul, kroneckerComul_of_stableSchur,
          Finsupp.smul_apply, smul_eq_mul]
        have hsum1 := sum_partition_eq_diagramsOfCardLE (m := n - i)
          (f := fun σ' : (n - i).Partition ↦
            ∑ τ' : (n - i).Partition, (spechtKroneckerCoeff σ' τ'
              (prependRowPartition rho (n - i) hrho) : ℚ) •
              ((DirectSum.of (fun j ↦ stableSymmetricSubmodule ℚ j) (n - i)
                  (stableSchur ℚ σ')) ⊗ₜ[ℚ]
                (DirectSum.of (fun j ↦ stableSymmetricSubmodule ℚ j) (n - i)
                  (stableSchur ℚ τ'))))
        rw [hsum1]
        simp only [map_sum, Finsupp.finsetSum_apply]
        have hsig_step : ∀ sigma ∈ diagramsOfCardLE (n - i),
            (B2.repr (if hsigma : CanPrependRow sigma (n - i) then
              ∑ τ' : (n - i).Partition, (spechtKroneckerCoeff
                (prependRowPartition sigma (n - i) hsigma) τ'
                (prependRowPartition rho (n - i) hrho) : ℚ) •
                (DirectSum.of _ (n - i) (stableSchur ℚ
                  (prependRowPartition sigma (n - i) hsigma)) ⊗ₜ[ℚ]
                  DirectSum.of _ (n - i) (stableSchur ℚ τ'))
            else 0))
              (⟨n₁, prependRowPartition mu n₁ hmu⟩, ⟨n₂, prependRowPartition nu n₂ hnu⟩) =
            if 0 ≤ a - (i : ℤ) ∧ 0 ≤ b - (i : ℤ) then
              ∑ tau ∈ diagramsOfCardLE (n - i),
                if hsigma : CanPrependRow sigma (n - i) then
                  if htau : CanPrependRow tau (n - i) then
                    (spechtKroneckerCoeff
                      (prependRowPartition sigma (n - i) hsigma)
                      (prependRowPartition tau (n - i) htau)
                      (prependRowPartition rho (n - i) hrho) : ℚ) *
                      schurToStableRowCoeff sigma mu (a - (i : ℤ)) (n - i) *
                      schurToStableRowCoeff tau nu (b - (i : ℤ)) (n - i)
                  else 0
                else 0
            else 0 := by
          intro sigma _
          by_cases hsigma : CanPrependRow sigma (n - i)
          · simp only [hsigma, ↓reduceDIte]
            have hsum2 := sum_partition_eq_diagramsOfCardLE (m := n - i)
              (f := fun τ' : (n - i).Partition ↦
                (spechtKroneckerCoeff (prependRowPartition sigma (n - i) hsigma) τ'
                  (prependRowPartition rho (n - i) hrho) : ℚ) •
                  ((DirectSum.of (fun j ↦ stableSymmetricSubmodule ℚ j) (n - i)
                      (stableSchur ℚ (prependRowPartition sigma (n - i) hsigma))) ⊗ₜ[ℚ]
                    (DirectSum.of (fun j ↦ stableSymmetricSubmodule ℚ j) (n - i)
                      (stableSchur ℚ τ'))))
            rw [hsum2]
            simp only [map_sum, Finsupp.finsetSum_apply]
            have htau_step : ∀ tau ∈ diagramsOfCardLE (n - i),
                (B2.repr (if htau : CanPrependRow tau (n - i) then
                  (spechtKroneckerCoeff (prependRowPartition sigma (n - i) hsigma)
                    (prependRowPartition tau (n - i) htau)
                    (prependRowPartition rho (n - i) hrho) : ℚ) •
                    (DirectSum.of _ (n - i) (stableSchur ℚ
                      (prependRowPartition sigma (n - i) hsigma)) ⊗ₜ[ℚ]
                      DirectSum.of _ (n - i) (stableSchur ℚ
                        (prependRowPartition tau (n - i) htau)))
                else 0))
                  (⟨n₁, prependRowPartition mu n₁ hmu⟩, ⟨n₂, prependRowPartition nu n₂ hnu⟩) =
                if 0 ≤ a - (i : ℤ) ∧ 0 ≤ b - (i : ℤ) then
                  if htau : CanPrependRow tau (n - i) then
                    (spechtKroneckerCoeff
                      (prependRowPartition sigma (n - i) hsigma)
                      (prependRowPartition tau (n - i) htau)
                      (prependRowPartition rho (n - i) hrho) : ℚ) *
                      schurToStableRowCoeff sigma mu (a - (i : ℤ)) (n - i) *
                      schurToStableRowCoeff tau nu (b - (i : ℤ)) (n - i)
                  else 0
                else 0 := by
              intro tau _
              by_cases htau : CanPrependRow tau (n - i)
              · simp only [htau, ↓reduceDIte, map_smul, Finsupp.smul_apply, smul_eq_mul]
                rw [stableSchur_prependRowPartition_eq_sum hsigma,
                  stableSchur_prependRowPartition_eq_sum htau]
                simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
                  Finsupp.finsetSum_apply]
                have hpair : ∀ j₂ ∈ Finset.range (n - i + 1),
                    ∀ ν' ∈ diagramsOfCardLE (n - i - j₂), ∀ j₁ ∈ Finset.range (n - i + 1),
                    ∀ μ' ∈ diagramsOfCardLE (n - i - j₁),
                    (B2.repr ((if hμ' : CanPrependRow μ' (n - i - j₁) then
                        schurToStableRowCoeff sigma μ' (j₁ : ℤ) (n - i) •
                          stableCharSymm ℚ (prependRowPartition μ' (n - i - j₁) hμ')
                      else 0) ⊗ₜ[ℚ]
                      (if hν' : CanPrependRow ν' (n - i - j₂) then
                        schurToStableRowCoeff tau ν' (j₂ : ℤ) (n - i) •
                          stableCharSymm ℚ (prependRowPartition ν' (n - i - j₂) hν')
                      else 0)))
                      (⟨n₁, prependRowPartition mu n₁ hmu⟩,
                        ⟨n₂, prependRowPartition nu n₂ hnu⟩) =
                    if (n - i - j₁ = n₁ ∧ μ' = mu) ∧ (n - i - j₂ = n₂ ∧ ν' = nu) then
                      schurToStableRowCoeff sigma mu (j₁ : ℤ) (n - i) *
                        schurToStableRowCoeff tau nu (j₂ : ℤ) (n - i)
                    else 0 := by
                  intro j₂ _ ν' _ j₁ _ μ' _
                  by_cases hμ' : CanPrependRow μ' (n - i - j₁)
                  · by_cases hν' : CanPrependRow ν' (n - i - j₂)
                    · simp only [hμ', hν', ↓reduceDIte, TensorProduct.smul_tmul',
                        TensorProduct.tmul_smul]
                      have hbasis : (schurToStableRowCoeff tau ν' (j₂ : ℤ) (n - i) •
                          (schurToStableRowCoeff sigma μ' (j₁ : ℤ) (n - i) •
                            stableCharSymm ℚ (prependRowPartition μ' (n - i - j₁) hμ'))) ⊗ₜ[ℚ]
                          stableCharSymm ℚ (prependRowPartition ν' (n - i - j₂) hν') =
                          (schurToStableRowCoeff sigma μ' (j₁ : ℤ) (n - i) *
                            schurToStableRowCoeff tau ν' (j₂ : ℤ) (n - i)) •
                            B2 (⟨n - i - j₁, prependRowPartition μ' (n - i - j₁) hμ'⟩,
                              ⟨n - i - j₂, prependRowPartition ν' (n - i - j₂) hν'⟩) := by
                        have hs1 : (schurToStableRowCoeff tau ν' (j₂ : ℤ) (n - i) •
                            (schurToStableRowCoeff sigma μ' (j₁ : ℤ) (n - i) •
                              stableCharSymm ℚ
                                (prependRowPartition μ' (n - i - j₁) hμ'))) ⊗ₜ[ℚ]
                            stableCharSymm ℚ (prependRowPartition ν' (n - i - j₂) hν') =
                            (schurToStableRowCoeff sigma μ' (j₁ : ℤ) (n - i) *
                              schurToStableRowCoeff tau ν' (j₂ : ℤ) (n - i)) •
                              (stableCharSymm ℚ (prependRowPartition μ' (n - i - j₁) hμ') ⊗ₜ[ℚ]
                                stableCharSymm ℚ (prependRowPartition ν' (n - i - j₂) hν')) := by
                          rw [smul_smul, mul_comm, ← TensorProduct.smul_tmul']
                        rw [hs1]
                        simp [B2, Module.Basis.tensorProduct_apply, stableCharSymmBasis_apply]
                      rw [hbasis, map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self]
                      by_cases hcond : (n - i - j₁ = n₁ ∧ μ' = mu) ∧ (n - i - j₂ = n₂ ∧ ν' = nu)
                      · obtain ⟨⟨hd₁, rfl⟩, ⟨hd₂, rfl⟩⟩ := hcond
                        rw [ite_eq_left ⟨⟨hd₁, rfl⟩, ⟨hd₂, rfl⟩⟩]
                        have hmk_eq : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) {δ : YoungDiagram}
                            (h₁ : CanPrependRow δ d₁) (h₂ : CanPrependRow δ d₂),
                            (⟨d₁, prependRowPartition δ d₁ h₁⟩ : Σ k : ℕ, k.Partition) =
                              ⟨d₂, prependRowPartition δ d₂ h₂⟩ := by
                          intro d₁ d₂ hd δ h₁ h₂
                          subst hd; rfl
                        rw [hmk_eq hd₁ hμ' hmu, hmk_eq hd₂ hν' hnu, Finsupp.single_eq_same, mul_one]
                      · rw [ite_eq_right hcond, Finsupp.single_eq_of_ne]
                        · ring
                        · intro heq; apply hcond
                          simp only [Prod.mk.injEq, Sigma.mk.injEq] at heq
                          obtain ⟨⟨hd₁, hp₁⟩, ⟨hd₂, hp₂⟩⟩ := heq
                          refine ⟨⟨hd₁.symm, ?_⟩, ⟨hd₂.symm, ?_⟩⟩
                          · have hdiag := congrArg (fun p : Σ k : ℕ, k.Partition ↦
                              dropTopRow (ofPartition p.2))
                              (Sigma.mk.inj_iff.mpr ⟨hd₁.symm, hp₁.symm⟩ :
                                (⟨n - i - j₁, prependRowPartition μ' (n - i - j₁) hμ'⟩ :
                                  Σ k : ℕ, k.Partition) = ⟨n₁, prependRowPartition mu n₁ hmu⟩)
                            dsimp only at hdiag
                            rw [ofPartition_prependRowPartition, ofPartition_prependRowPartition,
                              dropTopRow_prependRow, dropTopRow_prependRow] at hdiag
                            exact hdiag
                          · have hdiag := congrArg (fun p : Σ k : ℕ, k.Partition ↦
                              dropTopRow (ofPartition p.2))
                              (Sigma.mk.inj_iff.mpr ⟨hd₂.symm, hp₂.symm⟩ :
                                (⟨n - i - j₂, prependRowPartition ν' (n - i - j₂) hν'⟩ :
                                  Σ k : ℕ, k.Partition) = ⟨n₂, prependRowPartition nu n₂ hnu⟩)
                            dsimp only at hdiag
                            rw [ofPartition_prependRowPartition, ofPartition_prependRowPartition,
                              dropTopRow_prependRow, dropTopRow_prependRow] at hdiag
                            exact hdiag
                    · simp only [hν', ↓reduceDIte, TensorProduct.tmul_zero, map_zero,
                        Finsupp.zero_apply]
                      rw [ite_eq_right]
                      rintro ⟨_, ⟨h2, rfl⟩⟩
                      exact hν' (h2 ▸ hnu)
                  · simp only [hμ', ↓reduceDIte, TensorProduct.zero_tmul, map_zero,
                      Finsupp.zero_apply]
                    rw [ite_eq_right]
                    rintro ⟨⟨h1, rfl⟩, _⟩
                    exact hμ' (h1 ▸ hmu)
                have hpair_eq : (∑ j₂ ∈ Finset.range (n - i + 1),
                    ∑ ν' ∈ diagramsOfCardLE (n - i - j₂),
                      ∑ j₁ ∈ Finset.range (n - i + 1), ∑ μ' ∈ diagramsOfCardLE (n - i - j₁),
                        (B2.repr ((if hμ' : CanPrependRow μ' (n - i - j₁) then
                            schurToStableRowCoeff sigma μ' (j₁ : ℤ) (n - i) •
                              stableCharSymm ℚ (prependRowPartition μ' (n - i - j₁) hμ')
                          else 0) ⊗ₜ[ℚ]
                          (if hν' : CanPrependRow ν' (n - i - j₂) then
                            schurToStableRowCoeff tau ν' (j₂ : ℤ) (n - i) •
                              stableCharSymm ℚ (prependRowPartition ν' (n - i - j₂) hν')
                          else 0)))
                          (⟨n₁, prependRowPartition mu n₁ hmu⟩,
                            ⟨n₂, prependRowPartition nu n₂ hnu⟩)) =
                    if 0 ≤ a - (i : ℤ) ∧ 0 ≤ b - (i : ℤ) then
                      schurToStableRowCoeff sigma mu (a - (i : ℤ)) (n - i) *
                        schurToStableRowCoeff tau nu (b - (i : ℤ)) (n - i)
                    else 0 := by
                  rw [Finset.sum_congr rfl fun j₂ hj₂ ↦ Finset.sum_congr rfl fun ν' hν' ↦
                    Finset.sum_congr rfl fun j₁ hj₁ ↦ Finset.sum_congr rfl fun μ' hμ' ↦
                      hpair j₂ hj₂ ν' hν' j₁ hj₁ μ' hμ']
                  by_cases hab_i : 0 ≤ a - (i : ℤ) ∧ 0 ≤ b - (i : ℤ)
                  · rw [ite_eq_left hab_i]
                    have hj₁_le : (a - (i : ℤ)).toNat ≤ n - i := by omega
                    have hj₂_le : (b - (i : ℤ)).toNat ≤ n - i := by omega
                    have hd₁ : n - i - (a - (i : ℤ)).toNat = n₁ := by omega
                    have hd₂ : n - i - (b - (i : ℤ)).toNat = n₂ := by omega
                    rw [Finset.sum_eq_single (b - (i : ℤ)).toNat]
                    · rw [Finset.sum_eq_single nu]
                      · rw [Finset.sum_eq_single (a - (i : ℤ)).toNat]
                        · rw [Finset.sum_eq_single mu]
                          · rw [ite_eq_left ⟨⟨hd₁, rfl⟩, ⟨hd₂, rfl⟩⟩,
                              Int.toNat_of_nonneg hab_i.1, Int.toNat_of_nonneg hab_i.2]
                          · intro μ' _ hne; rw [ite_eq_right (fun h ↦ hne h.1.2)]
                          · intro hnot
                            exact absurd (hd₁ ▸ mem_diagramsOfCardLE.mpr hmu.card_le) hnot
                        · intro j₁ hj₁ hne; refine Finset.sum_eq_zero fun μ' _ ↦ ?_
                          have hj₁' : j₁ ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
                          rw [ite_eq_right (fun h ↦ hne (by omega))]
                        · intro hnot
                          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj₁_le)) hnot
                      · intro ν' _ hne; refine Finset.sum_eq_zero fun j₁ _ ↦
                          Finset.sum_eq_zero fun μ' _ ↦ ite_eq_right (fun h ↦ hne h.2.2)
                      · intro hnot; exact absurd (hd₂ ▸ mem_diagramsOfCardLE.mpr hnu.card_le) hnot
                    · intro j₂ hj₂ hne; refine Finset.sum_eq_zero fun ν' _ ↦
                        Finset.sum_eq_zero fun j₁ _ ↦ Finset.sum_eq_zero fun μ' _ ↦ ?_
                      have hj₂' : j₂ ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
                      rw [ite_eq_right (fun h ↦ hne (by omega))]
                    · intro hnot
                      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj₂_le)) hnot
                  · rw [ite_eq_right hab_i]
                    refine Finset.sum_eq_zero fun j₂ hj₂ ↦ Finset.sum_eq_zero fun ν' _ ↦
                      Finset.sum_eq_zero fun j₁ hj₁ ↦ Finset.sum_eq_zero fun μ' _ ↦ ?_
                    have hj₁' : j₁ ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
                    have hj₂' : j₂ ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₂)
                    rw [ite_eq_right (fun h ↦ hab_i ⟨by omega, by omega⟩)]
                rw [hpair_eq]
                split_ifs <;> ring
              · simp only [htau, ↓reduceDIte, map_zero, Finsupp.zero_apply]
                split_ifs <;> rfl
            rw [Finset.sum_congr rfl htau_step]
            split_ifs
            · refine Finset.sum_congr rfl fun tau _ ↦ ?_
              split_ifs <;> rfl
            · exact Finset.sum_const_zero
          · simp only [hsigma, ↓reduceDIte, map_zero, Finsupp.zero_apply]
            split_ifs
            · exact (Finset.sum_const_zero).symm
            · rfl
        rw [Finset.sum_congr rfl hsig_step]
        split_ifs
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun sigma _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun tau _ ↦ ?_
          split_ifs <;> ring
        · rw [Finset.sum_const_zero, mul_zero]
      · simp only [hrho, ↓reduceDIte, map_zero, Finsupp.zero_apply]
        split_ifs
        · exact (Finset.sum_eq_zero fun _ _ ↦ Finset.sum_const_zero).symm
        · rfl
    rw [Finset.sum_congr rfl hrho_step]
    split_ifs
    · rfl
    · exact Finset.sum_const_zero
  rw [Finset.sum_congr rfl hterm_i]
  by_cases hab : 0 ≤ a ∧ 0 ≤ b
  · rw [dite_eq_left hab]
    let M := min a.toNat b.toNat
    have hM_le : M ≤ n := by omega
    rw [← Finset.sum_subset (s₁ := Finset.range (M + 1)) (s₂ := Finset.range (n + 1))
      (Finset.range_mono (Nat.succ_le_succ hM_le))]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ite_eq_left ⟨by omega, by omega⟩, dite_eq_left (by omega)]
    · intro i hi hnot
      have hi_gt : M < i := by by_contra hle; exact hnot (Finset.mem_range.mpr (by omega))
      rw [ite_eq_right (fun h ↦ by omega)]
  · rw [dite_eq_right hab]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [ite_eq_right (fun h ↦ hab ⟨by omega, by omega⟩)]

/-- **Theorem 5.3** (`kron_comult.tex` line 543):
for fixed integers $a, b \in \mathbb{Z}$ and partitions $\lambda, \mu, \nu$, the sequence
$R_{\mu[n - a], \nu[n - b]}^{\lambda[n]}$ is constant for all
$n \ge \mathrm{twoRowStabilityThreshold}(\lambda, \mu, \nu, a, b)$, equal to
`twoRowKronComulLimit lam mu nu a b`. -/
theorem kronComulPrependRowCoeff_eq_limit_of_le (lam mu nu : YoungDiagram) (a b : ℤ)
    {n : ℕ} (hn : twoRowStabilityThreshold lam mu nu a b ≤ n) :
    kronComulPrependRowCoeff lam mu nu a b n = twoRowKronComulLimit lam mu nu a b := by
  classical
  dsimp only [twoRowStabilityThreshold] at hn
  have hna : 0 ≤ (n : ℤ) - a := by omega
  have hnb : 0 ≤ (n : ℤ) - b := by omega
  have hlam : CanPrependRow lam n := canPrependRow_of_two_mul_le (by omega)
  have hmu : CanPrependRow mu ((n : ℤ) - a).toNat := canPrependRow_of_two_mul_le (by omega)
  have hnu : CanPrependRow nu ((n : ℤ) - b).toNat := canPrependRow_of_two_mul_le (by omega)
  have hrat := kronComulPrependRowCoeff_eq_sum lam mu nu a b n hlam hna hmu hnb hnu
  rw [twoRowKronComulLimit_def]
  by_cases hab : 0 ≤ a ∧ 0 ≤ b
  · rw [dite_eq_left hab] at hrat ⊢
    let M := min a.toNat b.toNat
    have hsum_eq : (kronComulPrependRowCoeff lam mu nu a b n : ℚ) =
        ∑ i ∈ Finset.range (M + 1),
          ∑ rho ∈ diagramsOfCardLE (lam.card + 2 * i),
            ∑ sigma ∈ diagramsOfCardLE (mu.card + 2 * (a.toNat - i)),
              ∑ tau ∈ diagramsOfCardLE (nu.card + 2 * (b.toNat - i)),
                stableToSchurRowLimit lam rho (i : ℤ) *
                  (reducedKroneckerCoeff (shapePartition sigma) (shapePartition tau)
                    (shapePartition rho) : ℚ) *
                  schurToStableRowLimit sigma mu (a - (i : ℤ)) *
                  schurToStableRowLimit tau nu (b - (i : ℤ)) := by
      rw [hrat]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hin : i ≤ n := by omega
      rw [dite_eq_left hin]
      let Rbox := diagramsOfCardLE (lam.card + 2 * i)
      let Sbox := diagramsOfCardLE (mu.card + 2 * (a.toNat - i))
      let Tbox := diagramsOfCardLE (nu.card + 2 * (b.toNat - i))
      have hR_sub : Rbox ⊆ diagramsOfCardLE (n - i) := fun rho hrho ↦
        mem_diagramsOfCardLE.mpr (by have := mem_diagramsOfCardLE.mp hrho; omega)
      have hS_sub : Sbox ⊆ diagramsOfCardLE (n - i) := fun sigma hsigma ↦
        mem_diagramsOfCardLE.mpr (by have := mem_diagramsOfCardLE.mp hsigma; omega)
      have hT_sub : Tbox ⊆ diagramsOfCardLE (n - i) := fun tau htau ↦
        mem_diagramsOfCardLE.mpr (by have := mem_diagramsOfCardLE.mp htau; omega)
      rw [← Finset.sum_subset hR_sub]
      · refine Finset.sum_congr rfl fun rho hrho_mem ↦ ?_
        have hrho_card := mem_diagramsOfCardLE.mp hrho_mem
        have hrho_prep : CanPrependRow rho (n - i) := canPrependRow_of_two_mul_le (by omega)
        rw [← Finset.sum_subset hS_sub]
        · refine Finset.sum_congr rfl fun sigma hsigma_mem ↦ ?_
          have hsigma_card := mem_diagramsOfCardLE.mp hsigma_mem
          have hsigma_prep : CanPrependRow sigma (n - i) :=
            canPrependRow_of_two_mul_le (by omega)
          rw [← Finset.sum_subset hT_sub]
          · refine Finset.sum_congr rfl fun tau htau_mem ↦ ?_
            have htau_card := mem_diagramsOfCardLE.mp htau_mem
            have htau_prep : CanPrependRow tau (n - i) :=
              canPrependRow_of_two_mul_le (by omega)
            rw [dite_eq_left hrho_prep, dite_eq_left hsigma_prep, dite_eq_left htau_prep]
            have hM_lim := stableToSchurRowCoeff_eq_limit_of_le (lam := lam) (mu := rho)
              (i := (i : ℤ)) (Int.natCast_nonneg i) (n := n)
              (by simp only [Int.toNat_natCast]; omega)
            have hN1_lim := schurToStableRowCoeff_eq_limit_of_le (mu := sigma) (lam := mu)
              (i := a - (i : ℤ)) (by omega) (n := n - i)
              (by have : (a - (i : ℤ)).toNat = a.toNat - i := by omega
                  rw [this]; omega)
            have hN2_lim := schurToStableRowCoeff_eq_limit_of_le (mu := tau) (lam := nu)
              (i := b - (i : ℤ)) (by omega) (n := n - i)
              (by have : (b - (i : ℤ)).toNat = b.toNat - i := by omega
                  rw [this]; omega)
            have hk_lim : (spechtKroneckerCoeff
                  (prependRowPartition sigma (n - i) hsigma_prep)
                  (prependRowPartition tau (n - i) htau_prep)
                  (prependRowPartition rho (n - i) hrho_prep) : ℤ) =
                reducedKroneckerCoeff (shapePartition sigma) (shapePartition tau)
                  (shapePartition rho) := by
              have hred := reducedKroneckerCoeff_eq_spechtKroneckerCoeff_of_two_mul_le
                (shapePartition sigma) (shapePartition tau) (shapePartition rho)
                (n := n - i) (by omega) (by omega)
              have hs_eq : ∀ (d : YoungDiagram)
                  (hd1 : CanPrependRow (ofPartition (shapePartition d)) (n - i))
                  (hd2 : CanPrependRow d (n - i)),
                  prependRowPartition (ofPartition (shapePartition d)) (n - i) hd1 =
                    prependRowPartition d (n - i) hd2 := fun d hd1 hd2 ↦
                YoungDiagram.ofPartition_injective (rowLen_injective (funext fun k ↦ by
                  rw [ofPartition_prependRowPartition, ofPartition_prependRowPartition]
                  cases k <;> simp [ofPartition_shapePartition]))
              rw [hs_eq sigma _ hsigma_prep, hs_eq tau _ htau_prep, hs_eq rho _ hrho_prep] at hred
              exact hred.symm
            rw [hM_lim, hN1_lim, hN2_lim]
            congr 1; congr 1
            exact congrArg (fun x : ℤ ↦ stableToSchurRowLimit lam rho (i : ℤ) * (x : ℚ)) hk_lim
          · intro tau _ hnot
            have htau_gt : nu.card + 2 * (b.toNat - i) < tau.card := by
              have := mt (@mem_diagramsOfCardLE tau (nu.card + 2 * (b.toNat - i))).mpr hnot; omega
            split_ifs <;> try rfl
            rw [schurToStableRowCoeff_eq_zero_of_lt tau nu (by omega) (n - i) (by omega),
              mul_zero]
        · intro sigma _ hnot
          have hsigma_gt : mu.card + 2 * (a.toNat - i) < sigma.card := by
            have := mt (@mem_diagramsOfCardLE sigma (mu.card + 2 * (a.toNat - i))).mpr hnot; omega
          refine Finset.sum_eq_zero fun tau _ ↦ ?_
          split_ifs <;> try rfl
          rw [schurToStableRowCoeff_eq_zero_of_lt sigma mu (by omega) (n - i) (by omega),
            mul_zero, zero_mul]
      · intro rho _ hnot
        have hrho_gt : lam.card + 2 * i < rho.card := by
          have := mt (@mem_diagramsOfCardLE rho (lam.card + 2 * i)).mpr hnot; omega
        refine Finset.sum_eq_zero fun sigma _ ↦ Finset.sum_eq_zero fun tau _ ↦ ?_
        split_ifs <;> try rfl
        rw [stableToSchurRowCoeff_eq_zero_of_lt (Int.natCast_nonneg i) n
          (by simp only [Int.toNat_natCast]; omega), zero_mul, zero_mul, zero_mul]
    refine Int.cast_injective (α := ℚ) ?_
    rw [hsum_eq]
    simp only [Int.cast_sum, Int.cast_mul, intCast_stableToSchurRowLimitInt,
      intCast_schurToStableRowLimitInt]
    dsimp only [M]
  · rw [dite_eq_right hab] at hrat ⊢
    exact Int.cast_eq_zero.mp hrat

/-- **Theorem 5.3 (filter-limit form)** (`kron_comult.tex` line
546): $\lim_{n \to \infty} R_{\mu[n - a], \nu[n - b]}^{\lambda[n]} =
\mathrm{twoRowKronComulLimit}(\lambda, \mu, \nu, a, b)$. -/
theorem tendsto_kronComulPrependRowCoeff (lam mu nu : YoungDiagram) (a b : ℤ) :
    Tendsto (fun n : ℕ ↦ kronComulPrependRowCoeff lam mu nu a b n)
      atTop (nhds (twoRowKronComulLimit lam mu nu a b)) :=
  tendsto_atTop_of_eventually_const
    (i₀ := twoRowStabilityThreshold lam mu nu a b)
    fun _ hn ↦ kronComulPrependRowCoeff_eq_limit_of_le lam mu nu a b hn

/-- **Theorem 5.3 (existential convergence form)**: for any fixed integers $a, b$ and partitions
$\lambda, \mu, \nu$, $\lim_{n \to \infty} R_{\mu[n - a], \nu[n - b]}^{\lambda[n]}$ exists in
$\mathbb{Z}$. -/
theorem exists_tendsto_kronComulPrependRowCoeff (lam mu nu : YoungDiagram) (a b : ℤ) :
    ∃ L : ℤ, Tendsto (fun n : ℕ ↦ kronComulPrependRowCoeff lam mu nu a b n)
      atTop (nhds L) :=
  ⟨twoRowKronComulLimit lam mu nu a b, tendsto_kronComulPrependRowCoeff lam mu nu a b⟩

end RStabilityTheorem

/-! ### 3. Corollary 5.4: Two-row stability of restriction from $S_{pq}$ to $S_p \times S_q$ -/

section TwoRowRestrictionCorollary

/-- Two-row restriction multiplicity
$\dim_{\mathbb{C}} \mathrm{Hom}_{S_p \times S_q}(S^{\mu[n - a][p]} \boxtimes S^{\nu[n - b][q]},
\mathrm{Res}_{S_p \times S_q}^{S_{pq}}(S^{\lambda[n][pq]}))$ (`kron_comult.tex`, line 586),
defined as `0` when any of the two-row partitions is undefined. -/
noncomputable def twoRowRestrictionMult (lam mu nu : YoungDiagram) (a b : ℤ)
    (n p q : ℕ) : ℕ :=
  if hlam : CanPrependRow lam n then
    if hlam2 : CanPrependRow (prependRow lam n hlam) (p * q) then
      if _ : 0 ≤ (n : ℤ) - a then
        if hmu : CanPrependRow mu ((n : ℤ) - a).toNat then
          if hmu2 : CanPrependRow (prependRow mu ((n : ℤ) - a).toNat hmu) p then
            if _ : 0 ≤ (n : ℤ) - b then
              if hnu : CanPrependRow nu ((n : ℤ) - b).toNat then
                if hnu2 : CanPrependRow (prependRow nu ((n : ℤ) - b).toNat hnu) q then
                  Module.finrank ℂ
                    ((spechtModuleℂ
                        (twoRowPrependPartition mu ((n : ℤ) - a).toNat p hmu hmu2)).externalTensor
                      (spechtModuleℂ
                        (twoRowPrependPartition nu ((n : ℤ) - b).toNat q hnu hnu2)) ⟶
                      (Action.res (FGModuleCat ℂ) (Equiv.Perm.finTensorHom p q)).obj
                        (spechtModuleℂ (twoRowPrependPartition lam n (p * q) hlam hlam2)))
                else 0
              else 0
            else 0
          else 0
        else 0
      else 0
    else 0
  else 0

/-- For fixed $n$ with $\lambda[n]$, $\mu[n - a]$, $\nu[n - b]$ defined and all $p \ge 2(n - a)$,
$q \ge 2(n - b)$, $p, q \ge 2n$, the two-row restriction multiplicity equals
$R_{\mu[n - a], \nu[n - b]}^{\lambda[n]}$. -/
theorem twoRowRestrictionMult_eq_kronComulPrependRowCoeff_of_le
    (lam mu nu : YoungDiagram) (a b : ℤ) {n p q : ℕ}
    (hlam : CanPrependRow lam n) (hna : 0 ≤ (n : ℤ) - a)
    (hmu : CanPrependRow mu ((n : ℤ) - a).toNat) (hnb : 0 ≤ (n : ℤ) - b)
    (hnu : CanPrependRow nu ((n : ℤ) - b).toNat)
    (hp : 2 * max n ((n : ℤ) - a).toNat ≤ p) (hq : 2 * max n ((n : ℤ) - b).toNat ≤ q) :
    (twoRowRestrictionMult lam mu nu a b n p q : ℤ) =
      kronComulPrependRowCoeff lam mu nu a b n := by
  have hp_n : 2 * n ≤ p := le_trans (Nat.mul_le_mul_left 2 (le_max_left _ _)) hp
  have hp_a : 2 * ((n : ℤ) - a).toNat ≤ p :=
    le_trans (Nat.mul_le_mul_left 2 (le_max_right _ _)) hp
  have hq_n : 2 * n ≤ q := le_trans (Nat.mul_le_mul_left 2 (le_max_left _ _)) hq
  have hq_b : 2 * ((n : ℤ) - b).toNat ≤ q :=
    le_trans (Nat.mul_le_mul_left 2 (le_max_right _ _)) hq
  have hmu2 : CanPrependRow (prependRow mu ((n : ℤ) - a).toNat hmu) p :=
    canPrependRow_of_two_mul_le (by rw [card_prependRow]; exact hp_a)
  have hnu2 : CanPrependRow (prependRow nu ((n : ℤ) - b).toNat hnu) q :=
    canPrependRow_of_two_mul_le (by rw [card_prependRow]; exact hq_b)
  have hlam2 : CanPrependRow (prependRow lam n hlam) (p * q) := by
    refine canPrependRow_of_two_mul_le ?_
    rw [card_prependRow]
    cases n with
    | zero => simp
    | succ k =>
      have hp1 : 1 ≤ p := by omega
      have hq1 : 2 * (k + 1) ≤ q := hq_n
      nlinarith
  rw [twoRowRestrictionMult, dite_eq_left hlam, dite_eq_left hlam2, dite_eq_left hna,
    dite_eq_left hmu, dite_eq_left hmu2, dite_eq_left hnb, dite_eq_left hnu, dite_eq_left hnu2,
    kronComulPrependRowCoeff_def, dite_eq_left hlam, dite_eq_left hna, dite_eq_left hmu,
    dite_eq_left hnb, dite_eq_left hnu]
  have hprep_eq : ∀ (d : YoungDiagram) (m₁ m₂ : ℕ) (hm₁ : CanPrependRow d m₁)
      (hm₂ : CanPrependRow (prependRow d m₁ hm₁) m₂)
      (hm₂' : CanPrependRow (ofPartition (prependRowPartition d m₁ hm₁)) m₂),
      twoRowPrependPartition d m₁ m₂ hm₁ hm₂ =
        prependRowPartition (ofPartition (prependRowPartition d m₁ hm₁)) m₂ hm₂' :=
    fun d m₁ m₂ hm₁ hm₂ hm₂' ↦
      YoungDiagram.ofPartition_injective (rowLen_injective (funext fun k ↦ by
      rw [twoRowPrependPartition, ofPartition_prependRowPartition,
        ofPartition_prependRowPartition]
      cases k <;> simp [ofPartition_prependRowPartition]))
  rw [hprep_eq lam n (p * q) hlam hlam2 (by rwa [ofPartition_prependRowPartition]),
    hprep_eq mu ((n : ℤ) - a).toNat p hmu hmu2 (by rwa [ofPartition_prependRowPartition]),
    hprep_eq nu ((n : ℤ) - b).toNat q hnu hnu2 (by rwa [ofPartition_prependRowPartition])]
  exact (kronComulCoeff_eq_finrank_hom_externalTensor_res_of_max
    (prependRowPartition lam n hlam)
    (prependRowPartition mu ((n : ℤ) - a).toNat hmu)
    (prependRowPartition nu ((n : ℤ) - b).toNat hnu)
    hp hq
    (by rwa [ofPartition_prependRowPartition])
    (by rwa [ofPartition_prependRowPartition])
    (by rwa [ofPartition_prependRowPartition])).symm

/-- **Corollary 5.4 (explicit stabilization)** (`kron_comult.tex`, lines 583–589):
for any $n \ge \mathrm{twoRowStabilityThreshold}(\lambda, \mu, \nu, a, b)$ and all
$p \ge 2 \max(n, n - a)$, $q \ge 2 \max(n, n - b)$, the restriction multiplicity
$\dim_{\mathbb{C}} \mathrm{Hom}_{S_p \times S_q}(S^{\mu[n-a][p]} \boxtimes S^{\nu[n-b][q]},
\mathrm{Res}_{S_p \times S_q}^{S_{pq}}(S^{\lambda[n][pq]}))$ equals
`(twoRowKronComulLimit lam mu nu a b).toNat`. -/
theorem twoRowRestrictionMult_eq_limit_of_le (lam mu nu : YoungDiagram) (a b : ℤ)
    {n p q : ℕ} (hn : twoRowStabilityThreshold lam mu nu a b ≤ n)
    (hp : 2 * max n ((n : ℤ) - a).toNat ≤ p) (hq : 2 * max n ((n : ℤ) - b).toNat ≤ q) :
    twoRowRestrictionMult lam mu nu a b n p q =
      (twoRowKronComulLimit lam mu nu a b).toNat := by
  have hth := hn; dsimp only [twoRowStabilityThreshold] at hth
  have hna : 0 ≤ (n : ℤ) - a := by omega
  have hnb : 0 ≤ (n : ℤ) - b := by omega
  have hlam : CanPrependRow lam n := canPrependRow_of_two_mul_le (by omega)
  have hmu : CanPrependRow mu ((n : ℤ) - a).toNat := canPrependRow_of_two_mul_le (by omega)
  have hnu : CanPrependRow nu ((n : ℤ) - b).toNat := canPrependRow_of_two_mul_le (by omega)
  have heq := twoRowRestrictionMult_eq_kronComulPrependRowCoeff_of_le lam mu nu a b
    hlam hna hmu hnb hnu hp hq
  have hlim := kronComulPrependRowCoeff_eq_limit_of_le lam mu nu a b hn
  have hnonneg : 0 ≤ twoRowKronComulLimit lam mu nu a b := by
    rw [← hlim, kronComulPrependRowCoeff_def, dite_eq_left hlam, dite_eq_left hna,
      dite_eq_left hmu, dite_eq_left hnb, dite_eq_left hnu]
    exact kronComulCoeff_nonneg _ _ _
  rw [hlim] at heq
  exact Int.ofNat.inj (heq.trans (Int.toNat_of_nonneg hnonneg).symm)

/-- Inner limit of Corollary 5.4: for every sufficiently large $n$, as
$(p, q) \to (\infty, \infty)$, the restriction multiplicity converges to
`(kronComulPrependRowCoeff lam mu nu a b n).toNat`. -/
theorem tendsto_twoRowRestrictionMult_inner (lam mu nu : YoungDiagram) (a b : ℤ)
    {n : ℕ} (hlam : CanPrependRow lam n) (hna : 0 ≤ (n : ℤ) - a)
    (hmu : CanPrependRow mu ((n : ℤ) - a).toNat) (hnb : 0 ≤ (n : ℤ) - b)
    (hnu : CanPrependRow nu ((n : ℤ) - b).toNat) :
    Tendsto (fun pq : ℕ × ℕ ↦ twoRowRestrictionMult lam mu nu a b n pq.1 pq.2)
      (atTop ×ˢ atTop) (nhds (kronComulPrependRowCoeff lam mu nu a b n).toNat) := by
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.eventuallyEq_iff_exists_mem]
  refine ⟨Set.Ici (2 * max n ((n : ℤ) - a).toNat) ×ˢ
      Set.Ici (2 * max n ((n : ℤ) - b).toNat),
    Filter.prod_mem_prod (Filter.Ici_mem_atTop _) (Filter.Ici_mem_atTop _),
    fun pq hpq ↦ ?_⟩
  have heq := twoRowRestrictionMult_eq_kronComulPrependRowCoeff_of_le lam mu nu a b
    hlam hna hmu hnb hnu hpq.1 hpq.2
  have hnonneg : 0 ≤ kronComulPrependRowCoeff lam mu nu a b n := by
    rw [kronComulPrependRowCoeff_def, dite_eq_left hlam, dite_eq_left hna, dite_eq_left hmu,
      dite_eq_left hnb, dite_eq_left hnu]
    exact kronComulCoeff_nonneg _ _ _
  exact (Int.ofNat.inj (heq.trans (Int.toNat_of_nonneg hnonneg).symm)).symm

/-- **Corollary 5.4 (iterated limit)** (`kron_comult.tex`, line 586):
$\lim_{n \to \infty} \lim_{p, q \to \infty} \dim_{\mathbb{C}} \mathrm{Hom}_{S_p \times S_q}
(S^{\mu[n - a][p]} \boxtimes S^{\nu[n - b][q]}, \mathrm{Res}_{S_p \times S_q}^{S_{pq}}
(S^{\lambda[n][pq]})) = \mathrm{twoRowKronComulLimit}(\lambda, \mu, \nu, a, b).\mathrm{toNat}$. -/
theorem tendsto_twoRowRestrictionMult_iterated (lam mu nu : YoungDiagram) (a b : ℤ) :
    Tendsto (fun n : ℕ ↦ (kronComulPrependRowCoeff lam mu nu a b n).toNat)
      atTop (nhds (twoRowKronComulLimit lam mu nu a b).toNat) :=
  tendsto_atTop_of_eventually_const
    (i₀ := twoRowStabilityThreshold lam mu nu a b)
    fun _ hn ↦ congrArg Int.toNat (kronComulPrependRowCoeff_eq_limit_of_le lam mu nu a b hn)

/-- **Corollary 5.4 (existential iterated limit)**: for all integers $a, b$ and partitions
$\lambda, \mu, \nu$, the iterated restriction multiplicity limit exists and is finite. -/
theorem exists_iterated_limit_twoRowRestrictionMult (lam mu nu : YoungDiagram) (a b : ℤ) :
    ∃ (L : ℕ) (inner : ℕ → ℕ),
      (∀ᶠ n in atTop,
        Tendsto (fun pq : ℕ × ℕ ↦ twoRowRestrictionMult lam mu nu a b n pq.1 pq.2)
          (atTop ×ˢ atTop) (nhds (inner n))) ∧
      Tendsto inner atTop (nhds L) := by
  refine ⟨(twoRowKronComulLimit lam mu nu a b).toNat,
    fun n ↦ (kronComulPrependRowCoeff lam mu nu a b n).toNat, ?_,
    tendsto_twoRowRestrictionMult_iterated lam mu nu a b⟩
  rw [Filter.eventually_atTop]
  refine ⟨twoRowStabilityThreshold lam mu nu a b, fun n hn ↦ ?_⟩
  have hth := hn; dsimp only [twoRowStabilityThreshold] at hth
  exact tendsto_twoRowRestrictionMult_inner lam mu nu a b
    (canPrependRow_of_two_mul_le (by omega)) (by omega)
    (canPrependRow_of_two_mul_le (by omega)) (by omega)
    (canPrependRow_of_two_mul_le (by omega))

end TwoRowRestrictionCorollary

/-! ### 4. Intended-domain sanity checks -/

section SanityChecks

private theorem diagramsOfCardLE_zero : diagramsOfCardLE 0 = {⊥} := by
  ext d
  rw [mem_diagramsOfCardLE, Finset.mem_singleton, Nat.le_zero]
  constructor
  · intro hd
    exact YoungDiagram.ext (Finset.ext fun c ↦ by
      simp only [YoungDiagram.cells_bot, Finset.notMem_empty, iff_false]
      intro hc
      have hpos : 0 < d.card := Finset.card_pos.mpr ⟨c, hc⟩
      omega)
  · rintro rfl; rfl

/-- For $\lambda = \mu = \nu = \emptyset$ and $a = b = 0$, the limiting Kronecker
comultiplication structure constant is $1$. -/
theorem twoRowKronComulLimit_bot_bot_bot_zero_zero :
    twoRowKronComulLimit ⊥ ⊥ ⊥ 0 0 = 1 := by
  classical
  have hk0 :
      reducedKroneckerCoeff (shapePartition ⊥) (shapePartition ⊥) (shapePartition ⊥) = 1 := by
    have h0 : reducedKroneckerCoeff (shapePartition ⊥) (shapePartition ⊥) (shapePartition ⊥) =
        (spechtKroneckerCoeff (prependRowPartition (ofPartition (shapePartition ⊥)) 0
            (by rw [ofPartition_shapePartition]; exact bot_canPrependRow 0))
          (prependRowPartition (ofPartition (shapePartition ⊥)) 0
            (by rw [ofPartition_shapePartition]; exact bot_canPrependRow 0))
          (prependRowPartition (ofPartition (shapePartition ⊥)) 0
            (by rw [ofPartition_shapePartition]; exact bot_canPrependRow 0)) : ℤ) :=
      reducedKroneckerCoeff_eq_spechtKroneckerCoeff_of_two_mul_le
        (shapePartition ⊥) (shapePartition ⊥) (shapePartition ⊥) (n := 0) (by simp) (by simp)
    have hbot0 :
        prependRowPartition (ofPartition (shapePartition ⊥)) 0
            (by rw [ofPartition_shapePartition]; exact bot_canPrependRow 0) =
          _root_.Nat.Partition.indiscrete 0 :=
      Subsingleton.elim _ _
    rw [h0, hbot0, spechtKroneckerCoeff_indiscrete_left, ite_eq_left rfl, Int.ofNat_one]
  rw [twoRowKronComulLimit_def, dite_eq_left ⟨le_rfl, le_rfl⟩]
  have hcard0 : (⊥ : YoungDiagram).card = 0 := rfl
  simp only [Int.toNat_zero, min_self, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
    hcard0, mul_zero, Nat.sub_zero, sub_zero, CharP.cast_eq_zero,
    diagramsOfCardLE_zero, hk0, mul_one]
  rw [stableToSchurRowLimitInt_zero, schurToStableRowLimitInt_zero, ite_eq_left rfl]
  norm_num

/-- Intended-domain check on $S_2 \times S_2 \hookrightarrow S_4$: the restriction multiplicity of
$S^{(1,1)} \boxtimes S^{(1,1)}$ in $\mathrm{Res}_{S_2 \times S_2}^{S_4}(S^{(3,1)})$ is $1$. -/
theorem twoRowRestrictionMult_bot_bot_bot_two_two :
    twoRowRestrictionMult ⊥ ⊥ ⊥ 0 0 1 2 2 = 1 := by
  have h1 := twoRowRestrictionMult_eq_limit_of_le ⊥ ⊥ ⊥ 0 0 (n := 1) (p := 2) (q := 2)
    (by simp [twoRowStabilityThreshold]) (by norm_num) (by norm_num)
  rw [h1, twoRowKronComulLimit_bot_bot_bot_zero_zero]; rfl

end SanityChecks

end Papers.arxiv_2112_01456
