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

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Papers.arxiv_2110_14889.CrankKronecker
public import Papers.arxiv_2110_14889.Defs

import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Cyclotomic Quotient Rings, Reduction Modulo $(p, \zeta - 1)$, and Vandermonde Torus Matrices

Formalizes Section 3.1 and Definition 3.5 of Manik Dhar, *"The Kakeya Set Conjecture for
$\mathbb{Z}/N\mathbb{Z}$ for general $N$"* (`arXiv:2110.14889v3`):

- The cyclotomic ring $\mathbb{Z}(\zeta_{p^k}) = \mathbb{Z}[\zeta]/\langle \Phi_{p^k}(\zeta)
  \rangle$ (`ZetaRing p k`) and cyclotomic field $\mathbb{Q}(\zeta_{p^k})$ (`ZetaField p k`),
  together with primitive-$p^k$-root properties and the injective inclusion `zetaRingToField`.
- The quotient map $\psi_{p^k} : \mathbb{Z}(\zeta_{p^k}) \to \mathbb{F}_p$ (`psiZeta`) and
  isomorphism $\mathbb{Z}(\zeta_{p^k})/\langle p, \zeta - 1 \rangle \simeq \mathbb{F}_p$
  (`psiZetaQuotEquiv`, Lemma 3.2).
- Extension of $\psi_{p^k}$ to quotient polynomial rings $\mathbb{Z}(\zeta)[z]/\langle h(z) \rangle$
  (`psiPolyQuot`, `psiPolyQuotEquiv`, Corollary 3.3) and to the torus rings $T_\ell^k \to
  \overline{T}_\ell$ (`TRing`, `TBar`, `TQRing`, `psiTRing`, Definition 3.1).
- Rank preservation inequality $\mathrm{rank}_{\mathbb{Q}(\zeta)} A \ge
  \mathrm{rank}_{\mathbb{F}_p} \psi_{p^k}(A)$ (`polyRank_psiTRing_le`, `crank_psiTRing_le`,
  Lemma 3.4) via determinant minors over $\mathbb{Z}(\zeta)$.
- Definition of the torus Vandermonde matrix $M_{p^\ell, n}$ over $\overline{T}_\ell$
  (`vandermondeZModMat`, `vandermondeZModSubmat`, `vandermondeZModRow`, Definition 3.5).

## Main declarations

- `ZetaRing`, `ZetaField`, `zetaZ`, `zetaQ`, `zetaRingToField`, `isPrimitiveRoot_zetaQ`
- `psiZeta`, `psiZetaIdeal`, `psiZetaQuotEquiv`, `psiPolyQuot`, `psiPolyQuotEquiv`
- `zPowSubOne`, `TBar`, `TRing`, `TQRing`, `tRingToTQ`, `psiTRing`
- `polyRank_psiTRing_le`, `crank_psiTRing_le`
- `vandermondeZModMat`, `vandermondeZModSubmat`, `vandermondeZModRow`

## Source correspondence

- Definition 3.1 (`body.tex:232-238`): `ZetaRing`, `ZetaField`, `TBar`, `TRing`, `TQRing`
- Lemma 3.2 (`body.tex:249-259`): `psiZeta`, `psiZetaQuotEquiv`
- Corollary 3.3 (`body.tex:263-266`): `psiPolyQuot`, `psiPolyQuotEquiv`,
  `psiTRing`
- Lemma 3.4 (`body.tex:272-286`): `polyRank_psiTRing_le`,
  `crank_psiTRing_le`
- Definition 3.5 (`body.tex:293-296`, `305`): `vandermondeZModMat`, `vandermondeZModSubmat`,
  `vandermondeZModRow`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_14889

open Finset Matrix Polynomial

section CyclotomicRings

/-- The cyclotomic ring $\mathbb{Z}(\zeta_{p^k}) = \mathbb{Z}[X]/\langle \Phi_{p^k}(X) \rangle$. -/
@[nolint defsWithUnderscore]
abbrev ZetaRing (p k : ℕ) :=
  AdjoinRoot (Polynomial.cyclotomic (p ^ k) ℤ)

/-- The cyclotomic field $\mathbb{Q}(\zeta_{p^k}) =
\mathbb{Q}[X]/\langle \Phi_{p^k}(X) \rangle$. -/
@[nolint defsWithUnderscore]
abbrev ZetaField (p k : ℕ) :=
  AdjoinRoot (Polynomial.cyclotomic (p ^ k) ℚ)

/-- $\Phi_{p^k}(X) \in \mathbb{Q}[X]$ is irreducible for every prime $p$ and $k \in \mathbb{N}$,
giving $\mathbb{Q}(\zeta_{p^k})$ its canonical `AdjoinRoot` `Field` structure. -/
scoped instance instFactIrreducibleCyclotomicRat (p k : ℕ) [hp : Fact p.Prime] :
    Fact (Irreducible (Polynomial.cyclotomic (p ^ k) ℚ)) :=
  ⟨Polynomial.cyclotomic.irreducible_rat (Nat.pow_pos hp.out.pos)⟩

/-- Distinguished generator $\zeta_{p^k} \in \mathbb{Z}(\zeta_{p^k})$. -/
@[nolint defsWithUnderscore]
noncomputable def zetaZ (p k : ℕ) : ZetaRing p k :=
  AdjoinRoot.root (Polynomial.cyclotomic (p ^ k) ℤ)

/-- Distinguished generator $\zeta_{p^k} \in \mathbb{Q}(\zeta_{p^k})$. -/
@[nolint defsWithUnderscore]
noncomputable def zetaQ (p k : ℕ) : ZetaField p k :=
  AdjoinRoot.root (Polynomial.cyclotomic (p ^ k) ℚ)

/-- Canonical ring homomorphism $\mathbb{Z}(\zeta_{p^k}) \to \mathbb{Q}(\zeta_{p^k})$. -/
@[nolint defsWithUnderscore]
noncomputable def zetaRingToField (p k : ℕ) : ZetaRing p k →+* ZetaField p k :=
  AdjoinRoot.lift (algebraMap ℤ (ZetaField p k)) (zetaQ p k) (by
    have hroot : Polynomial.eval₂ (AdjoinRoot.of (Polynomial.cyclotomic (p ^ k) ℚ)) (zetaQ p k)
        ((Polynomial.cyclotomic (p ^ k) ℤ).map (Int.castRingHom ℚ)) = 0 := by
      rw [Polynomial.map_cyclotomic]
      exact AdjoinRoot.eval₂_root (Polynomial.cyclotomic (p ^ k) ℚ)
    rw [Polynomial.eval₂_map] at hroot
    have halg : (AdjoinRoot.of (Polynomial.cyclotomic (p ^ k) ℚ)).comp (Int.castRingHom ℚ) =
        algebraMap ℤ (ZetaField p k) := by
      ext n
      simp
    rwa [halg] at hroot)

@[simp]
theorem zetaRingToField_zetaZ (p k : ℕ) :
    zetaRingToField p k (zetaZ p k) = zetaQ p k := by
  simp [zetaRingToField, zetaQ, zetaZ]

@[simp]
theorem zetaRingToField_mk (p k : ℕ) (P : ℤ[X]) :
    zetaRingToField p k (AdjoinRoot.mk _ P) =
      AdjoinRoot.mk _ (P.map (Int.castRingHom ℚ)) := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => simp [Polynomial.map_add, hf, hg]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X]
    simp [zetaRingToField, zetaQ]

/-- The inclusion $\mathbb{Z}(\zeta_{p^k}) \hookrightarrow \mathbb{Q}(\zeta_{p^k})$ is
injective. -/
theorem zetaRingToField_injective (p k : ℕ) :
    Function.Injective (zetaRingToField p k) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using AdjoinRoot.induction_on with
  | ih P =>
    let ΦZ := Polynomial.cyclotomic (p ^ k) ℤ
    let ΦQ := Polynomial.cyclotomic (p ^ k) ℚ
    have hmZ : ΦZ.Monic := Polynomial.cyclotomic.monic (p ^ k) ℤ
    have hmQ : ΦQ.Monic := Polynomial.cyclotomic.monic (p ^ k) ℚ
    have hmapΦ : ΦZ.map (Int.castRingHom ℚ) = ΦQ :=
      Polynomial.map_cyclotomic (p ^ k) (Int.castRingHom ℚ)
    let R := P %ₘ ΦZ
    have hmk : AdjoinRoot.mk ΦZ P = AdjoinRoot.mk ΦZ R := by
      rw [← Polynomial.modByMonic_add_div P ΦZ]
      simp [R]
    rw [hmk, zetaRingToField_mk] at hx
    have hdvdQ : ΦQ ∣ R.map (Int.castRingHom ℚ) := AdjoinRoot.mk_eq_zero.mp hx
    have hdegR : (R.map (Int.castRingHom ℚ)).degree < ΦQ.degree := by
      refine (Polynomial.degree_map_le).trans_lt ?_
      have hlt := Polynomial.degree_modByMonic_lt P hmZ
      rwa [← hmapΦ, hmZ.degree_map (Int.castRingHom ℚ)]
    have hRmap0 : R.map (Int.castRingHom ℚ) = 0 := by
      have hmod0 : (R.map (Int.castRingHom ℚ)) %ₘ ΦQ = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hmQ).mpr hdvdQ
      have hself : (R.map (Int.castRingHom ℚ)) %ₘ ΦQ = R.map (Int.castRingHom ℚ) :=
        (Polynomial.modByMonic_eq_self_iff hmQ).mpr hdegR
      exact hself.symm.trans hmod0
    have hR0 : R = 0 :=
      Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hRmap0)
    rw [hmk, hR0, map_zero]

/-- $\zeta_{p^k}^{p^k} = 1$ in $\mathbb{Z}(\zeta_{p^k})$ for $1 \le k$. -/
theorem zetaZ_pow_primePow_eq_one (p k : ℕ) [hp : Fact p.Prime] (hk : 1 ≤ k) :
    zetaZ p k ^ p ^ k = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hmul := Polynomial.cyclotomic_prime_pow_mul_X_pow_sub_one ℤ p m
  have hmk := congrArg (AdjoinRoot.mk (Polynomial.cyclotomic (p ^ (m + 1)) ℤ)) hmul
  rw [map_mul, AdjoinRoot.mk_self, zero_mul, map_sub, map_pow, AdjoinRoot.mk_X, map_one] at hmk
  exact sub_eq_zero.mp hmk.symm

/-- $\zeta_{p^k}^{p^k} = 1$ in $\mathbb{Q}(\zeta_{p^k})$ for $1 \le k$. -/
theorem zetaQ_pow_primePow_eq_one (p k : ℕ) [hp : Fact p.Prime] (hk : 1 ≤ k) :
    zetaQ p k ^ p ^ k = 1 := by
  rw [← zetaRingToField_zetaZ, ← map_pow, zetaZ_pow_primePow_eq_one p k hk, map_one]

/-- $\zeta_{p^k}$ is a primitive $p^k$-th root of unity in $\mathbb{Q}(\zeta_{p^k})$ for
$1 \le k$. -/
theorem isPrimitiveRoot_zetaQ (p k : ℕ) [hp : Fact p.Prime] (hk : 1 ≤ k) :
    IsPrimitiveRoot (zetaQ p k) (p ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpow1 : zetaQ p (m + 1) ^ p ^ (m + 1) = 1 := zetaQ_pow_primePow_eq_one p (m + 1) (by omega)
  have hprev_ne : zetaQ p (m + 1) ^ p ^ m ≠ 1 := by
    intro h1
    have hroot : (Polynomial.eval₂RingHom (AdjoinRoot.of (Polynomial.cyclotomic (p ^ (m + 1)) ℚ))
        (zetaQ p (m + 1))) (∑ i ∈ Finset.range p, (X ^ p ^ m) ^ i) = 0 := by
      rw [← Polynomial.cyclotomic_prime_pow_eq_geom_sum (R := ℚ) hp.out (n := m)]
      exact AdjoinRoot.eval₂_root _
    rw [map_sum] at hroot
    have hsum : (∑ i ∈ Finset.range p,
        (Polynomial.eval₂RingHom (AdjoinRoot.of (Polynomial.cyclotomic (p ^ (m + 1)) ℚ))
          (zetaQ p (m + 1))) ((X ^ p ^ m) ^ i)) = (p : ZetaField p (m + 1)) := by
      calc
        _ = ∑ i ∈ Finset.range p, (zetaQ p (m + 1) ^ p ^ m) ^ i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [zetaQ, Polynomial.eval₂_pow, Polynomial.eval₂_X]
        _ = ∑ _ ∈ Finset.range p, (1 : ZetaField p (m + 1)) := by simp [h1]
        _ = (p : ZetaField p (m + 1)) := by simp
    rw [hsum] at hroot
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hinj : Function.Injective (algebraMap ℚ (ZetaField p (m + 1))) := RingHom.injective _
    exact hp0 (hinj (by simpa using hroot))
  refine IsPrimitiveRoot.iff_def (zetaQ p (m + 1)) (p ^ (m + 1)) |>.mpr ⟨hpow1, fun l hl ↦ ?_⟩
  have hord_dvd : orderOf (zetaQ p (m + 1)) ∣ p ^ (m + 1) := orderOf_dvd_of_pow_eq_one hpow1
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp.out).mp hord_dvd
  have hj_eq_succ : j = m + 1 := by
    by_contra hne
    have hj_m : j ≤ m := by omega
    have hdvd_m : orderOf (zetaQ p (m + 1)) ∣ p ^ m := by
      rw [hj_eq]
      exact pow_dvd_pow p hj_m
    exact hprev_ne (orderOf_dvd_iff_pow_eq_one.mp hdvd_m)
  have hord_eq : orderOf (zetaQ p (m + 1)) = p ^ (m + 1) := hj_eq.trans (by rw [hj_eq_succ])
  have hdvd_l : orderOf (zetaQ p (m + 1)) ∣ l := orderOf_dvd_of_pow_eq_one hl
  rwa [hord_eq] at hdvd_l

/-- Well-defined power $\zeta_{p^k}^a \in \mathbb{Z}(\zeta_{p^k})$ for
$a \in \mathbb{Z}/p^k\mathbb{Z}$. -/
@[nolint defsWithUnderscore]
noncomputable def zetaZPow (p k : ℕ) (a : ZMod (p ^ k)) : ZetaRing p k :=
  zetaZ p k ^ a.val

/-- Well-defined power $\zeta_{p^k}^a \in \mathbb{Q}(\zeta_{p^k})$ for
$a \in \mathbb{Z}/p^k\mathbb{Z}$. -/
@[nolint defsWithUnderscore]
noncomputable def zetaQPow (p k : ℕ) (a : ZMod (p ^ k)) : ZetaField p k :=
  zetaQ p k ^ a.val

@[simp]
theorem zetaRingToField_zetaZPow (p k : ℕ) (a : ZMod (p ^ k)) :
    zetaRingToField p k (zetaZPow p k a) = zetaQPow p k a := by
  simp [zetaZPow, zetaQPow]

theorem zetaZPow_natCast (p k : ℕ) [hp : Fact p.Prime] (hk : 1 ≤ k) (m : ℕ) :
    zetaZPow p k (m : ZMod (p ^ k)) = zetaZ p k ^ m := by
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.out.pos)⟩
  rw [zetaZPow, ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div m (p ^ k)]
  rw [pow_add, pow_mul, zetaZ_pow_primePow_eq_one p k hk, one_pow, mul_one]

theorem zetaQPow_natCast (p k : ℕ) [hp : Fact p.Prime] (hk : 1 ≤ k) (m : ℕ) :
    zetaQPow p k (m : ZMod (p ^ k)) = zetaQ p k ^ m := by
  rw [← zetaRingToField_zetaZPow, zetaZPow_natCast p k hk m, map_pow, zetaRingToField_zetaZ]

theorem zetaZPow_add (p k : ℕ) [hp : Fact p.Prime] (hk : 1 ≤ k) (a b : ZMod (p ^ k)) :
    zetaZPow p k (a + b) = zetaZPow p k a * zetaZPow p k b := by
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.out.pos)⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← Nat.cast_add]
  rw [zetaZPow_natCast p k hk, pow_add, zetaZPow, zetaZPow]

theorem zetaQPow_add (p k : ℕ) [hp : Fact p.Prime] (hk : 1 ≤ k) (a b : ZMod (p ^ k)) :
    zetaQPow p k (a + b) = zetaQPow p k a * zetaQPow p k b := by
  rw [← zetaRingToField_zetaZPow, zetaZPow_add p k hk, map_mul, zetaRingToField_zetaZPow,
    zetaRingToField_zetaZPow]

/-- Distinct residues modulo $p^k$ produce distinct powers $\zeta_{p^k}^a \in
\mathbb{Q}(\zeta_{p^k})$. -/
theorem zetaQPow_injective (p k : ℕ) [hp : Fact p.Prime] (hk : 1 ≤ k) :
    Function.Injective (zetaQPow p k) := by
  have hpos : 0 < p ^ k := Nat.pow_pos hp.out.pos
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt hpos⟩
  have hprim := isPrimitiveRoot_zetaQ p k hk
  have hne0 : zetaQ p k ≠ 0 := hprim.ne_zero (Nat.ne_of_gt hpos)
  have hlt_imp : ∀ {u v : ℕ}, u < v → v < p ^ k → zetaQ p k ^ u ≠ zetaQ p k ^ v := by
    intro u v huv hv heq
    have hmul : zetaQ p k ^ u * zetaQ p k ^ (v - u) = zetaQ p k ^ u * 1 := by
      rw [← pow_add, Nat.add_sub_of_le huv.le, mul_one, heq]
    have hpow1 : zetaQ p k ^ (v - u) = 1 := mul_left_cancel₀ (pow_ne_zero u hne0) hmul
    have hdvd : p ^ k ∣ v - u := ((IsPrimitiveRoot.iff_def _ _).mp hprim).2 (v - u) hpow1
    have hle : p ^ k ≤ v - u := Nat.le_of_dvd (by omega) hdvd
    omega
  intro a b hab
  dsimp only [zetaQPow] at hab
  rcases lt_trichotomy a.val b.val with hlt | heq | hgt
  · exact absurd hab (hlt_imp hlt (ZMod.val_lt b))
  · exact ZMod.val_injective (p ^ k) heq
  · exact absurd hab.symm (hlt_imp hgt (ZMod.val_lt a))

/-- Compatibility of $\zeta_{p^k}$-powers with reduction $\mathbb{Z}/p^\ell\mathbb{Z} \to
\mathbb{Z}/p^k\mathbb{Z}$ for $k \le \ell$. -/
theorem zetaZPow_cast (p k ℓ : ℕ) [hp : Fact p.Prime] (hk : 1 ≤ k) (hkℓ : k ≤ ℓ)
    (u' : ZMod (p ^ ℓ)) :
    zetaZPow p k (ZMod.castHom (pow_dvd_pow p hkℓ) (ZMod (p ^ k)) u') =
      zetaZ p k ^ u'.val := by
  have : NeZero (p ^ ℓ) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.out.pos)⟩
  have hcast : ZMod.castHom (pow_dvd_pow p hkℓ) (ZMod (p ^ k)) u' = (u'.val : ZMod (p ^ k)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val u']
    exact map_natCast _ u'.val
  rw [hcast, zetaZPow_natCast p k hk]

theorem zetaQPow_cast (p k ℓ : ℕ) [hp : Fact p.Prime] (hk : 1 ≤ k) (hkℓ : k ≤ ℓ)
    (u' : ZMod (p ^ ℓ)) :
    zetaQPow p k (ZMod.castHom (pow_dvd_pow p hkℓ) (ZMod (p ^ k)) u') =
      zetaQ p k ^ u'.val := by
  rw [← zetaRingToField_zetaZPow, zetaZPow_cast p k ℓ hk hkℓ, map_pow, zetaRingToField_zetaZ]

end CyclotomicRings

section QuotientMapPsi

/-- Lemma 3.2 (`body.tex:234-236`): the quotient ring homomorphism
$\psi_{p^k} : \mathbb{Z}(\zeta_{p^k}) \to \mathbb{F}_p$ sending $\mathbb{Z} \to \mathbb{F}_p$ mod
$p$ and $\zeta_{p^k} \mapsto 1$. -/
@[nolint defsWithUnderscore]
noncomputable def psiZeta (p k : ℕ) [hp : Fact p.Prime] (hk : 1 ≤ k) :
    ZetaRing p k →+* ZMod p :=
  AdjoinRoot.lift (Int.castRingHom (ZMod p)) 1 (by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Polynomial.eval₂_one_cyclotomic_prime_pow (Int.castRingHom (ZMod p)) m]
    simp)

@[simp]
theorem psiZeta_zetaZ (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    psiZeta p k hk (zetaZ p k) = 1 := by
  simp [psiZeta, zetaZ]

theorem psiZeta_intCast (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (n : ℤ) :
    psiZeta p k hk (n : ZetaRing p k) = (n : ZMod p) := by
  change psiZeta p k hk (AdjoinRoot.of _ n) = _
  simp [psiZeta]

theorem psiZeta_natCast (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (n : ℕ) :
    psiZeta p k hk (n : ZetaRing p k) = (n : ZMod p) := by
  change psiZeta p k hk ((n : ℤ) : ZetaRing p k) = _
  simp

@[simp]
theorem psiZeta_zetaZPow (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (a : ZMod (p ^ k)) :
    psiZeta p k hk (zetaZPow p k a) = 1 := by
  simp [zetaZPow]

/-- The ideal $\langle p, \zeta_{p^k} - 1 \rangle \subseteq \mathbb{Z}(\zeta_{p^k})$. -/
@[nolint defsWithUnderscore]
noncomputable def psiZetaIdeal (p k : ℕ) : Ideal (ZetaRing p k) :=
  Ideal.span ({(p : ZetaRing p k), zetaZ p k - 1} : Set (ZetaRing p k))

/-- Kernel characterization: $\ker(\psi_{p^k}) = \langle p, \zeta_{p^k} - 1 \rangle$. -/
theorem ker_psiZeta_eq (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    RingHom.ker (psiZeta p k hk) = psiZetaIdeal p k := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [RingHom.mem_ker] at hx
    induction x using AdjoinRoot.induction_on with
    | ih P =>
      have hImem : ∀ Q : ℤ[X],
          AdjoinRoot.mk (Polynomial.cyclotomic (p ^ k) ℤ) Q -
            ((Q.eval (1 : ℤ) : ℤ) : ZetaRing p k) ∈ psiZetaIdeal p k := by
        intro Q
        induction Q using Polynomial.induction_on' with
        | add f g hf hg =>
          have hsub : AdjoinRoot.mk (Polynomial.cyclotomic (p ^ k) ℤ) (f + g) -
              (((f + g).eval (1 : ℤ) : ℤ) : ZetaRing p k) =
              (AdjoinRoot.mk _ f - ((f.eval (1 : ℤ) : ℤ) : ZetaRing p k)) +
                (AdjoinRoot.mk _ g - ((g.eval (1 : ℤ) : ℤ) : ZetaRing p k)) := by
            simp [Polynomial.eval_add]
            ring
          rw [hsub]
          exact Ideal.add_mem _ hf hg
        | monomial n a =>
          have hpow : (zetaZ p k ^ n - 1 : ZetaRing p k) ∈ psiZetaIdeal p k := by
            induction n with
            | zero => simp
            | succ n ihn =>
              have hsplit : zetaZ p k ^ (n + 1) - 1 =
                  zetaZ p k ^ n * (zetaZ p k - 1) + (zetaZ p k ^ n - 1) := by ring
              rw [hsplit]
              refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) ihn
              exact Ideal.subset_span (by simp)
          have hmon : AdjoinRoot.mk (Polynomial.cyclotomic (p ^ k) ℤ) (Polynomial.monomial n a) -
              (((Polynomial.monomial n a).eval (1 : ℤ) : ℤ) : ZetaRing p k) =
              (a : ZetaRing p k) * (zetaZ p k ^ n - 1) := by
            rw [← Polynomial.C_mul_X_pow_eq_monomial]
            simp only [map_mul, AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
            change AdjoinRoot.of _ a * zetaZ p k ^ n - AdjoinRoot.of _ a =
              AdjoinRoot.of _ a * (zetaZ p k ^ n - 1)
            ring
          rw [hmon]
          exact Ideal.mul_mem_left _ _ hpow
      have hpsiP : psiZeta p k hk (AdjoinRoot.mk _ P) = ((P.eval (1 : ℤ) : ℤ) : ZMod p) := by
        have hdiff : AdjoinRoot.mk (Polynomial.cyclotomic (p ^ k) ℤ) P -
            ((P.eval (1 : ℤ) : ℤ) : ZetaRing p k) ∈ RingHom.ker (psiZeta p k hk) := by
          refine Ideal.span_le.mpr ?_ (hImem P)
          intro y hy
          rcases hy with rfl | rfl <;> simp [RingHom.mem_ker]
        rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hdiff
        simpa using hdiff
      rw [hpsiP] at hx
      have hdvd : (p : ℤ) ∣ P.eval (1 : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (P.eval (1 : ℤ)) p).mp hx
      obtain ⟨c, hc⟩ := hdvd
      have heval_mem : ((P.eval (1 : ℤ) : ℤ) : ZetaRing p k) ∈ psiZetaIdeal p k := by
        rw [hc, Int.cast_mul, Int.cast_natCast]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      have hdecomp : AdjoinRoot.mk (Polynomial.cyclotomic (p ^ k) ℤ) P =
          (AdjoinRoot.mk _ P - ((P.eval (1 : ℤ) : ℤ) : ZetaRing p k)) +
            ((P.eval (1 : ℤ) : ℤ) : ZetaRing p k) := by ring
      rw [hdecomp]
      exact Ideal.add_mem _ (hImem P) heval_mem
  · rw [psiZetaIdeal, Ideal.span_le]
    intro y hy
    rcases hy with rfl | rfl <;> simp [RingHom.mem_ker]

/-- Lemma 3.2 (`body.tex:234-236`): ring isomorphism
$\mathbb{Z}(\zeta_{p^k}) / \langle p, \zeta_{p^k} - 1 \rangle \simeq \mathbb{F}_p$. -/
@[nolint defsWithUnderscore]
noncomputable def psiZetaQuotEquiv (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    (ZetaRing p k ⧸ psiZetaIdeal p k) ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (ker_psiZeta_eq p k hk).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f := psiZeta p k hk) fun y ↦
      ⟨(y.val : ℤ), by simp⟩)

/-- Corollary 3.3 (`body.tex:248-250`): extension of $\psi_{p^k}$ to
$\mathbb{Z}(\zeta)[z]/\langle h(z) \rangle \to \mathbb{F}_p[z]/\langle \psi_{p^k}(h)(z) \rangle$. -/
@[nolint defsWithUnderscore]
noncomputable def psiPolyQuot {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (h : (ZetaRing p k)[X]) :
    PolyQuot (ZetaRing p k) h →+* PolyQuot (ZMod p) (h.map (psiZeta p k hk)) :=
  Ideal.Quotient.lift (Ideal.span ({h} : Set (ZetaRing p k)[X]))
    ((Ideal.Quotient.mk (Ideal.span ({h.map (psiZeta p k hk)} : Set (ZMod p)[X]))).comp
      (Polynomial.mapRingHom (psiZeta p k hk)))
    (by
      intro Q hQ
      rw [Ideal.mem_span_singleton] at hQ
      obtain ⟨c, rfl⟩ := hQ
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_mul,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨c.map (psiZeta p k hk), rfl⟩)

@[simp]
theorem psiPolyQuot_mk {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (h P : (ZetaRing p k)[X]) :
    psiPolyQuot hk h (Ideal.Quotient.mk _ P) =
      Ideal.Quotient.mk _ (P.map (psiZeta p k hk)) := by
  rfl

/-- Corollary 3.3: isomorphism
$\mathbb{Z}(\zeta)[z]/\langle h(z), p, \zeta - 1 \rangle \simeq
\mathbb{F}_p[z]/\langle \psi_{p^k}(h)(z) \rangle$. -/
@[nolint defsWithUnderscore]
noncomputable def psiPolyQuotEquiv {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (h : (ZetaRing p k)[X]) :
    ((ZetaRing p k)[X] ⧸
      Ideal.span ({h, Polynomial.C (p : ZetaRing p k),
        Polynomial.C (zetaZ p k - 1)} : Set (ZetaRing p k)[X])) ≃+*
      PolyQuot (ZMod p) (h.map (psiZeta p k hk)) := by
  let φ : (ZetaRing p k)[X] →+* PolyQuot (ZMod p) (h.map (psiZeta p k hk)) :=
    (Ideal.Quotient.mk (Ideal.span ({h.map (psiZeta p k hk)} : Set (ZMod p)[X]))).comp
      (Polynomial.mapRingHom (psiZeta p k hk))
  have hsurj : Function.Surjective φ := by
    intro q
    refine Submodule.Quotient.induction_on _ q fun Q ↦ ?_
    have hmap_surj : Function.Surjective (psiZeta p k hk) := fun y ↦ ⟨(y.val : ℤ), by simp⟩
    obtain ⟨P, hP⟩ := Polynomial.map_surjective (psiZeta p k hk) hmap_surj Q
    exact ⟨P, by simp [φ, hP]⟩
  have hker : RingHom.ker φ = Ideal.span ({h, Polynomial.C (p : ZetaRing p k),
      Polynomial.C (zetaZ p k - 1)} : Set (ZetaRing p k)[X]) := by
    refine le_antisymm ?_ ?_
    · intro P hP
      rw [RingHom.mem_ker] at hP
      change Ideal.Quotient.mk _ (P.map (psiZeta p k hk)) = 0 at hP
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hP
      obtain ⟨cBar, hcBar⟩ := hP
      have hmap_surj : Function.Surjective (psiZeta p k hk) := fun y ↦ ⟨(y.val : ℤ), by simp⟩
      obtain ⟨c, rfl⟩ := Polynomial.map_surjective (psiZeta p k hk) hmap_surj cBar
      let D := P - h * c
      have hD_map : D.map (psiZeta p k hk) = 0 := by
        simp [D, Polynomial.map_sub, Polynomial.map_mul, hcBar]
      have hD_mem : D ∈ Ideal.span ({h, Polynomial.C (p : ZetaRing p k),
          Polynomial.C (zetaZ p k - 1)} : Set (ZetaRing p k)[X]) := by
        rw [← Polynomial.sum_monomial_eq D]
        refine Ideal.sum_mem _ fun n _ ↦ ?_
        have hn0 : psiZeta p k hk (D.coeff n) = 0 := by
          simpa using congrArg (fun q ↦ q.coeff n) hD_map
        have hmem_psi : D.coeff n ∈ psiZetaIdeal p k := by
          rw [← ker_psiZeta_eq p k hk]
          exact hn0
        rw [psiZetaIdeal, Ideal.mem_span_pair] at hmem_psi
        obtain ⟨u, v, huv⟩ := hmem_psi
        have hmon : Polynomial.monomial n (D.coeff n) =
            Polynomial.monomial n u * Polynomial.C (p : ZetaRing p k) +
              Polynomial.monomial n v * Polynomial.C (zetaZ p k - 1) := by
          rw [← huv, map_add (Polynomial.monomial n), ← Polynomial.C_mul_X_pow_eq_monomial,
            ← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
            ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul]
          ring
        change Polynomial.monomial n (D.coeff n) ∈ _
        rw [hmon]
        refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_left _ _ ?_)
        · exact Ideal.subset_span (by simp)
        · exact Ideal.subset_span (by simp)
      have hP_eq : P = D + h * c := by simp [D]
      rw [hP_eq]
      exact Ideal.add_mem _ hD_mem (Ideal.mul_mem_right c _ (Ideal.subset_span (by simp)))
    · rw [Ideal.span_le]
      intro P hP
      rcases hP with rfl | rfl | rfl
      · simp [φ, RingHom.mem_ker]
      · change Ideal.Quotient.mk _ ((Polynomial.C (p : ZetaRing p k)).map (psiZeta p k hk)) = 0
        rw [Polynomial.map_C, psiZeta_natCast, ZMod.natCast_self, Polynomial.C_0, map_zero]
      · simp [φ, RingHom.mem_ker]
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

end QuotientMapPsi

section TorusRingsAndRank

/-- The modulus polynomial $z^{p^\ell} - 1 \in R[z]$. -/
@[nolint defsWithUnderscore]
noncomputable def zPowSubOne (R : Type*) [CommRing R] (p ℓ : ℕ) : R[X] :=
  Polynomial.X ^ (p ^ ℓ) - 1

theorem zPowSubOne_monic (R : Type*) [CommRing R] {p : ℕ} (hp : 1 ≤ p) (ℓ : ℕ) :
    (zPowSubOne R p ℓ).Monic :=
  Polynomial.monic_X_pow_sub_C 1 (Nat.ne_of_gt (Nat.pow_pos hp))

@[simp]
theorem natDegree_zPowSubOne (R : Type*) [CommRing R] [Nontrivial R] {p : ℕ} (_hp : 1 ≤ p)
    (ℓ : ℕ) :
    (zPowSubOne R p ℓ).natDegree = p ^ ℓ := by
  simpa [zPowSubOne] using Polynomial.natDegree_X_pow_sub_C (n := p ^ ℓ) (a := (1 : R))

@[simp]
theorem map_zPowSubOne {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (p ℓ : ℕ) :
    (zPowSubOne R p ℓ).map φ = zPowSubOne S p ℓ := by
  simp [zPowSubOne]

/-- Definition 3.1 (`body.tex:218-219`): $\overline{T}_\ell =
\mathbb{F}_p[z]/\langle z^{p^\ell} - 1 \rangle$. -/
@[nolint defsWithUnderscore]
abbrev TBar (p ℓ : ℕ) :=
  PolyQuot (ZMod p) (zPowSubOne (ZMod p) p ℓ)

/-- Definition 3.1 (`body.tex:220-222`): $T_\ell^k =
\mathbb{Z}(\zeta_{p^k})[z]/\langle z^{p^\ell} - 1 \rangle$. -/
@[nolint defsWithUnderscore]
abbrev TRing (p k ℓ : ℕ) :=
  PolyQuot (ZetaRing p k) (zPowSubOne (ZetaRing p k) p ℓ)

/-- Field-coefficient torus ring $\mathbb{Q}(\zeta_{p^k})[z]/\langle z^{p^\ell} - 1 \rangle$. -/
@[nolint defsWithUnderscore]
abbrev TQRing (p k ℓ : ℕ) :=
  PolyQuot (ZetaField p k) (zPowSubOne (ZetaField p k) p ℓ)

/-- Canonical ring inclusion $T_\ell^k \to
\mathbb{Q}(\zeta_{p^k})[z]/\langle z^{p^\ell} - 1 \rangle$. -/
@[nolint defsWithUnderscore]
noncomputable def tRingToTQ (p k ℓ : ℕ) : TRing p k ℓ →+* TQRing p k ℓ :=
  Ideal.Quotient.lift (Ideal.span ({zPowSubOne (ZetaRing p k) p ℓ} : Set (ZetaRing p k)[X]))
    ((Ideal.Quotient.mk _).comp (Polynomial.mapRingHom (zetaRingToField p k)))
    (by
      intro Q hQ
      rw [Ideal.mem_span_singleton] at hQ
      obtain ⟨c, rfl⟩ := hQ
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_mul,
        map_zPowSubOne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨c.map (zetaRingToField p k), rfl⟩)

@[simp]
theorem tRingToTQ_mk (p k ℓ : ℕ) (P : (ZetaRing p k)[X]) :
    tRingToTQ p k ℓ (Ideal.Quotient.mk _ P) =
      Ideal.Quotient.mk _ (P.map (zetaRingToField p k)) := by
  rfl

/-- Reduction homomorphism $\psi_{p^k} : T_\ell^k \to \overline{T}_\ell$. -/
@[nolint defsWithUnderscore]
noncomputable def psiTRing (p k ℓ : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    TRing p k ℓ →+* TBar p ℓ :=
  Ideal.Quotient.lift (Ideal.span ({zPowSubOne (ZetaRing p k) p ℓ} : Set (ZetaRing p k)[X]))
    ((Ideal.Quotient.mk _).comp (Polynomial.mapRingHom (psiZeta p k hk)))
    (by
      intro Q hQ
      rw [Ideal.mem_span_singleton] at hQ
      obtain ⟨c, rfl⟩ := hQ
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_mul,
        map_zPowSubOne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨c.map (psiZeta p k hk), rfl⟩)

@[simp]
theorem psiTRing_mk (p k ℓ : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (P : (ZetaRing p k)[X]) :
    psiTRing p k ℓ hk (Ideal.Quotient.mk _ P) =
      Ideal.Quotient.mk _ (P.map (psiZeta p k hk)) := by
  rfl

/-- Lemma 3.4 (`body.tex:257-261`): for any matrix $A$ with entries in
$T_\ell^k$, $\mathrm{rank}_{\mathbb{F}_p} \psi_{p^k}(A) \le \mathrm{rank}_{\mathbb{Q}(\zeta)} A$. -/
theorem polyRank_psiTRing_le {p k ℓ : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k) {m r : Type*}
    [Finite m] [Fintype r] (A : Matrix m r (TRing p k ℓ)) :
    polyRank (zPowSubOne (ZMod p) p ℓ) (A.map (psiTRing p k ℓ hk)) ≤
      polyRank (zPowSubOne (ZetaField p k) p ℓ) (A.map (tRingToTQ p k ℓ)) := by
  classical
  have hp1 : 1 ≤ p := hp.out.pos
  have : Nontrivial (ZetaRing p k) := (zetaRingToField p k).domain_nontrivial
  have hmZ : (zPowSubOne (ZetaRing p k) p ℓ).Monic := zPowSubOne_monic _ hp1 ℓ
  have hmQ : (zPowSubOne (ZetaField p k) p ℓ).Monic := zPowSubOne_monic _ hp1 ℓ
  have hmF : (zPowSubOne (ZMod p) p ℓ).Monic := zPowSubOne_monic _ hp1 ℓ
  have hdegQ : (zPowSubOne (ZetaField p k) p ℓ).natDegree = p ^ ℓ :=
    natDegree_zPowSubOne _ hp1 ℓ
  have hdegF : (zPowSubOne (ZMod p) p ℓ).natDegree = p ^ ℓ :=
    natDegree_zPowSubOne _ hp1 ℓ
  have hrep : ∀ (i : m) (j : r), ∃ P : (ZetaRing p k)[X],
      Ideal.Quotient.mk _ P = A i j := fun i j ↦ Submodule.Quotient.mk_surjective _ (A i j)
  choose P hP using hrep
  let Cint : Matrix (Fin (p ^ ℓ) × m) r (ZetaRing p k) :=
    Matrix.of fun (d, i) j ↦ (P i j %ₘ zPowSubOne (ZetaRing p k) p ℓ).coeff d.1
  let eQ : (Fin (p ^ ℓ) × m) ≃ (Fin (zPowSubOne (ZetaField p k) p ℓ).natDegree × m) :=
    Equiv.prodCongr (finCongr hdegQ.symm) (Equiv.refl m)
  let eF : (Fin (p ^ ℓ) × m) ≃ (Fin (zPowSubOne (ZMod p) p ℓ).natDegree × m) :=
    Equiv.prodCongr (finCongr hdegF.symm) (Equiv.refl m)
  have hCQ : Matrix.reindex eQ (Equiv.refl r) (Cint.map (zetaRingToField p k)) =
      coeffMatrix (zPowSubOne (ZetaField p k) p ℓ) (A.map (tRingToTQ p k ℓ)) := by
    ext ⟨d, i⟩ j
    simp only [eQ, Cint, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm,
      Equiv.refl_symm, Equiv.prodCongr_apply, Prod.map_apply, finCongr_symm, finCongr_apply,
      Equiv.refl_apply, Matrix.map_apply, Matrix.of_apply, Fin.val_cast, coeffMatrix_apply]
    rw [← hP i j, tRingToTQ_mk, polyRem_mk_of_monic hmQ, ← Polynomial.coeff_map,
      Polynomial.map_modByMonic (zetaRingToField p k) hmZ, map_zPowSubOne]
  have hCF : Matrix.reindex eF (Equiv.refl r) (Cint.map (psiZeta p k hk)) =
      coeffMatrix (zPowSubOne (ZMod p) p ℓ) (A.map (psiTRing p k ℓ hk)) := by
    ext ⟨d, i⟩ j
    simp only [eF, Cint, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodCongr_symm,
      Equiv.refl_symm, Equiv.prodCongr_apply, Prod.map_apply, finCongr_symm, finCongr_apply,
      Equiv.refl_apply, Matrix.map_apply, Matrix.of_apply, Fin.val_cast, coeffMatrix_apply]
    rw [← hP i j, psiTRing_mk, polyRem_mk_of_monic hmF, ← Polynomial.coeff_map,
      Polynomial.map_modByMonic (psiZeta p k hk) hmZ, map_zPowSubOne]
  rw [polyRank_coeffMatrix, polyRank_coeffMatrix, ← hCF, ← hCQ,
    Matrix.rank_reindex, Matrix.rank_reindex]
  let rk := (Cint.map (zetaRingToField p k)).rank
  have hminors :=
    (Matrix.rank_le_iff_forall_det_submatrix_eq_zero (A := Cint.map (zetaRingToField p k))
      (p := rk)).mp (le_refl rk)
  refine (Matrix.rank_le_iff_forall_det_submatrix_eq_zero (A := Cint.map (psiZeta p k hk))
    (p := rk)).mpr fun row col ↦ ?_
  have hdetQ : (zetaRingToField p k) ((Cint.submatrix row col).det) = 0 := by
    rw [RingHom.map_det_submatrix]
    exact hminors row col
  have hdet0 : (Cint.submatrix row col).det = 0 :=
    (map_eq_zero_iff (zetaRingToField p k) (zetaRingToField_injective p k)).mp hdetQ
  rw [← RingHom.map_det_submatrix, hdet0, map_zero]

/-- `crank` form of Lemma 3.4: applying $\psi_{p^k}$ to a finite family of
matrices over $T_\ell^k$ cannot increase `crank`. -/
theorem crank_psiTRing_le {p k ℓ : ℕ} [Fact p.Prime] (hk : 1 ≤ k) {ι m r : Type*}
    [Finite ι] [Finite m] [Fintype r] (T : ι → Matrix m r (TRing p k ℓ)) :
    crank (zPowSubOne (ZMod p) p ℓ) (fun t ↦ (T t).map (psiTRing p k ℓ hk)) ≤
      crank (zPowSubOne (ZetaField p k) p ℓ) (fun t ↦ (T t).map (tRingToTQ p k ℓ)) := by
  have hF : (concatCols fun t ↦ (T t).map (psiTRing p k ℓ hk)) =
      (concatCols T).map (psiTRing p k ℓ hk) := by
    ext ⟨t, i⟩ j
    simp [concatCols_apply]
  have hQ : (concatCols fun t ↦ (T t).map (tRingToTQ p k ℓ)) =
      (concatCols T).map (tRingToTQ p k ℓ) := by
    ext ⟨t, i⟩ j
    simp [concatCols_apply]
  rw [crank_def, crank_def, hF, hQ]
  exact polyRank_psiTRing_le hk (concatCols T)

end TorusRingsAndRank

section VandermondeMatrix

/-- Monomial power $z^m \in \overline{T}_\ell$ depends only on $m \bmod p^\ell$. -/
theorem tBarZPow_nat (p ℓ : ℕ) (m : ℕ) :
    (Ideal.Quotient.mk (Ideal.span ({zPowSubOne (ZMod p) p ℓ} : Set (ZMod p)[X]))
        (Polynomial.X ^ m) : TBar p ℓ) =
      Ideal.Quotient.mk _ (Polynomial.X ^ (m : ZMod (p ^ ℓ)).val) := by
  rw [ZMod.val_natCast]
  let π := Ideal.Quotient.mk (Ideal.span ({zPowSubOne (ZMod p) p ℓ} : Set (ZMod p)[X]))
  have hz1 : π (Polynomial.X ^ (p ^ ℓ)) = 1 := by
    rw [← sub_eq_zero, ← map_one π, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  change π (Polynomial.X ^ m) = π (Polynomial.X ^ (m % p ^ ℓ))
  conv_lhs => rw [← Nat.mod_add_div m (p ^ ℓ)]
  rw [pow_add, pow_mul, map_mul, map_pow π (Polynomial.X ^ p ^ ℓ), hz1, one_pow, mul_one]

/-- Definition 3.5 (`body.tex:278-281`): the Vandermonde torus matrix $M_{p^\ell, n}$ over
$\overline{T}_\ell$ with entry $z^{\langle u, v \rangle}$ at
$(u, v) \in (\mathbb{Z}/p^\ell\mathbb{Z})^n \times (\mathbb{Z}/p^\ell\mathbb{Z})^n$. -/
@[nolint defsWithUnderscore]
noncomputable def vandermondeZModMat (p ℓ n : ℕ) :
    Matrix (Fin n → ZMod (p ^ ℓ)) (Fin n → ZMod (p ^ ℓ)) (TBar p ℓ) :=
  Matrix.of fun u v ↦ Ideal.Quotient.mk _ (Polynomial.X ^ (dotProduct u v).val)

@[simp]
theorem vandermondeZModMat_apply (p ℓ n : ℕ) (u v : Fin n → ZMod (p ^ ℓ)) :
    vandermondeZModMat p ℓ n u v =
      Ideal.Quotient.mk _ (Polynomial.X ^ (dotProduct u v).val) := by
  rfl

/-- Row-restricted submatrix $M_{p^\ell, n}(V)$ indexed by $f : \iota \to
(\mathbb{Z}/p^\ell\mathbb{Z})^n$ (`body.tex:290`). -/
@[nolint defsWithUnderscore]
noncomputable def vandermondeZModSubmat (p ℓ n : ℕ) {ι : Type*}
    (f : ι → (Fin n → ZMod (p ^ ℓ))) :
    Matrix ι (Fin n → ZMod (p ^ ℓ)) (TBar p ℓ) :=
  (vandermondeZModMat p ℓ n).submatrix f id

@[simp]
theorem vandermondeZModSubmat_apply (p ℓ n : ℕ) {ι : Type*}
    (f : ι → (Fin n → ZMod (p ^ ℓ))) (i : ι) (v : Fin n → ZMod (p ^ ℓ)) :
    vandermondeZModSubmat p ℓ n f i v = vandermondeZModMat p ℓ n (f i) v := by
  rfl

/-- The $1 \times (p^\ell)^n$ row vector $M_{p^\ell, n}(u)$ corresponding to
$u \in (\mathbb{Z}/p^\ell\mathbb{Z})^n$ (`body.tex:290`). -/
@[nolint defsWithUnderscore]
noncomputable def vandermondeZModRow (p ℓ n : ℕ) (u : Fin n → ZMod (p ^ ℓ)) :
    Matrix Unit (Fin n → ZMod (p ^ ℓ)) (TBar p ℓ) :=
  Matrix.of fun _ v ↦ vandermondeZModMat p ℓ n u v

@[simp]
theorem vandermondeZModRow_apply (p ℓ n : ℕ) (u v : Fin n → ZMod (p ^ ℓ)) (star : Unit) :
    vandermondeZModRow p ℓ n u star v = vandermondeZModMat p ℓ n u v := by
  rfl

end VandermondeMatrix

end Papers.arxiv_2110_14889
