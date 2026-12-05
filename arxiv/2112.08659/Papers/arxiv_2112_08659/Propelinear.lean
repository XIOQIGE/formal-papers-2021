module

public import Papers.arxiv_2112_08659.Defs

import TauCeti.InformationTheory.Hamming

/-!
# Perfection and Propelinearity of Concatenated Mollard Codes from Regular Subgroups of `GA(r, F)`

This module formalizes Sections 3.1 and 3.2 of Ivan Mogilnykh, *"q-ary propelinear perfect codes
from the regular subgroups of the GA(r,q) and their ranks"*, `arXiv:2112.08659v1` (2021; CC0 1.0
public-domain dedication), under standard Lean axioms:

1. **Concatenated Mollard / Romanov $1$-perfect codes (Section 3.1)**: For every finite field $F$
   of order $q$, dimension parameter $r \in \mathbb{N}$, and permutation
   $\tau \in \mathrm{Sym}(F^r)$, we compute the exact coset cardinalities
   $|C_a| = q^{(q^r - 1)/(q - 1) - r}$ and $|D_a| = q^{q^r - (r + 1)}$, deduce the codeword count
   $|S_\tau| = q^{(q^{r + 1} - 1)/(q - 1) - (r + 1)}$ and sphere-packing identity
   $|S_\tau| \cdot V_q(n_{r + 1}, 1) = q^{n_{r + 1}}$, prove pairwise Hamming distance at least $3$
   between distinct codewords of $S_\tau$, and establish $1$-perfection of both `mollardCode τ` and
   `mollardFinCode τ` together with exact minimum distance $3$ and covering radius $1$ when
   $1 \le r$.
2. **Monomial action of $\mathrm{GL}(r, F)$ on projective coordinates**: Every invertible matrix
   $M \in \mathrm{GL}(r, F)$ induces a permutation `projPerm M` of
   `Projectivization F (Fin r → F)` and a $1$-cocycle `projCocycle M` valued in $F^\times$
   satisfying $M v_p = \mathrm{projCocycle}(M, p) \cdot v_{\mathrm{projPerm}(M)(p)}$. Bundling
   these via `TauCeti.monomialEquiv` yields a group homomorphism `glProjMonomialHom` into linear
   Hamming isometries of `Projectivization F (Fin r → F) → F` whose parity-check syndrome is
   $\mathrm{GL}(r, F)$-equivariant: $H_C (M \cdot x) = M (H_C x)$.
3. **Affine coordinate-permutation action and propelinearity of $S_\tau$ (Section 3.2)**: Every
   affine transformation $\gamma \in \mathrm{GA}(r, F)$ acts by coordinate relabelling
   `gaAffinePermHom` on `(Fin r → F) → F`, preserving Hamming distance and mapping each coset $D_u$
   into $D_{M_\gamma u}$. Given a regular subgroup $G \le \mathrm{GA}(r, F)$ and an automorphism
   $T \in \mathrm{Aut}(G)$ with induced permutation $\tau$, coupling `glProjMonomialHom` on the
   projective block with `gaAffinePermHom` on the affine block produces a regular subgroup of
   $\mathrm{Aut}(S_\tau)$, proving that `mollardCode (hG.inducedPerm T)` and
   `mollardFinCode (hG.inducedPerm T)` are propelinear $1$-perfect codes.

## Main declarations

* `Papers.arxiv_2112_08659.natCard_hammingCoset`,
  `Papers.arxiv_2112_08659.natCard_affineCoset`,
  `Papers.arxiv_2112_08659.natCard_mollardCode`,
  `Papers.arxiv_2112_08659.natCard_mollardCode_mul_hammingBallVolume_one`.
* `Papers.arxiv_2112_08659.three_le_hammingDist_of_mem_mollardCode`,
  `Papers.arxiv_2112_08659.pairwiseDisjoint_hammingBall_one_mollardCode`,
  `Papers.arxiv_2112_08659.isPerfectCode_mollardCode`,
  `Papers.arxiv_2112_08659.isPerfectCode_mollardFinCode`,
  `Papers.arxiv_2112_08659.hammingMinDist_mollardCode`,
  `Papers.arxiv_2112_08659.coveringRadius_mollardCode`,
  `Papers.arxiv_2112_08659.hammingMinDist_mollardFinCode`,
  `Papers.arxiv_2112_08659.coveringRadius_mollardFinCode`.
* `Papers.arxiv_2112_08659.projPerm`, `Papers.arxiv_2112_08659.projCocycle`,
  `Papers.arxiv_2112_08659.mulVec_rep_eq_projCocycle_smul`,
  `Papers.arxiv_2112_08659.projCocycle_mul`, `Papers.arxiv_2112_08659.glProjMonomialHom`,
  `Papers.arxiv_2112_08659.mulVec_hammingParityCheck_glProjMonomialHom`.
* `Papers.arxiv_2112_08659.gaAffinePermHom`,
  `Papers.arxiv_2112_08659.gaAffinePermHom_mem_affineComp_iff`,
  `Papers.arxiv_2112_08659.gaAffinePermHom_mem_affineCoset`,
  `Papers.arxiv_2112_08659.add_gaAffinePermHom_mem_affineCoset`.
* `Papers.arxiv_2112_08659.mollardShiftAut`, `Papers.arxiv_2112_08659.mollardShiftAut_mul`,
  `Papers.arxiv_2112_08659.mollardShiftAut_mem_codeAut`,
  `Papers.arxiv_2112_08659.isPropelinear_mollardCode`,
  `Papers.arxiv_2112_08659.isPropelinear_and_isPerfectCode_mollardCode`,
  `Papers.arxiv_2112_08659.isPropelinear_mollardFinCode`,
  `Papers.arxiv_2112_08659.isPropelinear_and_isPerfectCode_mollardFinCode`.

## Source correspondence

* `main.tex` (Section 3.1, , lines 151–156):
  `natCard_hammingCoset`, `natCard_affineCoset`, `natCard_mollardCode`,
  `natCard_mollardCode_mul_hammingBallVolume_one`, `three_le_hammingDist_of_mem_mollardCode`,
  `pairwiseDisjoint_hammingBall_one_mollardCode`, `isPerfectCode_mollardCode`,
  `isPerfectCode_mollardFinCode`, `hammingMinDist_mollardCode`, `coveringRadius_mollardCode`.
* `main.tex` (Section 3.2, second unlabelled theorem, lines 161–180):
  `projPerm`, `projCocycle`, `glProjMonomialHom`, `mulVec_hammingParityCheck_glProjMonomialHom`,
  `gaAffinePermHom`, `add_gaAffinePermHom_mem_affineCoset`, `mollardShiftAut`,
  `isPropelinear_mollardCode`, `isPropelinear_and_isPerfectCode_mollardCode`,
  `isPropelinear_mollardFinCode`, `isPropelinear_and_isPerfectCode_mollardFinCode`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_08659

open Finset Function Matrix

/-! ### 1. Coset cardinalities, minimum distance, and `1`-perfection of `mollardCode` -/

section ConcatenationPerfection

private lemma add_one_le_pow_of_two_le {q : ℕ} (hq : 2 ≤ q) (r : ℕ) : r + 1 ≤ q ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow : 1 ≤ q ^ r := Nat.one_le_pow r q (by omega)
    calc
      (r + 1) + 1 ≤ q ^ r + q ^ r := by omega
      _ = 2 * q ^ r := (two_mul _).symm
      _ ≤ q * q ^ r := Nat.mul_le_mul_right _ hq
      _ = q ^ (r + 1) := (pow_succ' _ _).symm

private lemma sub_one_mul_geomLength_add_one {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    (q - 1) * ((q ^ m - 1) / (q - 1)) + 1 = q ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← geomLength_add_pow hq m, mul_add, add_right_comm, ih, pow_succ']
    calc
      q ^ m + (q - 1) * q ^ m = (1 + (q - 1)) * q ^ m := by rw [add_mul, one_mul]
      _ = q * q ^ m := by rw [Nat.add_sub_of_le (by omega : 1 ≤ q)]

private lemma add_one_lt_geomLength_succ {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) :
    r + 1 < (q ^ (r + 1) - 1) / (q - 1) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [geomLength_eq_sum_range hq 2, Finset.sum_range_succ, Finset.sum_range_one, pow_zero,
        pow_one]
      omega
    · have ih' := ih (by omega)
      have hstep := geomLength_add_pow hq (r + 1)
      have hpow : 1 ≤ q ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
      omega

/-- Every syndrome coset `hammingCoset F r a` has cardinality $q^{(q^r - 1)/(q - 1) - r}$. -/
theorem natCard_hammingCoset (F : Type*) [Field F] [Fintype F] (r : ℕ) (a : Fin r → F) :
    Nat.card (hammingCoset F r a) =
      Fintype.card F ^ ((Fintype.card F ^ r - 1) / (Fintype.card F - 1) - r) := by
  obtain ⟨x₀, hx₀⟩ := hammingCoset_nonempty F r a
  let e : hammingComp F r ≃ hammingCoset F r a :=
    { toFun := fun z ↦ ⟨x₀ + z.1, (add_mem_hammingCoset_iff hx₀).mpr z.2⟩
      invFun := fun x ↦ ⟨x.1 - x₀, sub_mem_hammingComp_of_mem_hammingCoset x.2 hx₀⟩
      left_inv := fun z ↦ Subtype.ext (add_sub_cancel_left x₀ z.1)
      right_inv := fun x ↦ Subtype.ext (add_sub_cancel x₀ x.1) }
  rw [← Nat.card_congr e, Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
    finrank_hammingComp]

/-- Every extended-affine coset `affineCoset F r a` has cardinality $q^{q^r - (r + 1)}$. -/
theorem natCard_affineCoset (F : Type*) [Field F] [Fintype F] (r : ℕ) (a : Fin r → F) :
    Nat.card (affineCoset F r a) = Fintype.card F ^ (Fintype.card F ^ r - (r + 1)) := by
  let e : affineComp F r ≃ affineCoset F r a :=
    { toFun := fun d ↦ ⟨d.1 + cosetLeader F r a,
        mem_affineCoset_iff_sub.mpr (by rw [add_sub_cancel_right]; exact d.2)⟩
      invFun := fun y ↦ ⟨y.1 - cosetLeader F r a, mem_affineCoset_iff_sub.mp y.2⟩
      left_inv := fun d ↦ Subtype.ext (add_sub_cancel_right d.1 _)
      right_inv := fun y ↦ Subtype.ext (sub_add_cancel y.1 _) }
  rw [← Nat.card_congr e, Module.natCard_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
    finrank_affineComp]

private noncomputable def mollardSigmaEquiv {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (τ : Equiv.Perm (Fin r → F)) :
    (Σ a : Fin r → F, codeConcat (hammingCoset F r a) (affineCoset F r (τ a))) ≃
      mollardCode τ where
  toFun s := ⟨s.2.1, mem_mollardCode_iff.mpr ⟨s.1, s.2.2⟩⟩
  invFun w :=
    ⟨hammingParityCheck F r *ᵥ (w.1 ∘ Sum.inl), w.1, by
      refine mem_codeConcat_iff_comp.mpr ⟨mem_hammingCoset_iff.mpr rfl, ?_⟩
      have hw : wordConcat (w.1 ∘ Sum.inl) (w.1 ∘ Sum.inr) ∈ mollardCode τ := by
        rw [wordConcat_surjective]
        exact w.2
      exact wordConcat_mem_mollardCode_iff.mp hw⟩
  left_inv := by
    rintro ⟨a, w, hw⟩
    have ha : hammingParityCheck F r *ᵥ (w ∘ Sum.inl) = a :=
      mem_hammingCoset_iff.mp (mem_codeConcat_iff_comp.mp hw).1
    refine Sigma.ext ha ?_
    subst ha
    rfl
  right_inv _ := rfl

/-- Over any finite field `F` of order `q`, `mollardCode τ` has exact cardinality
$q^{(q^{r + 1} - 1)/(q - 1) - (r + 1)}$. -/
theorem natCard_mollardCode {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (τ : Equiv.Perm (Fin r → F)) :
    Nat.card (mollardCode τ) =
      Fintype.card F ^ ((Fintype.card F ^ (r + 1) - 1) / (Fintype.card F - 1) - (r + 1)) := by
  classical
  rw [← Nat.card_congr (mollardSigmaEquiv τ), Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hterm : ∀ a : Fin r → F,
      Fintype.card (codeConcat (hammingCoset F r a) (affineCoset F r (τ a))) =
        Fintype.card F ^ (((Fintype.card F ^ r - 1) / (Fintype.card F - 1) - r) +
          (Fintype.card F ^ r - (r + 1))) := fun a ↦ by
    rw [← Nat.card_eq_fintype_card, natCard_codeConcat, natCard_hammingCoset, natCard_affineCoset,
      ← pow_add]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    smul_eq_mul, ← pow_add]
  congr 1
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hle1 := le_geomLength hq r
  have hle2 := add_one_le_pow_of_two_le hq r
  have hsum := geomLength_add_pow hq r
  omega

/-- Sphere-packing identity $|S_\tau| \cdot V_q(n_{r + 1}, 1) = q^{n_{r + 1}}$ for `mollardCode τ`
on `Projectivization F (Fin r → F) ⊕ (Fin r → F)`. -/
theorem natCard_mollardCode_mul_hammingBallVolume_one {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (τ : Equiv.Perm (Fin r → F)) :
    Nat.card (mollardCode τ) *
        TauCeti.hammingBallVolume (Fintype.card F)
          (Fintype.card (Projectivization F (Fin r → F) ⊕ (Fin r → F))) 1 =
      Fintype.card F ^ Fintype.card (Projectivization F (Fin r → F) ⊕ (Fin r → F)) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hvol : TauCeti.hammingBallVolume (Fintype.card F)
      (Fintype.card (Projectivization F (Fin r → F) ⊕ (Fin r → F))) 1 =
      Fintype.card F ^ (r + 1) := by
    rw [card_mollardCoord, TauCeti.hammingBallVolume_succ, TauCeti.hammingBallVolume_zero_right,
      TauCeti.hammingSphereVolume_def, Nat.choose_one_right, pow_one, mul_comm, add_comm]
    exact sub_one_mul_geomLength_add_one hq (r + 1)
  have hle : r + 1 ≤ (Fintype.card F ^ (r + 1) - 1) / (Fintype.card F - 1) :=
    le_geomLength hq (r + 1)
  rw [natCard_mollardCode, hvol, card_mollardCoord, ← pow_add, Nat.sub_add_cancel hle]

private lemma two_le_hammingNorm_of_sum_eq_zero {ι F : Type*} [Fintype ι] [AddCommGroup F]
    [DecidableEq F] {z : ι → F} (hz0 : z ≠ 0) (hsum : ∑ i : ι, z i = 0) :
    2 ≤ hammingNorm z := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < hammingNorm z := hammingNorm_pos_iff.mpr hz0
  have h1 : (Finset.univ.filter fun i : ι ↦ z i ≠ 0).card = 1 := by
    change hammingNorm z = 1
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
  have hi₀_mem : i₀ ∈ Finset.univ.filter fun i : ι ↦ z i ≠ 0 := by
    rw [hi₀]
    exact Finset.mem_singleton_self i₀
  have hsum_eq : ∑ i : ι, z i = z i₀ := by
    refine Fintype.sum_eq_single i₀ fun i hi ↦ ?_
    by_contra hzi
    have hmem : i ∈ ({i₀} : Finset ι) := hi₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hzi⟩
    exact hi (Finset.mem_singleton.mp hmem)
  exact (Finset.mem_filter.mp hi₀_mem).2 (hsum_eq ▸ hsum)

/-- Any two distinct codewords of `mollardCode τ` are at Hamming distance at least `3`. -/
theorem three_le_hammingDist_of_mem_mollardCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r : ℕ} {τ : Equiv.Perm (Fin r → F)}
    {w₁ w₂ : Projectivization F (Fin r → F) ⊕ (Fin r → F) → F}
    (hw₁ : w₁ ∈ mollardCode τ) (hw₂ : w₂ ∈ mollardCode τ) (hne : w₁ ≠ w₂) :
    3 ≤ hammingDist w₁ w₂ := by
  set x₁ := w₁ ∘ Sum.inl
  set y₁ := w₁ ∘ Sum.inr
  set x₂ := w₂ ∘ Sum.inl
  set y₂ := w₂ ∘ Sum.inr
  have hw₁_eq : wordConcat x₁ y₁ = w₁ := wordConcat_surjective w₁
  have hw₂_eq : wordConcat x₂ y₂ = w₂ := wordConcat_surjective w₂
  rw [← hw₁_eq, ← hw₂_eq, hammingDist_wordConcat]
  set a₁ := hammingParityCheck F r *ᵥ x₁
  set a₂ := hammingParityCheck F r *ᵥ x₂
  have hy₁ : y₁ ∈ affineCoset F r (τ a₁) :=
    wordConcat_mem_mollardCode_iff.mp (hw₁_eq.symm ▸ hw₁)
  have hy₂ : y₂ ∈ affineCoset F r (τ a₂) :=
    wordConcat_mem_mollardCode_iff.mp (hw₂_eq.symm ▸ hw₂)
  by_cases ha : a₁ = a₂
  · by_cases hx : x₁ = x₂
    · have hy_ne : y₁ ≠ y₂ := fun hy ↦ hne (by rw [← hw₁_eq, ← hw₂_eq, hx, hy])
      have hsub : y₁ - y₂ ∈ affineComp F r :=
        sub_mem_affineComp_of_mem_affineCoset hy₁ (ha ▸ hy₂)
      have h3 : 3 ≤ hammingDist y₁ y₂ := by
        rw [TauCeti.hammingDist_eq_hammingNorm_sub]
        exact three_le_hammingNorm_of_mem_affineComp hsub (sub_ne_zero.mpr hy_ne)
      omega
    · have hsub : x₁ - x₂ ∈ hammingComp F r :=
        sub_mem_hammingComp_of_mem_hammingCoset (mem_hammingCoset_iff.mpr rfl)
          (mem_hammingCoset_iff.mpr ha.symm)
      have h3 : 3 ≤ hammingDist x₁ x₂ := by
        rw [TauCeti.hammingDist_eq_hammingNorm_sub]
        exact TauCeti.three_le_hammingNorm_of_mem_projectiveHammingCode hsub (sub_ne_zero.mpr hx)
      omega
  · have hx_ne : x₁ ≠ x₂ := fun hx ↦ ha (congrArg (hammingParityCheck F r *ᵥ ·) hx)
    have hx1 : 1 ≤ hammingDist x₁ x₂ := Nat.succ_le_of_lt (hammingDist_pos.mpr hx_ne)
    obtain ⟨hsum₁, hvec₁⟩ := mem_affineCoset_iff.mp hy₁
    obtain ⟨hsum₂, hvec₂⟩ := mem_affineCoset_iff.mp hy₂
    have hy_ne : y₁ ≠ y₂ := fun hy ↦ by
      rw [hy, hvec₂, neg_inj] at hvec₁
      exact ha (τ.injective hvec₁.symm)
    have hy2 : 2 ≤ hammingDist y₁ y₂ := by
      rw [TauCeti.hammingDist_eq_hammingNorm_sub]
      refine two_le_hammingNorm_of_sum_eq_zero (sub_ne_zero.mpr hy_ne) ?_
      simp [Finset.sum_sub_distrib, hsum₁, hsum₂]
    omega

/-- Closed radius-`1` Hamming balls centered at codewords of `mollardCode τ` are pairwise
disjoint. -/
theorem pairwiseDisjoint_hammingBall_one_mollardCode {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r : ℕ} (τ : Equiv.Perm (Fin r → F)) :
    (mollardCode τ).PairwiseDisjoint (fun c ↦ TauCeti.hammingBall c 1) := by
  intro c₁ hc₁ c₂ hc₂ hne
  refine Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
  have hd₁ := TauCeti.mem_hammingBall.mp hy₁
  have hd₂ := TauCeti.mem_hammingBall.mp hy₂
  have h3 := three_le_hammingDist_of_mem_mollardCode hc₁ hc₂ hne
  have htri : hammingDist c₁ c₂ ≤ hammingDist c₁ y + hammingDist c₂ y := by
    simpa [hammingDist_comm y c₂] using hammingDist_triangle c₁ y c₂
  omega

/-- For every finite field `F`, `r : ℕ`, and permutation `τ : Equiv.Perm (Fin r → F)`, the
concatenated Mollard code `mollardCode τ` is a `1`-perfect code. -/
theorem isPerfectCode_mollardCode {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}
    (τ : Equiv.Perm (Fin r → F)) : TauCeti.IsPerfectCode (mollardCode τ) 1 :=
  TauCeti.isPerfectCode_iff_pairwiseDisjoint_and_card_mul_eq.mpr
    ⟨pairwiseDisjoint_hammingBall_one_mollardCode τ,
      natCard_mollardCode_mul_hammingBallVolume_one τ⟩

private lemma isPerfectCode_coordEquiv {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    [DecidableEq α] (e : ι ≃ κ) {C : Set (ι → α)} {t : ℕ} (hC : TauCeti.IsPerfectCode C t) :
    TauCeti.IsPerfectCode ((fun w k ↦ w (e.symm k)) '' C) t := by
  rw [TauCeti.isPerfectCode_iff_existsUnique] at hC ⊢
  intro y
  obtain ⟨c, ⟨hc, hyc⟩, huniq⟩ := hC (y ∘ e)
  refine ⟨c ∘ e.symm, ⟨⟨c, hc, rfl⟩, ?_⟩, ?_⟩
  · rw [TauCeti.mem_hammingBall] at hyc ⊢
    have hy_eq : y = (y ∘ e) ∘ e.symm := funext fun k ↦ by simp
    rw [hy_eq, Equiv.hammingDist_comp]
    exact hyc
  · rintro c' ⟨⟨w, hw, rfl⟩, hy'⟩
    have hw_eq : w = c := huniq w ⟨hw, by
      rw [TauCeti.mem_hammingBall] at hy' ⊢
      change hammingDist (w ∘ e.symm) y ≤ t at hy'
      have hy_eq : y = (y ∘ e) ∘ e.symm := funext fun k ↦ by simp
      rw [hy_eq, Equiv.hammingDist_comp] at hy'
      exact hy'⟩
    subst hw_eq
    rfl

/-- For every finite field `F`, `r : ℕ`, and permutation `τ : Equiv.Perm (Fin r → F)`, the
`Fin`-indexed Mollard code `mollardFinCode τ` of length `(q ^ (r + 1) - 1) / (q - 1)` is
`1`-perfect. -/
theorem isPerfectCode_mollardFinCode {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}
    (τ : Equiv.Perm (Fin r → F)) : TauCeti.IsPerfectCode (mollardFinCode τ) 1 := by
  rw [mollardFinCode_def]
  exact isPerfectCode_coordEquiv (mollardCoordEquiv F r) (isPerfectCode_mollardCode τ)

private lemma nontrivial_mollardCode {F : Type*} [Field F] [Fintype F] {r : ℕ} (hr : 1 ≤ r)
    (τ : Equiv.Perm (Fin r → F)) : (mollardCode τ).Nontrivial := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hlt := add_one_lt_geomLength_succ hq hr
  have hcard : 1 < Fintype.card (mollardCode τ) := by
    rw [← Nat.card_eq_fintype_card, natCard_mollardCode]
    exact one_lt_pow₀ Fintype.one_lt_card (by omega)
  obtain ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩, hne⟩ := Fintype.one_lt_card_iff.mp hcard
  exact ⟨w₁, hw₁, w₂, hw₂, fun h ↦ hne (Subtype.ext h)⟩

/-- When `1 ≤ r`, `mollardCode τ` has exact minimum Hamming distance `3`. -/
@[simp]
theorem hammingMinDist_mollardCode {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}
    (hr : 1 ≤ r) (τ : Equiv.Perm (Fin r → F)) :
    (mollardCode τ).hammingMinDist = 3 := by
  have hlt : 1 < Fintype.card (Projectivization F (Fin r → F) ⊕ (Fin r → F)) := by
    rw [card_mollardCoord]
    exact lt_of_le_of_lt (by omega : 1 ≤ r + 1)
      (add_one_lt_geomLength_succ Fintype.one_lt_card hr)
  exact (isPerfectCode_mollardCode τ).hammingMinDist_eq (nontrivial_mollardCode hr τ) hlt

/-- When `1 ≤ r`, `mollardCode τ` has exact covering radius `1`. -/
@[simp]
theorem coveringRadius_mollardCode {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}
    (hr : 1 ≤ r) (τ : Equiv.Perm (Fin r → F)) :
    TauCeti.coveringRadius (mollardCode τ) = 1 := by
  have hlt : 1 < Fintype.card (Projectivization F (Fin r → F) ⊕ (Fin r → F)) := by
    rw [card_mollardCoord]
    exact lt_of_le_of_lt (by omega : 1 ≤ r + 1)
      (add_one_lt_geomLength_succ Fintype.one_lt_card hr)
  exact (isPerfectCode_mollardCode τ).coveringRadius_eq (nontrivial_mollardCode hr τ) hlt

/-- When `1 ≤ r`, `mollardFinCode τ` has exact minimum Hamming distance `3`. -/
@[simp]
theorem hammingMinDist_mollardFinCode {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}
    (hr : 1 ≤ r) (τ : Equiv.Perm (Fin r → F)) :
    (mollardFinCode τ).hammingMinDist = 3 := by
  have hfun : (fun w i ↦ w ((mollardCoordEquiv F r).symm i)) =
      fun w : Projectivization F (Fin r → F) ⊕ (Fin r → F) → F ↦
        w ∘ (mollardCoordEquiv F r).symm := rfl
  rw [mollardFinCode_def, hfun, Set.hammingMinDist_image _ fun _ _ _ _ _ ↦
    Equiv.hammingDist_comp (mollardCoordEquiv F r).symm _ _, hammingMinDist_mollardCode hr τ]

/-- When `1 ≤ r`, `mollardFinCode τ` has exact covering radius `1`. -/
@[simp]
theorem coveringRadius_mollardFinCode {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}
    (hr : 1 ≤ r) (τ : Equiv.Perm (Fin r → F)) :
    TauCeti.coveringRadius (mollardFinCode τ) = 1 := by
  have hnt : (mollardFinCode τ).Nontrivial := by
    rw [← Set.hammingMinDist_pos_iff, hammingMinDist_mollardFinCode hr τ]
    omega
  have hlt : 1 < Fintype.card (Fin ((Fintype.card F ^ (r + 1) - 1) / (Fintype.card F - 1))) := by
    rw [Fintype.card_fin]
    exact lt_of_le_of_lt (by omega : 1 ≤ r + 1)
      (add_one_lt_geomLength_succ Fintype.one_lt_card hr)
  exact (isPerfectCode_mollardFinCode τ).coveringRadius_eq hnt hlt

end ConcatenationPerfection

/-! ### 2. Monomial action of `GL(r, F)` on projective Hamming coordinates -/

section ProjectiveMonomialAction

/-- Permutation of `Projectivization F (Fin r → F)` induced by `M : GL(r, F)` via `v ↦ M *ᵥ v`. -/
def projPerm {F : Type*} [Field F] {r : ℕ} (M : Matrix.GeneralLinearGroup (Fin r) F) :
    Equiv.Perm (Projectivization F (Fin r → F)) :=
  let e := LinearMap.GeneralLinearGroup.generalLinearEquiv F (Fin r → F)
    (Matrix.GeneralLinearGroup.toLin M)
  { toFun := Projectivization.map e.toLinearMap e.injective
    invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
    left_inv := fun p ↦ by
      induction p using Projectivization.ind with | h v hv =>
      rw [Projectivization.map_mk, Projectivization.map_mk]
      exact (Projectivization.mk_eq_mk_iff' F _ v _ hv).mpr ⟨1, by simp⟩
    right_inv := fun p ↦ by
      induction p using Projectivization.ind with | h v hv =>
      rw [Projectivization.map_mk, Projectivization.map_mk]
      exact (Projectivization.mk_eq_mk_iff' F _ v _ hv).mpr ⟨1, by simp⟩ }

theorem projPerm_def {F : Type*} [Field F] {r : ℕ} (M : Matrix.GeneralLinearGroup (Fin r) F) :
    (projPerm M : Projectivization F (Fin r → F) → Projectivization F (Fin r → F)) =
      Projectivization.map
        (LinearMap.GeneralLinearGroup.generalLinearEquiv F (Fin r → F)
          (Matrix.GeneralLinearGroup.toLin M)).toLinearMap
        (LinearMap.GeneralLinearGroup.generalLinearEquiv F (Fin r → F)
          (Matrix.GeneralLinearGroup.toLin M)).injective := by rfl

/-- Evaluation of `projPerm M` on a projective point `Projectivization.mk F v hv`. -/
theorem projPerm_mk {F : Type*} [Field F] {r : ℕ} (M : Matrix.GeneralLinearGroup (Fin r) F)
    {v : Fin r → F} (hv : v ≠ 0) (hMv : M.1 *ᵥ v ≠ 0) :
    projPerm M (Projectivization.mk F v hv) = Projectivization.mk F (M.1 *ᵥ v) hMv := by
  have hfun := congrFun (projPerm_def M) (Projectivization.mk F v hv)
  rw [hfun, Projectivization.map_mk]
  refine (Projectivization.mk_eq_mk_iff' F _ _ _ hMv).mpr ⟨1, ?_⟩
  simp

@[simp]
theorem projPerm_one {F : Type*} [Field F] {r : ℕ} :
    projPerm (1 : Matrix.GeneralLinearGroup (Fin r) F) = Equiv.refl _ := by
  ext p
  induction p using Projectivization.ind with | h v hv =>
  have h1v : (1 : Matrix.GeneralLinearGroup (Fin r) F).1 *ᵥ v ≠ 0 := by simpa using hv
  rw [projPerm_mk 1 hv h1v, Equiv.refl_apply]
  refine (Projectivization.mk_eq_mk_iff' F _ v _ hv).mpr ⟨1, ?_⟩
  simp

@[simp, grind =]
theorem projPerm_mul_apply {F : Type*} [Field F] {r : ℕ}
    (M₁ M₂ : Matrix.GeneralLinearGroup (Fin r) F) (p : Projectivization F (Fin r → F)) :
    projPerm (M₁ * M₂) p = projPerm M₁ (projPerm M₂ p) := by
  induction p using Projectivization.ind with | h v hv =>
  let e₂ := LinearMap.GeneralLinearGroup.generalLinearEquiv F (Fin r → F)
    (Matrix.GeneralLinearGroup.toLin M₂)
  let e₁₂ := LinearMap.GeneralLinearGroup.generalLinearEquiv F (Fin r → F)
    (Matrix.GeneralLinearGroup.toLin (M₁ * M₂))
  have hv₂ : M₂.1 *ᵥ v ≠ 0 := by simpa [e₂] using e₂.injective.ne hv
  have hv₁₂ : (M₁ * M₂).1 *ᵥ v ≠ 0 := by simpa [e₁₂] using e₁₂.injective.ne hv
  have hv₁_₂ : M₁.1 *ᵥ (M₂.1 *ᵥ v) ≠ 0 := by
    rwa [Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec] at hv₁₂
  rw [projPerm_mk (M₁ * M₂) hv hv₁₂, projPerm_mk M₂ hv hv₂, projPerm_mk M₁ hv₂ hv₁_₂]
  refine (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, ?_⟩
  rw [one_smul, Matrix.GeneralLinearGroup.coe_mul, Matrix.mulVec_mulVec]

/-- Composition law `projPerm (M₁ * M₂) = (projPerm M₂).trans (projPerm M₁)`. -/
theorem projPerm_mul {F : Type*} [Field F] {r : ℕ}
    (M₁ M₂ : Matrix.GeneralLinearGroup (Fin r) F) :
    projPerm (M₁ * M₂) = (projPerm M₂).trans (projPerm M₁) :=
  Equiv.ext (projPerm_mul_apply M₁ M₂)

@[simp]
theorem projPerm_inv {F : Type*} [Field F] {r : ℕ} (M : Matrix.GeneralLinearGroup (Fin r) F) :
    projPerm M⁻¹ = (projPerm M).symm := by
  ext p
  exact (projPerm M).eq_symm_apply.mpr
    (by rw [← projPerm_mul_apply, mul_inv_cancel, projPerm_one, Equiv.refl_apply])

private lemma exists_unit_smul_projPerm_rep {F : Type*} [Field F] {r : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin r) F) (p : Projectivization F (Fin r → F)) :
    ∃ u : Fˣ, M.1 *ᵥ p.rep = (u : F) • (projPerm M p).rep := by
  let e := LinearMap.GeneralLinearGroup.generalLinearEquiv F (Fin r → F)
    (Matrix.GeneralLinearGroup.toLin M)
  have hne : M.1 *ᵥ p.rep ≠ 0 := by simpa [e] using e.injective.ne p.rep_ne_zero
  have hmk : Projectivization.mk F (M.1 *ᵥ p.rep) hne =
      Projectivization.mk F (projPerm M p).rep (projPerm M p).rep_ne_zero := by
    calc
      Projectivization.mk F (M.1 *ᵥ p.rep) hne =
          projPerm M (Projectivization.mk F p.rep p.rep_ne_zero) :=
            (projPerm_mk M p.rep_ne_zero hne).symm
      _ = projPerm M p := by rw [p.mk_rep]
      _ = Projectivization.mk F (projPerm M p).rep (projPerm M p).rep_ne_zero :=
          (projPerm M p).mk_rep.symm
  obtain ⟨u, hu⟩ :=
    (Projectivization.mk_eq_mk_iff F (M.1 *ᵥ p.rep) (projPerm M p).rep hne
      (projPerm M p).rep_ne_zero).mp hmk
  exact ⟨u, by simpa [Units.smul_def] using hu.symm⟩

/-- Unique scalar factor `projCocycle M p : Fˣ` satisfying
`M.1 *ᵥ p.rep = (projCocycle M p : F) • (projPerm M p).rep`. -/
noncomputable def projCocycle {F : Type*} [Field F] {r : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin r) F) (p : Projectivization F (Fin r → F)) : Fˣ :=
  (exists_unit_smul_projPerm_rep M p).choose

/-- Defining representative relation `M.1 *ᵥ p.rep = (projCocycle M p : F) • (projPerm M p).rep`. -/
theorem mulVec_rep_eq_projCocycle_smul {F : Type*} [Field F] {r : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin r) F) (p : Projectivization F (Fin r → F)) :
    M.1 *ᵥ p.rep = (projCocycle M p : F) • (projPerm M p).rep :=
  (exists_unit_smul_projPerm_rep M p).choose_spec

/-- Uniqueness characterization of `projCocycle M p`. -/
theorem projCocycle_eq_iff {F : Type*} [Field F] {r : ℕ}
    {M : Matrix.GeneralLinearGroup (Fin r) F} {p : Projectivization F (Fin r → F)} {u : Fˣ} :
    projCocycle M p = u ↔ M.1 *ᵥ p.rep = (u : F) • (projPerm M p).rep := by
  refine ⟨fun h ↦ h ▸ mulVec_rep_eq_projCocycle_smul M p, fun hu ↦ ?_⟩
  have heq : (projCocycle M p : F) • (projPerm M p).rep = (u : F) • (projPerm M p).rep :=
    (mulVec_rep_eq_projCocycle_smul M p).symm.trans hu
  exact Units.ext (smul_left_injective F (projPerm M p).rep_ne_zero heq)

@[simp, grind =]
theorem projCocycle_one {F : Type*} [Field F] {r : ℕ} (p : Projectivization F (Fin r → F)) :
    projCocycle (1 : Matrix.GeneralLinearGroup (Fin r) F) p = 1 := by
  rw [projCocycle_eq_iff]
  simp

/-- `1`-cocycle law `projCocycle (M₁ * M₂) p = projCocycle M₁ (projPerm M₂ p) * projCocycle M₂ p`
for the projective representative factors of `GL(r, F)`. -/
theorem projCocycle_mul {F : Type*} [Field F] {r : ℕ}
    (M₁ M₂ : Matrix.GeneralLinearGroup (Fin r) F) (p : Projectivization F (Fin r → F)) :
    projCocycle (M₁ * M₂) p = projCocycle M₁ (projPerm M₂ p) * projCocycle M₂ p := by
  rw [projCocycle_eq_iff]
  calc
    (M₁ * M₂).1 *ᵥ p.rep = M₁.1 *ᵥ (M₂.1 *ᵥ p.rep) := by
      rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mulVec_mulVec]
    _ = M₁.1 *ᵥ ((projCocycle M₂ p : F) • (projPerm M₂ p).rep) := by
      rw [mulVec_rep_eq_projCocycle_smul]
    _ = (projCocycle M₂ p : F) •
          ((projCocycle M₁ (projPerm M₂ p) : F) • (projPerm M₁ (projPerm M₂ p)).rep) := by
      rw [Matrix.mulVec_smul, mulVec_rep_eq_projCocycle_smul]
    _ = ((projCocycle M₁ (projPerm M₂ p) * projCocycle M₂ p : Fˣ) : F) •
          (projPerm (M₁ * M₂) p).rep := by
      rw [projPerm_mul_apply, smul_smul, Units.val_mul, mul_comm]

/-- Monomial linear action of `GL(r, F)` on words `Projectivization F (Fin r → F) → F`, sending
`M` to `TauCeti.monomialEquiv (projCocycle M) (projPerm M)`. -/
noncomputable def glProjMonomialHom (F : Type*) [Field F] (r : ℕ) :
    Matrix.GeneralLinearGroup (Fin r) F →*
      ((Projectivization F (Fin r → F) → F) ≃ₗ[F] (Projectivization F (Fin r → F) → F)) where
  toFun M := TauCeti.monomialEquiv (projCocycle M) (projPerm M)
  map_one' := by
    refine LinearEquiv.ext fun x ↦ funext fun p ↦ ?_
    simp [TauCeti.monomialEquiv_apply]
  map_mul' M₁ M₂ := by
    rw [LinearEquiv.mul_eq_trans, TauCeti.monomialEquiv_trans, ← projPerm_mul]
    congr 1
    ext p
    rw [projCocycle_mul, mul_comm]

theorem glProjMonomialHom_def (F : Type*) [Field F] (r : ℕ)
    (M : Matrix.GeneralLinearGroup (Fin r) F) :
    glProjMonomialHom F r M = TauCeti.monomialEquiv (projCocycle M) (projPerm M) := by rfl

@[simp, grind =]
theorem glProjMonomialHom_apply (F : Type*) [Field F] (r : ℕ)
    (M : Matrix.GeneralLinearGroup (Fin r) F) (x : Projectivization F (Fin r → F) → F)
    (q : Projectivization F (Fin r → F)) :
    glProjMonomialHom F r M x q =
      (projCocycle M ((projPerm M).symm q) : F) * x ((projPerm M).symm q) :=
  TauCeti.monomialEquiv_apply (projCocycle M) (projPerm M) x q

/-- Evaluating `glProjMonomialHom F r M x` at `projPerm M p` yields
`(projCocycle M p : F) * x p`. -/
theorem glProjMonomialHom_apply_projPerm (F : Type*) [Field F] (r : ℕ)
    (M : Matrix.GeneralLinearGroup (Fin r) F) (x : Projectivization F (Fin r → F) → F)
    (p : Projectivization F (Fin r → F)) :
    glProjMonomialHom F r M x (projPerm M p) = (projCocycle M p : F) * x p := by simp

@[simp]
theorem hammingNorm_glProjMonomialHom {F : Type*} [Field F] [Finite F] [DecidableEq F] {r : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin r) F) (x : Projectivization F (Fin r → F) → F) :
    hammingNorm (glProjMonomialHom F r M x) = hammingNorm x :=
  TauCeti.hammingNorm_monomialEquiv (projCocycle M) (projPerm M) x

@[simp]
theorem hammingDist_glProjMonomialHom {F : Type*} [Field F] [Finite F] [DecidableEq F] {r : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin r) F) (x₁ x₂ : Projectivization F (Fin r → F) → F) :
    hammingDist (glProjMonomialHom F r M x₁) (glProjMonomialHom F r M x₂) = hammingDist x₁ x₂ :=
  TauCeti.hammingDist_monomialEquiv (projCocycle M) (projPerm M) x₁ x₂

/-- Syndrome equivariance `H_C (M · x) = M (H_C x)` of `glProjMonomialHom` with respect to
`hammingParityCheck F r`. -/
@[simp]
theorem mulVec_hammingParityCheck_glProjMonomialHom (F : Type*) [Field F] [Finite F] (r : ℕ)
    (M : Matrix.GeneralLinearGroup (Fin r) F) (x : Projectivization F (Fin r → F) → F) :
    hammingParityCheck F r *ᵥ glProjMonomialHom F r M x =
      M.1 *ᵥ (hammingParityCheck F r *ᵥ x) := by
  rw [mulVec_hammingParityCheck, mulVec_hammingParityCheck,
    ← Equiv.sum_comp (projPerm M) (fun q ↦ glProjMonomialHom F r M x q • q.rep)]
  have hterm : ∀ p : Projectivization F (Fin r → F),
      glProjMonomialHom F r M x (projPerm M p) • (projPerm M p).rep =
        M.1.mulVecLin (x p • p.rep) := fun p ↦ by
    rw [glProjMonomialHom_apply_projPerm, mul_comm, ← smul_smul,
      ← mulVec_rep_eq_projCocycle_smul, Matrix.mulVecLin_apply, Matrix.mulVec_smul]
  simp_rw [hterm, ← map_sum, Matrix.mulVecLin_apply]

/-- `glProjMonomialHom F r M` preserves and reflects membership in `hammingComp F r`. -/
theorem glProjMonomialHom_mem_hammingComp_iff {F : Type*} [Field F] [Finite F] {r : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin r) F) {x : Projectivization F (Fin r → F) → F} :
    glProjMonomialHom F r M x ∈ hammingComp F r ↔ x ∈ hammingComp F r := by
  rw [← checkedBy_hammingParityCheck, Matrix.mem_checkedBy_iff,
    mulVec_hammingParityCheck_glProjMonomialHom, Matrix.mem_checkedBy_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  simpa [Matrix.mulVec_mulVec] using congrArg ((M⁻¹).1 *ᵥ ·) h

end ProjectiveMonomialAction

/-! ### 3. Coordinate-permutation action of `GeneralAffineGroup r F` on `(Fin r → F) → F` -/

section AffineCoordinateAction

/-- Coordinate-permutation linear action of `GeneralAffineGroup r F` on `(Fin r → F) → F`, sending
`γ` to `permWordEquiv F (MulAction.toPerm γ)` (`(γ · y) w = y (γ⁻¹ • w)`). -/
def gaAffinePermHom (F : Type*) [CommRing F] (r : ℕ) :
    GeneralAffineGroup r F →* (((Fin r → F) → F) ≃ₗ[F] ((Fin r → F) → F)) where
  toFun γ := permWordEquiv F (MulAction.toPerm γ)
  map_one' := LinearEquiv.ext fun y ↦ funext fun w ↦ by simp
  map_mul' γ₁ γ₂ := LinearEquiv.ext fun y ↦ funext fun w ↦ by simp [mul_smul]

theorem gaAffinePermHom_def (F : Type*) [CommRing F] (r : ℕ) (γ : GeneralAffineGroup r F) :
    gaAffinePermHom F r γ = permWordEquiv F (MulAction.toPerm γ) := by rfl

@[simp, grind =]
theorem gaAffinePermHom_apply (F : Type*) [CommRing F] (r : ℕ) (γ : GeneralAffineGroup r F)
    (y : (Fin r → F) → F) (w : Fin r → F) :
    gaAffinePermHom F r γ y w = y (γ⁻¹ • w) :=
  permWordEquiv_apply F (MulAction.toPerm γ) y w

/-- `gaAffinePermHom F r γ` sends `Pi.single z c` to `Pi.single (γ • z) c`. -/
theorem gaAffinePermHom_single (F : Type*) [CommRing F] (r : ℕ) [DecidableEq (Fin r → F)]
    (γ : GeneralAffineGroup r F) (z : Fin r → F) (c : F) :
    gaAffinePermHom F r γ (Pi.single z c) = Pi.single (γ • z) c :=
  permWordEquiv_single F (MulAction.toPerm γ) z c

@[simp]
theorem hammingNorm_gaAffinePermHom {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {r : ℕ}
    (γ : GeneralAffineGroup r F) (y : (Fin r → F) → F) :
    hammingNorm (gaAffinePermHom F r γ y) = hammingNorm y := by
  have heq : (gaAffinePermHom F r γ y : (Fin r → F) → F) = y ∘ (MulAction.toPerm γ).symm :=
    funext fun w ↦ gaAffinePermHom_apply F r γ y w
  rw [heq]
  exact Equiv.hammingNorm_comp (MulAction.toPerm γ).symm y

@[simp]
theorem hammingDist_gaAffinePermHom {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {r : ℕ}
    (γ : GeneralAffineGroup r F) (y₁ y₂ : (Fin r → F) → F) :
    hammingDist (gaAffinePermHom F r γ y₁) (gaAffinePermHom F r γ y₂) = hammingDist y₁ y₂ := by
  have heq : ∀ y : (Fin r → F) → F,
      (gaAffinePermHom F r γ y : (Fin r → F) → F) = y ∘ (MulAction.toPerm γ).symm :=
    fun y ↦ funext fun w ↦ gaAffinePermHom_apply F r γ y w
  rw [heq y₁, heq y₂]
  exact Equiv.hammingDist_comp (MulAction.toPerm γ).symm y₁ y₂

private lemma sum_gaAffinePermHom {F : Type*} [CommRing F] [Fintype F] {r : ℕ}
    (γ : GeneralAffineGroup r F) (y : (Fin r → F) → F) :
    ∑ w : Fin r → F, gaAffinePermHom F r γ y w = ∑ z : Fin r → F, y z := by
  rw [← Equiv.sum_comp (MulAction.toPerm γ) (fun w ↦ gaAffinePermHom F r γ y w)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [gaAffinePermHom_apply, MulAction.toPerm_apply, inv_smul_smul]

private lemma sum_smul_gaAffinePermHom {F : Type*} [CommRing F] [Fintype F] {r : ℕ}
    (γ : GeneralAffineGroup r F) (y : (Fin r → F) → F) :
    ∑ w : Fin r → F, gaAffinePermHom F r γ y w • w =
      (∑ z : Fin r → F, y z) • γ.transVec +
        γ.linearMat.1 *ᵥ ∑ z : Fin r → F, y z • z := by
  rw [← Equiv.sum_comp (MulAction.toPerm γ) (fun w ↦ gaAffinePermHom F r γ y w • w)]
  have hterm : ∀ z : Fin r → F,
      gaAffinePermHom F r γ y (MulAction.toPerm γ z) • MulAction.toPerm γ z =
        y z • γ.transVec + γ.linearMat.1.mulVecLin (y z • z) := fun z ↦ by
    rw [gaAffinePermHom_apply, MulAction.toPerm_apply, inv_smul_smul,
      GeneralAffineGroup.smul_vec_eq, smul_add, Matrix.mulVecLin_apply, Matrix.mulVec_smul]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_smul, ← map_sum, Matrix.mulVecLin_apply]

/-- Every affine coordinate permutation `gaAffinePermHom F r γ` maps `affineCoset F r u` into
`affineCoset F r (γ.linearMat.1 *ᵥ u)`. -/
theorem gaAffinePermHom_mem_affineCoset {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (γ : GeneralAffineGroup r F) {u : Fin r → F} {y : (Fin r → F) → F}
    (hy : y ∈ affineCoset F r u) :
    gaAffinePermHom F r γ y ∈ affineCoset F r (γ.linearMat.1 *ᵥ u) := by
  obtain ⟨hsum, hvec⟩ := mem_affineCoset_iff.mp hy
  rw [mem_affineCoset_iff, sum_gaAffinePermHom, sum_smul_gaAffinePermHom, hsum, hvec, zero_smul,
    zero_add, Matrix.mulVec_neg]
  exact ⟨rfl, rfl⟩

/-- `gaAffinePermHom F r γ` maps `affineComp F r` into itself. -/
theorem gaAffinePermHom_mem_affineComp {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (γ : GeneralAffineGroup r F) {y : (Fin r → F) → F} (hy : y ∈ affineComp F r) :
    gaAffinePermHom F r γ y ∈ affineComp F r := by
  have hy' : y ∈ affineCoset F r 0 := by rwa [affineCoset_zero]
  have himg := gaAffinePermHom_mem_affineCoset γ hy'
  rwa [Matrix.mulVec_zero, affineCoset_zero] at himg

/-- `gaAffinePermHom F r γ` preserves and reflects membership in `affineComp F r`. -/
theorem gaAffinePermHom_mem_affineComp_iff {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (γ : GeneralAffineGroup r F) {y : (Fin r → F) → F} :
    gaAffinePermHom F r γ y ∈ affineComp F r ↔ y ∈ affineComp F r := by
  refine ⟨fun h ↦ ?_, gaAffinePermHom_mem_affineComp γ⟩
  have hinv := gaAffinePermHom_mem_affineComp γ⁻¹ h
  have hinv_eq : gaAffinePermHom F r γ⁻¹ (gaAffinePermHom F r γ y) = y :=
    funext fun w ↦ by rw [gaAffinePermHom_apply, gaAffinePermHom_apply, smul_inv_smul]
  rwa [hinv_eq] at hinv

/-- Key coset-shift identity for regular affine subgroups: for `v ∈ D_{τ(a)}` and `y ∈ D_{τ(b)}`,
`v + gaAffinePermHom F r g_{τ(a)} y` belongs to `D_{τ(a + M_a b)}`. -/
theorem add_gaAffinePermHom_mem_affineCoset {F : Type*} [Field F] [Fintype F] {r : ℕ}
    {G : Subgroup (GeneralAffineGroup r F)} (hG : IsRegularSubgroup G) (T : G ≃* G)
    {a b : Fin r → F} {v y : (Fin r → F) → F}
    (hv : v ∈ affineCoset F r (hG.inducedPerm T a))
    (hy : y ∈ affineCoset F r (hG.inducedPerm T b)) :
    v + gaAffinePermHom F r (hG.elemOfVec (hG.inducedPerm T a)).1 y ∈
      affineCoset F r (hG.inducedPerm T (a + (hG.elemOfVec a).1.linearMat.1 *ᵥ b)) := by
  obtain ⟨hv_sum, hv_vec⟩ := mem_affineCoset_iff.mp hv
  obtain ⟨hy_sum, hy_vec⟩ := mem_affineCoset_iff.mp
    (gaAffinePermHom_mem_affineCoset (hG.elemOfVec (hG.inducedPerm T a)).1 hy)
  rw [mem_affineCoset_iff]
  refine ⟨by simp only [Pi.add_apply, Finset.sum_add_distrib, hv_sum, hy_sum, add_zero], ?_⟩
  have hsum : ∑ w : Fin r → F,
      (v + gaAffinePermHom F r (hG.elemOfVec (hG.inducedPerm T a)).1 y) w • w =
      (∑ w : Fin r → F, v w • w) +
        ∑ w : Fin r → F, gaAffinePermHom F r (hG.elemOfVec (hG.inducedPerm T a)).1 y w • w := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  rw [hsum, hv_vec, hy_vec, hG.inducedPerm_add_mulVec T a b, neg_add_rev, add_comm]

end AffineCoordinateAction

/-! ### 4. Coupled regular subgroup of `codeAut` and propelinearity of `mollardCode` -/

section CoupledPropelinearity

private lemma wordConcat_comp_inl {ι κ α : Type*} (x : ι → α) (y : κ → α) :
    wordConcat x y ∘ Sum.inl = x := funext fun i ↦ wordConcat_inl x y i

private lemma wordConcat_comp_inr {ι κ α : Type*} (x : ι → α) (y : κ → α) :
    wordConcat x y ∘ Sum.inr = y := funext fun k ↦ wordConcat_inr x y k

private lemma hammingDist_add_left_pi {ι α : Type*} [Fintype ι] [AddCommGroup α] [DecidableEq α]
    (u x₁ x₂ : ι → α) : hammingDist (u + x₁) (u + x₂) = hammingDist x₁ x₂ := by
  rw [TauCeti.hammingDist_eq_hammingNorm_sub, TauCeti.hammingDist_eq_hammingNorm_sub,
    add_sub_add_left_eq_sub]

variable {F : Type*} [Field F] [Fintype F] {r : ℕ} {G : Subgroup (GeneralAffineGroup r F)}

/-- Ambient Hamming-graph automorphism $\pi_c$ associated to `hG : IsRegularSubgroup G`,
`T : G ≃* G`, and a word `c` on `Projectivization F (Fin r → F) ⊕ (Fin r → F)`, acting on
`wordConcat x y` by `(c_L + M_a · x) | (c_R + g_{τ(a)} · y)` where `a = H_C c_L`. -/
noncomputable def mollardShiftAut (hG : IsRegularSubgroup G) (T : G ≃* G)
    (c : Projectivization F (Fin r → F) ⊕ (Fin r → F) → F) :
    HammingAut (Projectivization F (Fin r → F) ⊕ (Fin r → F)) F :=
  let a := hammingParityCheck F r *ᵥ (c ∘ Sum.inl)
  let φL := glProjMonomialHom F r (hG.elemOfVec a).1.linearMat
  let φR := gaAffinePermHom F r (hG.elemOfVec (hG.inducedPerm T a)).1
  { toFun := fun w ↦
      wordConcat ((c ∘ Sum.inl) + φL (w ∘ Sum.inl)) ((c ∘ Sum.inr) + φR (w ∘ Sum.inr))
    invFun := fun w ↦
      wordConcat (φL.symm (w ∘ Sum.inl - c ∘ Sum.inl)) (φR.symm (w ∘ Sum.inr - c ∘ Sum.inr))
    left_inv := fun w ↦ by
      dsimp only
      rw [wordConcat_comp_inl, wordConcat_comp_inr, add_sub_cancel_left, add_sub_cancel_left,
        LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, wordConcat_surjective]
    right_inv := fun w ↦ by
      dsimp only
      rw [wordConcat_comp_inl, wordConcat_comp_inr, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply, add_sub_cancel, add_sub_cancel, wordConcat_surjective]
    map_rel_iff' := fun {w₁ w₂} ↦ by
      classical
      rw [SimpleGraph.hammingGraph_adj_iff_hammingDist_eq_one,
        SimpleGraph.hammingGraph_adj_iff_hammingDist_eq_one]
      dsimp only [Equiv.coe_fn_mk]
      have hd : hammingDist
          (wordConcat ((c ∘ Sum.inl) + φL (w₁ ∘ Sum.inl)) ((c ∘ Sum.inr) + φR (w₁ ∘ Sum.inr)))
          (wordConcat ((c ∘ Sum.inl) + φL (w₂ ∘ Sum.inl)) ((c ∘ Sum.inr) + φR (w₂ ∘ Sum.inr))) =
          hammingDist w₁ w₂ := by
        rw [hammingDist_wordConcat, hammingDist_add_left_pi, hammingDist_add_left_pi,
          hammingDist_glProjMonomialHom, hammingDist_gaAffinePermHom, ← hammingDist_wordConcat,
          wordConcat_surjective, wordConcat_surjective]
      rw [hd] }

@[simp, grind =]
theorem mollardShiftAut_inl (hG : IsRegularSubgroup G) (T : G ≃* G)
    (c w : Projectivization F (Fin r → F) ⊕ (Fin r → F) → F)
    (p : Projectivization F (Fin r → F)) :
    mollardShiftAut hG T c w (Sum.inl p) =
      c (Sum.inl p) +
        glProjMonomialHom F r (hG.elemOfVec (hammingParityCheck F r *ᵥ (c ∘ Sum.inl))).1.linearMat
          (w ∘ Sum.inl) p :=
  wordConcat_inl _ _ p

@[simp, grind =]
theorem mollardShiftAut_inr (hG : IsRegularSubgroup G) (T : G ≃* G)
    (c w : Projectivization F (Fin r → F) ⊕ (Fin r → F) → F) (z : Fin r → F) :
    mollardShiftAut hG T c w (Sum.inr z) =
      c (Sum.inr z) +
        gaAffinePermHom F r
          (hG.elemOfVec (hG.inducedPerm T (hammingParityCheck F r *ᵥ (c ∘ Sum.inl)))).1
          (w ∘ Sum.inr) z :=
  wordConcat_inr _ _ z

/-- Action of `mollardShiftAut hG T c` on a concatenated word `wordConcat x y`. -/
theorem mollardShiftAut_apply_wordConcat (hG : IsRegularSubgroup G) (T : G ≃* G)
    (c : Projectivization F (Fin r → F) ⊕ (Fin r → F) → F)
    (x : Projectivization F (Fin r → F) → F) (y : (Fin r → F) → F) :
    mollardShiftAut hG T c (wordConcat x y) =
      wordConcat
        ((c ∘ Sum.inl) +
          glProjMonomialHom F r (hG.elemOfVec (hammingParityCheck F r *ᵥ (c ∘ Sum.inl))).1.linearMat
            x)
        ((c ∘ Sum.inr) +
          gaAffinePermHom F r
            (hG.elemOfVec (hG.inducedPerm T (hammingParityCheck F r *ᵥ (c ∘ Sum.inl)))).1 y) := by
  ext (p | z)
  · rw [mollardShiftAut_inl, wordConcat_inl, wordConcat_comp_inl]; rfl
  · rw [mollardShiftAut_inr, wordConcat_inr, wordConcat_comp_inr]; rfl

@[simp]
theorem mollardShiftAut_zero (hG : IsRegularSubgroup G) (T : G ≃* G) :
    mollardShiftAut hG T 0 = 1 := by
  refine RelIso.ext fun w ↦ ?_
  have h0L : (0 : Projectivization F (Fin r → F) ⊕ (Fin r → F) → F) ∘ Sum.inl = 0 := rfl
  ext (p | z) <;> simp [h0L]

@[simp]
theorem mollardShiftAut_apply_zero (hG : IsRegularSubgroup G) (T : G ≃* G)
    (c : Projectivization F (Fin r → F) ⊕ (Fin r → F) → F) :
    mollardShiftAut hG T c 0 = c := by
  have h0L : (0 : Projectivization F (Fin r → F) ⊕ (Fin r → F) → F) ∘ Sum.inl = 0 := rfl
  have h0R : (0 : Projectivization F (Fin r → F) ⊕ (Fin r → F) → F) ∘ Sum.inr = 0 := rfl
  ext (p | z)
  · simp [h0L]
  · simp [h0R]

/-- Propelinear composition law `π_{c₁} * π_{c₂} = π_{π_{c₁}(c₂)}` for `mollardShiftAut`. -/
theorem mollardShiftAut_mul (hG : IsRegularSubgroup G) (T : G ≃* G)
    (c₁ c₂ : Projectivization F (Fin r → F) ⊕ (Fin r → F) → F) :
    mollardShiftAut hG T c₁ * mollardShiftAut hG T c₂ =
      mollardShiftAut hG T (mollardShiftAut hG T c₁ c₂) := by
  set a₁ := hammingParityCheck F r *ᵥ (c₁ ∘ Sum.inl)
  set a₂ := hammingParityCheck F r *ᵥ (c₂ ∘ Sum.inl)
  have hc₃_inl : mollardShiftAut hG T c₁ c₂ ∘ Sum.inl =
      (c₁ ∘ Sum.inl) +
        glProjMonomialHom F r (hG.elemOfVec a₁).1.linearMat (c₂ ∘ Sum.inl) :=
    funext fun p ↦ mollardShiftAut_inl hG T c₁ c₂ p
  have ha₃ : hammingParityCheck F r *ᵥ (mollardShiftAut hG T c₁ c₂ ∘ Sum.inl) =
      a₁ + (hG.elemOfVec a₁).1.linearMat.1 *ᵥ a₂ := by
    rw [hc₃_inl, Matrix.mulVec_add, mulVec_hammingParityCheck_glProjMonomialHom]
  have hM₃ : (hG.elemOfVec (a₁ + (hG.elemOfVec a₁).1.linearMat.1 *ᵥ a₂)).1.linearMat =
      (hG.elemOfVec a₁).1.linearMat * (hG.elemOfVec a₂).1.linearMat :=
    hG.linearMat_elemOfVec_mul a₁ a₂
  have hg₃ : (hG.elemOfVec (hG.inducedPerm T (a₁ + (hG.elemOfVec a₁).1.linearMat.1 *ᵥ a₂))).1 =
      (hG.elemOfVec (hG.inducedPerm T a₁)).1 * (hG.elemOfVec (hG.inducedPerm T a₂)).1 := by
    rw [hG.elemOfVec_inducedPerm, ← hG.elemOfVec_mul, map_mul, Subgroup.coe_mul,
      ← hG.elemOfVec_inducedPerm, ← hG.elemOfVec_inducedPerm]
  refine RelIso.ext fun w ↦ ?_
  have hwL : mollardShiftAut hG T c₂ w ∘ Sum.inl =
      (c₂ ∘ Sum.inl) + glProjMonomialHom F r (hG.elemOfVec a₂).1.linearMat (w ∘ Sum.inl) :=
    funext fun p ↦ mollardShiftAut_inl hG T c₂ w p
  have hwR : mollardShiftAut hG T c₂ w ∘ Sum.inr =
      (c₂ ∘ Sum.inr) +
        gaAffinePermHom F r (hG.elemOfVec (hG.inducedPerm T a₂)).1 (w ∘ Sum.inr) :=
    funext fun z ↦ mollardShiftAut_inr hG T c₂ w z
  ext (p | z)
  · rw [RelIso.mul_apply, mollardShiftAut_inl, mollardShiftAut_inl, mollardShiftAut_inl, hwL,
      ha₃, hM₃, map_add, map_mul, LinearEquiv.mul_eq_trans, LinearEquiv.trans_apply, Pi.add_apply,
      add_assoc]
  · rw [RelIso.mul_apply, mollardShiftAut_inr, mollardShiftAut_inr, mollardShiftAut_inr, hwR,
      ha₃, hg₃, map_add, map_mul, LinearEquiv.mul_eq_trans, LinearEquiv.trans_apply, Pi.add_apply,
      add_assoc]

/-- Inverse formula for `mollardShiftAut`:
`(mollardShiftAut hG T c)⁻¹ = mollardShiftAut hG T ((mollardShiftAut hG T c).symm 0)`. -/
theorem mollardShiftAut_inv (hG : IsRegularSubgroup G) (T : G ≃* G)
    (c : Projectivization F (Fin r → F) ⊕ (Fin r → F) → F) :
    (mollardShiftAut hG T c)⁻¹ = mollardShiftAut hG T ((mollardShiftAut hG T c).symm 0) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [mollardShiftAut_mul, RelIso.apply_symm_apply, mollardShiftAut_zero]

/-- Whenever `c` and `w` belong to `mollardCode (hG.inducedPerm T)`, so does
`mollardShiftAut hG T c w`. -/
theorem mollardShiftAut_mem_mollardCode (hG : IsRegularSubgroup G) (T : G ≃* G)
    {c w : Projectivization F (Fin r → F) ⊕ (Fin r → F) → F}
    (hc : c ∈ mollardCode (hG.inducedPerm T)) (hw : w ∈ mollardCode (hG.inducedPerm T)) :
    mollardShiftAut hG T c w ∈ mollardCode (hG.inducedPerm T) := by
  have hc' : wordConcat (c ∘ Sum.inl) (c ∘ Sum.inr) ∈ mollardCode (hG.inducedPerm T) := by
    rwa [wordConcat_surjective]
  have hw' : wordConcat (w ∘ Sum.inl) (w ∘ Sum.inr) ∈ mollardCode (hG.inducedPerm T) := by
    rwa [wordConcat_surjective]
  rw [← wordConcat_surjective w, mollardShiftAut_apply_wordConcat, wordConcat_mem_mollardCode_iff,
    Matrix.mulVec_add, mulVec_hammingParityCheck_glProjMonomialHom]
  exact add_gaAffinePermHom_mem_affineCoset hG T (wordConcat_mem_mollardCode_iff.mp hc')
    (wordConcat_mem_mollardCode_iff.mp hw')

/-- For every codeword `c ∈ mollardCode (hG.inducedPerm T)`, `mollardShiftAut hG T c` belongs to
the code automorphism group `codeAut (mollardCode (hG.inducedPerm T))`. -/
theorem mollardShiftAut_mem_codeAut (hG : IsRegularSubgroup G) (T : G ≃* G)
    {c : Projectivization F (Fin r → F) ⊕ (Fin r → F) → F}
    (hc : c ∈ mollardCode (hG.inducedPerm T)) :
    mollardShiftAut hG T c ∈ codeAut (mollardCode (hG.inducedPerm T)) := by
  classical
  set C := mollardCode (hG.inducedPerm T)
  set φ := mollardShiftAut hG T c
  rw [mem_codeAut_iff_image]
  have hsub : C.toFinset.image (φ : _ → _) ⊆ C.toFinset := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
    exact Set.mem_toFinset.mpr (mollardShiftAut_mem_mollardCode hG T hc (Set.mem_toFinset.mp hw))
  have hcard : (C.toFinset.image (φ : _ → _)).card = C.toFinset.card :=
    Finset.card_image_of_injective _ φ.injective
  have hfin := Finset.eq_of_subset_of_card_le hsub hcard.ge
  have himg := congrArg
    (fun s : Finset (Projectivization F (Fin r → F) ⊕ (Fin r → F) → F) ↦
      (s : Set (Projectivization F (Fin r → F) ⊕ (Fin r → F) → F))) hfin
  simpa [Finset.coe_image, Set.coe_toFinset] using himg

private noncomputable def mollardRegSubgroup (hG : IsRegularSubgroup G) (T : G ≃* G) :
    Subgroup (codeAut (mollardCode (hG.inducedPerm T))) where
  carrier := {g | ∃ c ∈ mollardCode (hG.inducedPerm T), g.1 = mollardShiftAut hG T c}
  one_mem' := ⟨0, zero_mem_mollardCode (hG.inducedPerm_zero T), (mollardShiftAut_zero hG T).symm⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨c₁, hc₁, hg₁⟩ ⟨c₂, hc₂, hg₂⟩
    refine ⟨mollardShiftAut hG T c₁ c₂, mollardShiftAut_mem_mollardCode hG T hc₁ hc₂, ?_⟩
    rw [Subgroup.coe_mul, hg₁, hg₂, mollardShiftAut_mul]
  inv_mem' := by
    rintro g ⟨c, hc, hg⟩
    have h0 : (0 : Projectivization F (Fin r → F) ⊕ (Fin r → F) → F) ∈
        mollardCode (hG.inducedPerm T) := zero_mem_mollardCode (hG.inducedPerm_zero T)
    have hinv_aut : (mollardShiftAut hG T c)⁻¹ ∈ codeAut (mollardCode (hG.inducedPerm T)) :=
      (codeAut _).inv_mem (mollardShiftAut_mem_codeAut hG T hc)
    have hsymm_mem : (mollardShiftAut hG T c).symm 0 ∈ mollardCode (hG.inducedPerm T) :=
      (mem_codeAut_iff.mp hinv_aut 0).mpr h0
    exact ⟨(mollardShiftAut hG T c).symm 0, hsymm_mem, by
      rw [Subgroup.coe_inv, hg, mollardShiftAut_inv]⟩

/-- Every Mollard code `mollardCode (hG.inducedPerm T)` constructed from an automorphism `T` of a
regular subgroup `G ≤ GeneralAffineGroup r F` is propelinear. -/
theorem isPropelinear_mollardCode (hG : IsRegularSubgroup G) (T : G ≃* G) :
    IsPropelinear (mollardCode (hG.inducedPerm T)) := by
  set C := mollardCode (hG.inducedPerm T)
  have h0 : (0 : Projectivization F (Fin r → F) ⊕ (Fin r → F) → F) ∈ C :=
    zero_mem_mollardCode (hG.inducedPerm_zero T)
  rw [isPropelinear_def]
  refine ⟨mollardRegSubgroup hG T, ?_⟩
  rw [isRegularAction_iff_existsUnique_base ⟨0, h0⟩]
  intro y
  let gy : codeAut C := ⟨mollardShiftAut hG T y.1, mollardShiftAut_mem_codeAut hG T y.2⟩
  refine ⟨⟨gy, y.1, y.2, rfl⟩, ?_, ?_⟩
  · refine Subtype.ext ?_
    rw [Subgroup.smul_def, coe_smul_codeAut]
    exact mollardShiftAut_apply_zero hG T y.1
  · rintro ⟨g, c, hc, hg⟩ hy
    have hval : g.1 0 = y.1 := by
      have hy' := congrArg Subtype.val hy
      rwa [Subgroup.smul_def, coe_smul_codeAut] at hy'
    rw [hg, mollardShiftAut_apply_zero] at hval
    subst hval
    exact Subtype.ext (Subtype.ext hg)

/-- Every `Fin`-indexed Mollard code `mollardFinCode (hG.inducedPerm T)` of length
`(q ^ (r + 1) - 1) / (q - 1)` from an automorphism `T` of a regular subgroup
`G ≤ GeneralAffineGroup r F` is propelinear. -/
theorem isPropelinear_mollardFinCode (hG : IsRegularSubgroup G) (T : G ≃* G) :
    IsPropelinear (mollardFinCode (hG.inducedPerm T)) :=
  (isPropelinear_mollardFinCode_iff (hG.inducedPerm T)).mpr (isPropelinear_mollardCode hG T)

end CoupledPropelinearity

/-- Every Mollard code `mollardCode (hG.inducedPerm T)` from an automorphism `T` of a regular
subgroup `G ≤ GeneralAffineGroup r F` is both propelinear and `1`-perfect. -/
theorem isPropelinear_and_isPerfectCode_mollardCode {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r : ℕ} {G : Subgroup (GeneralAffineGroup r F)} (hG : IsRegularSubgroup G)
    (T : G ≃* G) :
    IsPropelinear (mollardCode (hG.inducedPerm T)) ∧
      TauCeti.IsPerfectCode (mollardCode (hG.inducedPerm T)) 1 :=
  ⟨isPropelinear_mollardCode hG T, isPerfectCode_mollardCode (hG.inducedPerm T)⟩

/-- Every `Fin`-indexed Mollard code `mollardFinCode (hG.inducedPerm T)` of length
`(q ^ (r + 1) - 1) / (q - 1)` from an automorphism `T` of a regular subgroup
`G ≤ GeneralAffineGroup r F` is both propelinear and `1`-perfect. -/
theorem isPropelinear_and_isPerfectCode_mollardFinCode {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {r : ℕ} {G : Subgroup (GeneralAffineGroup r F)} (hG : IsRegularSubgroup G)
    (T : G ≃* G) :
    IsPropelinear (mollardFinCode (hG.inducedPerm T)) ∧
      TauCeti.IsPerfectCode (mollardFinCode (hG.inducedPerm T)) 1 :=
  ⟨isPropelinear_mollardFinCode hG T, isPerfectCode_mollardFinCode (hG.inducedPerm T)⟩

end Papers.arxiv_2112_08659
