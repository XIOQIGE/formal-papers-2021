module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew R. Linshaw, Bailin Song, "Standard
   monomials and invariant theory for arc spaces I: general linear group", arXiv:2108.06864v4,
   https://arxiv.org/abs/2108.06864, DOI: https://doi.org/10.1142/S021919972350013X. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Papers.arxiv_2108_06864.ClassicalSlice

/-!
# Classical Invariant Theory for $\mathrm{GL}_h(K)$ (Theorem 1.1)

First and Second Fundamental Theorems of classical invariant theory for $\mathrm{GL}_h(K)$
acting on $V = W^{\oplus p} \oplus (W^*)^{\oplus q}$, proved for arbitrary $(p, q, h)$ over any
integral domain (coinvariants) and any infinite field $K$ (ring of invariants) via
$\Delta$-saturation, `ClassicalSlice`, and $(p + h, q + h)$ padding retraction under standard Lean
axioms:

1. **$(p + h, q + h)$ coordinate padding and retraction**: `padBaseBPoly`, `retractBaseBPoly`,
   `padBaseBPoly_coequivariant`, and `retractBaseBPoly_mem_baseCSubalgebra`.
2. **Coinvariant equality and FFT/SFT (Theorem 1.1)**:
   `baseCSubalgebra_eq_coinvariants` over any integral domain $K$,
   `glBaseFixedSubalgebra_eq_baseCSubalgebra`, `classicalInvariantEquiv`,
   `classicalInvariantQuotientIso`, and `theorem_1_1_classical_invariants`.

## Main declarations

- `Papers.arxiv_2108_06864.padBaseBPoly`, `Papers.arxiv_2108_06864.retractBaseBPoly`,
  `Papers.arxiv_2108_06864.padBaseBPoly_coequivariant`
- `Papers.arxiv_2108_06864.baseCSubalgebra_eq_coinvariants`,
  `Papers.arxiv_2108_06864.glBaseFixedSubalgebra_eq_baseCSubalgebra`,
  `Papers.arxiv_2108_06864.classicalInvariantEquiv`,
  `Papers.arxiv_2108_06864.classicalInvariantQuotientIso`,
  `Papers.arxiv_2108_06864.theorem_1_1_classical_invariants`

## Source correspondence

- Andrew R. Linshaw and Bailin Song, *Standard monomials and invariant theory for arc spaces I:
  general linear group*, `arXiv:2108.06864v4` (*Commun. Contemp. Math.* **26** (2024), Paper
  No. 2350013), Section 1 ("Classical invariant theory", Theorem 1.1,
  $V /\!\!/ \mathrm{GL}_h(K) \cong D_{h+1}(K)$) and Section 4 ("Invariant theory for
  $J_\infty(\mathrm{GL}_h(K))$", localized slice and $(p + h, q + h)$ retraction).
-/

public section

namespace Papers.arxiv_2108_06864

open AlgebraicGeometry
open scoped TensorProduct Papers.arxiv_2108_06864

universe u

section ClassicalInvariantTheory

private lemma baseCSubalgebra_eq_coinvariants_of_le (K : Type*) [CommRing K] [IsDomain K]
    {p q h : ℕ} (hp : h ≤ p) (hq : h ≤ q) :
    TauCeti.ComoduleAlgebra.coinvariants K
        (TauCeti.GeneralLinear.coordinateHopfAlgebra K h) (BaseBPoly K p q h) =
      baseCSubalgebra K p q h := by
  apply le_antisymm _ (baseCSubalgebra_le_coinvariants K p q h)
  intro f hf
  let H₀ := TauCeti.GeneralLinear.coordinateHopfAlgebra K h
  let hs := baseDeltaPoly_mem_coinvariants K hp hq
  let _ : TauCeti.ComoduleAlgebra K H₀ (Localization.Away (baseDeltaPoly K hp hq)) :=
    localizationAwayComoduleAlgebra hs
  have hf_loc : algebraMap (BaseBPoly K p q h) (Localization.Away (baseDeltaPoly K hp hq)) f ∈
      TauCeti.ComoduleAlgebra.coinvariants K H₀ (Localization.Away (baseDeltaPoly K hp hq)) := by
    rw [TauCeti.ComoduleAlgebra.mem_coinvariants, ← TauCeti.ComoduleAlgebra.coactAlgHom_apply,
      coactAlgHom_localizationAway_eq hs, localizationAwayCoactHom_algebraMap,
      TauCeti.ComoduleAlgebra.coactAlgHom_apply, TauCeti.ComoduleAlgebra.mem_coinvariants.mp hf,
      Algebra.TensorProduct.map_tmul]
    simp
  rw [coinvariants_localizationAway_baseDeltaPoly_eq_range K hp hq] at hf_loc
  rcases hf_loc with ⟨z, hz⟩
  change awaySubalgebraMap (baseCSubalgebra K p q h)
    (baseDeltaPoly_mem_baseCSubalgebra K hp hq) z = _ at hz
  obtain ⟨⟨gC, t⟩, hgt⟩ := IsLocalization.surj
    (Submonoid.powers (⟨baseDeltaPoly K hp hq, baseDeltaPoly_mem_baseCSubalgebra K hp hq⟩ :
      baseCSubalgebra K p q h)) z
  obtain ⟨n, hn⟩ := t.2; dsimp only at hn hgt; rw [← hn] at hgt
  have heq_loc : algebraMap (BaseBPoly K p q h) (Localization.Away (baseDeltaPoly K hp hq))
      (baseDeltaPoly K hp hq ^ n * f - gC.1) = 0 := by
    have hz' := congr_arg
      (awaySubalgebraMap (baseCSubalgebra K p q h) (baseDeltaPoly_mem_baseCSubalgebra K hp hq)) hgt
    simp only [map_mul, map_pow, awaySubalgebraMap_algebraMap, hz] at hz'
    rw [map_sub, map_mul, map_pow]
    exact sub_eq_zero.mpr (by simpa [mul_comm] using hz')
  obtain ⟨m_sub, hm_eq⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (baseDeltaPoly K hp hq))
      (Localization.Away (baseDeltaPoly K hp hq)) _).mp heq_loc
  obtain ⟨m, hm⟩ := m_sub.2; dsimp only at hm hm_eq; rw [← hm] at hm_eq
  have hmul_C : baseDeltaPoly K hp hq ^ (m + n) * f ∈ baseCSubalgebra K p q h := by
    have hpow : baseDeltaPoly K hp hq ^ (m + n) * f = baseDeltaPoly K hp hq ^ m * gC.1 := by
      rw [pow_add, mul_assoc]; exact sub_eq_zero.mp (by simpa [mul_sub] using hm_eq)
    rw [hpow]
    exact (baseCSubalgebra K p q h).mul_mem
      ((baseCSubalgebra K p q h).pow_mem (baseDeltaPoly_mem_baseCSubalgebra K hp hq) m) gC.2
  rw [baseCSubalgebra_def] at hmul_C; rcases hmul_C with ⟨P, hP⟩
  change baseQHom K p q h P = _ at hP
  have harc_mem : deltaPoly K hp hq ^ (m + n) * baseToArcBHom K p q h f ∈
      Submodule.span K (Set.range fun x : StdMinorWord p q h ↦
        qHom K p q h (quotEvalMinorWord K p q h x.1)) := by
    have h1 : deltaPoly K hp hq ^ (m + n) * baseToArcBHom K p q h f =
        qHom K p q h (baseToArcDetHom K p q h (Ideal.Quotient.mk _ P)) := by
      rw [← baseToArcBHom_baseDeltaPoly K hp hq, ← map_pow, ← map_mul, ← hP, ← AlgHom.comp_apply,
        baseToArcBHom_comp_baseQHom, AlgHom.comp_apply, baseToArcDetHom_mk, qHom_mk]
    rw [h1]
    have hsp : baseToArcDetHom K p q h (Ideal.Quotient.mk _ P) ∈
        Submodule.span K (Set.range fun x : StdMinorWord p q h ↦
          quotEvalMinorWord K p q h x.1) := by
      rw [span_standardMonomials_arcDetQuotient_eq_top]; exact Submodule.mem_top
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hsp
    rintro _ ⟨x, rfl⟩; exact Submodule.subset_span ⟨x, rfl⟩
  have hsat := mem_standardSpan_of_deltaPoly_pow_mul_mem K hp hq (m + n) (baseToArcBHom K p q h f)
    harc_mem
  have hret := Submodule.span_induction
    (p := fun y _ ↦ arcToBaseBHom K p q h y ∈ baseCSubalgebra K p q h) ?_ (by simp)
    (fun x y _ _ hx hy ↦ by rw [map_add]; exact (baseCSubalgebra K p q h).add_mem hx hy)
    (fun c x _ hx ↦ by rw [map_smul]; exact (baseCSubalgebra K p q h).smul_mem hx c) hsat
  · have hback : arcToBaseBHom K p q h (baseToArcBHom K p q h f) = f := by
      have h := DFunLike.congr_fun (arcToBaseBHom_comp_baseToArcBHom K p q h) f
      simpa only [AlgHom.comp_apply, AlgHom.id_apply] using h
    rwa [hback] at hret
  · rintro _ ⟨x, rfl⟩; dsimp only
    rw [qHom_quotEvalMinorWord, ← AlgHom.comp_apply, arcToBaseBHom_comp_tildeQHom,
      AlgHom.comp_apply, baseCSubalgebra_def]
    exact ⟨arcToBaseMatHom K p q (evalMinorWord K x.1), rfl⟩

/-- Padding algebra inclusion `BaseBPoly K p q h →ₐ[K] BaseBPoly K (p + h) (q + h) h`. -/
noncomputable def padBaseBPoly (K : Type*) [CommRing K] (p q h : ℕ) :
    BaseBPoly K p q h →ₐ[K] BaseBPoly K (p + h) (q + h) h :=
  MvPolynomial.rename (Sum.elim
    (fun il : Fin p × Fin h ↦ Sum.inl (Fin.castAdd h il.1, il.2))
    (fun jl : Fin q × Fin h ↦ Sum.inr (Fin.castAdd h jl.1, jl.2)))

@[simp, grind =] theorem padBaseBPoly_baseA (K : Type*) [CommRing K] {p q h : ℕ}
    (i : Fin p) (l : Fin h) :
    padBaseBPoly K p q h (baseA (K := K) (q := q) i l) = baseA (Fin.castAdd h i) l := by
  simp [padBaseBPoly, baseA_def]

@[simp, grind =] theorem padBaseBPoly_baseB (K : Type*) [CommRing K] {p q h : ℕ}
    (j : Fin q) (l : Fin h) :
    padBaseBPoly K p q h (baseB (K := K) (p := p) j l) = baseB (Fin.castAdd h j) l := by
  simp [padBaseBPoly, baseB_def]

/-- Retraction `BaseBPoly K (p + h) (q + h) h →ₐ[K] BaseBPoly K p q h` killing padded indices. -/
noncomputable def retractBaseBPoly (K : Type*) [CommRing K] (p q h : ℕ) :
    BaseBPoly K (p + h) (q + h) h →ₐ[K] BaseBPoly K p q h :=
  MvPolynomial.aeval (Sum.elim
    (fun il : Fin (p + h) × Fin h ↦ if hi : il.1.1 < p then baseA ⟨il.1.1, hi⟩ il.2 else 0)
    (fun jl : Fin (q + h) × Fin h ↦ if hj : jl.1.1 < q then baseB ⟨jl.1.1, hj⟩ jl.2 else 0))

@[simp] theorem retractBaseBPoly_comp_padBaseBPoly (K : Type*) [CommRing K] (p q h : ℕ) :
    (retractBaseBPoly K p q h).comp (padBaseBPoly K p q h) = AlgHom.id K (BaseBPoly K p q h) := by
  apply MvPolynomial.algHom_ext; rintro (⟨i, l⟩ | ⟨j, l⟩)
  · rw [AlgHom.comp_apply, AlgHom.id_apply, ← baseA_def, padBaseBPoly_baseA]
    simp [retractBaseBPoly, baseA_def]
  · rw [AlgHom.comp_apply, AlgHom.id_apply, ← baseB_def, padBaseBPoly_baseB]
    simp [retractBaseBPoly, baseB_def]

theorem padBaseBPoly_coequivariant (K : Type*) [CommRing K] (p q h : ℕ) :
    (Algebra.TensorProduct.map (padBaseBPoly K p q h)
        (.id K (TauCeti.GeneralLinear.coordinateHopfAlgebra K h))).comp
        (baseBPolyCoactHom K p q h) =
      (baseBPolyCoactHom K (p + h) (q + h) h).comp (padBaseBPoly K p q h) := by
  apply MvPolynomial.algHom_ext; rintro (⟨i, l⟩ | ⟨j, l⟩)
  · rw [← baseA_def, AlgHom.comp_apply, AlgHom.comp_apply, baseBPolyCoactHom_baseA,
      padBaseBPoly_baseA, baseBPolyCoactHom_baseA, map_sum]
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, padBaseBPoly_baseA]
  · rw [← baseB_def, AlgHom.comp_apply, AlgHom.comp_apply, baseBPolyCoactHom_baseB,
      padBaseBPoly_baseB, baseBPolyCoactHom_baseB, map_sum]
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, padBaseBPoly_baseB]

theorem retractBaseBPoly_mem_baseCSubalgebra (K : Type*) [CommRing K] (p q h : ℕ)
    {g : BaseBPoly K (p + h) (q + h) h} (hg : g ∈ baseCSubalgebra K (p + h) (q + h) h) :
    retractBaseBPoly K p q h g ∈ baseCSubalgebra K p q h := by
  rw [baseCSubalgebra_def] at hg ⊢
  rcases hg with ⟨P, hP⟩
  change baseQHom K (p + h) (q + h) h P = g at hP; subst hP
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    exact (baseQHom K p q h).range.algebraMap_mem c
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add]; exact (baseQHom K p q h).range.add_mem ih₁ ih₂
  | mul_X P ij ih =>
    rcases ij with ⟨i, j⟩
    rw [map_mul, map_mul]; refine (baseQHom K p q h).range.mul_mem ih ?_
    rw [baseQHom_X, baseX_def, map_sum]
    by_cases hi : i.1 < p
    · by_cases hj : j.1 < q
      · refine ⟨MvPolynomial.X (⟨i.1, hi⟩, ⟨j.1, hj⟩), ?_⟩
        simp [baseX_def, retractBaseBPoly, baseA_def, baseB_def, hi, hj]
      · have h0 : ∑ l : Fin h, retractBaseBPoly K p q h (baseA i l * baseB j l) = 0 :=
          Finset.sum_eq_zero fun l _ ↦ by simp [retractBaseBPoly, baseB_def, hj]
        rw [h0]; exact (baseQHom K p q h).range.zero_mem
    · have h0 : ∑ l : Fin h, retractBaseBPoly K p q h (baseA i l * baseB j l) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by simp [retractBaseBPoly, baseA_def, hi]
      rw [h0]; exact (baseQHom K p q h).range.zero_mem

/-- For any integral domain $K$ and all $p, q, h \ge 0$, the $\mathrm{GL}_h$-coinvariants in
$B^K$ equal $C^K = K[X^{(0)}_{ij}]$. -/
theorem baseCSubalgebra_eq_coinvariants (K : Type*) [CommRing K] [IsDomain K] (p q h : ℕ) :
    TauCeti.ComoduleAlgebra.coinvariants K
        (TauCeti.GeneralLinear.coordinateHopfAlgebra K h) (BaseBPoly K p q h) =
      baseCSubalgebra K p q h := by
  apply le_antisymm _ (baseCSubalgebra_le_coinvariants K p q h)
  intro f hf
  have hpad_mem : padBaseBPoly K p q h f ∈ TauCeti.ComoduleAlgebra.coinvariants K
      (TauCeti.GeneralLinear.coordinateHopfAlgebra K h) (BaseBPoly K (p + h) (q + h) h) := by
    rw [TauCeti.ComoduleAlgebra.mem_coinvariants, ← TauCeti.ComoduleAlgebra.coactAlgHom_apply,
      coactAlgHom_baseBPoly_eq, ← AlgHom.comp_apply, ← padBaseBPoly_coequivariant,
      AlgHom.comp_apply, ← coactAlgHom_baseBPoly_eq, TauCeti.ComoduleAlgebra.coactAlgHom_apply,
      TauCeti.ComoduleAlgebra.mem_coinvariants.mp hf]
    simp
  rw [baseCSubalgebra_eq_coinvariants_of_le K (Nat.le_add_left h p) (Nat.le_add_left h q)]
    at hpad_mem
  have hret := retractBaseBPoly_mem_baseCSubalgebra K p q h hpad_mem
  have hback : retractBaseBPoly K p q h (padBaseBPoly K p q h f) = f := by
    have h := DFunLike.congr_fun (retractBaseBPoly_comp_padBaseBPoly K p q h) f
    simpa only [AlgHom.comp_apply, AlgHom.id_apply] using h
  rwa [hback] at hret

/-- First Fundamental Theorem (Theorem 1.1, part 1) over any infinite field $K$:
$K[V]^{\mathrm{GL}_h(K)} = C^K = K[X^{(0)}_{ij}]$. -/
theorem glBaseFixedSubalgebra_eq_baseCSubalgebra (K : Type*) [Field K] [Infinite K] (p q h : ℕ) :
    glBaseFixedSubalgebra K p q h = baseCSubalgebra K p q h :=
  (glBaseFixedSubalgebra_eq_coinvariants K p q h).trans (baseCSubalgebra_eq_coinvariants K p q h)

/-- $K$-algebra isomorphism $R^K / R^K[h + 1] \simeq_K K[V]^{\mathrm{GL}_h(K)}$ over any infinite
field $K$. -/
noncomputable def classicalInvariantEquiv (K : Type*) [Field K] [Infinite K] (p q h : ℕ) :
    determinantalCoordRing K p q (h + 1) ≃ₐ[K] glBaseFixedSubalgebra K p q h :=
  (baseQQuotRangeEquiv K p q h).trans
    (Subalgebra.equivOfEq _ _ (glBaseFixedSubalgebra_eq_baseCSubalgebra K p q h).symm)

@[simp, grind =]
theorem classicalInvariantEquiv_apply_val (K : Type*) [Field K] [Infinite K] (p q h : ℕ)
    (x : determinantalCoordRing K p q (h + 1)) :
    (classicalInvariantEquiv K p q h x : BaseBPoly K p q h) = baseQQuotHom K p q h x := by
  dsimp [classicalInvariantEquiv]
  exact baseQQuotRangeEquiv_apply_val K p q h x

/-- Affine quotient scheme isomorphism $V /\!\!/ \mathrm{GL}_h(K) \cong D_{h+1}(K)$ over any
infinite field $K$. -/
noncomputable def classicalInvariantQuotientIso (K : Type u) [Field K] [Infinite K]
    (p q h : ℕ) :
    Spec (.of (glBaseFixedSubalgebra K p q h)) ≅ determinantalVariety K p q (h + 1) :=
  (specIsoOfAlgEquiv (classicalInvariantEquiv K p q h)).symm

/-- Theorem 1.1: over any algebraically closed field $K$ (or more generally
any infinite field $K$), for $G = \mathrm{GL}_h(K)$ acting on
$V = W^{\oplus p} \oplus (W^*)^{\oplus q}$,
1. $K[V]^{\mathrm{GL}_h(K)}$ is generated as a $K$-algebra by $\{X^{(0)}_{ij} =
   \sum_l a^{(0)}_{il} b^{(0)}_{jl}\}$;
2. the kernel of `baseQHom K p q h : R^K →ₐ[K] B^K` equals the determinantal ideal of
   $(h + 1)$-minors;
3. $R^K / R^K[h + 1] \simeq_K K[V]^{\mathrm{GL}_h(K)}$ and $V /\!\!/ \mathrm{GL}_h(K) \cong
   D_{h+1}(K)$. -/
theorem theorem_1_1_classical_invariants (K : Type u) [Field K] [IsAlgClosed K] (p q h : ℕ) :
    glBaseFixedSubalgebra K p q h =
        Algebra.adjoin K (Set.range fun ij : Fin p × Fin q ↦ baseX h ij.1 ij.2) ∧
      RingHom.ker (baseQHom K p q h).toRingHom =
        MvPolynomial.determinantalIdeal K (Fin p) (Fin q) (Fin (h + 1)) ∧
      Nonempty (determinantalCoordRing K p q (h + 1) ≃ₐ[K] glBaseFixedSubalgebra K p q h) ∧
      Nonempty (Spec (.of (glBaseFixedSubalgebra K p q h)) ≅
        determinantalVariety K p q (h + 1)) := by
  refine ⟨?_, ker_baseQHom_eq_determinantalIdeal K p q h,
    ⟨classicalInvariantEquiv K p q h⟩, ⟨classicalInvariantQuotientIso K p q h⟩⟩
  rw [glBaseFixedSubalgebra_eq_baseCSubalgebra, baseCSubalgebra_def]
  apply le_antisymm
  · rintro _ ⟨P, hP⟩
    change baseQHom K p q h P = _ at hP; subst hP
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      exact Subalgebra.algebraMap_mem _ c
    | add P₁ P₂ ih₁ ih₂ => rw [map_add]; exact Subalgebra.add_mem _ ih₁ ih₂
    | mul_X P ij ih =>
      rcases ij with ⟨i, j⟩
      rw [map_mul, baseQHom_X]
      exact Subalgebra.mul_mem _ ih (Algebra.subset_adjoin ⟨(i, j), rfl⟩)
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact ⟨MvPolynomial.X (i, j), baseQHom_X K h i j⟩

@[deprecated theorem_1_1_classical_invariants (since := "2026-04-01")]
theorem theorem_1_2_classical_invariants (K : Type u) [Field K] [IsAlgClosed K] (p q h : ℕ) :
    glBaseFixedSubalgebra K p q h =
        Algebra.adjoin K (Set.range fun ij : Fin p × Fin q ↦ baseX h ij.1 ij.2) ∧
      RingHom.ker (baseQHom K p q h).toRingHom =
        MvPolynomial.determinantalIdeal K (Fin p) (Fin q) (Fin (h + 1)) ∧
      Nonempty (determinantalCoordRing K p q (h + 1) ≃ₐ[K] glBaseFixedSubalgebra K p q h) ∧
      Nonempty (Spec (.of (glBaseFixedSubalgebra K p q h)) ≅
        determinantalVariety K p q (h + 1)) :=
  theorem_1_1_classical_invariants K p q h

end ClassicalInvariantTheory

end Papers.arxiv_2108_06864

end
