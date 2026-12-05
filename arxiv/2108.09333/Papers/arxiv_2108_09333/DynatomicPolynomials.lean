module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John R. Doyle, Paul Fili, Trevor Hyde,
   "Dynatomic polynomials, necklace operators, and universal relations for dynamical units",
   arXiv:2108.09333 (v1), https://arxiv.org/abs/2108.09333. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09333.UniversalDynatomic

/-!
# Universal Dynatomic Polynomials and Lemma 2.16

This module descends the universal localized dynatomic polynomials from
`UniversalDynatomic.lean` to define the $n$-th dynatomic polynomial $\Phi_{f,n}(x) \in R[x]$ and
the $(m,n)$-th generalized dynatomic polynomial $\Phi_{f,m,n}(x) \in R[x]$ over any commutative
ring $R$ for any polynomial $f(x) \in R[x]$ of degree at least $2$ with unit leading coefficient,
and establishes base-change compatibility, Lemma 2.16 (``), monicity,
and generic separability.

## Main declarations
- `Papers.arxiv_2108_09333.dynatomicPoly`, `Papers.arxiv_2108_09333.genDynatomicPoly`: the
  $n$-th dynatomic polynomial $\Phi_{f,n}(x)$ and $(m,n)$-th generalized dynatomic polynomial
  $\Phi_{f,m,n}(x)$ over any commutative ring $R$.
- `Papers.arxiv_2108_09333.dynatomicPoly_map`,
  `Papers.arxiv_2108_09333.genDynatomicPoly_map`: base-change compatibility under arbitrary
  ring homomorphisms $\varphi : R \to+* S$.
- `Papers.arxiv_2108_09333.prod_dynatomicPoly`,
  `Papers.arxiv_2108_09333.iterate_sub_eq_prod_genDynatomicPoly`: Möbius product identity
  and Lemma 2.16 $f^{m+n}(x) - f^m(x) = \prod_{i \le m,\, j \mid n} \Phi_{f,i,j}(x)$.
- `Papers.arxiv_2108_09333.genericPoly_genDynatomicPoly_separable`: generic separability of
  $\Phi_{f,m,n}(x)$ over $K(a_0, \dots, a_k)$.

## Source correspondence
- Section 2.4 (``): `dynatomicPoly`, `genDynatomicPoly`,
  `dynatomicPoly_map`, `genDynatomicPoly_map`, `prod_dynatomicPoly`,
  `iterate_sub_eq_prod_genDynatomicPoly`, `genericPoly_genDynatomicPoly_separable`.
-/

public section

namespace Papers.arxiv_2108_09333

open scoped Polynomial Papers.arxiv_2108_09333

/-! ### Public `dynatomicPoly` and `genDynatomicPoly` over any commutative ring -/

/-- The `n`-th dynatomic polynomial `Φ_{f,n}(x) ∈ R[X]` for any polynomial `f ∈ R[X]` of degree
at least `2` with unit leading coefficient and any `n ≥ 1`. -/
@[expose]
noncomputable def dynatomicPoly {R : Type*} [CommRing R] (f : R[X]) (n : ℕ) : R[X] := by
  classical
  exact if h : 2 ≤ f.natDegree ∧ IsUnit f.leadingCoeff then
    (univDynatomicPoly h.1 n).map (univEvalHomOfDeg f.natDegree f h.2)
  else 0

/-- The `(m, n)`-th generalized dynatomic polynomial `Φ_{f,m,n}(x) ∈ R[X]` for `m ≥ 0` and
`n ≥ 1`. -/
@[expose]
noncomputable def genDynatomicPoly {R : Type*} [CommRing R] (f : R[X]) (m n : ℕ) : R[X] := by
  classical
  exact if h : 2 ≤ f.natDegree ∧ IsUnit f.leadingCoeff then
    (univGenDynatomicPoly h.1 m n).map (univEvalHomOfDeg f.natDegree f h.2)
  else 0

lemma dynatomicPoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {f : R[X]}
    (hf_deg : 2 ≤ f.natDegree) (hf_lc : IsUnit f.leadingCoeff) (n : ℕ) :
    (dynatomicPoly f n).map φ = dynatomicPoly (f.map φ) n := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  have hφ_lc : φ f.leadingCoeff ≠ 0 := (hf_lc.map φ).ne_zero
  have hfφ_deg : (f.map φ).natDegree = f.natDegree := by
    refine le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff]
    exact hφ_lc
  have hfφ_lc : IsUnit (f.map φ).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hfφ_deg, Polynomial.coeff_map, ← Polynomial.leadingCoeff]
    exact hf_lc.map φ
  dsimp only [dynatomicPoly]
  rw [dite_eq_left ⟨hf_deg, hf_lc⟩, dite_eq_left ⟨by rw [hfφ_deg]; exact hf_deg, hfφ_lc⟩,
    Polynomial.map_map]
  have hlc_k : IsUnit ((f.map φ).coeff f.natDegree) := by
    rw [Polynomial.coeff_map]
    exact hf_lc.map φ
  have hhom : φ.comp (univEvalHomOfDeg f.natDegree f hf_lc) =
      univEvalHomOfDeg f.natDegree (f.map φ) hlc_k := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (univLeadingVar f.natDegree)) ?_
    rw [RingHom.comp_assoc, univEvalHomOfDeg_comp_algebraMap f.natDegree f hf_lc,
      univEvalHomOfDeg_comp_algebraMap, MvPolynomial.comp_eval₂Hom]
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro _
      rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C,
        RingHom.eq_intCast' (φ.comp (Int.castRingHom R))]
    · intro _
      rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', Polynomial.coeff_map]
  rw [hhom]
  have hcongr : ∀ (k₁ k₂ : ℕ) (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂)
      (hu₁ : IsUnit ((f.map φ).coeff k₁)) (hu₂ : IsUnit ((f.map φ).coeff k₂)),
      k₁ = k₂ →
      (univDynatomicPoly hk₁ n).map (univEvalHomOfDeg k₁ (f.map φ) hu₁) =
        (univDynatomicPoly hk₂ n).map (univEvalHomOfDeg k₂ (f.map φ) hu₂) := by
    rintro k₁ k₂ hk₁ hk₂ hu₁ hu₂ rfl; rfl
  exact hcongr _ _ _ _ _ _ hfφ_deg.symm

lemma genDynatomicPoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {f : R[X]}
    (hf_deg : 2 ≤ f.natDegree) (hf_lc : IsUnit f.leadingCoeff) (m n : ℕ) :
    (genDynatomicPoly f m n).map φ = genDynatomicPoly (f.map φ) m n := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Subsingleton.elim _ _
  have hφ_lc : φ f.leadingCoeff ≠ 0 := (hf_lc.map φ).ne_zero
  have hfφ_deg : (f.map φ).natDegree = f.natDegree := by
    refine le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [Polynomial.coeff_map, ← Polynomial.leadingCoeff]
    exact hφ_lc
  have hfφ_lc : IsUnit (f.map φ).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hfφ_deg, Polynomial.coeff_map, ← Polynomial.leadingCoeff]
    exact hf_lc.map φ
  dsimp only [genDynatomicPoly]
  rw [dite_eq_left ⟨hf_deg, hf_lc⟩, dite_eq_left ⟨by rw [hfφ_deg]; exact hf_deg, hfφ_lc⟩,
    Polynomial.map_map]
  have hlc_k : IsUnit ((f.map φ).coeff f.natDegree) := by
    rw [Polynomial.coeff_map]
    exact hf_lc.map φ
  have hhom : φ.comp (univEvalHomOfDeg f.natDegree f hf_lc) =
      univEvalHomOfDeg f.natDegree (f.map φ) hlc_k := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (univLeadingVar f.natDegree)) ?_
    rw [RingHom.comp_assoc, univEvalHomOfDeg_comp_algebraMap f.natDegree f hf_lc,
      univEvalHomOfDeg_comp_algebraMap, MvPolynomial.comp_eval₂Hom]
    refine MvPolynomial.ringHom_ext ?_ ?_
    · intro _
      rw [MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C,
        RingHom.eq_intCast' (φ.comp (Int.castRingHom R))]
    · intro _
      rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', Polynomial.coeff_map]
  rw [hhom]
  have hcongr : ∀ (k₁ k₂ : ℕ) (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂)
      (hu₁ : IsUnit ((f.map φ).coeff k₁)) (hu₂ : IsUnit ((f.map φ).coeff k₂)),
      k₁ = k₂ →
      (univGenDynatomicPoly hk₁ m n).map (univEvalHomOfDeg k₁ (f.map φ) hu₁) =
        (univGenDynatomicPoly hk₂ m n).map (univEvalHomOfDeg k₂ (f.map φ) hu₂) := by
    rintro k₁ k₂ hk₁ hk₂ hu₁ hu₂ rfl; rfl
  exact hcongr _ _ _ _ _ _ hfφ_deg.symm

lemma dynatomicNegProd_mul_dynatomicPoly {R : Type*} [CommRing R] {f : R[X]}
    (hf_deg : 2 ≤ f.natDegree) (hf_lc : IsUnit f.leadingCoeff) {n : ℕ} (hn : 1 ≤ n) :
    dynatomicNegProd f n * dynatomicPoly f n = dynatomicPosProd f n := by
  dsimp only [dynatomicPoly]
  rw [dite_eq_left ⟨hf_deg, hf_lc⟩]
  have hmap := congr_arg (Polynomial.map (univEvalHomOfDeg f.natDegree f hf_lc))
    (univ_dynatomicNegProd_mul_dynatomicPoly hf_deg hn)
  rw [Polynomial.map_mul, dynatomicNegProd_map, dynatomicPosProd_map,
    univGenericPoly_map_univEvalHomOfDeg f.natDegree f le_rfl hf_lc] at hmap
  exact hmap

lemma prod_dynatomicPoly {R : Type*} [CommRing R] {f : R[X]}
    (hf_deg : 2 ≤ f.natDegree) (hf_lc : IsUnit f.leadingCoeff) {n : ℕ} (hn : 1 ≤ n) :
    ∏ d ∈ n.divisors, dynatomicPoly f d = f.polyIterate n - Polynomial.X := by
  have hinj : Function.Injective (algebraMap (UnivBaseRing f.natDegree) (UnivField f.natDegree)) :=
    FaithfulSMul.algebraMap_injective _ _
  have hpoly : ∀ d : ℕ, dynatomicPoly f d =
      (univDynatomicPoly hf_deg d).map (univEvalHomOfDeg f.natDegree f hf_lc) := fun d ↦ by
    dsimp only [dynatomicPoly]
    exact dite_eq_left ⟨hf_deg, hf_lc⟩
  simp_rw [hpoly]
  rw [← Polynomial.map_prod]
  conv_rhs =>
    rw [← univGenericPoly_map_univEvalHomOfDeg f.natDegree f le_rfl hf_lc,
      polyIterate_map, ← Polynomial.map_X (univEvalHomOfDeg f.natDegree f hf_lc),
      ← Polynomial.map_sub]
  congr 1
  apply Polynomial.map_injective _ hinj
  rw [Polynomial.map_prod, Polynomial.map_sub, ← polyIterate_map,
    Polynomial.map_X (algebraMap (UnivBaseRing f.natDegree) (UnivField f.natDegree))]
  have hprod_eq : ∏ d ∈ n.divisors,
      (univDynatomicPoly hf_deg d).map
        (algebraMap (UnivBaseRing f.natDegree) (UnivField f.natDegree)) =
      ∏ d ∈ n.divisors, dynatomicPolyField (univGenericPolyField f.natDegree) d := by
    refine Finset.prod_congr rfl fun d hd ↦ ?_
    exact univDynatomicPoly_map_field hf_deg (Nat.pos_of_mem_divisors hd)
  rw [hprod_eq]
  exact prod_dynatomicPolyField (by rw [univGenericPolyField_natDegree]; exact hf_deg) hn

lemma genDynatomicPoly_zero {R : Type*} [CommRing R] (f : R[X]) (n : ℕ) :
    genDynatomicPoly f 0 n = dynatomicPoly f n := by
  dsimp only [genDynatomicPoly, dynatomicPoly]
  by_cases h : 2 ≤ f.natDegree ∧ IsUnit f.leadingCoeff
  · rw [dite_eq_left h, dite_eq_left h, univGenDynatomicPoly_zero]
  · rw [dite_eq_right h, dite_eq_right h]

lemma mul_genDynatomicPoly_succ {R : Type*} [CommRing R] {f : R[X]}
    (hf_deg : 2 ≤ f.natDegree) (hf_lc : IsUnit f.leadingCoeff) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (dynatomicPoly f n).comp (f.polyIterate m) * genDynatomicPoly f (m + 1) n =
      (dynatomicPoly f n).comp (f.polyIterate (m + 1)) := by
  dsimp only [dynatomicPoly, genDynatomicPoly]
  rw [dite_eq_left ⟨hf_deg, hf_lc⟩, dite_eq_left ⟨hf_deg, hf_lc⟩]
  have hmap := congr_arg (Polynomial.map (univEvalHomOfDeg f.natDegree f hf_lc))
    (univ_mul_genDynatomicPoly_succ hf_deg m hn)
  rw [Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_comp, ← polyIterate_map,
    ← polyIterate_map, univGenericPoly_map_univEvalHomOfDeg f.natDegree f le_rfl hf_lc] at hmap
  exact hmap

lemma prod_genDynatomicPoly_range {R : Type*} [CommRing R] {f : R[X]}
    (hf_deg : 2 ≤ f.natDegree) (hf_lc : IsUnit f.leadingCoeff) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∏ i ∈ Finset.range (m + 1), genDynatomicPoly f i n =
      (dynatomicPoly f n).comp (f.polyIterate m) := by
  induction m with
  | zero =>
    rw [Finset.range_one, Finset.prod_singleton, genDynatomicPoly_zero,
      Polynomial.polyIterate_zero, Polynomial.comp_X]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, mul_genDynatomicPoly_succ hf_deg hf_lc m hn]

/-- Lemma 2.16 (``): for any polynomial `f ∈ R[X]` of degree at least `2`
with unit leading coefficient and any `m ≥ 0`, `n ≥ 1`,
`f^{m+n}(x) - f^m(x) = ∏_{i ≤ m} ∏_{j ∣ n} Φ_{f,i,j}(x)`. -/
theorem iterate_sub_eq_prod_genDynatomicPoly {R : Type*} [CommRing R] {f : R[X]}
    (hf_deg : 2 ≤ f.natDegree) (hf_lc : IsUnit f.leadingCoeff) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    f.polyIterate (m + n) - f.polyIterate m =
      ∏ i ∈ Finset.range (m + 1), ∏ j ∈ n.divisors, genDynatomicPoly f i j := by
  rw [Finset.prod_comm]
  have hinner : ∏ j ∈ n.divisors, ∏ i ∈ Finset.range (m + 1), genDynatomicPoly f i j =
      ∏ j ∈ n.divisors, (dynatomicPoly f j).comp (f.polyIterate m) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    exact prod_genDynatomicPoly_range hf_deg hf_lc m (Nat.pos_of_mem_divisors hj)
  rw [hinner, ← Polynomial.prod_comp, prod_dynatomicPoly hf_deg hf_lc hn,
    Polynomial.sub_comp, Polynomial.X_comp, ← Polynomial.polyIterate_add, Nat.add_comm n m]

lemma isUnit_leadingCoeff_dynatomicPoly {R : Type*} [CommRing R] {f : R[X]}
    (hf_deg : 2 ≤ f.natDegree) (hf_lc : IsUnit f.leadingCoeff) {n : ℕ} (hn : 1 ≤ n) :
    IsUnit (dynatomicPoly f n).leadingCoeff := by
  have hmul := dynatomicNegProd_mul_dynatomicPoly hf_deg hf_lc hn
  have hN_unit := isUnit_leadingCoeff_dynatomicPosProd hf_deg hf_lc hn
  have hD_unit := isUnit_leadingCoeff_dynatomicNegProd hf_deg hf_lc hn
  exact isUnit_leadingCoeff_right_of_mul hmul hD_unit hN_unit

lemma isUnit_leadingCoeff_genDynatomicPoly {R : Type*} [CommRing R] {f : R[X]}
    (hf_deg : 2 ≤ f.natDegree) (hf_lc : IsUnit f.leadingCoeff) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    IsUnit (genDynatomicPoly f m n).leadingCoeff := by
  have hdef : genDynatomicPoly f m n =
      (univGenDynatomicPoly hf_deg m n).map (univEvalHomOfDeg f.natDegree f hf_lc) := by
    dsimp only [genDynatomicPoly]
    exact dite_eq_left ⟨hf_deg, hf_lc⟩
  rw [hdef]
  exact isUnit_leadingCoeff_map_of_isUnit _ (univGenDynatomicPoly_leadingCoeff_isUnit hf_deg m hn)

lemma monic_dynatomicPoly {R : Type*} [CommRing R] {f : R[X]}
    (hf_deg : 2 ≤ f.natDegree) (hf_monic : f.Monic) {n : ℕ} (hn : 1 ≤ n) :
    (dynatomicPoly f n).Monic := by
  have hf0 : f ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hf_deg; omega
  have : Nontrivial R := ⟨⟨f.leadingCoeff, 0, Polynomial.leadingCoeff_ne_zero.mpr hf0⟩⟩
  have hf_lc : IsUnit f.leadingCoeff := by
    rw [hf_monic.leadingCoeff]
    exact isUnit_one
  have hmul := dynatomicNegProd_mul_dynatomicPoly hf_deg hf_lc hn
  have hN_monic : (dynatomicPosProd f n).Monic := by
    change (∏ e ∈ n.divisors with ArithmeticFunction.moebius e = 1,
      (f.polyIterate (n / e) - Polynomial.X)).Monic
    refine Polynomial.monic_prod_of_monic _ _ fun e he ↦ ?_
    rw [Finset.mem_filter, Nat.mem_divisors] at he
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he.1.1 (by omega)
    have hq_pos : 1 ≤ n / e := Nat.div_pos (Nat.le_of_dvd (by omega) he.1.1) he_pos
    refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one (f.natDegree ^ (n / e)) ?_ ?_
    · rw [(isUnit_leadingCoeff_polyIterate_sub_X hf_deg hf_lc hq_pos).2]
    · have hsub := isUnit_leadingCoeff_polyIterate_sub_X hf_deg hf_lc hq_pos
      rw [← hsub.2, ← Polynomial.leadingCoeff]
      have hlt : (Polynomial.X (R := R)).natDegree < (f.polyIterate (n / e)).natDegree := by
        rw [Polynomial.natDegree_X,
          (monic_and_natDegree_polyIterate hf_deg hf_monic (n / e)).2]
        have : 2 ≤ f.natDegree ^ (n / e) :=
          le_trans hf_deg (Nat.le_self_pow (by omega) f.natDegree)
        omega
      rw [leadingCoeff_sub_of_natDegree_lt hlt]
      exact (monic_and_natDegree_polyIterate hf_deg hf_monic (n / e)).1.leadingCoeff
  have hD_monic : (dynatomicNegProd f n).Monic := by
    change (∏ e ∈ n.divisors with ArithmeticFunction.moebius e = -1,
      (f.polyIterate (n / e) - Polynomial.X)).Monic
    refine Polynomial.monic_prod_of_monic _ _ fun e he ↦ ?_
    rw [Finset.mem_filter, Nat.mem_divisors] at he
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he.1.1 (by omega)
    have hq_pos : 1 ≤ n / e := Nat.div_pos (Nat.le_of_dvd (by omega) he.1.1) he_pos
    refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one (f.natDegree ^ (n / e)) ?_ ?_
    · rw [(isUnit_leadingCoeff_polyIterate_sub_X hf_deg hf_lc hq_pos).2]
    · have hsub := isUnit_leadingCoeff_polyIterate_sub_X hf_deg hf_lc hq_pos
      rw [← hsub.2, ← Polynomial.leadingCoeff]
      have hlt : (Polynomial.X (R := R)).natDegree < (f.polyIterate (n / e)).natDegree := by
        rw [Polynomial.natDegree_X,
          (monic_and_natDegree_polyIterate hf_deg hf_monic (n / e)).2]
        have : 2 ≤ f.natDegree ^ (n / e) :=
          le_trans hf_deg (Nat.le_self_pow (by omega) f.natDegree)
        omega
      rw [leadingCoeff_sub_of_natDegree_lt hlt]
      exact (monic_and_natDegree_polyIterate hf_deg hf_monic (n / e)).1.leadingCoeff
  exact monic_right_of_mul hmul hD_monic hN_monic

lemma monic_genDynatomicPoly {R : Type*} [CommRing R] {f : R[X]}
    (hf_deg : 2 ≤ f.natDegree) (hf_monic : f.Monic) (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (genDynatomicPoly f m n).Monic := by
  have hf_lc : IsUnit f.leadingCoeff := by
    rw [hf_monic.leadingCoeff]
    exact isUnit_one
  induction m with
  | zero =>
    rw [genDynatomicPoly_zero]
    exact monic_dynatomicPoly hf_deg hf_monic hn
  | succ m _ =>
    have hmul := mul_genDynatomicPoly_succ hf_deg hf_lc m hn
    have hcomp_m : ((dynatomicPoly f n).comp (f.polyIterate m)).Monic :=
      (monic_dynatomicPoly hf_deg hf_monic hn).comp
        (monic_and_natDegree_polyIterate hf_deg hf_monic m).1
        (by rw [(monic_and_natDegree_polyIterate hf_deg hf_monic m).2]
            exact (Nat.pow_pos (by omega)).ne')
    have hcomp_m1 : ((dynatomicPoly f n).comp (f.polyIterate (m + 1))).Monic :=
      (monic_dynatomicPoly hf_deg hf_monic hn).comp
        (monic_and_natDegree_polyIterate hf_deg hf_monic (m + 1)).1
        (by rw [(monic_and_natDegree_polyIterate hf_deg hf_monic (m + 1)).2]
            exact (Nat.pow_pos (by omega)).ne')
    exact monic_right_of_mul hmul hcomp_m hcomp_m1

/-- For the generic degree-`k` polynomial over any field `K`, the generalized dynatomic polynomial
`Φ_{f,m,n}(x)` is separable for all `m ≥ 0` and `n ≥ 1`. -/
theorem genericPoly_genDynatomicPoly_separable {K : Type*} [Field K] {k : ℕ} (hk : 2 ≤ k)
    (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    let R := MvPolynomial (Fin (k + 1)) K
    let L := FractionRing R
    let fL : L[X] := (genericPoly K k).map (algebraMap R L)
    (genDynatomicPoly fL m n).Separable := by
  dsimp only
  set fL := (genericPoly K k).map
    (algebraMap (MvPolynomial (Fin (k + 1)) K) (FractionRing (MvPolynomial (Fin (k + 1)) K)))
  have hfL_deg : fL.natDegree = k := by
    dsimp only [fL]
    rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective _ _),
      natDegree_genericPoly]
  have hfL_lc : IsUnit fL.leadingCoeff :=
    Ne.isUnit (Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hfL_deg; omega))
  have hsep := genericPoly_iterate_sub_separable (K := K) hk m hn
  dsimp only at hsep
  have hdvd : genDynatomicPoly fL m n ∣ fL.polyIterate (m + n) - fL.polyIterate m := by
    rw [iterate_sub_eq_prod_genDynatomicPoly (by rw [hfL_deg]; exact hk) hfL_lc m hn]
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.self_mem_range_succ m))
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩)
  exact hsep.of_dvd hdvd

end Papers.arxiv_2108_09333
