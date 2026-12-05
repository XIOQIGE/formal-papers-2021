module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Brunat, Rishi Nath, "A crank-based
   approach to the theory of 3-core partitions", arXiv:2101.01512,
   https://arxiv.org/abs/2101.01512, DOI: https://doi.org/10.1090/proc/15748. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01512.EisensteinFactorization
public import Papers.arxiv_2101_01512.ThreeCoreParam

/-!
# Eisenstein Integers, $3$-Core Partitions, Han–Ono Ideals, and the Granville–Ono Formula

Connects the Eisenstein factorization theory of `EisensteinFactorization` with the $3$-core crank
parameterization of `ThreeCoreParam` under standard Lean axioms (`arXiv:2101.01512v1`):

1. **Fermat–Euler criterion**: `intSolCount_ne_zero_of_prime_mod_three_eq_one` for $p \equiv 1
   \pmod 3$.
2. **Half-lattice norm bijection $\rho$**: `rhoMap` and `rhoEquivNormSet` identify
   $\mathcal{U}_{12n+4}$ with $\{z \in \mathbb{Z}[\omega] \mid N(z) = 3n + 1\}$, intertwining
   `rGen` with `oneAddOmegaUnit` (`rhoMap_stepR`, `rhoMap_rGen_pow`).
3. **Eisenstein parameterization of $\mathcal{C}_n$ and $\mathcal{E}_n$**: unit-omission witness
   `erratum_thm_eisenstein_two` at $n = 2$, solvability criteria
   `nonempty_intSolSet_twelve_mul_add_four_iff` and `nonempty_threeCorePartitions_iff`, unique
   $(1, 1) \bmod 3$ unit rotation (`yUnit`, `yElem`, `uvRep`), bijections `exponentBoxEquivCharVec`
   and `exponentBoxEquivThreeCores`, `charVecSet_eq_image_exponentBox`, and `thm_eisenstein`.
4. **Canonical Han–Ono ideal bijections**: `threeCoreEquivEisensteinIdeals` and
   `threeCoreEquivRingOfIntegersIdeals` unconditionally for all $n \in \mathbb{N}$.
5. **Granville–Ono formula**: `threeCoreCount_eq_prod_of_even`, `threeCoreCount_eq_finprod_of_even`,
   `threeCoreCount_eq_zero_of_not_even`, `threeCoreCount_eq_ite`, and `threeCoreCount_three`.
6. **Worked $n = 100$ case**: `example100_factorization`, `example100_alphas_and_ys`,
   `threeCoreCount_hundred`, `charVecSet_hundred_eq`, `repSet_hundred_eq`, and
   `threeCoreDiagrams_hundred`.

## Source correspondence (`3cores-brunat-nath.tex`, `arXiv:2101.01512v1`)

- Abstract, Section 1 (lines 356–358, 394, 443–450), Remark 4.2:
  `intSolCount_ne_zero_of_prime_mod_three_eq_one`, `threeCoreCount_three`,
  `threeCoreEquivEisensteinIdeals`, `threeCoreEquivRingOfIntegersIdeals`.
- Section 4 (, , lines 1032–1152): `rhoMap`,
  `rhoEquivNormSet`, `thm_eisenstein`, `exponentBoxEquivCharVec`, `exponentBoxEquivThreeCores`.
- Remark 4.3 (, lines 1167–1176) and Example 4.4 (lines 1181–1225):
  `threeCoreCount_eq_finprod_of_even`, `threeCoreCount_eq_ite`, `threeCoreDiagrams_hundred`.

## Formalization Notes

- In `3cores-brunat-nath.tex` (`arXiv:2101.01512v1`, Theorem 4.1, , lines
  1083–1090), setting $y_{\underline{j}} = x_{\underline{j}} q_n$ without the unit factor $\xi \in
  \mathbb{Z}[\omega]^\times$ constructed in the proof (lines 1147–1149) fails at $n = 2$
  (`erratum_thm_eisenstein_two`). In `yUnit` and `yElem`, the unique unit rotation $\xi_{\underline
  j} \in \mathbb{Z}[\omega]^\times$ placing $\xi_{\underline j} x_{\underline j} q_n$ in
  $\rho(\mathcal{F}_n)$ is included explicitly.
-/

public section

namespace Papers.arxiv_2101_01512

open EisensteinInt Finset Function NumberField
open scoped BigOperators

/-! ### Fermat–Euler representation theorem on `intSolCount` -/

/-- Every rational prime $p \equiv 1 \pmod 3$ admits an integral solution in `intSolSet p`. -/
theorem nonempty_intSolSet_of_prime_mod_three_eq_one {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    (intSolSet p).Nonempty := by
  obtain ⟨x, y, hxy⟩ := exists_sq_add_three_mul_sq_of_prime_mod_three_eq_one hp hp3
  exact ⟨(x, y), mem_intSolSet_iff.mpr hxy⟩

/-- For every rational prime $p \equiv 1 \pmod 3$, `intSolCount p` is nonzero. -/
theorem intSolCount_ne_zero_of_prime_mod_three_eq_one {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    intSolCount p ≠ 0 := by
  rw [Ne, intSolCount_eq_zero_iff, ← ne_eq, ← Set.nonempty_iff_ne_empty]
  exact nonempty_intSolSet_of_prime_mod_three_eq_one hp hp3

/-- For every rational prime $p \equiv 1 \pmod 3$, `0 < intSolCount p`. -/
theorem intSolCount_pos_of_prime_mod_three_eq_one {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    0 < intSolCount p :=
  Nat.pos_of_ne_zero (intSolCount_ne_zero_of_prime_mod_three_eq_one hp hp3)

/-! ### Half-lattice bijection $\rho : \mathcal{U}_{12n+4} \simeq \{z \mid N(z) = 3n + 1\}$ -/

/-- For every `p : intSolSet (12 * n + 4)`, the coordinate sum `p.1.1 + p.1.2` is even. -/
theorem even_add_of_mem_intSolSet_twelve_mul_add_four {n : ℕ} (p : intSolSet (12 * n + 4)) :
    Even (p.1.1 + p.1.2) :=
  parity_of_sq_add_three_sq (n := n) (by
    simpa [Nat.cast_add, Nat.cast_mul] using mem_intSolSet_iff.mp p.2)

/-- The half-integer lattice map $\rho : \mathcal{U}_{12n+4} \to \mathbb{Z}[\omega]$ sending
$(u, v)$ to $\frac{u + v}{2} + v\omega = \frac{1}{2}(u + v i\sqrt{3})$. -/
def rhoMap (n : ℕ) (p : intSolSet (12 * n + 4)) : EisensteinInt :=
  halfLattice p.1.1 p.1.2 (even_add_of_mem_intSolSet_twelve_mul_add_four p)
theorem rhoMap_def (n : ℕ) (p : intSolSet (12 * n + 4)) :
    rhoMap n p = halfLattice p.1.1 p.1.2 (even_add_of_mem_intSolSet_twelve_mul_add_four p) := (rfl)
@[scoped simp] theorem re_rhoMap (n : ℕ) (p : intSolSet (12 * n + 4)) :
    (rhoMap n p).re = (p.1.1 + p.1.2) / 2 := by rw [rhoMap_def, re_halfLattice]
@[scoped simp] theorem im_rhoMap (n : ℕ) (p : intSolSet (12 * n + 4)) :
    (rhoMap n p).im = p.1.2 := by rw [rhoMap_def, im_halfLattice]

/-- Every image of `rhoMap n` has Eisenstein norm $3n + 1$. -/
@[scoped simp] theorem eisensteinNorm_rhoMap (n : ℕ) (p : intSolSet (12 * n + 4)) :
    (rhoMap n p).eisensteinNorm = 3 * (n : ℤ) + 1 :=
  eisensteinNorm_halfLattice_eq (by
    simpa [Nat.cast_add, Nat.cast_mul] using mem_intSolSet_iff.mp p.2)

/-- For every `n : ℕ`, `rhoMap n` is injective on `intSolSet (12 * n + 4)`. -/
theorem rhoMap_injective (n : ℕ) : Injective (rhoMap n) := fun p₁ p₂ h ↦ by
  obtain ⟨h1, h2⟩ := halfLattice_injective h
  exact Subtype.ext (Prod.ext h1 h2)

/-- `rhoMap n` intertwines `stepR` with multiplication by `oneAddOmega = 1 + \omega`. -/
theorem rhoMap_stepR (n : ℕ) (p : intSolSet (12 * n + 4)) :
    rhoMap n ⟨stepR p.1, stepR_mem_intSolSet (even_twelve_mul_add_four n) p.2⟩ =
      oneAddOmega * rhoMap n p := by
  rw [rhoMap_def, rhoMap_def, oneAddOmega_mul_halfLattice]; ext <;> simp [stepR_def]

/-- `rhoMap n` intertwines `rGen • p` with multiplication by `oneAddOmega`. -/
theorem rhoMap_rGen_smul (n : ℕ) (p : intSolSet (12 * n + 4)) :
    rhoMap n (rGen • p) = oneAddOmega * rhoMap n p := by
  have heq : rGen • p = ⟨stepR p.1, stepR_mem_intSolSet (even_twelve_mul_add_four n) p.2⟩ :=
    Subtype.ext (rGen_smul_intSolSet p)
  rw [heq, rhoMap_stepR]

/-- Iterated equivariance: `rhoMap n (rGen ^ m • p) = (1 + \omega)^m * rhoMap n p`. -/
theorem rhoMap_rGen_pow (n m : ℕ) (p : intSolSet (12 * n + 4)) :
    rhoMap n (rGen ^ m • p) = ((oneAddOmegaUnit ^ m : EisensteinIntˣ) : EisensteinInt) *
      rhoMap n p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_smul, rhoMap_rGen_smul, ih, pow_succ', Units.val_mul, coe_oneAddOmegaUnit,
      mul_assoc]

/-- Canonical bijection $\rho : \mathcal{U}_{12n+4} \simeq \{z \in \mathbb{Z}[\omega] \mid N(z) =
3n + 1\}$. -/
def rhoEquivNormSet (n : ℕ) :
    intSolSet (12 * n + 4) ≃ {z : EisensteinInt // z.eisensteinNorm = 3 * (n : ℤ) + 1} where
  toFun p := ⟨rhoMap n p, eisensteinNorm_rhoMap n p⟩
  invFun z := ⟨(2 * z.1.re - z.1.im, z.1.im), mem_intSolSet_iff.mpr <| by
    have h4 := four_mul_eisensteinNorm z.1; have hz := z.2; push_cast; linarith⟩
  left_inv p := Subtype.ext <| Prod.ext
    (by dsimp only; rw [rhoMap_def]; exact two_mul_re_sub_im_halfLattice _) (by simp)
  right_inv z := Subtype.ext <| halfLattice_coords z.1
@[simp, grind =] theorem coe_rhoEquivNormSet_apply (n : ℕ) (p : intSolSet (12 * n + 4)) :
    ((rhoEquivNormSet n p : {z : EisensteinInt // z.eisensteinNorm = 3 * (n : ℤ) + 1}) :
      EisensteinInt) = rhoMap n p := by rfl

/-! ### Unit-rotation necessity at $n = 2$ and Eisenstein parameterization of $\mathcal{C}_n$ -/

/-- At $n = 2$ ($12n + 4 = 28$, $3n + 1 = 7$), every prime in $\Pi_2$ has even valuation in $7$,
yet there is no map `uv : exponentBox 2 → intSolSet 28` landing in `repSet 2` such that the
un-rotated element `xElem 2 j * qNat 2` equals `rhoMap 2 (uv j)` for all `j`. -/
theorem erratum_thm_eisenstein_two :
    (∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * 2 + 1))) ∧
      ¬ ∃ uv : exponentBox 2 → intSolSet 28,
        ∀ j : exponentBox 2, uv j ∈ repSet 2 ∧
          xElem 2 j * (qNat 2 : EisensteinInt) = rhoMap 2 (uv j) := by
  refine ⟨(exists_eisensteinNorm_eq_three_mul_add_one_iff 2).mp
    ⟨⟨3, 2⟩, by rw [eisensteinNorm_mk]; norm_num⟩, ?_⟩
  rintro ⟨uv, huv⟩
  refine not_forall_exponentBox_two_xElem_mul_qNat fun j ↦ ?_
  obtain ⟨hrep, hrho⟩ := huv j
  obtain ⟨hu1, hv1⟩ := mem_repSet_iff.mp hrep
  exact ⟨(uv j).1.1, (uv j).1.2,
    even_add_of_mem_intSolSet_twelve_mul_add_four (n := 2) (uv j), hu1, hv1, hrho⟩

/-- $\mathcal{U}_{12n+4}$ is nonempty if and only if $\nu_p(3n + 1)$ is even for every $p \in
\Pi_2$. -/
theorem nonempty_intSolSet_twelve_mul_add_four_iff (n : ℕ) :
    (intSolSet (12 * n + 4)).Nonempty ↔
      ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1)) := by
  rw [← Set.nonempty_coe_sort, (rhoEquivNormSet n).nonempty_congr, nonempty_subtype,
    ← exists_eisensteinNorm_eq_three_mul_add_one_iff n]
  exact exists_congr fun z ↦ by push_cast; rfl

/-- $\mathcal{E}_n$ is nonempty if and only if $\nu_p(3n + 1)$ is even for every $p \in \Pi_2$. -/
theorem nonempty_threeCorePartitions_iff (n : ℕ) :
    (threeCorePartitions n).Nonempty ↔
      ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1)) := by
  rw [← nonempty_intSolSet_twelve_mul_add_four_iff n, ← Set.nonempty_coe_sort,
    ← Set.nonempty_coe_sort, ← (threeCoreMulFinSixEquivIntSol n).nonempty_congr]
  exact ⟨fun ⟨π⟩ ↦ ⟨(π, 0)⟩, fun ⟨p⟩ ↦ ⟨p.1⟩⟩

/-- $a_3(n) \neq 0$ if and only if $\nu_p(3n + 1)$ is even for every $p \in \Pi_2$. -/
theorem threeCoreCount_ne_zero_iff (n : ℕ) :
    threeCoreCount n ≠ 0 ↔ ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1)) := by
  rw [Ne, threeCoreCount_eq_zero_iff, ← ne_eq, ← Set.nonempty_iff_ne_empty,
    nonempty_threeCorePartitions_iff]

/-- Every Eisenstein integer $z$ of norm $3n + 1$ has a unique unit multiple $\xi z$ lying in
`rhoMap n '' repSet n`, determining a unique pair $(\xi, q) \in \mathbb{Z}[\omega]^\times \times
\mathcal{F}_n$ with $\xi z = \rho(q)$. -/
theorem existsUnique_unit_mul_eq_rhoMap_repSet {n : ℕ} {z : EisensteinInt}
    (hz : z.eisensteinNorm = 3 * (n : ℤ) + 1) :
    ∃! ξq : EisensteinIntˣ × repSet n, (ξq.1 : EisensteinInt) * z = rhoMap n ξq.2.1 := by
  let p₀ : intSolSet (12 * n + 4) := (rhoEquivNormSet n).symm ⟨z, hz⟩
  have hp₀ : rhoMap n p₀ = z := by
    rw [← coe_rhoEquivNormSet_apply, (rhoEquivNormSet n).apply_symm_apply]
  obtain ⟨q₀, ⟨⟨g, hgp⟩, hq1, hq2⟩, huniq⟩ := existsUnique_mod_three_one_one_in_orbit p₀
  dsimp only at hgp
  obtain ⟨i, rfl⟩ := exists_pow_lt_six_of_mem_crankG g
  have hq₀_mem : q₀ ∈ repSet n := mem_repSet_iff.mpr ⟨hq1, hq2⟩
  refine ⟨(oneAddOmegaUnit ^ (i : ℕ), ⟨q₀, hq₀_mem⟩), ?_, ?_⟩
  · dsimp only; rw [← hp₀, ← rhoMap_rGen_pow, hgp]
  · rintro ⟨ξ', q'⟩ hξ'
    dsimp only at hξ'
    obtain ⟨k, rfl⟩ := exists_pow_oneAddOmegaUnit ξ'
    obtain ⟨hq'1, hq'2⟩ := mem_repSet_iff.mp q'.2
    have hq'_orb : rGen ^ (k : ℕ) • p₀ = q'.1 :=
      rhoMap_injective n (by rw [rhoMap_rGen_pow, hp₀, hξ'])
    have hq_eq : q'.1 = q₀ := huniq q'.1 ⟨⟨rGen ^ (k : ℕ), hq'_orb⟩, hq'1, hq'2⟩
    have hzq : q' = ⟨q₀, hq₀_mem⟩ := Subtype.ext hq_eq
    have hzne : z ≠ 0 := fun h0 ↦ by rw [h0, eisensteinNorm_zero] at hz; omega
    have hξ_eq : oneAddOmegaUnit ^ (k : ℕ) = oneAddOmegaUnit ^ (i : ℕ) := Units.ext <|
      mul_right_cancel₀ hzne (by rw [hξ', hq_eq, ← hgp, rhoMap_rGen_pow, hp₀])
    exact Prod.ext hξ_eq hzq

/-- When all $\Pi_2$-valuations of $3n + 1$ are even, each $\underline{j} \in \mathcal{V}_n$
determines a unique pair $(\xi, q) \in \mathbb{Z}[\omega]^\times \times \mathcal{F}_n$ with
$\xi \cdot (x_{\underline{j}} q_n) = \rho(q)$. -/
theorem existsUnique_unit_repSet_of_exponentBox (n : ℕ)
    (hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1))) (j : exponentBox n) :
    ∃! ξq : EisensteinIntˣ × repSet n,
      (ξq.1 : EisensteinInt) * (xElem n j * (qNat n : EisensteinInt)) = rhoMap n ξq.2.1 :=
  existsUnique_unit_mul_eq_rhoMap_repSet (by
    simpa [Nat.cast_add, Nat.cast_mul] using eisensteinNorm_xElem_mul_qNat n hEven j)

/-- Canonical unit factor $\xi_{\underline{j}} \in \mathbb{Z}[\omega]^\times$ rotating
$x_{\underline{j}} q_n$ into $\rho(\mathcal{F}_n)$. -/
noncomputable def yUnit (n : ℕ)
    (hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1)))
    (j : exponentBox n) : EisensteinIntˣ :=
  (Classical.choose (existsUnique_unit_repSet_of_exponentBox n hEven j)).1

/-- Canonical $(1, 1) \bmod 3$ solution $(u_{\underline{j}}, v_{\underline{j}}) \in \mathcal{F}_n$
associated to $\underline{j} \in \mathcal{V}_n$. -/
noncomputable def uvRep (n : ℕ)
    (hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1)))
    (j : exponentBox n) : repSet n :=
  (Classical.choose (existsUnique_unit_repSet_of_exponentBox n hEven j)).2

/-- Unit-normalized Eisenstein element $y_{\underline{j}} = \xi_{\underline{j}} x_{\underline{j}}
q_n \in \mathbb{Z}[\omega]$ whose half-lattice coordinates lie in $\mathcal{F}_n$. -/
noncomputable def yElem (n : ℕ)
    (hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1)))
    (j : exponentBox n) : EisensteinInt :=
  (yUnit n hEven j : EisensteinInt) * (xElem n j * (qNat n : EisensteinInt))
theorem yElem_def (n : ℕ) (hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1)))
    (j : exponentBox n) :
    yElem n hEven j = (yUnit n hEven j : EisensteinInt) * (xElem n j * (qNat n : EisensteinInt)) :=
  (rfl)

/-- Fundamental identity $y_{\underline{j}} = \rho(u_{\underline{j}}, v_{\underline{j}})$. -/
@[simp, grind =] theorem yElem_eq_rhoMap_uvRep (n : ℕ)
    (hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1))) (j : exponentBox n) :
    yElem n hEven j = rhoMap n (uvRep n hEven j).1 :=
  (Classical.choose_spec (existsUnique_unit_repSet_of_exponentBox n hEven j)).1

/-- Uniqueness characterization of `(yUnit n hEven j, uvRep n hEven j)`. -/
theorem eq_yUnit_and_uvRep_of_mul_eq_rhoMap {n : ℕ}
    (hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1))) {j : exponentBox n}
    {ξ : EisensteinIntˣ} {q : repSet n}
    (h : (ξ : EisensteinInt) * (xElem n j * (qNat n : EisensteinInt)) = rhoMap n q.1) :
    ξ = yUnit n hEven j ∧ q = uvRep n hEven j := by
  have heq := (Classical.choose_spec (existsUnique_unit_repSet_of_exponentBox n hEven j)).2 (ξ, q) h
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- The assignment $\underline{j} \mapsto (u_{\underline{j}}, v_{\underline{j}})$ is a bijection
from $\mathcal{V}_n$ onto $\mathcal{F}_n$. -/
theorem uvRep_bijective (n : ℕ)
    (hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1))) :
    Bijective (uvRep n hEven) := by
  refine ⟨fun j₁ j₂ hj ↦ ?_, fun q ↦ ?_⟩
  · have hmul : (yUnit n hEven j₁ : EisensteinInt) * (xElem n j₁ * (qNat n : EisensteinInt)) =
        (yUnit n hEven j₂ : EisensteinInt) * (xElem n j₂ * (qNat n : EisensteinInt)) := by
      rw [← yElem_def, ← yElem_def, yElem_eq_rhoMap_uvRep, yElem_eq_rhoMap_uvRep, hj]
    exact (unit_mul_xElemOf_mul_qNatOf_injective (by omega) hmul).2
  · have hnorm : (rhoMap n q.1).eisensteinNorm = (3 * n + 1 : ℕ) := by
      simp [Nat.cast_add, Nat.cast_mul]
    obtain ⟨_, ⟨⟨u, j⟩, huj, _⟩⟩ :=
      (eisensteinNorm_eq_three_mul_add_one_iff_existsUnique n (rhoMap n q.1)).mp hnorm
    dsimp only at huj
    exact ⟨j, (eq_yUnit_and_uvRep_of_mul_eq_rhoMap hEven huj.symm).2.symm⟩

/-- Bijection $\mathcal{V}_n \simeq \mathcal{F}_n$ induced by `uvRep n hEven`. -/
noncomputable def exponentBoxEquivRepSet (n : ℕ)
    (hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1))) :
    exponentBox n ≃ repSet n :=
  Equiv.ofBijective (uvRep n hEven) (uvRep_bijective n hEven)
@[simp, grind =] theorem exponentBoxEquivRepSet_apply (n : ℕ)
    (hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1))) (j : exponentBox n) :
    exponentBoxEquivRepSet n hEven j = uvRep n hEven j := (rfl)

/-- Bijection $\mathcal{V}_n \simeq \mathcal{C}_n$ sending $\underline{j}$ to
$\vartheta^{-1}(u_{\underline{j}}, v_{\underline{j}})$. -/
noncomputable def exponentBoxEquivCharVec (n : ℕ)
    (hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1))) :
    exponentBox n ≃ charVecSet n :=
  (exponentBoxEquivRepSet n hEven).trans (thetaEquivRepSet n).symm
@[simp, grind =] theorem exponentBoxEquivCharVec_apply (n : ℕ)
    (hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1))) (j : exponentBox n) :
    exponentBoxEquivCharVec n hEven j = (thetaEquivRepSet n).symm (uvRep n hEven j) := (rfl)

/-- Bijection $\mathcal{V}_n \simeq \mathcal{E}_n$ between the exponent box and $3$-core partitions
of $n$. -/
noncomputable def exponentBoxEquivThreeCores (n : ℕ)
    (hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1))) :
    exponentBox n ≃ threeCorePartitions n :=
  (exponentBoxEquivCharVec n hEven).trans (threeCoreEquivCharVec n).symm

/-- Exact set equality $\mathcal{C}_n = \{\vartheta^{-1}(u_{\underline{j}}, v_{\underline{j}}) \mid
\underline{j} \in \mathcal{V}_n\}$. -/
theorem charVecSet_eq_image_exponentBox (n : ℕ)
    (hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1))) :
    charVecSet n =
      Set.range (fun j : exponentBox n ↦ ((thetaEquivRepSet n).symm (uvRep n hEven j)).1) := by
  ext xy; simp only [Set.mem_range]
  exact ⟨fun hxy ↦ ⟨(exponentBoxEquivCharVec n hEven).symm ⟨xy, hxy⟩,
      congrArg Subtype.val ((exponentBoxEquivCharVec n hEven).apply_symm_apply ⟨xy, hxy⟩)⟩,
    fun ⟨j, hj⟩ ↦ hj ▸ ((thetaEquivRepSet n).symm (uvRep n hEven j)).2⟩

/-- Alias for `charVecSet_eq_image_exponentBox`. -/
theorem charVecSet_eq_range_exponentBox (n : ℕ)
    (hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1))) :
    charVecSet n =
      Set.range (fun j : exponentBox n ↦ ((thetaEquivRepSet n).symm (uvRep n hEven j)).1) :=
  charVecSet_eq_image_exponentBox n hEven

/-- Combined Eisenstein parameterization of $\mathcal{U}_{12n+4}$ and $\mathcal{C}_n$:
solvability of $\mathcal{U}_{12n+4}$ holds iff all $\Pi_2$-valuations of $3n + 1$ are even, and in
that case every $\underline{j} \in \mathcal{V}_n$ admits a unique unit rotation into
$\rho(\mathcal{F}_n)$ parameterizing $\mathcal{C}_n$ bijectively. -/
theorem thm_eisenstein (n : ℕ) :
    ((intSolSet (12 * n + 4)).Nonempty ↔
      ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1))) ∧
    ∀ hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1)),
      (∀ j : exponentBox n,
        ∃! ξq : EisensteinIntˣ × repSet n,
          (ξq.1 : EisensteinInt) * (xElem n j * (qNat n : EisensteinInt)) = rhoMap n ξq.2.1) ∧
      charVecSet n =
        Set.range (fun j : exponentBox n ↦ ((thetaEquivRepSet n).symm (uvRep n hEven j)).1) :=
  ⟨nonempty_intSolSet_twelve_mul_add_four_iff n, fun hEven ↦
    ⟨existsUnique_unit_repSet_of_exponentBox n hEven, charVecSet_eq_image_exponentBox n hEven⟩⟩

/-! ### Canonical choice-free Han–Ono bijections with ideals of norm $3n + 1$ -/

/-- Two principal ideals in `EisensteinInt` coincide if and only if their generators are
associated. -/
theorem span_singleton_eq_span_singleton_iff (z₁ z₂ : EisensteinInt) :
    Ideal.span ({z₁} : Set EisensteinInt) = Ideal.span ({z₂} : Set EisensteinInt) ↔
      Associated z₁ z₂ :=
  Ideal.span_singleton_eq_span_singleton

/-- For every `p : intSolSet (12 * n + 4)`, the principal ideal `(rhoMap n p)` has absolute norm
$3n + 1$. -/
theorem absNorm_span_rhoMap (n : ℕ) (p : intSolSet (12 * n + 4)) :
    Ideal.absNorm (Ideal.span {rhoMap n p}) = 3 * n + 1 := by
  rw [absNorm_span_singleton, eisensteinNorm_rhoMap]; omega

/-- Every ideal $I \subseteq \mathbb{Z}[\omega]$ of absolute norm $3n + 1$ is generated by
`rhoMap n p.1` for a unique $p \in \mathcal{F}_n$. -/
theorem existsUnique_repSet_span_eq (n : ℕ)
    (I : {I : Ideal EisensteinInt // I.absNorm = 3 * n + 1}) :
    ∃! p : repSet n, Ideal.span ({rhoMap n p.1} : Set EisensteinInt) = I.1 := by
  let g : EisensteinInt := Submodule.IsPrincipal.generator I.1
  have hspan : Ideal.span ({g} : Set EisensteinInt) = I.1 := Ideal.span_singleton_generator I.1
  have hgnorm_abs : g.eisensteinNorm.natAbs = 3 * n + 1 := by
    rw [← absNorm_span_singleton, hspan, I.2]
  have hgnorm : g.eisensteinNorm = 3 * (n : ℤ) + 1 := by
    have h0 := eisensteinNorm_nonneg g; omega
  obtain ⟨⟨ξ, p⟩, hξp, huniq⟩ := existsUnique_unit_mul_eq_rhoMap_repSet hgnorm
  dsimp only at hξp
  have hp_span : Ideal.span ({rhoMap n p.1} : Set EisensteinInt) = I.1 := by
    rw [← hspan, Ideal.span_singleton_eq_span_singleton]
    exact ⟨ξ⁻¹, by rw [← hξp, mul_comm, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul]⟩
  refine ⟨p, hp_span, fun q hq_span ↦ ?_⟩
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (hspan.trans hq_span.symm)
  have hu' : (u : EisensteinInt) * g = rhoMap n q.1 := by rw [mul_comm, hu]
  exact congrArg Prod.snd (huniq (u, q) hu')

/-- Unconditional bijection between $\mathcal{F}_n$ and ideals of `EisensteinInt` of norm
$3n + 1$. -/
noncomputable def repSetEquivEisensteinIdeals (n : ℕ) :
    repSet n ≃ {I : Ideal EisensteinInt // I.absNorm = 3 * n + 1} :=
  Equiv.ofBijective (fun p ↦ ⟨Ideal.span {rhoMap n p.1}, absNorm_span_rhoMap n p.1⟩)
    ⟨fun p₁ p₂ h ↦ by
      have hspan : Ideal.span ({rhoMap n p₁.1} : Set EisensteinInt) = Ideal.span {rhoMap n p₂.1} :=
        congrArg Subtype.val h
      obtain ⟨_, _, huniq⟩ := existsUnique_repSet_span_eq n
        ⟨Ideal.span {rhoMap n p₁.1}, absNorm_span_rhoMap n p₁.1⟩
      exact (huniq p₁ rfl).trans (huniq p₂ hspan.symm).symm,
    fun I ↦ let ⟨p, hp, _⟩ := existsUnique_repSet_span_eq n I; ⟨p, Subtype.ext hp⟩⟩
@[simp, grind =] theorem coe_repSetEquivEisensteinIdeals_apply (n : ℕ) (p : repSet n) :
    (repSetEquivEisensteinIdeals n p).1 = Ideal.span {rhoMap n p.1} := (rfl)

/-- Canonical choice-free Han–Ono bijection $\mathcal{E}_n \simeq \{I \trianglelefteq
\mathbb{Z}[\omega] \mid N(I) = 3n + 1\}$, valid unconditionally for all $n \in \mathbb{N}$. -/
noncomputable def threeCoreEquivEisensteinIdeals (n : ℕ) :
    threeCorePartitions n ≃ {I : Ideal EisensteinInt // I.absNorm = 3 * n + 1} :=
  (threeCoreEquivCharVec n).trans ((thetaEquivRepSet n).trans (repSetEquivEisensteinIdeals n))
@[simp, grind =] theorem threeCoreEquivEisensteinIdeals_apply (n : ℕ)
    (π : threeCorePartitions n) :
    threeCoreEquivEisensteinIdeals n π =
      ⟨Ideal.span {rhoMap n (thetaMap n (threeCoreEquivCharVec n π))},
        absNorm_span_rhoMap n (thetaMap n (threeCoreEquivCharVec n π))⟩ := by
  apply Subtype.ext; simp [threeCoreEquivEisensteinIdeals]

private theorem map_ringEquiv_symm_map {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    (I : Ideal R) : (I.map e).map e.symm = I := Ideal.ext fun z ↦ by
  simp only [Ideal.mem_map_iff_of_surjective _ (RingEquiv.surjective _)]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ by rwa [← hy, RingEquiv.symm_apply_apply],
    fun hz ↦ ⟨_, ⟨z, hz, rfl⟩, e.symm_apply_apply z⟩⟩

/-- Norm-preserving equivalence of ideals of norm $m$ along `eisensteinIntEquivRingOfIntegers`. -/
noncomputable def eisensteinIdealsEquivRingOfIntegersIdeals {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (m : ℕ) :
    {I : Ideal EisensteinInt // I.absNorm = m} ≃ {J : Ideal (𝓞 K) // J.absNorm = m} where
  toFun I := ⟨I.1.map (eisensteinIntEquivRingOfIntegers hζ),
    (absNorm_map_eisensteinEquiv hζ I.1).trans I.2⟩
  invFun J := ⟨J.1.map (eisensteinIntEquivRingOfIntegers hζ).symm,
    (Ideal.absNorm_map_of_ringEquiv (eisensteinIntEquivRingOfIntegers hζ).symm J.1).trans J.2⟩
  left_inv I := Subtype.ext <| map_ringEquiv_symm_map (eisensteinIntEquivRingOfIntegers hζ) I.1
  right_inv J := Subtype.ext <|
    map_ringEquiv_symm_map (eisensteinIntEquivRingOfIntegers hζ).symm J.1

/-- Canonical choice-free Han–Ono bijection $\mathcal{E}_n \simeq \{J \trianglelefteq \mathcal{O}_K
\mid N(J) = 3n + 1\}$ for any third cyclotomic field $K / \mathbb{Q}$ with primitive cube root of
unity $\zeta$. -/
noncomputable def threeCoreEquivRingOfIntegersIdeals {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (n : ℕ) :
    threeCorePartitions n ≃ {J : Ideal (𝓞 K) // J.absNorm = 3 * n + 1} :=
  (threeCoreEquivEisensteinIdeals n).trans
    (eisensteinIdealsEquivRingOfIntegersIdeals hζ (3 * n + 1))
@[simp, grind =] theorem threeCoreEquivRingOfIntegersIdeals_apply {K : Type*} [Field K]
    [NumberField K] [IsCyclotomicExtension {3} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (n : ℕ)
    (π : threeCorePartitions n) :
    (threeCoreEquivRingOfIntegersIdeals hζ n π).1 =
      (Ideal.span {rhoMap n (thetaMap n (threeCoreEquivCharVec n π))}).map
        (eisensteinIntEquivRingOfIntegers hζ) := by
  simp [threeCoreEquivRingOfIntegersIdeals, eisensteinIdealsEquivRingOfIntegersIdeals]

/-! ### Granville–Ono formula for `threeCoreCount` -/

/-- When every prime $p \in \Pi_2$ has even valuation in $3n + 1$,
$a_3(n) = \prod_{p \in \Pi_1, p \mid 3n+1} (\nu_p(3n + 1) + 1)$. -/
theorem threeCoreCount_eq_prod_of_even {n : ℕ}
    (hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1))) :
    threeCoreCount n =
      ∏ p ∈ primeFactorsModOne (3 * n + 1), (padicValNat p (3 * n + 1) + 1) := by
  rw [threeCoreCount_def, ← Nat.card_congr (exponentBoxEquivThreeCores n hEven),
    natCard_exponentBox n]

/-- `finprod` form of the Granville–Ono formula: when all $\Pi_2$-valuations of $3n + 1$ are even,
$a_3(n) = \prod_{p \in \Pi_1} (\nu_p(3n + 1) + 1)$. -/
theorem threeCoreCount_eq_finprod_of_even {n : ℕ}
    (hEven : ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1))) :
    threeCoreCount n = ∏ᶠ p : primesModThreeOne, (padicValNat p.1 (3 * n + 1) + 1) := by
  rw [threeCoreCount_def, ← Nat.card_congr (exponentBoxEquivThreeCores n hEven),
    natCard_exponentBox_eq_finprod n]

/-- When some prime $p \in \Pi_2$ divides $3n + 1$ to an odd power, $a_3(n) = 0$. -/
theorem threeCoreCount_eq_zero_of_not_even {n : ℕ}
    (h : ¬ ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1))) :
    threeCoreCount n = 0 :=
  not_ne_iff.mp (mt (threeCoreCount_ne_zero_iff n).mp h)

/-- Quantifying even $\Pi_2$-valuations of $3n + 1$ over all $p \in \Pi_2$ is equivalent to
quantifying over the finite set `primeFactorsModTwo (3 * n + 1)`. -/
theorem forall_primesModThreeTwo_even_iff (n : ℕ) :
    (∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1))) ↔
      ∀ p ∈ primeFactorsModTwo (3 * n + 1), Even (padicValNat p (3 * n + 1)) :=
  ⟨fun h p hp ↦
      let ⟨hp1, _, _, hp3⟩ := mem_primeFactorsModTwo_iff.mp hp
      h ⟨p, mem_primesModThreeTwo_iff.mpr ⟨hp1, hp3⟩⟩,
    fun h p ↦ by
      obtain ⟨hp1, hp3⟩ := mem_primesModThreeTwo_iff.mp p.2
      by_cases hd : p.1 ∣ 3 * n + 1
      · exact h p.1 (mem_primeFactorsModTwo_iff.mpr ⟨hp1, hd, by omega, hp3⟩)
      · rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp1,
          Nat.factorization_eq_zero_of_not_dvd hd]
        exact Even.zero⟩

/-- Constructive decidability of the $\Pi_2$ even-valuation condition on $3n + 1$. -/
scoped instance instDecidableForallEvenPadicValTwo (n : ℕ) :
    Decidable (∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1))) :=
  decidable_of_iff _ (forall_primesModThreeTwo_even_iff n).symm

/-- Complete closed-form Granville–Ono formula for $a_3(n)$ for every $n \in \mathbb{N}$. -/
theorem threeCoreCount_eq_ite (n : ℕ) :
    threeCoreCount n =
      if ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * n + 1)) then
        ∏ p ∈ primeFactorsModOne (3 * n + 1), (padicValNat p (3 * n + 1) + 1)
      else 0 := by
  split_ifs with hEven
  · exact threeCoreCount_eq_prod_of_even hEven
  · exact threeCoreCount_eq_zero_of_not_even hEven

private theorem padicValNat_eq_one_of_dvd_of_not_sq_dvd {p m : ℕ} (hp : p.Prime)
    (hd1 : p ∣ m) (hd2 : ¬ p ^ 2 ∣ m) : padicValNat p m = 1 := by
  have hm0 : m ≠ 0 := fun h0 ↦ hd2 (h0 ▸ dvd_zero _)
  rw [Nat.padicValNat_def, ← Nat.factorization_def m hp]
  have h1 := (hp.dvd_iff_one_le_factorization hm0).mp hd1
  have h2 := mt (hp.pow_dvd_iff_le_factorization hm0).mpr hd2; omega

/-- Concrete vanishing witness $a_3(3) = 0$ ($3 \cdot 3 + 1 = 10 = 2 \cdot 5$, $\nu_2(10) = 1$). -/
theorem threeCoreCount_three : threeCoreCount 3 = 0 := by
  refine threeCoreCount_eq_zero_of_not_even fun hEven ↦ ?_
  have hv : padicValNat 2 (3 * 3 + 1) = 1 :=
    padicValNat_eq_one_of_dvd_of_not_sq_dvd Nat.prime_two (by decide) (by decide)
  obtain ⟨k, hk⟩ := hEven ⟨2, mem_primesModThreeTwo_iff.mpr ⟨Nat.prime_two, rfl⟩⟩
  dsimp only at hk; rw [hv] at hk; omega

/-- There exist positive integers $n$ having zero $3$-core partitions. -/
theorem exists_threeCoreCount_eq_zero : ∃ n : ℕ, threeCoreCount n = 0 := ⟨3, threeCoreCount_three⟩

/-! ### Worked determination of $\mathcal{E}_{100}$ ($3 \cdot 100 + 1 = 301 = 7 \times 43$) -/

/-- Prime decomposition of $3 \cdot 100 + 1 = 301 = 7 \times 43$ in $\mathbb{Z}$ and in
`EisensteinInt` via $x_7 = \langle 3, 2 \rangle = 2 + i\sqrt{3}$ and
$x_{43} = \langle 7, 6 \rangle = 4 + 3i\sqrt{3}$. -/
theorem example100_factorization :
    3 * 100 + 1 = 7 * 43 ∧ 7 ∈ primesModThreeOne ∧ 43 ∈ primesModThreeOne ∧
      (⟨3, 2⟩ : EisensteinInt) = halfLattice 4 2 (by decide) ∧
      eisensteinNorm (⟨3, 2⟩ : EisensteinInt) = 7 ∧
      (⟨7, 6⟩ : EisensteinInt) = halfLattice 8 6 (by decide) ∧
      eisensteinNorm (⟨7, 6⟩ : EisensteinInt) = 43 :=
  ⟨by norm_num, mem_primesModThreeOne_iff.mpr ⟨by decide, rfl⟩,
    mem_primesModThreeOne_iff.mpr ⟨by decide, rfl⟩,
    by rw [halfLattice_def]; ext <;> norm_num, by rw [eisensteinNorm_mk]; norm_num,
    by rw [halfLattice_def]; ext <;> norm_num, by rw [eisensteinNorm_mk]; norm_num⟩

/-- Explicit evaluation of $\alpha_1, \alpha_2, \alpha_3, \alpha_4$ and the unit-rotated elements
$y_{0,0}, y_{0,1}, y_{1,0}, y_{1,1}$ at $n = 100$ together with their $(1, 1) \bmod 3$ half-lattice
coordinates $(-2, -20), (34, 4), (-11, 19), (-29, -11)$. -/
theorem example100_alphas_and_ys :
    let x7 : EisensteinInt := ⟨3, 2⟩
    let x43 : EisensteinInt := ⟨7, 6⟩
    let α₁ : EisensteinInt := star (x7 * x43)
    let α₂ : EisensteinInt := x7 * star x43
    let α₃ : EisensteinInt := star x7 * x43
    let α₄ : EisensteinInt := x7 * x43
    α₁ = halfLattice (-2) (-20) (by decide) ∧
      α₂ = halfLattice 34 (-4) (by decide) ∧
      α₃ = halfLattice 34 4 (by decide) ∧
      α₄ = halfLattice (-2) 20 (by decide) ∧
      oneAddOmega ^ 2 * α₂ = halfLattice (-11) 19 (by decide) ∧
      oneAddOmega ^ 2 * α₄ = halfLattice (-29) (-11) (by decide) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [halfLattice_def]; try rw [oneAddOmega_sq, eisensteinOmega_def]) <;> (ext <;> simp)

private theorem even_padicValNat_301 :
    ∀ p : primesModThreeTwo, Even (padicValNat p.1 (3 * 100 + 1)) :=
  (exists_eisensteinNorm_eq_three_mul_add_one_iff 100).mp
    ⟨⟨9, 20⟩, by rw [eisensteinNorm_mk]; norm_num⟩

private theorem primeFactorsModOne_301 : primeFactorsModOne (3 * 100 + 1) = {7, 43} := by
  have hp7 : Nat.Prime 7 := by decide
  have hp43 : Nat.Prime 43 := by decide
  ext p; simp only [mem_primeFactorsModOne_iff, mem_insert, mem_singleton]
  refine ⟨fun ⟨hp, hd, _, _⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> decide⟩
  rw [show 3 * 100 + 1 = 7 * 43 by norm_num] at hd
  rcases hp.dvd_mul.mp hd with h7 | h43
  · exact Or.inl (((Nat.dvd_prime hp7).mp h7).resolve_left hp.ne_one)
  · exact Or.inr (((Nat.dvd_prime hp43).mp h43).resolve_left hp.ne_one)

/-- There are exactly $4$ $3$-core partitions of $100$. -/
theorem threeCoreCount_hundred : threeCoreCount 100 = 4 := by
  rw [threeCoreCount_eq_prod_of_even even_padicValNat_301, primeFactorsModOne_301]
  have hv7 : padicValNat 7 301 = 1 :=
    padicValNat_eq_one_of_dvd_of_not_sq_dvd (by decide) (by decide) (by decide)
  have hv43 : padicValNat 43 301 = 1 :=
    padicValNat_eq_one_of_dvd_of_not_sq_dvd (by decide) (by decide) (by decide)
  change ∏ p ∈ ({7, 43} : Finset ℕ), (padicValNat p 301 + 1) = 4
  rw [Finset.prod_pair (by decide), hv7, hv43]; norm_num

/-- Complete enumeration $\mathcal{C}_{100} = \{(3, -7), (-5, 6), (-3, -4), (5, 1)\}$. -/
theorem charVecSet_hundred_eq :
    charVecSet 100 = {(3, -7), (-5, 6), (-3, -4), (5, 1)} := by
  classical
  let S : Finset (ℤ × ℤ) := {(3, -7), (-5, 6), (-3, -4), (5, 1)}
  have hsub : ∀ p ∈ S, p ∈ charVecSet 100 := by
    intro p hp; simp only [S, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> (rw [mem_charVecSet_iff]; norm_num)
  let _ : Fintype (charVecSet 100) := Fintype.ofFinite (charVecSet 100)
  let f : S → charVecSet 100 := fun x ↦ ⟨x.1, hsub x.1 x.2⟩
  have hinj : Injective f := fun _ _ h ↦ Subtype.ext (congrArg (fun z : charVecSet 100 ↦ z.1) h)
  have hcard : Fintype.card S = Fintype.card (charVecSet 100) := by
    rw [Fintype.card_coe, ← Nat.card_eq_fintype_card, natCard_charVecSet, threeCoreCount_hundred]
    decide
  have hsurj : Surjective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩ |>.2
  ext p
  have hmemS : p ∈ S ↔ p ∈ ({(3, -7), (-5, 6), (-3, -4), (5, 1)} : Set (ℤ × ℤ)) := by
    simp [S]
  rw [← hmemS]
  refine ⟨fun hp ↦ ?_, fun hp ↦ hsub p hp⟩
  obtain ⟨x, hx⟩ := hsurj ⟨p, hp⟩
  have hxp : x.1 = p := congrArg (fun z : charVecSet 100 ↦ z.1) hx
  exact hxp ▸ x.2

/-- Complete enumeration $\mathcal{F}_{100} = \{(-2, -20), (-11, 19), (-29, -11), (34, 4)\}$ as
underlying integer pairs in $\mathcal{U}_{1204}$. -/
theorem repSet_hundred_eq :
    Subtype.val '' repSet 100 = {(-2, -20), (-11, 19), (-29, -11), (34, 4)} := by
  rw [← range_thetaMap_eq_repSet 100, ← Set.range_comp]
  ext uv; simp only [Set.mem_range, comp_apply, coe_thetaMap]
  refine ⟨fun ⟨⟨xy, hxy⟩, h⟩ ↦ ?_, ?_⟩
  · rw [charVecSet_hundred_eq] at hxy; subst h
    rcases hxy with rfl | rfl | rfl | rfl <;> simp [thetaRaw_def]
  · have hmem : ((3 : ℤ), (-7 : ℤ)) ∈ charVecSet 100 ∧ ((-5 : ℤ), (6 : ℤ)) ∈ charVecSet 100 ∧
        ((-3 : ℤ), (-4 : ℤ)) ∈ charVecSet 100 ∧ ((5 : ℤ), (1 : ℤ)) ∈ charVecSet 100 := by
      simp [charVecSet_hundred_eq]
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨(3, -7), hmem.1⟩, by simp [thetaRaw_def]⟩
    · exact ⟨⟨(-5, 6), hmem.2.1⟩, by simp [thetaRaw_def]⟩
    · exact ⟨⟨(-3, -4), hmem.2.2.1⟩, by simp [thetaRaw_def]⟩
    · exact ⟨⟨(5, 1), hmem.2.2.2⟩, by simp [thetaRaw_def]⟩

private theorem image_val_univ (n : ℕ) :
    (Finset.univ : Finset (Fin n)).image Fin.val = Finset.range n := by
  ext k; simp only [mem_image, mem_univ, true_and, mem_range]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun hk ↦ ⟨⟨k, hk⟩, rfl⟩⟩

private theorem durfee_ofRowLensFin_eq {m d : ℕ} (f : Fin m → ℕ) (hf : Antitone f)
    (hd0 : 0 < d) (hdm : d < m) (hd1 : d - 1 < f ⟨d - 1, by omega⟩) (hd2 : ¬ d < f ⟨d, hdm⟩) :
    (YoungDiagram.ofRowLensFin f hf).durfee = d := by
  have hlt : d - 1 < (YoungDiagram.ofRowLensFin f hf).durfee :=
    YoungDiagram.lt_durfee_iff.mpr ((YoungDiagram.mem_ofRowLensFin_iff f hf).mpr ⟨by omega, hd1⟩)
  have hnot : ¬ d < (YoungDiagram.ofRowLensFin f hf).durfee := fun h ↦
    let ⟨_, hd'⟩ := (YoungDiagram.mem_ofRowLensFin_iff f hf).mp (YoungDiagram.lt_durfee_iff.mp h)
    hd2 hd'
  omega

private theorem eval_threeCore_ofRowLensFin {m d n : ℕ} (f : Fin m → ℕ) (c : Fin 3 → ℤ)
    (hf : Antitone f) (hpos : ∀ i : Fin m, 0 < f i) (hsum : ∑ i, f i = n)
    (hb1 : ∀ i : Fin m, ¬ 3 ∣ (f i + (m - 1 - i.1)))
    (hb2 : ∀ i : Fin m, 3 < f i + (m - 1 - i.1) →
      ∃ j : Fin m, f j + (m - 1 - j.1) = f i + (m - 1 - i.1) - 3)
    (hd0 : 0 < d) (hdm : d < m) (hd1 : d - 1 < f ⟨d - 1, by omega⟩) (hd2 : ¬ d < f ⟨d, hdm⟩)
    (hvec : ∀ r : Fin 3,
      ((Finset.univ.filter fun i : Fin d ↦ (f ⟨i.1, i.2.trans hdm⟩ - 1 - i.1) % 3 = r.1).card :
        ℤ) -
      ((Finset.univ.filter fun j : Fin d ↦
        ((Finset.univ.filter fun k : Fin m ↦ j.1 < f k).card - 1 - j.1) % 3 = 3 - 1 - r.1).card :
        ℤ) = c r) :
    let μ := YoungDiagram.ofRowLensFin f hf
    μ.card = n ∧ μ.IsCore 3 ∧ μ.pCoreVec 3 = c := by
  intro μ
  have hc0 : μ.colLen 0 = m := by
    rw [YoungDiagram.colLen_ofRowLensFin, Finset.filter_true_of_mem fun i _ ↦ hpos i,
      Finset.card_univ, Fintype.card_fin]
  have hbeta : μ.betaSet = Finset.univ.image (fun i : Fin m ↦ f i + (m - 1 - i.1)) := by
    rw [YoungDiagram.betaSet_def, hc0, ← image_val_univ, Finset.image_image]
    refine Finset.image_congr fun i _ ↦ ?_
    dsimp only [comp_apply]
    rw [YoungDiagram.firstColHook_eq_rowLen_add (by rw [hc0]; exact i.2), hc0,
      YoungDiagram.rowLen_ofRowLensFin]
  have hcore : μ.IsCore 3 := by
    rw [YoungDiagram.isCore_iff_betaSet (by decide), hbeta]
    refine ⟨fun h hh ↦ ?_, fun h hh hi3 ↦ ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hh; exact hb1 i
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hh
      obtain ⟨j, hj⟩ := hb2 i hi3; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩
  have hdur : μ.durfee = d := durfee_ofRowLensFin_eq f hf hd0 hdm hd1 hd2
  let armEmb : Fin d ↪ ℕ := ⟨fun i ↦ μ.frobeniusArm i.1, fun i₁ i₂ h ↦ Fin.ext <|
    (YoungDiagram.strictAntiOn_frobeniusArm μ).injOn
      (by rw [Set.mem_Iio, hdur]; exact i₁.2) (by rw [Set.mem_Iio, hdur]; exact i₂.2) h⟩
  let legEmb : Fin d ↪ ℕ := ⟨fun j ↦ μ.frobeniusLeg j.1, fun j₁ j₂ h ↦ Fin.ext <|
    (YoungDiagram.strictAntiOn_frobeniusLeg μ).injOn
      (by rw [Set.mem_Iio, hdur]; exact j₁.2) (by rw [Set.mem_Iio, hdur]; exact j₂.2) h⟩
  have htop_map : μ.frobeniusTop = Finset.univ.map armEmb := by
    ext a; simp only [YoungDiagram.frobeniusTop_def, hdur, mem_image, mem_range, mem_map, mem_univ,
      true_and, armEmb]
    exact ⟨fun ⟨k, hk, ha⟩ ↦ ⟨⟨k, hk⟩, ha⟩, fun ⟨i, ha⟩ ↦ ⟨i.1, i.2, ha⟩⟩
  have hbot_map : μ.frobeniusBot = Finset.univ.map legEmb := by
    ext b; simp only [YoungDiagram.frobeniusBot_def, hdur, mem_image, mem_range, mem_map, mem_univ,
      true_and, legEmb]
    exact ⟨fun ⟨k, hk, hb⟩ ↦ ⟨⟨k, hk⟩, hb⟩, fun ⟨j, hb⟩ ↦ ⟨j.1, j.2, hb⟩⟩
  have harm_eq : ∀ i : Fin d, armEmb i = f ⟨i.1, i.2.trans hdm⟩ - 1 - i.1 := fun i ↦ by
    change μ.frobeniusArm i.1 = _
    rw [YoungDiagram.frobeniusArm_eq_rowLen_sub,
      ← YoungDiagram.rowLen_ofRowLensFin f hf ⟨i.1, i.2.trans hdm⟩]
  have hleg_eq : ∀ j : Fin d,
      legEmb j = (Finset.univ.filter fun k : Fin m ↦ j.1 < f k).card - 1 - j.1 := fun j ↦ by
    change μ.frobeniusLeg j.1 = _
    rw [YoungDiagram.frobeniusLeg_eq_colLen_sub, YoungDiagram.colLen_ofRowLensFin]
  refine ⟨by rw [YoungDiagram.card_ofRowLensFin, hsum], hcore, ?_⟩
  ext r; rw [YoungDiagram.pCoreVec_def, YoungDiagram.blackBeads_def, YoungDiagram.whiteBeads_def,
    htop_map, hbot_map, Finset.filter_map, Finset.filter_map, Finset.card_map, Finset.card_map]
  simp only [comp_apply, harm_eq, hleg_eq]; exact hvec r

private theorem frobenius_ofRowLensFin_eq {m d : ℕ} {topSet botSet : Finset ℕ}
    (f : Fin m → ℕ) (hf : Antitone f) (hd0 : 0 < d) (hdm : d < m)
    (hd1 : d - 1 < f ⟨d - 1, by omega⟩) (hd2 : ¬ d < f ⟨d, hdm⟩)
    (ht1 : ∀ i : Fin d, f ⟨i.1, i.2.trans hdm⟩ - 1 - i.1 ∈ topSet)
    (ht2 : ∀ a ∈ topSet, ∃ i : Fin d, f ⟨i.1, i.2.trans hdm⟩ - 1 - i.1 = a)
    (hb1 : ∀ j : Fin d, (Finset.univ.filter fun k : Fin m ↦ j.1 < f k).card - 1 - j.1 ∈ botSet)
    (hb2 : ∀ b ∈ botSet, ∃ j : Fin d,
      (Finset.univ.filter fun k : Fin m ↦ j.1 < f k).card - 1 - j.1 = b) :
    (YoungDiagram.ofRowLensFin f hf).frobeniusTop = topSet ∧
      (YoungDiagram.ofRowLensFin f hf).frobeniusBot = botSet := by
  have hdur := durfee_ofRowLensFin_eq f hf hd0 hdm hd1 hd2
  constructor
  · ext a; rw [YoungDiagram.frobeniusTop_def, hdur, mem_image]
    refine ⟨fun ⟨k, hk, ha⟩ ↦ ?_, fun ha ↦ ?_⟩
    · rw [mem_range] at hk; rw [← ha, YoungDiagram.frobeniusArm_eq_rowLen_sub]
      have hrl := YoungDiagram.rowLen_ofRowLensFin f hf ⟨k, hk.trans hdm⟩
      dsimp only at hrl; rw [hrl]; exact ht1 ⟨k, hk⟩
    · obtain ⟨i, hi⟩ := ht2 a ha; refine ⟨i.1, mem_range.mpr i.2, ?_⟩
      rw [YoungDiagram.frobeniusArm_eq_rowLen_sub]
      have hrl := YoungDiagram.rowLen_ofRowLensFin f hf ⟨i.1, i.2.trans hdm⟩
      dsimp only at hrl; rw [hrl, hi]
  · ext b; rw [YoungDiagram.frobeniusBot_def, hdur, mem_image]
    refine ⟨fun ⟨k, hk, hb⟩ ↦ ?_, fun hb ↦ ?_⟩
    · rw [mem_range] at hk
      rw [← hb, YoungDiagram.frobeniusLeg_eq_colLen_sub, YoungDiagram.colLen_ofRowLensFin]
      exact hb1 ⟨k, hk⟩
    · obtain ⟨j, hj⟩ := hb2 b hb; refine ⟨j.1, mem_range.mpr j.2, ?_⟩
      rw [YoungDiagram.frobeniusLeg_eq_colLen_sub, YoungDiagram.colLen_ofRowLensFin, hj]

/-- Row lengths `(10, 9^2, 8^2, 7^2, 6^2, 5^2, 4^2, 3^2, 2^2, 1^2)` of the first $3$-core partition
of $100$. -/
def rowLens100_one : Fin 19 → ℕ := ![10, 9, 9, 8, 8, 7, 7, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2, 1, 1]
/-- Row lengths `(18, 16, 14, 12, 10, 8, 6, 4, 3^2, 2^2, 1^2)` of the second $3$-core partition of
$100$. -/
def rowLens100_two : Fin 14 → ℕ := ![18, 16, 14, 12, 10, 8, 6, 4, 3, 3, 2, 2, 1, 1]
/-- Row lengths `(19, 17, 15, 13, 11, 9, 7, 5, 3, 1)` of the third $3$-core partition of $100$. -/
def rowLens100_three : Fin 10 → ℕ := ![19, 17, 15, 13, 11, 9, 7, 5, 3, 1]
/-- Row lengths `(14, 12, 10, 8, 7^2, 6^2, 5^2, 4^2, 3^2, 2^2, 1^2)` of the fourth $3$-core
partition of $100$. -/
def rowLens100_four : Fin 18 → ℕ := ![14, 12, 10, 8, 7, 7, 6, 6, 5, 5, 4, 4, 3, 3, 2, 2, 1, 1]

/-- Complete verification of all four $3$-core Young diagrams of size $100$, including the
Frobenius symbol $(\mathcal{L}_\lambda \mid \mathcal{A}_\lambda) = (18, 15, 12, 9, 6, 3, 0 \mid
0, 1, 3, 4, 6, 7, 9)$ of the first diagram and characteristic vectors `![4, 3, -7]`, `![-1, -5, 6]`,
`![7, -3, -4]`, and `![-6, 5, 1]`. -/
theorem threeCoreDiagrams_hundred :
    let μ₁ := YoungDiagram.ofRowLensFin rowLens100_one (Fin.antitone_iff_succ_le.mpr (by decide))
    let μ₂ := YoungDiagram.ofRowLensFin rowLens100_two (Fin.antitone_iff_succ_le.mpr (by decide))
    let μ₃ := YoungDiagram.ofRowLensFin rowLens100_three (Fin.antitone_iff_succ_le.mpr (by decide))
    let μ₄ := YoungDiagram.ofRowLensFin rowLens100_four (Fin.antitone_iff_succ_le.mpr (by decide))
    (μ₁.card = 100 ∧ μ₁.IsCore 3 ∧ μ₁.frobeniusTop = {9, 7, 6, 4, 3, 1, 0} ∧
      μ₁.frobeniusBot = {18, 15, 12, 9, 6, 3, 0} ∧ μ₁.pCoreVec 3 = ![4, 3, -7]) ∧
    (μ₂.card = 100 ∧ μ₂.IsCore 3 ∧ μ₂.pCoreVec 3 = ![-1, -5, 6]) ∧
    (μ₃.card = 100 ∧ μ₃.IsCore 3 ∧ μ₃.pCoreVec 3 = ![7, -3, -4]) ∧
    (μ₄.card = 100 ∧ μ₄.IsCore 3 ∧ μ₄.pCoreVec 3 = ![-6, 5, 1]) := by
  have h1 := eval_threeCore_ofRowLensFin (d := 7) (n := 100) rowLens100_one ![4, 3, -7]
    (Fin.antitone_iff_succ_le.mpr (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hf1 := frobenius_ofRowLensFin_eq (d := 7) (topSet := {9, 7, 6, 4, 3, 1, 0})
    (botSet := {18, 15, 12, 9, 6, 3, 0}) rowLens100_one
    (Fin.antitone_iff_succ_le.mpr (by decide)) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨h1.1, h1.2.1, hf1.1, hf1.2, h1.2.2⟩,
    eval_threeCore_ofRowLensFin (d := 6) (n := 100) rowLens100_two ![-1, -5, 6]
      (Fin.antitone_iff_succ_le.mpr (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    eval_threeCore_ofRowLensFin (d := 7) (n := 100) rowLens100_three ![7, -3, -4]
      (Fin.antitone_iff_succ_le.mpr (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    eval_threeCore_ofRowLensFin (d := 6) (n := 100) rowLens100_four ![-6, 5, 1]
      (Fin.antitone_iff_succ_le.mpr (by decide)) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end Papers.arxiv_2101_01512

end
