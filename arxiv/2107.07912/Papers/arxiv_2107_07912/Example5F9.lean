module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Ball, James Dixon, "The equivalence
   of linear codes implies semi-linear equivalence", arXiv:2107.07912 (v1),
   https://arxiv.org/abs/2107.07912. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2107_07912.SemilinearEquivalence
public import Papers.arxiv_2107_07912.AdditiveMDS

import Mathlib.Data.Finset.Sort

/-!
# Example 5: The Three Additive MDS $(8, 9^3, 6)_9$ Codes over $\mathbb{F}_9$

Formalizes Example 5 of Section 3 (`main.tex`, lines 360–395) from
Simeon Ball and James Dixon, *The equivalence of linear codes implies semi-linear equivalence*
(`arXiv:2107.07912v1`), over any finite field $F$ of order $9$ with primitive element $e \in F$
satisfying $e^2 = e + 1$ (instantiated on `GaloisField 3 2` in `example5_gf9`):

1. **Primitive order of $e$ (`e_pow_eight`, `e_pow_ne_one`)**: $e^8 = 1$ and $e^k \neq 1$ for
   $1 \le k < 8$.
2. **Linear $[8, 3, 6]_9$ MDS codes $C_1, C_2$ (`exampleG1`, `exampleC1`, `exampleG2`,
   `exampleG2Printed`, `exampleC2`)**: row independence, `TauCeti.IsMDS`, minimum distance $6$,
   and the printed $(1, 3)$-entry $e$ versus $e^5$ in $G_2^{\mathrm{printed}}$ (see
   `Papers/arxiv_2107_07912/README.md`, `## Formalization Notes`).
3. **Conic separation & non-equivalence of $C_1, C_2$ (`exampleConic`, `evalQuadraticConic`,
   `exampleConic_col_exampleG2`, `eq_zero_of_forall_col_exampleG1_on_conic`,
   `not_isSemilinearEquivalent_exampleC1_exampleC2`,
   `not_isMonomialEquivalent_exampleC1_exampleC2`, `not_isCodeEquivalent_exampleC1_exampleC2`)**.
4. **Non-linear additive MDS $(8, 9^3, 6)_9$ code $C_3$ (`exampleG3Subfield`, `exampleG3Row`,
   `exampleC3`, `mem_exampleC3_iff`, `natCard_exampleC3`, `hammingMinDist_exampleC3`,
   `isAdditiveMDS_exampleC3`, `exists_mem_exampleC3_smul_notMem`,
   `not_isSemilinearEquivalent_linear_exampleC3`, `not_isCodeEquivalent_linear_exampleC3`,
   `not_isCodeEquivalent_exampleC1_exampleC3`, `not_isCodeEquivalent_exampleC2_exampleC3`,
   `not_isAdditivelyEquivalent_exampleC1_exampleC3`,
   `not_isAdditivelyEquivalent_exampleC2_exampleC3`)**.
-/

public section

open Function Matrix TauCeti

namespace Papers.arxiv_2107_07912

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-! ### Private 9-element finite field gadget and canonical field isomorphism -/

section PrivateF9Gadget

@[ext]
private structure F9 where
  a : ZMod 3
  b : ZMod 3
  deriving DecidableEq

private instance : Fintype F9 where
  elems := (Finset.univ : Finset (ZMod 3 × ZMod 3)).map
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun p q h ↦ by cases p; cases q; simp_all⟩
  complete x := by rcases x with ⟨a, b⟩; exact Finset.mem_map.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩

private def F9.e : F9 := ⟨0, 1⟩
private def F9.add (x y : F9) : F9 := ⟨x.a + y.a, x.b + y.b⟩
private def F9.mul (x y : F9) : F9 := ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
private def F9.inv (x : F9) : F9 :=
  let n : ZMod 3 := x.a * x.a + x.a * x.b - x.b * x.b
  ⟨n * (x.a + x.b), -(n * x.b)⟩

private instance : Zero F9 := ⟨⟨0, 0⟩⟩
private instance : One F9 := ⟨⟨1, 0⟩⟩
private instance : Add F9 := ⟨F9.add⟩
private instance : Neg F9 := ⟨fun x ↦ ⟨-x.a, -x.b⟩⟩
private instance : Sub F9 := ⟨fun x y ↦ ⟨x.a - y.a, x.b - y.b⟩⟩
private instance : Mul F9 := ⟨F9.mul⟩
private instance : Inv F9 := ⟨F9.inv⟩

private lemma F9.add_def (x y : F9) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
private lemma F9.mul_def (x y : F9) :
    x * y = ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩ := rfl

private instance : CommRing F9 :=
  { add := (· + ·), zero := 0, nsmul := nsmulRec, neg := (- ·), sub := (· - ·), zsmul := zsmulRec,
    mul := (· * ·), one := 1,
    add_assoc := fun x y z ↦ by ext <;> simp only [F9.add_def] <;> ring,
    zero_add := by decide, add_zero := by decide, sub_eq_add_neg := by decide,
    neg_add_cancel := by decide, add_comm := by decide,
    left_distrib := fun x y z ↦ by ext <;> simp only [F9.mul_def, F9.add_def] <;> ring,
    right_distrib := fun x y z ↦ by ext <;> simp only [F9.mul_def, F9.add_def] <;> ring,
    zero_mul := by decide, mul_zero := by decide,
    mul_assoc := fun x y z ↦ by ext <;> simp only [F9.mul_def] <;> ring,
    one_mul := by decide, mul_one := by decide, mul_comm := by decide }

private instance : Field F9 :=
  { inv := (·⁻¹), exists_pair_ne := ⟨0, 1, by decide⟩, mul_inv_cancel := by decide,
    inv_zero := by decide, nnqsmul := _, qsmul := _ }

private lemma card_F9 : Fintype.card F9 = 9 := by decide

private lemma charP_three_of_card_eq_nine (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) : CharP F 3 := by
  obtain ⟨p, hchar⟩ := CharP.exists F
  obtain ⟨k, hp, hcard⟩ := FiniteField.card F p
  have hpk : p ^ (k : ℕ) = 3 ^ 2 := by rw [← hcard, hF]; norm_num
  have hp_dvd : p ∣ 3 ^ 2 := ⟨p ^ ((k : ℕ) - 1), by rw [← pow_succ', Nat.sub_add_cancel k.pos, hpk]⟩
  have hp3 : p = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp (hp.dvd_of_dvd_pow hp_dvd)).resolve_left hp.ne_one
  rwa [hp3] at hchar

private def f9ToFieldRingHom (F : Type*) [Field F] [CharP F 3] (e : F) (he : e ^ 2 = e + 1) :
    F9 →+* F where
  toFun x := ZMod.castHom (show 3 ∣ 3 from dvd_rfl) F x.a +
    ZMod.castHom (show 3 ∣ 3 from dvd_rfl) F x.b * e
  map_zero' := by change ZMod.castHom _ F 0 + ZMod.castHom _ F 0 * e = 0; simp
  map_one' := by change ZMod.castHom _ F 1 + ZMod.castHom _ F 0 * e = 1; simp
  map_add' x y := by simp only [F9.add_def, map_add]; ring
  map_mul' x y := by
    simp only [F9.mul_def, map_add, map_mul]
    set φ := ZMod.castHom (show 3 ∣ 3 from dvd_rfl) F
    calc φ x.a * φ y.a + φ x.b * φ y.b + (φ x.a * φ y.b + φ x.b * φ y.a + φ x.b * φ y.b) * e
        = (φ x.a + φ x.b * e) * (φ y.a + φ y.b * e) - φ x.b * φ y.b * (e ^ 2 - (e + 1)) := by ring
      _ = (φ x.a + φ x.b * e) * (φ y.a + φ y.b * e) := by rw [he, sub_self, mul_zero, sub_zero]

private noncomputable def f9RingEquiv (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) : F9 ≃+* F :=
  have : CharP F 3 := charP_three_of_card_eq_nine F hF
  let f := f9ToFieldRingHom F e he
  RingEquiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by rw [card_F9, hF]⟩)

private lemma f9RingEquiv_e (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) :
    f9RingEquiv F hF e he F9.e = e := by
  simp only [f9RingEquiv, RingEquiv.ofBijective_apply, f9ToFieldRingHom, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, F9.e, map_zero, map_one, zero_add, one_mul]

private lemma f9RingEquiv_mk (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) (a b : ZMod 3) :
    f9RingEquiv F hF e he ⟨a, b⟩ = (a.val : F) + (b.val : F) * e := by
  have : CharP F 3 := charP_three_of_card_eq_nine F hF
  have hcast : ∀ z : ZMod 3, ZMod.castHom (show 3 ∣ 3 from dvd_rfl) F z = (z.val : F) :=
    fun z ↦ by conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
  change ZMod.castHom _ F a + ZMod.castHom _ F b * e = _
  rw [hcast a, hcast b]

private lemma map_hammingNorm {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    (σ : K →+* L) (u : Fin 8 → K) : hammingNorm (σ ∘ u) = hammingNorm u :=
  hammingNorm_comp (fun _ ↦ σ) (fun _ ↦ σ.injective) (fun _ ↦ map_zero σ)

end PrivateF9Gadget

/-! ### Canonical `GaloisField 3 2` root and primitive order of `e` -/

/-- Existence of an element `e : GaloisField 3 2` satisfying `e ^ 2 = e + 1`. -/
theorem exists_root_sq_eq_add_one_gf9 : ∃ e : GaloisField 3 2, e ^ 2 = e + 1 := by
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  have hcard : Fintype.card (GaloisField 3 2) = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]; norm_num
  let σ : F9 ≃+* GaloisField 3 2 := FiniteField.ringEquivOfCardEq (by rw [card_F9, hcard])
  have heF9 : F9.e ^ 2 = F9.e + 1 := by decide
  exact ⟨σ F9.e, by rw [← map_pow, heF9, map_add, map_one]⟩

/-- Over any 9-element field `F`, a root `e` of `e ^ 2 = e + 1` satisfies `e ^ 8 = 1`. -/
theorem e_pow_eight (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) : e ^ 8 = 1 := by
  have h8 : F9.e ^ 8 = 1 := by decide
  rw [← f9RingEquiv_e F hF e he, ← map_pow, h8, map_one]

/-- Over any 9-element field `F`, a root `e` of `e ^ 2 = e + 1` has primitive order `8`:
`e ^ k ≠ 1` for all `1 ≤ k < 8`. -/
theorem e_pow_ne_one (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) :
    ∀ k : ℕ, 1 ≤ k → k < 8 → e ^ k ≠ 1 := by
  let σ := f9RingEquiv F hF e he
  have hkF9 : ∀ k : Fin 8, 1 ≤ k.val → F9.e ^ k.val ≠ 1 := by decide
  intro k hk1 hk8 hpow
  exact hkF9 ⟨k, hk8⟩ hk1 (σ.injective (by rw [map_pow, f9RingEquiv_e, hpow, map_one]))

/-! ### Generator matrices and linear $[8, 3, 6]_9$ MDS codes $C_1$ and $C_2$ -/

/-- The $3 \times 8$ generator matrix $G_1$ of the first linear $[8, 3, 6]_9$ MDS code $C_1$
(`main.tex`, lines 363–367). -/
@[expose] def exampleG1 (F : Type*) [Field F] (e : F) : Matrix (Fin 3) (Fin 8) F :=
  Matrix.of ![![1, 0, 0, 1, e, e ^ 6, e ^ 6, e], ![0, 1, 0, e, 1, e, e ^ 6, e ^ 6],
    ![0, 0, 1, e ^ 6, e, 1, e, e ^ 6]]

/-- Defining matrix equation for `exampleG1`. -/
theorem exampleG1_def (F : Type*) [Field F] (e : F) :
    exampleG1 F e = Matrix.of ![![1, 0, 0, 1, e, e ^ 6, e ^ 6, e],
      ![0, 1, 0, e, 1, e, e ^ 6, e ^ 6], ![0, 0, 1, e ^ 6, e, 1, e, e ^ 6]] := rfl

/-- The first linear $[8, 3, 6]_9$ MDS code $C_1$ generated by `exampleG1 F e`. -/
@[expose] def exampleC1 (F : Type*) [Field F] (e : F) : LinearCode F (Fin 8) :=
  (exampleG1 F e).generatedBy

/-- Defining submodule equation for `exampleC1`. -/
theorem exampleC1_def (F : Type*) [Field F] (e : F) :
    exampleC1 F e = (exampleG1 F e).generatedBy := rfl

/-- The restored $3 \times 8$ generator matrix $G_2$ of the second linear $[8, 3, 6]_9$ MDS code
$C_2$ (`main.tex`, lines 368–372, with $(1, 3)$-entry $e^5$). -/
@[expose] def exampleG2 (F : Type*) [Field F] (e : F) : Matrix (Fin 3) (Fin 8) F :=
  Matrix.of ![![1, 0, 0, 1, e ^ 5, e ^ 7, e ^ 7, e ^ 5], ![0, 1, 0, e ^ 5, 1, e ^ 5, e ^ 7, e ^ 7],
    ![0, 0, 1, e ^ 7, e ^ 5, 1, e ^ 5, e ^ 7]]

/-- Defining matrix equation for `exampleG2`. -/
theorem exampleG2_def (F : Type*) [Field F] (e : F) :
    exampleG2 F e = Matrix.of ![![1, 0, 0, 1, e ^ 5, e ^ 7, e ^ 7, e ^ 5],
      ![0, 1, 0, e ^ 5, 1, e ^ 5, e ^ 7, e ^ 7], ![0, 0, 1, e ^ 7, e ^ 5, 1, e ^ 5, e ^ 7]] := rfl

/-- The literally printed $3 \times 8$ matrix $G_2^{\mathrm{printed}}$ in `main.tex`, lines 368–372,
having $(1, 3)$-entry $e$ instead of $e^5$. -/
@[expose] def exampleG2Printed (F : Type*) [Field F] (e : F) : Matrix (Fin 3) (Fin 8) F :=
  Matrix.of ![![1, 0, 0, 1, e ^ 5, e ^ 7, e ^ 7, e ^ 5], ![0, 1, 0, e, 1, e ^ 5, e ^ 7, e ^ 7],
    ![0, 0, 1, e ^ 7, e ^ 5, 1, e ^ 5, e ^ 7]]

/-- Defining matrix equation for `exampleG2Printed`. -/
theorem exampleG2Printed_def (F : Type*) [Field F] (e : F) :
    exampleG2Printed F e = Matrix.of ![![1, 0, 0, 1, e ^ 5, e ^ 7, e ^ 7, e ^ 5],
      ![0, 1, 0, e, 1, e ^ 5, e ^ 7, e ^ 7], ![0, 0, 1, e ^ 7, e ^ 5, 1, e ^ 5, e ^ 7]] := rfl

/-- The second linear $[8, 3, 6]_9$ MDS code $C_2$ generated by `exampleG2 F e`. -/
@[expose] def exampleC2 (F : Type*) [Field F] (e : F) : LinearCode F (Fin 8) :=
  (exampleG2 F e).generatedBy

/-- Defining submodule equation for `exampleC2`. -/
theorem exampleC2_def (F : Type*) [Field F] (e : F) :
    exampleC2 F e = (exampleG2 F e).generatedBy := rfl

private lemma map_exampleG1 {K L : Type*} [Field K] [Field L] (σ : K →+* L) (e : K) :
    (exampleG1 K e).map σ = exampleG1 L (σ e) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exampleG1]

private lemma map_exampleG2 {K L : Type*} [Field K] [Field L] (σ : K →+* L) (e : K) :
    (exampleG2 K e).map σ = exampleG2 L (σ e) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exampleG2]

private lemma map_exampleG2Printed {K L : Type*} [Field K] [Field L] (σ : K →+* L) (e : K) :
    (exampleG2Printed K e).map σ = exampleG2Printed L (σ e) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exampleG2Printed]

/-- The rows of `exampleG1 F e` are linearly independent over `F`. -/
theorem linearIndependent_row_exampleG1 (F : Type*) [Field F] (e : F) :
    LinearIndependent F (exampleG1 F e).row := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  fin_cases i
  · simpa [exampleG1, Fin.sum_univ_three] using congrFun hc 0
  · simpa [exampleG1, Fin.sum_univ_three] using congrFun hc 1
  · simpa [exampleG1, Fin.sum_univ_three] using congrFun hc 2

/-- The linear code `exampleC1 F e` has dimension `3` over `F`. -/
theorem finrank_exampleC1 (F : Type*) [Field F] (e : F) :
    Module.finrank F (exampleC1 F e) = 3 := by
  have h := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy (exampleG1 F e)) (linearIndependent_row_exampleG1 F e)
  rw [exampleC1, ← h, Fintype.card_fin]

/-- The rows of `exampleG2 F e` are linearly independent over `F`. -/
theorem linearIndependent_row_exampleG2 (F : Type*) [Field F] (e : F) :
    LinearIndependent F (exampleG2 F e).row := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  fin_cases i
  · simpa [exampleG2, Fin.sum_univ_three] using congrFun hc 0
  · simpa [exampleG2, Fin.sum_univ_three] using congrFun hc 1
  · simpa [exampleG2, Fin.sum_univ_three] using congrFun hc 2

/-- The linear code `exampleC2 F e` has dimension `3` over `F`. -/
theorem finrank_exampleC2 (F : Type*) [Field F] (e : F) :
    Module.finrank F (exampleC2 F e) = 3 := by
  have h := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy (exampleG2 F e)) (linearIndependent_row_exampleG2 F e)
  rw [exampleC2, ← h, Fintype.card_fin]

private def det3 {R : Type*} [CommRing R] (u v w : Fin 3 → R) : R :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

private lemma map_det3 {K L : Type*} [Field K] [Field L] (σ : K →+* L) (u v w : Fin 3 → K) :
    det3 (σ ∘ u) (σ ∘ v) (σ ∘ w) = σ (det3 u v w) := by
  simp only [det3, Function.comp_apply, map_add, map_sub, map_mul]

private lemma linearIndependent_of_det3_ne_zero {F : Type*} [Field F] {u v w : Fin 3 → F}
    (hdet : det3 u v w ≠ 0) : LinearIndependent F ![u, v, w] := by
  let A : Matrix (Fin 3) (Fin 3) F := (Matrix.of ![u, v, w])ᵀ
  have hAdet : A.det = det3 u v w := by
    simp only [A, Matrix.det_fin_three, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, det3]; ring
  have hcol : A.col = ![u, v, w] := by ext i j; fin_cases i <;> rfl
  exact hcol ▸ Matrix.linearIndependent_cols_of_det_ne_zero (hAdet.symm ▸ hdet)

private lemma isMDS_generatedBy_of_det3 {F : Type*} [Field F] [DecidableEq F]
    {G : Matrix (Fin 3) (Fin 8) F} (hli : LinearIndependent F G.row)
    (hdet : ∀ i j k : Fin 8, i < j → j < k → det3 (G.col i) (G.col j) (G.col k) ≠ 0) :
    TauCeti.IsMDS G.generatedBy := by
  classical
  have hdim : Module.finrank F G.generatedBy = 3 := by
    have h := LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G) hli
    rw [← h, Fintype.card_fin]
  have hne : G.generatedBy ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  rw [LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hne
    (Matrix.isGeneratorMatrix_generatedBy G) hli]
  intro s hs; rw [hdim] at hs
  have hs_fin : s.toFinset.card = 3 := by rw [← Set.ncard_eq_toFinset_card']; exact hs
  let f : Fin 3 ≃o s.toFinset := s.toFinset.orderIsoOfFin hs_fin
  let g : Fin 3 → Fin 8 := fun m ↦ (f m).1
  have hg_strict : StrictMono g := fun a b hab ↦ f.strictMono hab
  have hrange : Set.range g = s := by
    ext x
    exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ Set.mem_toFinset.mp (f m).2,
      fun hx ↦ ⟨f.symm ⟨x, Set.mem_toFinset.mpr hx⟩,
        congrArg Subtype.val (f.apply_symm_apply ⟨x, Set.mem_toFinset.mpr hx⟩)⟩⟩
  have hvec : (G.col ∘ g) = ![G.col (g 0), G.col (g 1), G.col (g 2)] := by
    ext m r; fin_cases m <;> rfl
  rw [← hrange, linearIndepOn_range_iff hg_strict.injective, hvec]
  exact linearIndependent_of_det3_ne_zero
    (hdet (g 0) (g 1) (g 2) (hg_strict (by decide)) (hg_strict (by decide)))

private lemma isMDS_transport_F9 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1)
    {G : Matrix (Fin 3) (Fin 8) F} {G9 : Matrix (Fin 3) (Fin 8) F9}
    (hli : LinearIndependent F G.row) (hmap : ∀ σ : F9 →+* F, σ F9.e = e → G9.map σ = G)
    (hdet9 : ∀ i j k : Fin 8, i < j → j < k → det3 (G9.col i) (G9.col j) (G9.col k) ≠ 0) :
    TauCeti.IsMDS G.generatedBy := by
  let σ := f9RingEquiv F hF e he
  refine isMDS_generatedBy_of_det3 hli fun i j k hij hjk ↦ ?_
  have hG := hmap (σ : F9 →+* F) (f9RingEquiv_e F hF e he)
  have hcol : ∀ r : Fin 8, G.col r = σ ∘ G9.col r := fun r ↦ by
    ext m; exact (congrFun (congrFun hG m) r).symm
  have hdet_map := map_det3 (σ : F9 →+* F) (G9.col i) (G9.col j) (G9.col k)
  simp only [RingEquiv.coe_toRingHom] at hdet_map
  rw [hcol i, hcol j, hcol k, hdet_map]
  exact (map_ne_zero_iff σ σ.injective).mpr (hdet9 i j k hij hjk)

private lemma det3_exampleG1_F9 : ∀ i j k : Fin 8, i < j → j < k →
    det3 ((exampleG1 F9 F9.e).col i) ((exampleG1 F9 F9.e).col j)
      ((exampleG1 F9 F9.e).col k) ≠ 0 := by decide

private lemma det3_exampleG2_F9 : ∀ i j k : Fin 8, i < j → j < k →
    det3 ((exampleG2 F9 F9.e).col i) ((exampleG2 F9 F9.e).col j)
      ((exampleG2 F9 F9.e).col k) ≠ 0 := by decide

/-- The linear code `exampleC1 F e` is a Maximum Distance Separable $[8, 3, 6]_9$ code. -/
theorem isMDS_exampleC1 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) :
    TauCeti.IsMDS (exampleC1 F e) :=
  isMDS_transport_F9 hF e he (linearIndependent_row_exampleG1 F e)
    (fun σ hσ ↦ by rw [map_exampleG1, hσ]) det3_exampleG1_F9

/-- The linear code `exampleC1 F e` has exact minimum Hamming distance `6`. -/
theorem hammingMinDist_exampleC1 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) :
    (exampleC1 F e : Set (Fin 8 → F)).hammingMinDist = 6 := by
  rw [(isMDS_exampleC1 F hF e he).hammingMinDist_eq, finrank_exampleC1, Fintype.card_fin]

/-- The linear code `exampleC2 F e` is a Maximum Distance Separable $[8, 3, 6]_9$ code. -/
theorem isMDS_exampleC2 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) :
    TauCeti.IsMDS (exampleC2 F e) :=
  isMDS_transport_F9 hF e he (linearIndependent_row_exampleG2 F e)
    (fun σ hσ ↦ by rw [map_exampleG2, hσ]) det3_exampleG2_F9

/-- The linear code `exampleC2 F e` has exact minimum Hamming distance `6`. -/
theorem hammingMinDist_exampleC2 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) :
    (exampleC2 F e : Set (Fin 8 → F)).hammingMinDist = 6 := by
  rw [(isMDS_exampleC2 F hF e he).hammingMinDist_eq, finrank_exampleC2, Fintype.card_fin]

/-! ### Conic separation and non-equivalence of $C_1$ and $C_2$ -/

/-- The conic $x_1 x_2 + e^3 x_1 x_3 + x_2 x_3$ (`main.tex`, line 376) evaluated at `x`. -/
@[expose] def exampleConic (F : Type*) [Field F] (e : F) (x : Fin 3 → F) : F :=
  x 0 * x 1 + e ^ 3 * x 0 * x 2 + x 1 * x 2

/-- Defining formula for `exampleConic`. -/
theorem exampleConic_def (F : Type*) [Field F] (e : F) (x : Fin 3 → F) :
    exampleConic F e x = x 0 * x 1 + e ^ 3 * x 0 * x 2 + x 1 * x 2 := rfl

/-- Pointwise evaluation of `exampleConic`. -/
@[simp] theorem exampleConic_apply (F : Type*) [Field F] (e : F) (x : Fin 3 → F) :
    exampleConic F e x = x 0 * x 1 + e ^ 3 * x 0 * x 2 + x 1 * x 2 := rfl

/-- General homogeneous ternary quadratic form
$a_0 x_0^2 + a_1 x_1^2 + a_2 x_2^2 + a_3 x_0 x_1 + a_4 x_0 x_2 + a_5 x_1 x_2$. -/
@[expose] def evalQuadraticConic (F : Type*) [Field F] (a : Fin 6 → F) (x : Fin 3 → F) : F :=
  a 0 * x 0 ^ 2 + a 1 * x 1 ^ 2 + a 2 * x 2 ^ 2 +
    a 3 * x 0 * x 1 + a 4 * x 0 * x 2 + a 5 * x 1 * x 2

/-- Defining formula for `evalQuadraticConic`. -/
theorem evalQuadraticConic_def (F : Type*) [Field F] (a : Fin 6 → F) (x : Fin 3 → F) :
    evalQuadraticConic F a x = a 0 * x 0 ^ 2 + a 1 * x 1 ^ 2 + a 2 * x 2 ^ 2 +
      a 3 * x 0 * x 1 + a 4 * x 0 * x 2 + a 5 * x 1 * x 2 := rfl

/-- Pointwise evaluation of `evalQuadraticConic`. -/
@[simp] theorem evalQuadraticConic_apply (F : Type*) [Field F] (a : Fin 6 → F) (x : Fin 3 → F) :
    evalQuadraticConic F a x = a 0 * x 0 ^ 2 + a 1 * x 1 ^ 2 + a 2 * x 2 ^ 2 +
      a 3 * x 0 * x 1 + a 4 * x 0 * x 2 + a 5 * x 1 * x 2 := rfl

private lemma map_exampleConic {K L : Type*} [Field K] [Field L] (σ : K →+* L)
    (e : K) (x : Fin 3 → K) : exampleConic L (σ e) (σ ∘ x) = σ (exampleConic K e x) := by
  simp only [exampleConic_apply, Function.comp_apply, map_add, map_mul, map_pow]

private lemma map_evalQuadraticConic {K L : Type*} [Field K] [Field L] (σ : K →+* L)
    (a : Fin 6 → K) (x : Fin 3 → K) :
    evalQuadraticConic L (σ ∘ a) (σ ∘ x) = σ (evalQuadraticConic K a x) := by
  simp only [evalQuadraticConic_apply, Function.comp_apply, map_add, map_mul, map_pow]

private lemma exampleConic_col_transport {F : Type*} [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1)
    {G : Matrix (Fin 3) (Fin 8) F} {G9 : Matrix (Fin 3) (Fin 8) F9}
    (hmap : ∀ σ : F9 →+* F, σ F9.e = e → G9.map σ = G) (i : Fin 8) (val9 : F9)
    (hval : exampleConic F9 F9.e (G9.col i) = val9) :
    exampleConic F e (G.col i) = f9RingEquiv F hF e he val9 := by
  let σ := f9RingEquiv F hF e he
  have he_eq : (σ : F9 →+* F) F9.e = e := f9RingEquiv_e F hF e he
  have hG : G9.map (σ : F9 →+* F) = G := hmap (σ : F9 →+* F) he_eq
  have hcol : G.col i = σ ∘ G9.col i := by ext m; exact (congrFun (congrFun hG m) i).symm
  conv_lhs => rw [hcol, ← he_eq]
  change exampleConic F ((σ : F9 →+* F) F9.e) ((σ : F9 →+* F) ∘ G9.col i) = (σ : F9 →+* F) val9
  rw [map_exampleConic, hval]

/-- Every column of `exampleG2 F e` lies on the conic `exampleConic F e`. -/
theorem exampleConic_col_exampleG2 (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) (i : Fin 8) :
    exampleConic F e ((exampleG2 F e).col i) = 0 := by
  have hF9 : ∀ r : Fin 8, exampleConic F9 F9.e ((exampleG2 F9 F9.e).col r) = 0 := by decide
  rw [exampleConic_col_transport hF e he (fun σ hσ ↦ by rw [map_exampleG2, hσ]) i 0 (hF9 i),
    map_zero]

/-- Every column `i ≠ 3` of the printed matrix `exampleG2Printed F e` lies on `exampleConic F e`. -/
theorem exampleConic_col_exampleG2Printed_of_ne_three (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) {i : Fin 8} (hi : i ≠ 3) :
    exampleConic F e ((exampleG2Printed F e).col i) = 0 := by
  have hF9 : ∀ r : Fin 8, r ≠ 3 →
      exampleConic F9 F9.e ((exampleG2Printed F9 F9.e).col r) = 0 := by decide
  rw [exampleConic_col_transport hF e he (fun σ hσ ↦ by rw [map_exampleG2Printed, hσ])
    i 0 (hF9 i hi), map_zero]

/-- Column `3` of the printed matrix `exampleG2Printed F e` evaluates on `exampleConic F e` to
`e ^ 6`. -/
theorem exampleConic_col_three_exampleG2Printed (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) :
    exampleConic F e ((exampleG2Printed F e).col 3) = e ^ 6 := by
  have hF9 : exampleConic F9 F9.e ((exampleG2Printed F9 F9.e).col 3) = F9.e ^ 6 := by decide
  rw [exampleConic_col_transport hF e he (fun σ hσ ↦ by rw [map_exampleG2Printed, hσ])
    3 (F9.e ^ 6) hF9, map_pow, f9RingEquiv_e]

/-- Column `3` of the printed matrix `exampleG2Printed F e` does not lie on `exampleConic F e`. -/
theorem exampleConic_col_three_exampleG2Printed_ne_zero (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) :
    exampleConic F e ((exampleG2Printed F e).col 3) ≠ 0 := by
  rw [exampleConic_col_three_exampleG2Printed F hF e he]
  exact pow_ne_zero 6 (fun h ↦ by rw [h] at he; norm_num at he)

/-- No nonzero homogeneous ternary quadratic form vanishes on all columns of `exampleG1 F e`. -/
theorem eq_zero_of_forall_col_exampleG1_on_conic (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1)
    (a : Fin 6 → F) (ha : ∀ i : Fin 8, evalQuadraticConic F a ((exampleG1 F e).col i) = 0) :
    a = 0 := by
  let σ := f9RingEquiv F hF e he
  have ha0 : a 0 = 0 := by simpa [exampleG1, evalQuadraticConic] using ha 0
  have ha1 : a 1 = 0 := by simpa [exampleG1, evalQuadraticConic] using ha 1
  have ha2 : a 2 = 0 := by simpa [exampleG1, evalQuadraticConic] using ha 2
  have hcol3 : a 3 * e + a 4 * e ^ 6 + a 5 * e ^ 7 = 0 := by
    have h := ha 3
    simp only [evalQuadraticConic_apply, Matrix.col_apply, exampleG1, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ha0, ha1, ha2] at h
    linear_combination h
  have hcol4 : a 3 * e + a 4 * e ^ 2 + a 5 * e = 0 := by
    have h := ha 4
    simp only [evalQuadraticConic_apply, Matrix.col_apply, exampleG1, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ha0, ha1, ha2] at h
    linear_combination h
  have hcol5 : a 3 * e ^ 7 + a 4 * e ^ 6 + a 5 * e = 0 := by
    have h := ha 5
    simp only [evalQuadraticConic_apply, Matrix.col_apply, exampleG1, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ha0, ha1, ha2] at h
    linear_combination h
  have hd1 : e ^ 6 - e ^ 2 = e ^ 2 := by
    have hF9 : F9.e ^ 6 - F9.e ^ 2 = F9.e ^ 2 := by decide
    rw [← f9RingEquiv_e F hF e he, ← map_pow, ← map_pow, ← map_sub, hF9, map_pow]
  have hd2 : e ^ 7 - e = 2 := by
    have hF9 : F9.e ^ 7 - F9.e = 2 := by decide
    rw [← f9RingEquiv_e F hF e he, ← map_pow, ← map_sub, hF9, map_ofNat]
  have hd3 : 2 * e ^ 2 - 2 * e ^ 3 = e := by
    have hF9 : (2 : F9) * F9.e ^ 2 - 2 * F9.e ^ 3 = F9.e := by decide
    rw [← f9RingEquiv_e F hF e he]
    simpa only [map_sub, map_mul, map_pow, map_ofNat] using congrArg σ hF9
  have htwo : (2 : F) ≠ 0 :=
    fun h ↦ (by decide : (2 : F9) ≠ 0) (σ.injective (by simpa only [map_ofNat, map_zero] using h))
  have he_ne : e ≠ 0 := fun h ↦ by rw [h] at he; norm_num at he
  have h54 : a 4 * e ^ 2 + a 5 * 2 = 0 := by
    linear_combination hcol3 - hcol4 - a 4 * hd1 - a 5 * hd2
  have h34 : a 3 * 2 + a 4 * e ^ 2 = 0 := by
    linear_combination hcol5 - hcol4 - a 3 * hd2 - a 4 * hd1
  have ha4_mul : a 4 * e = 0 := by linear_combination 2 * hcol4 - e * h34 - e * h54 - a 4 * hd3
  have ha4 : a 4 = 0 := (mul_eq_zero.mp ha4_mul).resolve_right he_ne
  have ha3 : a 3 = 0 :=
    (mul_eq_zero.mp (by rwa [ha4, zero_mul, add_zero] at h34)).resolve_right htwo
  have ha5 : a 5 = 0 :=
    (mul_eq_zero.mp (by rwa [ha4, zero_mul, zero_add] at h54)).resolve_right htwo
  ext i; fin_cases i <;> assumption

private def conicPullbackCoeffs {F : Type*} [Field F] (e : F) (N : Matrix (Fin 3) (Fin 3) F) :
    Fin 6 → F :=
  ![N 0 0 * N 1 0 + e ^ 3 * N 0 0 * N 2 0 + N 1 0 * N 2 0,
    N 0 1 * N 1 1 + e ^ 3 * N 0 1 * N 2 1 + N 1 1 * N 2 1,
    N 0 2 * N 1 2 + e ^ 3 * N 0 2 * N 2 2 + N 1 2 * N 2 2,
    (N 0 0 * N 1 1 + N 0 1 * N 1 0) +
      e ^ 3 * (N 0 0 * N 2 1 + N 0 1 * N 2 0) + (N 1 0 * N 2 1 + N 1 1 * N 2 0),
    (N 0 0 * N 1 2 + N 0 2 * N 1 0) +
      e ^ 3 * (N 0 0 * N 2 2 + N 0 2 * N 2 0) + (N 1 0 * N 2 2 + N 1 2 * N 2 0),
    (N 0 1 * N 1 2 + N 0 2 * N 1 1) +
      e ^ 3 * (N 0 1 * N 2 2 + N 0 2 * N 2 1) + (N 1 1 * N 2 2 + N 1 2 * N 2 1)]

private lemma exampleConic_mulVec {F : Type*} [Field F] (e : F)
    (N : Matrix (Fin 3) (Fin 3) F) (w : Fin 3 → F) :
    exampleConic F e (N *ᵥ w) = evalQuadraticConic F (conicPullbackCoeffs e N) w := by
  simp only [exampleConic_apply, evalQuadraticConic_apply, conicPullbackCoeffs, Matrix.mulVec,
    dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma exampleConic_smul {F : Type*} [Field F] (e c : F) (v : Fin 3 → F) :
    exampleConic F e (c • v) = c ^ 2 * exampleConic F e v := by
  simp only [exampleConic_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma exists_mulVec_eq_of_linearIndependent_rows {F : Type*} [Field F]
    {N : Matrix (Fin 3) (Fin 3) F} (hN : LinearIndependent F N.row) (v : Fin 3 → F) :
    ∃ w : Fin 3 → F, N *ᵥ w = v := by
  have hinj : Function.Injective N.vecMulLinear := by
    rw [injective_iff_map_eq_zero]; intro x hx; ext k
    exact Fintype.linearIndependent_iff.mp hN x
      (by ext i; simpa [Matrix.vecMulLinear_apply, Matrix.vecMul_apply, dotProduct] using
        congrFun hx i) k
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  choose B_row hB_row using fun k : Fin 3 ↦ hsurj (Pi.single k 1)
  have hBN : Matrix.of B_row * N = 1 := by
    ext k j; have hkj := congrFun (hB_row k) j
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul_apply, dotProduct, Pi.single_apply,
      Matrix.col_apply] at hkj
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply]
    split_ifs with h
    · subst h; simpa using hkj
    · simpa [Ne.symm h] using hkj
  have hmul_inj : Function.Injective N.mulVecLin := by
    rw [injective_iff_map_eq_zero]; intro w hw
    have hw' : N *ᵥ w = 0 := by simpa [Matrix.mulVecLin_apply] using hw
    calc w = (1 : Matrix (Fin 3) (Fin 3) F) *ᵥ w := (Matrix.one_mulVec w).symm
      _ = (Matrix.of B_row * N) *ᵥ w := by rw [hBN]
      _ = Matrix.of B_row *ᵥ (N *ᵥ w) := (Matrix.mulVec_mulVec w (Matrix.of B_row) N).symm
      _ = 0 := by rw [hw', Matrix.mulVec_zero]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hmul_inj v

/-- The linear codes `exampleC1 F e` and `exampleC2 F e` are not semilinearly equivalent. -/
theorem not_isSemilinearEquivalent_exampleC1_exampleC2 (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) :
    ¬ IsSemilinearEquivalent (exampleC1 F e) (exampleC2 F e) := by
  classical
  rw [TauCeti.isSemilinearEquivalent_iff]
  rintro ⟨β, u, α, hmap⟩
  let φ := semilinearMonomialEquiv u α β
  have hrow_mem : ∀ k : Fin 3, φ.symm ((exampleG2 F e).row k) ∈ exampleC1 F e := fun k ↦ by
    have hk2 : (exampleG2 F e).row k ∈ exampleC2 F e :=
      Matrix.mem_generatedBy_iff.mpr ⟨Pi.single k 1, by simp⟩
    rw [← hmap, Submodule.mem_map] at hk2; rcases hk2 with ⟨x, hx1, hxk⟩
    rwa [show φ.symm ((exampleG2 F e).row k) = x from hxk ▸ φ.symm_apply_apply x]
  choose M_row hM_row using fun k : Fin 3 ↦ Matrix.mem_generatedBy_iff.mp (hrow_mem k)
  let M : Matrix (Fin 3) (Fin 3) F := Matrix.of M_row
  let N : Matrix (Fin 3) (Fin 3) F := M.map β
  have hG2_eq : ∀ j : Fin 8,
      (exampleG2 F e).col (α j) = (u j : F) • (N *ᵥ fun i ↦ β (exampleG1 F e i j)) := by
    intro j; ext k; have hj := congrFun (hM_row k) j
    simp only [φ, semilinearMonomialEquiv_symm_apply, Matrix.row_apply, Matrix.vecMul_apply,
      dotProduct] at hj
    have hβ := congrArg β hj; rw [β.apply_symm_apply, map_sum] at hβ; simp only [map_mul] at hβ
    have hmul := congrArg ((u j : F) * ·) hβ; rw [← mul_assoc, Units.mul_inv, one_mul] at hmul
    simpa [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, N,
      Matrix.map_apply, M, Matrix.of_apply] using hmul.symm
  let b : Fin 6 → F := conicPullbackCoeffs e N
  let a : Fin 6 → F := fun m ↦ β.symm (b m)
  have ha_vanish : ∀ j : Fin 8, evalQuadraticConic F a ((exampleG1 F e).col j) = 0 := fun j ↦ by
    have hconic2 := exampleConic_col_exampleG2 F hF e he (α j)
    rw [hG2_eq j, exampleConic_smul, exampleConic_mulVec] at hconic2
    have hb_zero := (mul_eq_zero.mp hconic2).resolve_left (pow_ne_zero 2 (u j).ne_zero)
    have hba : (β ∘ a) = b := by ext m; exact β.apply_symm_apply (b m)
    have hmap_q := map_evalQuadraticConic (β : F →+* F) a ((exampleG1 F e).col j)
    simp only [RingEquiv.coe_toRingHom] at hmap_q
    exact β.injective (by rw [← hmap_q, hba, map_zero]; exact hb_zero)
  have hb0 : b = 0 := by
    ext m; simpa [a] using congrArg β
      (congrFun (eq_zero_of_forall_col_exampleG1_on_conic F hF e he a ha_vanish) m)
  have hM_li : LinearIndependent F M.row := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum1 : ∑ k : Fin 3, c k • φ.symm ((exampleG2 F e).row k) = 0 := by
      have h0 : (∑ k : Fin 3, c k • M.row k) ᵥ* exampleG1 F e = 0 := by rw [hc, Matrix.zero_vecMul]
      rw [Matrix.sum_vecMul] at h0; refine h0 ▸ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.smul_vecMul]; exact congrArg (c k • ·) (hM_row k).symm
    have hsum2 : φ.symm (∑ k : Fin 3, β (c k) • (exampleG2 F e).row k) = 0 := by
      rw [map_sum]; refine hsum1 ▸ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smulₛₗ]; simp only [RingEquiv.coe_toRingHom, β.symm_apply_apply]
    have hsum3 : ∑ k : Fin 3, β (c k) • (exampleG2 F e).row k = 0 :=
      φ.symm.injective (by simpa using hsum2)
    intro k; exact β.injective ((Fintype.linearIndependent_iff.mp
      (linearIndependent_row_exampleG2 F e) (fun k ↦ β (c k)) hsum3 k).trans (map_zero β).symm)
  have hN_li : LinearIndependent F N.row := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    have hM0 : ∑ j : Fin 3, β.symm (c j) • M.row j = 0 := by
      ext i; simpa [N, map_sum, map_mul] using congrArg β.symm (congrFun hc i)
    exact β.symm.injective ((Fintype.linearIndependent_iff.mp
      hM_li (fun j ↦ β.symm (c j)) hM0 k).trans (map_zero β.symm).symm)
  obtain ⟨w, hNw⟩ := exists_mulVec_eq_of_linearIndependent_rows hN_li ![1, 1, 0]
  have hconic_w : exampleConic F e (N *ᵥ w) = 0 := by
    rw [exampleConic_mulVec]; change evalQuadraticConic F b w = 0; simp [hb0, evalQuadraticConic]
  rw [hNw] at hconic_w
  simp only [exampleConic_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_one, mul_zero, add_zero] at hconic_w
  exact one_ne_zero hconic_w

/-- The linear codes `exampleC1 F e` and `exampleC2 F e` are not monomially equivalent. -/
theorem not_isMonomialEquivalent_exampleC1_exampleC2 (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) :
    ¬ IsMonomialEquivalent (exampleC1 F e) (exampleC2 F e) :=
  fun h ↦ not_isSemilinearEquivalent_exampleC1_exampleC2 F hF e he h.isSemilinearEquivalent

/-- The linear codes `exampleC1 F e` and `exampleC2 F e` are not equivalent as codes. -/
theorem not_isCodeEquivalent_exampleC1_exampleC2 (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) :
    ¬ IsCodeEquivalent (exampleC1 F e : Set (Fin 8 → F)) (exampleC2 F e : Set (Fin 8 → F)) := by
  classical
  rw [isSemilinearEquivalent_iff_isCodeEquivalent_of_isMDS (isMDS_exampleC1 F hF e he)]
  exact not_isSemilinearEquivalent_exampleC1_exampleC2 F hF e he

/-! ### Non-linear additive MDS $(8, 9^3, 6)_9$ code $C_3$ and non-equivalence -/

/-- The $6 \times 8$ subfield generator matrix over $F$ whose rows span the additive MDS code $C_3$
over $\mathbb{F}_3$ (`main.tex`, lines 382–390). -/
@[expose] def exampleG3Subfield (F : Type*) [Field F] (e : F) : Matrix (Fin 6) (Fin 8) F :=
  Matrix.of ![![1, 0, 0, 1, 1, 1, 1, 1], ![e, 0, 0, e, e, e, e, e],
    ![0, 1, 0, 1, 2 + 2 * e, 2 * e, 2, 1 + 2 * e], ![0, e, 0, e, 2 * e, 1 + e, 1 + 2 * e, 1],
    ![0, 0, 1, 1, e, 2, 1 + e, 2 + e], ![0, 0, e, e, 2 + e, 2 + 2 * e, 2, 2 * e]]

/-- Defining matrix equation for `exampleG3Subfield`. -/
theorem exampleG3Subfield_def (F : Type*) [Field F] (e : F) :
    exampleG3Subfield F e = Matrix.of ![![1, 0, 0, 1, 1, 1, 1, 1], ![e, 0, 0, e, e, e, e, e],
      ![0, 1, 0, 1, 2 + 2 * e, 2 * e, 2, 1 + 2 * e], ![0, e, 0, e, 2 * e, 1 + e, 1 + 2 * e, 1],
      ![0, 0, 1, 1, e, 2, 1 + e, 2 + e], ![0, 0, e, e, 2 + e, 2 + 2 * e, 2, 2 * e]] := rfl

/-- The `i`-th generator row (`i : Fin 6`) of the additive code $C_3$. -/
@[expose] def exampleG3Row (F : Type*) [Field F] (e : F) (i : Fin 6) : Fin 8 → F :=
  (exampleG3Subfield F e).row i

/-- Defining row equation for `exampleG3Row`. -/
theorem exampleG3Row_def (F : Type*) [Field F] (e : F) (i : Fin 6) :
    exampleG3Row F e i = (exampleG3Subfield F e).row i := rfl

/-- Pointwise evaluation of `exampleG3Row`. -/
@[simp] theorem exampleG3Row_apply (F : Type*) [Field F] (e : F) (i : Fin 6) (j : Fin 8) :
    exampleG3Row F e i j = exampleG3Subfield F e i j := rfl

/-- The non-linear additive MDS $(8, 9^3, 6)_9$ code $C_3$ (`main.tex`, lines 380–390), defined
as the additive subgroup generated by the $6$ rows `exampleG3Row F e i`. -/
@[expose] def exampleC3 (F : Type*) [Field F] (e : F) : AdditiveCode F (Fin 8) :=
  AddSubgroup.closure (Set.range (exampleG3Row F e))

/-- Defining subgroup equation for `exampleC3`. -/
theorem exampleC3_def (F : Type*) [Field F] (e : F) :
    exampleC3 F e = AddSubgroup.closure (Set.range (exampleG3Row F e)) := rfl

private lemma map_exampleG3Subfield {K L : Type*} [Field K] [Field L] (σ : K →+* L) (e : K) :
    (exampleG3Subfield K e).map σ = exampleG3Subfield L (σ e) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exampleG3Subfield, map_ofNat]

private def exampleC3Word (F : Type*) [Field F] (e : F) (c : Fin 6 → ZMod 3) : Fin 8 → F :=
  ∑ i : Fin 6, (c i).val • exampleG3Row F e i

private lemma map_exampleC3Word {K L : Type*} [Field K] [Field L] (σ : K →+* L)
    (e : K) (c : Fin 6 → ZMod 3) :
    (fun j ↦ σ (exampleC3Word K e c j)) = exampleC3Word L (σ e) c := by
  ext j
  simp only [exampleC3Word, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : σ (exampleG3Subfield K e i j) = exampleG3Subfield L (σ e) i j := by
    simpa using congrFun (congrFun (map_exampleG3Subfield σ e) i) j
  rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul, map_mul, map_natCast,
    exampleG3Row_apply, exampleG3Row_apply, hij]

private lemma zmod_add_val_nsmul {F : Type*} [Field F] [CharP F 3]
    (a b : ZMod 3) (v : Fin 8 → F) : a.val • v + b.val • v = (a + b).val • v := by
  have h3F : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have h3 : 3 • v = 0 := by ext j; simp [nsmul_eq_mul, h3F]
  have hdiv : a.val + b.val = 3 * ((a.val + b.val) / 3) + (a + b).val := by
    rw [ZMod.val_add]; exact (Nat.div_add_mod (a.val + b.val) 3).symm
  rw [← add_nsmul, hdiv, add_nsmul, mul_nsmul, h3, smul_zero, zero_add]

/-- Membership characterization in `exampleC3 F e`: `u ∈ exampleC3 F e` if and only if `u` is a
$\mathbb{Z}/3\mathbb{Z}$-linear combination of the $6$ generator rows `exampleG3Row F e i`. -/
theorem mem_exampleC3_iff (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (u : Fin 8 → F) :
    u ∈ exampleC3 F e ↔
      ∃ c : Fin 6 → ZMod 3, u = ∑ i : Fin 6, (c i).val • exampleG3Row F e i := by
  have : CharP F 3 := charP_three_of_card_eq_nine F hF
  constructor
  · intro hu
    induction hu using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩; refine ⟨Pi.single i 1, ?_⟩
      rw [Fintype.sum_eq_single i]
      · simp only [Pi.single_eq_same, ZMod.val_one, one_smul]
      · intro k hki; simp [Pi.single_eq_of_ne hki]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨c, rfl⟩; rcases ihy with ⟨d, rfl⟩; refine ⟨c + d, ?_⟩
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ zmod_add_val_nsmul (c i) (d i) (exampleG3Row F e i)
    | neg x _ ihx =>
      rcases ihx with ⟨c, rfl⟩; refine ⟨-c, ?_⟩
      rw [neg_eq_iff_add_eq_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      change (c i).val • exampleG3Row F e i + (-c i).val • exampleG3Row F e i = 0
      rw [zmod_add_val_nsmul, add_neg_cancel, ZMod.val_zero, zero_nsmul]
  · rintro ⟨c, rfl⟩
    exact AddSubgroup.sum_mem (exampleC3 F e) fun i _ ↦
      AddSubgroup.nsmul_mem (exampleC3 F e) (AddSubgroup.subset_closure ⟨i, rfl⟩) _

private def wordF9 (c0 c1 c2 c3 c4 c5 : ZMod 3) (j : Fin 8) : F9 :=
  if j.val = 0 then ⟨c0, c1⟩ else if j.val = 1 then ⟨c2, c3⟩ else if j.val = 2 then ⟨c4, c5⟩
  else if j.val = 3 then ⟨c0 + c2 + c4, c1 + c3 + c5⟩
  else if j.val = 4 then ⟨c0 + 2 * c2 + 2 * c5, c1 + 2 * c2 + 2 * c3 + c4 + c5⟩
  else if j.val = 5 then ⟨c0 + c3 + 2 * c4 + 2 * c5, c1 + 2 * c2 + c3 + 2 * c5⟩
  else if j.val = 6 then ⟨c0 + 2 * c2 + c3 + c4 + 2 * c5, c1 + 2 * c3 + c4⟩
  else ⟨c0 + c2 + c3 + 2 * c4, c1 + 2 * c2 + c4 + 2 * c5⟩

private def rowF9 (i : Fin 6) : Fin 8 → F9 :=
  if i.val = 0 then wordF9 1 0 0 0 0 0 else if i.val = 1 then wordF9 0 1 0 0 0 0
  else if i.val = 2 then wordF9 0 0 1 0 0 0 else if i.val = 3 then wordF9 0 0 0 1 0 0
  else if i.val = 4 then wordF9 0 0 0 0 1 0 else wordF9 0 0 0 0 0 1

private lemma exampleG3Row_F9_eq : exampleG3Row F9 F9.e = rowF9 := by decide
private lemma zmod_val_smul_F9 : ∀ (x : ZMod 3) (y : F9), x.val • y = ⟨x, 0⟩ * y := by decide

private lemma exampleC3Word_F9_eq (c : Fin 6 → ZMod 3) :
    exampleC3Word F9 F9.e c = wordF9 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) := by
  funext j
  simp_rw [exampleC3Word, Finset.sum_apply, Pi.smul_apply, exampleG3Row_F9_eq, zmod_val_smul_F9,
    Fin.sum_univ_six]
  fin_cases j <;> (apply F9.ext <;> simp only [rowF9] <;> norm_num <;>
    simp only [wordF9, F9.add_def, F9.mul_def] <;> norm_num <;> ring)

private lemma exampleC3Word_eq_map_wordF9 (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) (c : Fin 6 → ZMod 3) :
    exampleC3Word F e c = f9RingEquiv F hF e he ∘ wordF9 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) := by
  ext j
  have hmap := congrFun (map_exampleC3Word (f9RingEquiv F hF e he : F9 →+* F) F9.e c) j
  rw [RingEquiv.coe_toRingHom, f9RingEquiv_e, exampleC3Word_F9_eq] at hmap
  exact hmap.symm

private lemma exampleC3Word_injective (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) :
    Function.Injective (exampleC3Word F e) := by
  intro c d hcd
  have hw : wordF9 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) =
      wordF9 (d 0) (d 1) (d 2) (d 3) (d 4) (d 5) := funext fun j ↦
    (f9RingEquiv F hF e he).injective (by
      have hj := congrFun hcd j
      rwa [exampleC3Word_eq_map_wordF9 F hF e he c, exampleC3Word_eq_map_wordF9 F hF e he d] at hj)
  have h0 : (⟨c 0, c 1⟩ : F9) = ⟨d 0, d 1⟩ := congrFun hw 0
  have h1 : (⟨c 2, c 3⟩ : F9) = ⟨d 2, d 3⟩ := congrFun hw 1
  have h2 : (⟨c 4, c 5⟩ : F9) = ⟨d 4, d 5⟩ := congrFun hw 2
  ext i; fin_cases i
  exacts [congrArg F9.a h0, congrArg F9.b h0, congrArg F9.a h1, congrArg F9.b h1,
    congrArg F9.a h2, congrArg F9.b h2]

/-- The additive code `exampleC3 F e` has exact cardinality `9 ^ 3` (`729`). -/
theorem natCard_exampleC3 (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) :
    Nat.card (exampleC3 F e) = 9 ^ 3 := by
  let toC3 : (Fin 6 → ZMod 3) → exampleC3 F e :=
    fun c ↦ ⟨exampleC3Word F e c, (mem_exampleC3_iff F hF e (exampleC3Word F e c)).mpr ⟨c, rfl⟩⟩
  have hbij : Function.Bijective toC3 :=
    ⟨fun c d hcd ↦ exampleC3Word_injective F hF e he (congrArg Subtype.val hcd),
     fun ⟨u, hu⟩ ↦ by obtain ⟨c, rfl⟩ := (mem_exampleC3_iff F hF e u).mp hu; exact ⟨c, rfl⟩⟩
  rw [Nat.card_congr (Equiv.ofBijective toC3 hbij).symm, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  norm_num

private def nzPair (a b : ZMod 3) : ℕ := if a == 0 && b == 0 then 0 else 1
private def nzF9 (x : F9) : ℕ := nzPair x.a x.b
private lemma nzF9_eq : ∀ x : F9, (if x ≠ 0 then 1 else 0) = nzF9 x := by decide

private lemma hammingNorm_wordF9_eq (c0 c1 c2 c3 c4 c5 : ZMod 3) :
    hammingNorm (wordF9 c0 c1 c2 c3 c4 c5) =
      nzPair c0 c1 + nzPair c2 c3 + nzPair c4 c5 +
        nzPair (c0 + c2 + c4) (c1 + c3 + c5) +
        nzPair (c0 + 2 * c2 + 2 * c5) (c1 + 2 * c2 + 2 * c3 + c4 + c5) +
        nzPair (c0 + c3 + 2 * c4 + 2 * c5) (c1 + 2 * c2 + c3 + 2 * c5) +
        nzPair (c0 + 2 * c2 + c3 + c4 + 2 * c5) (c1 + 2 * c3 + c4) +
        nzPair (c0 + c2 + c3 + 2 * c4) (c1 + 2 * c2 + c4 + 2 * c5) := by
  rw [hammingNorm, Finset.card_filter, Fin.sum_univ_eight]; simp only [nzF9_eq]; rfl

private lemma weight_nz_ge_six :
    ∀ c0 c1 c2 c3 c4 c5 : ZMod 3,
      (c0 != 0 || c1 != 0 || c2 != 0 || c3 != 0 || c4 != 0 || c5 != 0) = true →
      6 ≤ nzPair c0 c1 + nzPair c2 c3 + nzPair c4 c5 +
        nzPair (c0 + c2 + c4) (c1 + c3 + c5) +
        nzPair (c0 + 2 * c2 + 2 * c5) (c1 + 2 * c2 + 2 * c3 + c4 + c5) +
        nzPair (c0 + c3 + 2 * c4 + 2 * c5) (c1 + 2 * c2 + c3 + 2 * c5) +
        nzPair (c0 + 2 * c2 + c3 + c4 + 2 * c5) (c1 + 2 * c3 + c4) +
        nzPair (c0 + c2 + c3 + 2 * c4) (c1 + 2 * c2 + c4 + 2 * c5) := by decide

private lemma wordF9_zero_eq_zero : wordF9 0 0 0 0 0 0 = 0 := by decide

private lemma six_le_hammingNorm_exampleC3Word_F9
    (c : Fin 6 → ZMod 3) (hc : exampleC3Word F9 F9.e c ≠ 0) :
    6 ≤ hammingNorm (exampleC3Word F9 F9.e c) := by
  rw [exampleC3Word_F9_eq, hammingNorm_wordF9_eq]
  refine weight_nz_ge_six (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) ?_
  by_contra hfalse
  simp only [Bool.not_eq_true, Bool.or_eq_false_eq_eq_false_and_eq_false, bne_eq_false_iff_eq]
    at hfalse
  rcases hfalse with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
  exact hc (by rw [exampleC3Word_F9_eq, h0, h1, h2, h3, h4, h5, wordF9_zero_eq_zero])

/-- The additive code `exampleC3 F e` has exact minimum Hamming distance `6`. -/
theorem hammingMinDist_exampleC3 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) :
    (exampleC3 F e : Set (Fin 8 → F)).hammingMinDist = 6 := by
  let σ := f9RingEquiv F hF e he
  have hne : exampleC3 F e ≠ ⊥ := fun hbot ↦ by
    have hcard := natCard_exampleC3 F hF e he; rw [hbot] at hcard; simp at hcard
  have hle : (exampleC3 F e : Set (Fin 8 → F)).hammingMinDist ≤ 6 := by
    let u0 : Fin 8 → F := exampleG3Row F e 0
    have hu0_ne : u0 ≠ 0 := fun h0 ↦ by
      have h00 : u0 0 = 0 := congrFun h0 0; simp [u0, exampleG3Row, exampleG3Subfield] at h00
    have hnorm0 : hammingNorm u0 = 6 := by
      have hu0_map : u0 = σ ∘ exampleG3Row F9 F9.e 0 := by
        ext j; have hj := congrFun (congrFun (map_exampleG3Subfield (σ : F9 →+* F) F9.e) 0) j
        rw [RingEquiv.coe_toRingHom, f9RingEquiv_e] at hj; exact hj.symm
      exact hu0_map ▸ (map_hammingNorm (σ : F9 →+* F) (exampleG3Row F9 F9.e 0)).trans (by decide)
    exact hnorm0 ▸ Set.hammingMinDist_le_hammingNorm (exampleC3 F e).zero_mem
      (AddSubgroup.subset_closure ⟨0, rfl⟩) hu0_ne
  have hge : 6 ≤ (exampleC3 F e : Set (Fin 8 → F)).hammingMinDist := by
    rw [Set.le_hammingMinDist_iff_hammingNorm hne]
    rintro u hu hu0; obtain ⟨c, rfl⟩ := (mem_exampleC3_iff F hF e u).mp hu
    have hc_ne : exampleC3Word F9 F9.e c ≠ 0 := fun hc0 ↦ hu0 (by
      ext j; change exampleC3Word F e c j = 0
      rw [exampleC3Word_eq_map_wordF9 F hF e he c, ← exampleC3Word_F9_eq]; simp [hc0])
    have hnorm := map_hammingNorm (σ : F9 →+* F) (exampleC3Word F9 F9.e c)
    simp only [RingEquiv.coe_toRingHom] at hnorm
    change 6 ≤ hammingNorm (exampleC3Word F e c)
    rw [exampleC3Word_eq_map_wordF9 F hF e he c, ← exampleC3Word_F9_eq, hnorm]
    exact six_le_hammingNorm_exampleC3Word_F9 c hc_ne
  exact le_antisymm hle hge

/-- The additive code `exampleC3 F e` is an additive MDS $(8, 9^3, 6)_9$ code (`IsAdditiveMDS`). -/
theorem isAdditiveMDS_exampleC3 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) :
    IsAdditiveMDS (exampleC3 F e) := by
  rw [isAdditiveMDS_def, hammingMinDist_exampleC3 F hF e he, natCard_exampleC3 F hF e he,
    hF, Fintype.card_fin]; decide

/-- The additive code `exampleC3 F e` is not closed under scalar multiplication by `F`
(specifically, `e • exampleG3Row F e 2 ∉ exampleC3 F e`). -/
theorem exists_mem_exampleC3_smul_notMem (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) :
    ∃ u ∈ exampleC3 F e, ∃ c : F, c • u ∉ exampleC3 F e := by
  refine ⟨exampleG3Row F e 2, AddSubgroup.subset_closure ⟨2, rfl⟩, e, fun hmem ↦ ?_⟩
  obtain ⟨c, hc⟩ := (mem_exampleC3_iff F hF e (e • exampleG3Row F e 2)).mp hmem
  let σ := f9RingEquiv F hF e he
  have he_eq : σ F9.e = e := f9RingEquiv_e F hF e he
  have hpull : ∀ j : Fin 8,
      F9.e * exampleG3Row F9 F9.e 2 j = wordF9 (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) j := by
    intro j; have hj : (e • exampleG3Row F e 2) j = exampleC3Word F e c j := congrFun hc j
    rw [exampleC3Word_eq_map_wordF9 F hF e he c] at hj
    have hij := congrFun (congrFun (map_exampleG3Subfield (σ : F9 →+* F) F9.e) 2) j
    simp only [RingEquiv.coe_toRingHom, he_eq, Matrix.map_apply, ← exampleG3Row_apply] at hij
    exact σ.injective (by rw [map_mul, he_eq, hij]; exact hj)
  have h0 : (⟨c 0, c 1⟩ : F9) = 0 := (hpull 0).symm.trans (by decide)
  have h1 : (⟨c 2, c 3⟩ : F9) = ⟨0, 1⟩ := (hpull 1).symm.trans (by decide)
  have h2 : (⟨c 4, c 5⟩ : F9) = 0 := (hpull 2).symm.trans (by decide)
  obtain ⟨hc0, hc1⟩ : c 0 = 0 ∧ c 1 = 0 := ⟨congrArg F9.a h0, congrArg F9.b h0⟩
  obtain ⟨hc2, hc3⟩ : c 2 = 0 ∧ c 3 = 1 := ⟨congrArg F9.a h1, congrArg F9.b h1⟩
  obtain ⟨hc4, hc5⟩ : c 4 = 0 ∧ c 5 = 0 := ⟨congrArg F9.a h2, congrArg F9.b h2⟩
  have h4 := hpull 4; rw [hc0, hc1, hc2, hc3, hc4, hc5] at h4; exact absurd h4 (by decide)

/-- The additive code `exampleC3 F e` is not semilinearly equivalent to any linear code over `F`. -/
theorem not_isSemilinearEquivalent_linear_exampleC3 (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) (L : LinearCode F (Fin 8)) :
    ¬ ∃ (σ : F ≃+* F) (u : Fin 8 → Fˣ) (α : Equiv.Perm (Fin 8)),
      (semilinearMonomialEquiv u α σ : (Fin 8 → F) → (Fin 8 → F)) ''
        (L : Set (Fin 8 → F)) = (exampleC3 F e : Set (Fin 8 → F)) := by
  rintro ⟨σ, u, α, himg⟩
  obtain ⟨w, hw, c, hcw⟩ := exists_mem_exampleC3_smul_notMem F hF e he
  let φ := semilinearMonomialEquiv u α σ
  have hw_map : w ∈ L.map φ.toLinearMap := by
    rw [← SetLike.mem_coe, Submodule.map_coe, LinearEquiv.coe_toLinearMap, himg]; exact hw
  have hcw' : c • w ∈ (L.map φ.toLinearMap : Set (Fin 8 → F)) :=
    (L.map φ.toLinearMap).smul_mem c hw_map
  rw [Submodule.map_coe, LinearEquiv.coe_toLinearMap, himg] at hcw'
  exact hcw hcw'

private lemma eq_div_mul_of_hammingMinDist_eq_six {F : Type*} [Field F] [DecidableEq F]
    {L : LinearCode F (Fin 8)} (hmin : (L : Set (Fin 8 → F)).hammingMinDist = 6)
    {i₁ i₂ r : Fin 8} (h12 : i₁ ≠ i₂) (h1r : i₁ ≠ r) (h2r : i₂ ≠ r)
    {w₁ w₂ : Fin 8 → F} (hw₁ : w₁ ∈ L) (hw₂ : w₂ ∈ L)
    (hw₁1 : w₁ i₁ = 0) (hw₁2 : w₁ i₂ = 0) (hw₁r : w₁ r ≠ 0)
    (hw₂1 : w₂ i₁ = 0) (hw₂2 : w₂ i₂ = 0) (s : Fin 8) :
    w₂ s = (w₂ r / w₁ r) * w₁ s := by
  let c : F := w₂ r / w₁ r
  let z : Fin 8 → F := w₂ - c • w₁
  have hz_zero : z = 0 := by
    by_contra hz0
    have hsub : Finset.univ.filter (fun k : Fin 8 ↦ z k ≠ 0) ⊆
        ({i₁, i₂, r} : Finset (Fin 8))ᶜ := by
      intro k hk; rw [Finset.mem_filter] at hk
      rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl | rfl)
      · exact hk.2 (by simp [z, hw₂1, hw₁1])
      · exact hk.2 (by simp [z, hw₂2, hw₁2])
      · exact hk.2 (by simp [z, c, div_mul_cancel₀ _ hw₁r])
    have hcard_triple : ({i₁, i₂, r} : Finset (Fin 8)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h2r]; simp [h12, h1r]
    have hnorm_le : hammingNorm z ≤ 5 := by
      have hle := Finset.card_le_card hsub
      rw [Finset.card_compl, Fintype.card_fin, hcard_triple] at hle; simpa [hammingNorm] using hle
    have hmin_le : 6 ≤ hammingNorm z := by
      rw [← hmin]
      exact Set.hammingMinDist_le_hammingNorm L.zero_mem (L.sub_mem hw₂ (L.smul_mem c hw₁)) hz0
    omega
  exact sub_eq_zero.mp (congrFun hz_zero s)

private def cU1 : Fin 6 → ZMod 3 := ![0, 1, 0, 1, 0, 0]
private def cV1 : Fin 6 → ZMod 3 := ![0, 1, 0, 1, 0, 1]
private def cU2 : Fin 6 → ZMod 3 := ![1, 2, 1, 1, 0, 0]
private def cV2 : Fin 6 → ZMod 3 := ![1, 2, 1, 0, 1, 1]

private lemma witness_F9_props :
    wordF9 0 1 0 1 0 0 0 ≠ 0 ∧ wordF9 0 1 0 1 0 0 2 = 0 ∧ wordF9 0 1 0 1 0 0 4 = 0 ∧
    wordF9 1 2 1 1 0 0 2 = 0 ∧ wordF9 1 2 1 1 0 0 4 = 0 ∧
    wordF9 0 1 0 1 0 1 3 = 0 ∧ wordF9 0 1 0 1 0 1 6 = 0 ∧
    wordF9 1 2 1 0 1 1 3 = 0 ∧ wordF9 1 2 1 0 1 1 6 = 0 ∧
    wordF9 0 1 0 1 0 0 0 = wordF9 0 1 0 1 0 1 0 ∧
    wordF9 0 1 0 1 0 0 1 = wordF9 0 1 0 1 0 1 1 ∧
    wordF9 1 2 1 1 0 0 0 = wordF9 1 2 1 0 1 1 0 ∧
    wordF9 1 2 1 1 0 0 1 ≠ wordF9 1 2 1 0 1 1 1 := by decide

private lemma exists_exampleC3_codewords_for_non_linear (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) :
    ∃ u₁ u₂ v₁ v₂ : Fin 8 → F,
      u₁ ∈ exampleC3 F e ∧ u₂ ∈ exampleC3 F e ∧ v₁ ∈ exampleC3 F e ∧ v₂ ∈ exampleC3 F e ∧
      u₁ 0 ≠ 0 ∧ u₁ 2 = 0 ∧ u₁ 4 = 0 ∧ u₂ 2 = 0 ∧ u₂ 4 = 0 ∧
      v₁ 3 = 0 ∧ v₁ 6 = 0 ∧ v₂ 3 = 0 ∧ v₂ 6 = 0 ∧
      u₁ 0 = v₁ 0 ∧ u₁ 1 = v₁ 1 ∧ u₂ 0 = v₂ 0 ∧ u₂ 1 ≠ v₂ 1 := by
  let φ := f9RingEquiv F hF e he
  rcases witness_F9_props with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  have hz : ∀ {x : F9}, x = 0 → φ x = 0 := fun h ↦ h ▸ map_zero φ
  refine ⟨exampleC3Word F e cU1, exampleC3Word F e cU2, exampleC3Word F e cV1,
    exampleC3Word F e cV2, (mem_exampleC3_iff F hF e _).mpr ⟨cU1, rfl⟩,
    (mem_exampleC3_iff F hF e _).mpr ⟨cU2, rfl⟩, (mem_exampleC3_iff F hF e _).mpr ⟨cV1, rfl⟩,
    (mem_exampleC3_iff F hF e _).mpr ⟨cV2, rfl⟩, ?_⟩
  simp only [exampleC3Word_eq_map_wordF9 F hF e he, Function.comp_apply]
  exact ⟨(map_ne_zero_iff φ φ.injective).mpr h1, hz h2, hz h3, hz h4, hz h5, hz h6, hz h7,
    hz h8, hz h9, congrArg φ h10, congrArg φ h11, congrArg φ h12, fun h ↦ h13 (φ.injective h)⟩

/-- The additive code `exampleC3 F e` is not equivalent as a code (`IsCodeEquivalent`) to any
linear code `L : LinearCode F (Fin 8)`. -/
theorem not_isCodeEquivalent_linear_exampleC3 (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) (L : LinearCode F (Fin 8)) :
    ¬ IsCodeEquivalent (L : Set (Fin 8 → F)) (exampleC3 F e : Set (Fin 8 → F)) := by
  classical
  intro hce
  have hminL := hce.hammingMinDist_eq.trans (hammingMinDist_exampleC3 F hF e he)
  rcases isCodeEquivalent_iff.mp hce with ⟨α, σ, hα⟩
  have h0_mem : codeEquivMap α σ 0 ∈ (exampleC3 F e : Set (Fin 8 → F)) :=
    hα ▸ Set.mem_image_of_mem _ L.zero_mem
  have hpull : ∀ y ∈ exampleC3 F e, ∃ w ∈ L, ∀ i : Fin 8, shiftPerm (σ i) (w (α i)) = y i := by
    intro y hy
    have hy' : y + codeEquivMap α σ 0 ∈ (exampleC3 F e : Set (Fin 8 → F)) :=
      (exampleC3 F e).add_mem hy h0_mem
    rw [← hα] at hy'; rcases hy' with ⟨w, hwL, hw_eq⟩
    refine ⟨w, hwL, fun i ↦ ?_⟩
    have hi := congrFun hw_eq i
    simp only [Pi.add_apply, codeEquivMap_apply, Pi.zero_apply] at hi
    rw [shiftPerm_apply, hi, add_sub_cancel_right]
  obtain ⟨u₁, u₂, v₁, v₂, hu₁, hu₂, hv₁, hv₂, hu1_0_ne, hu1_2, hu1_4, hu2_2, hu2_4,
    hv1_3, hv1_6, hv2_3, hv2_6, huv1_0, huv1_1, huv2_0, huv2_1⟩ :=
    exists_exampleC3_codewords_for_non_linear F hF e he
  obtain ⟨w₁, hw₁L, hw₁_eq⟩ := hpull u₁ hu₁; obtain ⟨w₁', hw₁'L, hw₁'_eq⟩ := hpull v₁ hv₁
  obtain ⟨w₂, hw₂L, hw₂_eq⟩ := hpull u₂ hu₂; obtain ⟨w₂', hw₂'L, hw₂'_eq⟩ := hpull v₂ hv₂
  have hz : ∀ {w y : Fin 8 → F},
      (∀ i, shiftPerm (σ i) (w (α i)) = y i) → ∀ i, y i = 0 → w (α i) = 0 :=
    fun hw i hy ↦ (shiftPerm_eq_zero_iff (σ i)).mp ((hw i).trans hy)
  have heq : ∀ {w w' y y' : Fin 8 → F}, (∀ i, shiftPerm (σ i) (w (α i)) = y i) →
      (∀ i, shiftPerm (σ i) (w' (α i)) = y' i) → ∀ i, y i = y' i → w (α i) = w' (α i) :=
    fun hw hw' i hyy ↦ injective_shiftPerm (σ i) ((hw i).trans (hyy.trans (hw' i).symm))
  have hw1_0_ne : w₁ (α 0) ≠ 0 :=
    fun h ↦ hu1_0_ne ((hw₁_eq 0).symm.trans (by rw [h, shiftPerm_zero]))
  have hww1_0 := heq hw₁_eq hw₁'_eq 0 huv1_0
  have hinj : ∀ a b : Fin 8, a ≠ b → α a ≠ α b := fun a b hab h ↦ hab (α.injective h)
  have hrel1 := eq_div_mul_of_hammingMinDist_eq_six hminL (hinj 2 4 (by decide))
    (hinj 2 0 (by decide)) (hinj 4 0 (by decide)) hw₁L hw₂L (hz hw₁_eq 2 hu1_2)
    (hz hw₁_eq 4 hu1_4) hw1_0_ne (hz hw₂_eq 2 hu2_2) (hz hw₂_eq 4 hu2_4) (α 1)
  have hrel2 := eq_div_mul_of_hammingMinDist_eq_six hminL (hinj 3 6 (by decide))
    (hinj 3 0 (by decide)) (hinj 6 0 (by decide)) hw₁'L hw₂'L (hz hw₁'_eq 3 hv1_3)
    (hz hw₁'_eq 6 hv1_6) (hww1_0 ▸ hw1_0_ne) (hz hw₂'_eq 3 hv2_3) (hz hw₂'_eq 6 hv2_6) (α 1)
  have hww2_1 : w₂ (α 1) = w₂' (α 1) := by
    rw [hrel1, hrel2, heq hw₂_eq hw₂'_eq 0 huv2_0, hww1_0, heq hw₁_eq hw₁'_eq 1 huv1_1]
  exact huv2_1 ((hw₂_eq 1).symm.trans (by rw [hww2_1, hw₂'_eq 1]))

/-- `exampleC1 F e` and `exampleC3 F e` are not equivalent as codes (`IsCodeEquivalent`). -/
theorem not_isCodeEquivalent_exampleC1_exampleC3 (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) :
    ¬ IsCodeEquivalent (exampleC1 F e : Set (Fin 8 → F)) (exampleC3 F e : Set (Fin 8 → F)) :=
  not_isCodeEquivalent_linear_exampleC3 F hF e he (exampleC1 F e)

/-- `exampleC2 F e` and `exampleC3 F e` are not equivalent as codes (`IsCodeEquivalent`). -/
theorem not_isCodeEquivalent_exampleC2_exampleC3 (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) :
    ¬ IsCodeEquivalent (exampleC2 F e : Set (Fin 8 → F)) (exampleC3 F e : Set (Fin 8 → F)) :=
  not_isCodeEquivalent_linear_exampleC3 F hF e he (exampleC2 F e)

/-- The underlying additive code of `exampleC1 F e` and `exampleC3 F e` are not additively
equivalent (`TauCeti.AdditiveCode.IsAdditiveEquivalent`). -/
theorem not_isAdditivelyEquivalent_exampleC1_exampleC3 (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) :
    ¬ AdditiveCode.IsAdditiveEquivalent (exampleC1 F e).toAddSubgroup (exampleC3 F e) :=
  fun h ↦ not_isCodeEquivalent_exampleC1_exampleC3 F hF e he
    (isCodeEquivalent_of_isAdditivelyEquivalent h)

/-- The underlying additive code of `exampleC2 F e` and `exampleC3 F e` are not additively
equivalent (`TauCeti.AdditiveCode.IsAdditiveEquivalent`). -/
theorem not_isAdditivelyEquivalent_exampleC2_exampleC3 (F : Type*) [Field F] [Fintype F]
    (hF : Fintype.card F = 9) (e : F) (he : e ^ 2 = e + 1) :
    ¬ AdditiveCode.IsAdditiveEquivalent (exampleC2 F e).toAddSubgroup (exampleC3 F e) :=
  fun h ↦ not_isCodeEquivalent_exampleC2_exampleC3 F hF e he
    (isCodeEquivalent_of_isAdditivelyEquivalent h)

/-! ### Canonical `GaloisField 3 2` instantiation of Example 5 -/

section GaloisField32

/-- Local finiteness instance for `GaloisField 3 2` used in `example5_gf9`. -/
noncomputable local instance instFintypeGaloisField32 : Fintype (GaloisField 3 2) :=
  Fintype.ofFinite (GaloisField 3 2)

/-- Local decidable equality instance for `GaloisField 3 2` used in `example5_gf9`. -/
noncomputable local instance instDecidableEqGaloisField32 : DecidableEq (GaloisField 3 2) :=
  Classical.decEq (GaloisField 3 2)

/-- Complete instantiation of Example 5 (`main.tex`, lines 360–395) on the canonical finite field
`GaloisField 3 2`. -/
theorem example5_gf9 :
    ∃ e : GaloisField 3 2,
      e ^ 2 = e + 1 ∧ e ^ 8 = 1 ∧ (∀ k : ℕ, 1 ≤ k → k < 8 → e ^ k ≠ 1) ∧
      TauCeti.IsMDS (exampleC1 (GaloisField 3 2) e) ∧
      (exampleC1 (GaloisField 3 2) e : Set (Fin 8 → GaloisField 3 2)).hammingMinDist = 6 ∧
      TauCeti.IsMDS (exampleC2 (GaloisField 3 2) e) ∧
      (exampleC2 (GaloisField 3 2) e : Set (Fin 8 → GaloisField 3 2)).hammingMinDist = 6 ∧
      (∀ i : Fin 8,
        exampleConic (GaloisField 3 2) e ((exampleG2 (GaloisField 3 2) e).col i) = 0) ∧
      exampleConic (GaloisField 3 2) e ((exampleG2Printed (GaloisField 3 2) e).col 3) = e ^ 6 ∧
      ¬ IsSemilinearEquivalent (exampleC1 (GaloisField 3 2) e) (exampleC2 (GaloisField 3 2) e) ∧
      ¬ IsCodeEquivalent
        (exampleC1 (GaloisField 3 2) e : Set (Fin 8 → GaloisField 3 2))
        (exampleC2 (GaloisField 3 2) e : Set (Fin 8 → GaloisField 3 2)) ∧
      Nat.card (exampleC3 (GaloisField 3 2) e) = 9 ^ 3 ∧
      (exampleC3 (GaloisField 3 2) e : Set (Fin 8 → GaloisField 3 2)).hammingMinDist = 6 ∧
      IsAdditiveMDS (exampleC3 (GaloisField 3 2) e) ∧
      (∀ L : LinearCode (GaloisField 3 2) (Fin 8),
        ¬ IsCodeEquivalent
          (L : Set (Fin 8 → GaloisField 3 2))
          (exampleC3 (GaloisField 3 2) e : Set (Fin 8 → GaloisField 3 2))) ∧
      ¬ AdditiveCode.IsAdditiveEquivalent
        (exampleC1 (GaloisField 3 2) e).toAddSubgroup (exampleC3 (GaloisField 3 2) e) ∧
      ¬ AdditiveCode.IsAdditiveEquivalent
        (exampleC2 (GaloisField 3 2) e).toAddSubgroup (exampleC3 (GaloisField 3 2) e) := by
  have hF : Fintype.card (GaloisField 3 2) = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]; norm_num
  obtain ⟨e, he⟩ := exists_root_sq_eq_add_one_gf9
  let K := GaloisField 3 2
  exact ⟨e, he, e_pow_eight K hF e he, e_pow_ne_one K hF e he, isMDS_exampleC1 K hF e he,
    hammingMinDist_exampleC1 K hF e he, isMDS_exampleC2 K hF e he,
      hammingMinDist_exampleC2 K hF e he,
    exampleConic_col_exampleG2 K hF e he, exampleConic_col_three_exampleG2Printed K hF e he,
    not_isSemilinearEquivalent_exampleC1_exampleC2 K hF e he,
    not_isCodeEquivalent_exampleC1_exampleC2 K hF e he, natCard_exampleC3 K hF e he,
    hammingMinDist_exampleC3 K hF e he, isAdditiveMDS_exampleC3 K hF e he,
    not_isCodeEquivalent_linear_exampleC3 K hF e he,
    not_isAdditivelyEquivalent_exampleC1_exampleC3 K hF e he,
    not_isAdditivelyEquivalent_exampleC2_exampleC3 K hF e he⟩

end GaloisField32

end Papers.arxiv_2107_07912

end
