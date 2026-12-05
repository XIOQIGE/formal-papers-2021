module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqing Jiang, Xin Wang, "Lower bound for
   the T count via unitary stabilizer nullity", arXiv:2103.09999 (v2),
   https://arxiv.org/abs/2103.09999, DOI: https://doi.org/10.1103/PhysRevApplied.19.034052.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_09999.ExplicitUnitary

/-!
# Entangled Ancillas, the Transpose Trick, and Auxiliary-System Stabilizer Nullity

Formalization of Section 4.4, the maximally entangled versus product-Clifford comparison in
Appendix C.1, Appendix C.3, and Appendix D of Jiaqing Jiang and Xin Wang, "Lower bound for the T
count via unitary stabilizer nullity", `arXiv:2103.09999v2`:

1. **Transpose trick and maximally entangled state characterization**:
   $(M \otimes I_{2^n})|\Phi^+\rangle_n = (I_{2^n} \otimes M^T)|\Phi^+\rangle_n$, exact identity
   $v(U) = v_s((I_{2^n} \otimes U)|\Phi^+\rangle_n)$, and Clifford preparation of
   $|\Phi^+\rangle_n$.
2. **Dominance and strict advantage of maximally entangled ancillas**:
   $v_s((I_{2^n} \otimes U)|\Phi^+\rangle_n) \ge \sup_{C \in \mathcal{C}_n}
   v_s(U C|0\rangle^{\otimes n})$ (and over the stabilizer-state subtype), strict separation for
   $n \ge 3$ via $C^{n-1}Z\, H^{\otimes n}\, C^{n-1}Z$ and for all $n > 0$ via
   $(T H T)^{\otimes n}$, and strict dominance over every product Clifford preparation
   $(I_{2^n} \otimes C)|0\rangle^{\otimes 2n}$.
3. **Monotonicity in ancilla dimension and optimality across all ancilla sizes**:
   monotonicity of
   $\sup_{C \in \mathcal{C}_{d+n}} v_s((I_{2^d} \otimes U) C|0\rangle^{\otimes (d+n)})$
   for $d' \le d$, and exact equality with $v(U)$ when maximizing over all $d \in \mathbb{N}^+$
   and $(d + n)$-qubit stabilizer states.

## Main declarations

- `Papers.arxiv_2103_09999.transpose_trick`,
  `Papers.arxiv_2103_09999.unitaryStabilizerNullity_eq_stateStabilizerNullity_maxEntangled`,
  `Papers.arxiv_2103_09999.ketZero_add`,
  `Papers.arxiv_2103_09999.isStabilizerState_maxEntangledState`:
  transpose trick, maximally entangled realization of unitary stabilizer nullity, and stabilizer
  state property of $|\Phi^+\rangle_n$.
- `Papers.arxiv_2103_09999.stateStabilizerNullity_maxEntangled_ge`,
  `Papers.arxiv_2103_09999.stateStabilizerNullity_maxEntangled_ge_iSup_subtype`,
  `Papers.arxiv_2103_09999.exists_stateStabilizerNullity_maxEntangled_strict`,
  `Papers.arxiv_2103_09999.exists_stateStabilizerNullity_maxEntangled_strict_of_pos`,
  `Papers.arxiv_2103_09999.exists_stateStabilizerNullity_maxEntangled_gt_iSup_subtype_of_pos`,
  `Papers.arxiv_2103_09999.exists_unitary_maxEntangled_gt_product_clifford`:
  dominance and strict advantage of maximally entangled ancillas over unassisted and
  product-Clifford preparations.
- `Papers.arxiv_2103_09999.iSup_stateStabilizerNullity_aux_mono`,
  `Papers.arxiv_2103_09999.unitaryStabilizerNullity_eq_iSup_aux`,
  `Papers.arxiv_2103_09999.unitaryStabilizerNullity_eq_iSup_aux_subtype`:
  ancilla-dimension monotonicity and exact supremum characterization over $d \in \mathbb{N}^+$.

## Source correspondence

- `final-version-0202.tex`
  (`arXiv:2103.09999v2`, Section 4.4 and Appendices C.1,
  C.3, and D):
  - Section 4.4, ``:
    `unitaryStabilizerNullity_eq_stateStabilizerNullity_maxEntangled`,
    `isStabilizerState_maxEntangledState`, `ketZero_add`.
  - Section 4.4, ``, ``:
    `stateStabilizerNullity_maxEntangled_ge`,
    `stateStabilizerNullity_maxEntangled_ge_iSup_subtype`,
    `exists_stateStabilizerNullity_maxEntangled_strict`,
    `exists_stateStabilizerNullity_maxEntangled_strict_of_pos`,
    `exists_stateStabilizerNullity_maxEntangled_gt_iSup_subtype_of_pos`.
  - Section 4.4, ``:
    `unitaryStabilizerNullity_eq_iSup_aux`,
    `unitaryStabilizerNullity_eq_iSup_aux_subtype`.
  - Appendix C.1, `` (product-Clifford strict inequality):
    `exists_unitary_maxEntangled_gt_product_clifford`.
  - Appendix C.3, ``:
    `iSup_stateStabilizerNullity_aux_mono`.
  - Appendix D, ``:
    `transpose_trick`.

-/

public section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
open PaperLib PaperLib.QuantumInformation

namespace Papers.arxiv_2103_09999

section TransposeTrickAndMaxEntangled

/-- The transpose trick on the $2n$-qubit maximally entangled state:
$(M \otimes I_{2^n})|\Phi^+\rangle_n = (I_{2^n} \otimes M^T)|\Phi^+\rangle_n$ for every $n$-qubit
complex matrix `M`. -/
theorem transpose_trick {n : ℕ} (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    matAction (tensorMat M 1) (maxEntangledState n) =
      matAction (tensorMat 1 Mᵀ) (maxEntangledState n) := by
  ext z
  let a : Fin n → Bool := fun i ↦ z (Fin.castAdd n i)
  let b : Fin n → Bool := fun j ↦ z (Fin.natAdd n j)
  have hz : z = Fin.append a b := funext fun k ↦
    Fin.addCases (fun i ↦ by rw [Fin.append_left]) (fun j ↦ by rw [Fin.append_right]) k
  conv_lhs => rw [hz]
  conv_rhs => rw [hz]
  rw [matAction_apply, matAction_apply,
    Finset.sum_eq_single (Fin.append b b), Finset.sum_eq_single (Fin.append a a)]
  · simp only [tensorMat_apply, maxEntangledState_apply, Matrix.one_apply, Matrix.transpose_apply,
      show (fun i ↦ Fin.append a b (Fin.castAdd n i)) = a from funext (Fin.append_left a b),
      show (fun j ↦ Fin.append a b (Fin.natAdd n j)) = b from funext (Fin.append_right a b),
      show (fun i ↦ Fin.append b b (Fin.castAdd n i)) = b from funext (Fin.append_left b b),
      show (fun j ↦ Fin.append b b (Fin.natAdd n j)) = b from funext (Fin.append_right b b),
      show (fun i ↦ Fin.append a a (Fin.castAdd n i)) = a from funext (Fin.append_left a a),
      show (fun j ↦ Fin.append a a (Fin.natAdd n j)) = a from funext (Fin.append_right a a),
      ↓reduceIte, mul_one, one_mul]
  · intro w _ hw
    by_cases h12 : (fun i ↦ w (Fin.castAdd n i)) = (fun j ↦ w (Fin.natAdd n j))
    · have hne : a ≠ fun i ↦ w (Fin.castAdd n i) := fun ha ↦ hw <| funext fun k ↦
        Fin.addCases (fun i ↦ by rw [Fin.append_left]; exact (congrFun ha i).symm)
          (fun j ↦ by
            rw [Fin.append_right]; exact ((congrFun ha j).trans (congrFun h12 j)).symm) k
      rw [tensorMat_apply, Matrix.one_apply,
        show (fun i ↦ Fin.append a b (Fin.castAdd n i)) = a from funext (Fin.append_left a b),
        ite_eq_right hne, zero_mul, zero_mul]
    · rw [maxEntangledState_apply, ite_eq_right h12, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro w _ hw
    by_cases h12 : (fun i ↦ w (Fin.castAdd n i)) = (fun j ↦ w (Fin.natAdd n j))
    · have hne : b ≠ fun j ↦ w (Fin.natAdd n j) := fun hb ↦ hw <| funext fun k ↦
        Fin.addCases
          (fun i ↦ by
            rw [Fin.append_left]; exact ((congrFun hb i).trans (congrFun h12 i).symm).symm)
          (fun j ↦ by rw [Fin.append_right]; exact (congrFun hb j).symm) k
      rw [tensorMat_apply, Matrix.one_apply,
        show (fun j ↦ Fin.append a b (Fin.natAdd n j)) = b from funext (Fin.append_right a b),
        ite_eq_right hne, mul_zero, zero_mul]
    · rw [maxEntangledState_apply, ite_eq_right h12, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma inner_maxEntangledState_tensorMat_one {n : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ⟪maxEntangledState n, matAction (tensorMat 1 A) (maxEntangledState n)⟫_ℂ =
      ((2 : ℂ)⁻¹ ^ n) * A.trace := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    ← Equiv.sum_comp (splitBitEquiv n n).symm, Fintype.sum_prod_type]
  have hterm (x y : Fin n → Bool) :
      (matAction (tensorMat 1 A) (maxEntangledState n)).ofLp
          ((splitBitEquiv n n).symm (x, y)) *
        star ((maxEntangledState n).ofLp ((splitBitEquiv n n).symm (x, y))) =
      if x = y then ((2 : ℂ)⁻¹ ^ n) * A x x else 0 := by
    rw [maxEntangledState_apply, matAction_apply]
    have h1 : (fun i ↦ (splitBitEquiv n n).symm (x, y) (Fin.castAdd n i)) = x :=
      funext (Fin.append_left x y)
    have h2 : (fun j ↦ (splitBitEquiv n n).symm (x, y) (Fin.natAdd n j)) = y :=
      funext (Fin.append_right x y)
    rw [h1, h2]
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left rfl, Finset.sum_eq_single (Fin.append x x)]
      · simp only [tensorMat_apply, maxEntangledState_apply, Matrix.one_apply, h1, h2,
          show (fun i ↦ Fin.append x x (Fin.castAdd n i)) = x from funext (Fin.append_left x x),
          show (fun j ↦ Fin.append x x (Fin.natAdd n j)) = x from funext (Fin.append_right x x),
          ↓reduceIte, one_mul]
        have hstar : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n := by
          rw [star_pow, star_inv₀, Complex.star_def, Complex.conj_ofReal]
        have hinv2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n =
            (2 : ℂ)⁻¹ ^ n := by
          rw [← mul_pow, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
          norm_num
        calc (A x x * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n) * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n)
            = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n) * A x x := by
              rw [hstar]; ring
          _ = (2 : ℂ)⁻¹ ^ n * A x x := by rw [hinv2]
      · intro w _ hw
        by_cases h12 : (fun i ↦ w (Fin.castAdd n i)) = (fun j ↦ w (Fin.natAdd n j))
        · have hne : x ≠ fun i ↦ w (Fin.castAdd n i) := fun hx ↦ hw <| funext fun k ↦
            Fin.addCases (fun i ↦ by rw [Fin.append_left]; exact (congrFun hx i).symm)
              (fun j ↦ by
                rw [Fin.append_right]; exact ((congrFun hx j).trans (congrFun h12 j)).symm) k
          rw [tensorMat_apply, Matrix.one_apply, h1, ite_eq_right hne, zero_mul, zero_mul]
        · rw [maxEntangledState_apply, ite_eq_right h12, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · rw [ite_eq_right hxy, star_zero, mul_zero]
      exact (ite_eq_right hxy).symm
  simp_rw [Pi.star_apply, hterm, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply]

private lemma statePauliFun_matAction_tensorMat_maxEntangled {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (u v : Fin n → Fin 4) :
    statePauliFun (matAction (tensorMat 1 U.1) (maxEntangledState n)) (Fin.append u v) =
      (-1 : ℝ) ^ pauliYCount u * unitaryPauliFun U.1 v u := by
  have hmul_mat :
      tensorMat (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) U.1ᴴ *
        tensorMat (pauliStringMat u) (pauliStringMat v) *
        tensorMat (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) U.1 =
      tensorMat 1 (U.1ᴴ * pauliStringMat v * U.1) * tensorMat (pauliStringMat u) 1 := by
    rw [tensorMat_mul, tensorMat_mul, tensorMat_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one]
  rw [statePauliFun_eq_re_inner, pauliStringMat_append, inner_matAction_left,
    tensorMat_conjTranspose, Matrix.conjTranspose_one, ← LinearMap.comp_apply,
    ← LinearMap.comp_apply, ← matAction_mul, ← matAction_mul, hmul_mat, matAction_mul,
    LinearMap.comp_apply, transpose_trick, pauliStringMat_transpose]
  have hsmul :
      matAction (tensorMat (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
          (((-1 : ℂ) ^ pauliYCount u) • pauliStringMat u)) (maxEntangledState n) =
        ((-1 : ℂ) ^ pauliYCount u) •
          matAction (tensorMat 1 (pauliStringMat u)) (maxEntangledState n) := by
    ext z
    simp [matAction_apply, tensorMat_apply, Finset.mul_sum, mul_assoc, mul_left_comm]
  rw [hsmul, map_smul, ← LinearMap.comp_apply, ← matAction_mul, tensorMat_mul, Matrix.one_mul,
    inner_smul_right, inner_maxEntangledState_tensorMat_one, unitaryPauliFun_def]
  have htr : (U.1ᴴ * pauliStringMat v * U.1 * pauliStringMat u).trace =
      (pauliStringMat v * U.1 * pauliStringMat u * U.1ᴴ).trace := by
    have hcyc : ((U.1ᴴ) * (pauliStringMat v * U.1 * pauliStringMat u)).trace =
        ((pauliStringMat v * U.1 * pauliStringMat u) * U.1ᴴ).trace :=
      Matrix.trace_mul_comm _ _
    simpa only [mul_assoc] using hcyc
  have hcast : (-1 : ℂ) ^ pauliYCount u = (((-1 : ℝ) ^ pauliYCount u : ℝ) : ℂ) := by
    push_cast; rfl
  rw [htr, inv_pow, ← div_eq_inv_mul, hcast, Complex.re_ofReal_mul]

/-- For every $n$-qubit unitary $U$, its unitary stabilizer nullity $v(U)$ equals the state
stabilizer nullity $v_s((I_{2^n} \otimes U)|\Phi^+\rangle_n)$ of its action on half of the
$2n$-qubit maximally entangled state. -/
theorem unitaryStabilizerNullity_eq_stateStabilizerNullity_maxEntangled {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryStabilizerNullity U.1 =
      stateStabilizerNullity (matAction (tensorMat 1 U.1) (maxEntangledState n)) := by
  let S_st := Finset.univ.filter fun w : Fin (n + n) → Fin 4 ↦
    statePauliFun (matAction (tensorMat 1 U.1) (maxEntangledState n)) w = 1 ∨
      statePauliFun (matAction (tensorMat 1 U.1) (maxEntangledState n)) w = -1
  let S_u := Finset.univ.filter fun p : (Fin n → Fin 4) × (Fin n → Fin 4) ↦
    unitaryPauliFun U.1 p.1 p.2 = 1 ∨ unitaryPauliFun U.1 p.1 p.2 = -1
  let e : S_st ≃ S_u :=
    { toFun := fun w ↦ by
        let u : Fin n → Fin 4 := fun i ↦ w.1 (Fin.castAdd n i)
        let v : Fin n → Fin 4 := fun j ↦ w.1 (Fin.natAdd n j)
        have hw : w.1 = Fin.append u v := by
          ext k
          exact Fin.addCases (fun i ↦ by rw [Fin.append_left]) (fun j ↦ by rw [Fin.append_right]) k
        have hmem := (Finset.mem_filter.mp w.2).2
        rw [hw, statePauliFun_matAction_tensorMat_maxEntangled] at hmem
        have hv : unitaryPauliFun U.1 v u = 1 ∨ unitaryPauliFun U.1 v u = -1 := by
          rcases Nat.even_or_odd (pauliYCount u) with hev | hodd
          · rwa [hev.neg_one_pow, one_mul] at hmem
          · rw [hodd.neg_one_pow, neg_one_mul, neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg]
              at hmem
            exact hmem.symm
        exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      invFun := fun p ↦
        ⟨Fin.append p.1.2 p.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [statePauliFun_matAction_tensorMat_maxEntangled]
          have hp := (Finset.mem_filter.mp p.2).2
          rcases Nat.even_or_odd (pauliYCount p.1.2) with hev | hodd
          · rw [hev.neg_one_pow, one_mul]
            exact hp
          · rw [hodd.neg_one_pow, neg_one_mul]
            rcases hp with h | h <;> simp [h]⟩⟩
      left_inv := fun w ↦ Subtype.ext <| funext fun k ↦ by
        dsimp only
        exact Fin.addCases (fun i ↦ by rw [Fin.append_left]) (fun j ↦ by rw [Fin.append_right]) k
      right_inv := fun p ↦ Subtype.ext <| Prod.ext
        (funext fun j ↦ Fin.append_right _ _ j)
        (funext fun i ↦ Fin.append_left _ _ i) }
  have hcount :
      statePauliOneCount (matAction (tensorMat 1 U.1) (maxEntangledState n)) =
        unitaryPauliOneCount U.1 := by
    simpa [statePauliOneCount_def, unitaryPauliOneCount_def] using Fintype.card_congr e
  rw [unitaryStabilizerNullity_def, stateStabilizerNullity_def, hcount, two_mul]

private lemma fin_castAdd_ne_natAdd {m s : ℕ} (j : Fin m) (q : Fin s) :
    Fin.castAdd s j ≠ Fin.natAdd m q := by
  intro h; have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega

private noncomputable def bellCnotStep {n : ℕ} (i : Fin n) : cliffordGroup (n + n) :=
  ⟨⟨cnotMat (Fin.castAdd n i) (Fin.natAdd n i) (fin_castAdd_ne_natAdd i i),
    cnotMat_mem_unitaryGroup _ _ _⟩, cnotMat_mem_cliffordGroup _ _ _⟩

private noncomputable def bellCnotProd (n : ℕ) : ℕ → cliffordGroup (n + n)
  | 0 => 1
  | k + 1 => if hk : k < n then bellCnotStep ⟨k, hk⟩ * bellCnotProd n k else bellCnotProd n k

private lemma matAction_bellCnotStep_tensorKet {n : ℕ} (i : Fin n) (x y : Fin n → Bool) :
    matAction (bellCnotStep i).1.1 (tensorKet (ket x) (ket y)) =
      tensorKet (ket x) (ket (if x i then bitFlip i y else y)) := by
  rw [tensorKet_ket, tensorKet_ket]
  ext z
  change (matAction (cnotMat (Fin.castAdd n i) (Fin.natAdd n i) (fin_castAdd_ne_natAdd i i))
    (ket (Fin.append x y))).ofLp z = _
  rw [matAction_ket_apply, cnotMat_apply, ket_apply]
  have hiff :
      (z = if Fin.append x y (Fin.castAdd n i) then
        bitFlip (Fin.natAdd n i) (Fin.append x y) else Fin.append x y) ↔
      z = Fin.append x (if x i then bitFlip i y else y) := by
    rw [Fin.append_left]
    by_cases hxi : x i <;> simp only [hxi, ↓reduceIte]
    · have hbf : bitFlip (Fin.natAdd n i) (Fin.append x y) = Fin.append x (bitFlip i y) :=
        funext fun k ↦ Fin.addCases
          (fun a ↦ by
            rw [bitFlip_ne _ (fin_castAdd_ne_natAdd a i), Fin.append_left, Fin.append_left])
          (fun b ↦ by
            by_cases hbi : b = i
            · subst hbi
              simp only [bitFlip_apply, Function.update_self, Fin.append_right]
            · have hne : Fin.natAdd n b ≠ Fin.natAdd n i :=
                fun h ↦ hbi (Fin.natAdd_inj n |>.mp h)
              rw [bitFlip_ne _ hne, Fin.append_right, Fin.append_right, bitFlip_ne _ hbi]) k
      rw [hbf]
    · rfl
  by_cases h : z = Fin.append x (if x i then bitFlip i y else y)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

private lemma matAction_bellCnotProd_tensorKet {n : ℕ} :
    ∀ (k : ℕ), k ≤ n → ∀ (x : Fin n → Bool),
      matAction (bellCnotProd n k).1.1 (tensorKet (ket x) (ketZero n)) =
        tensorKet (ket x) (ket fun j : Fin n ↦ if j.1 < k then x j else false)
  | 0, _, x => by
    simp only [bellCnotProd, OneMemClass.coe_one, matAction_one, LinearMap.id_apply,
      Nat.not_lt_zero, ↓reduceIte]
    rw [ketZero_def]
  | k + 1, hk, x => by
    have hk' : k < n := Nat.lt_of_succ_le hk
    let i₀ : Fin n := ⟨k, hk'⟩
    have hmul : (bellCnotProd n (k + 1)).1.1 =
        (bellCnotStep i₀).1.1 * (bellCnotProd n k).1.1 := by
      simp only [bellCnotProd, dite_eq_left hk', Subgroup.coe_mul, Submonoid.coe_mul, i₀]
    rw [hmul, matAction_mul, LinearMap.comp_apply,
      matAction_bellCnotProd_tensorKet k (Nat.le_of_succ_le hk) x,
      matAction_bellCnotStep_tensorKet]
    congr 2; ext j
    by_cases hjk : j.1 < k
    · have hjne : j ≠ i₀ := fun h ↦ by simp only [h, i₀, lt_self_iff_false] at hjk
      have hjk1 : j.1 < k + 1 := Nat.lt_succ_of_lt hjk
      by_cases hxi : x i₀
      · rw [ite_eq_left hxi, bitFlip_ne _ hjne, ite_eq_left hjk, ite_eq_left hjk1]
      · rw [ite_eq_right hxi, ite_eq_left hjk, ite_eq_left hjk1]
    · by_cases hjeq : j.1 = k
      · have hj_eq : j = i₀ := Fin.ext hjeq
        rw [hj_eq]
        by_cases hxi : x i₀
        · rw [ite_eq_left hxi, bitFlip_apply, Function.update_self, ite_eq_right (lt_irrefl _),
            ite_eq_left (Nat.lt_succ_self _), hxi]
          rfl
        · rw [ite_eq_right hxi, ite_eq_right (lt_irrefl _), ite_eq_left (Nat.lt_succ_self _)]
          exact (Bool.eq_false_iff.mpr hxi).symm
      · have hjne : j ≠ i₀ := fun h ↦ hjeq (congrArg Fin.val h)
        have hjk1 : ¬ j.1 < k + 1 := by omega
        by_cases hxi : x i₀
        · rw [ite_eq_left hxi, bitFlip_ne _ hjne, ite_eq_right hjk, ite_eq_right hjk1]
        · rw [ite_eq_right hxi, ite_eq_right hjk, ite_eq_right hjk1]

private lemma exists_bellCnotProd (n : ℕ) :
    ∃ C : cliffordGroup (n + n),
      ∀ x : Fin n → Bool,
        matAction C.1.1 (tensorKet (ket x) (ketZero n)) = tensorKet (ket x) (ket x) := by
  refine ⟨bellCnotProd n n, fun x ↦ ?_⟩
  rw [matAction_bellCnotProd_tensorKet n le_rfl x]
  have hx : (fun j : Fin n ↦ if j.1 < n then x j else false) = x :=
    funext fun j ↦ ite_eq_left j.2
  rw [hx]

/-- Decomposition of the computational zero state $|0\rangle^{\otimes (n + m)}$ as
$|0\rangle^{\otimes n} \otimes |0\rangle^{\otimes m}$. -/
lemma ketZero_add (n m : ℕ) :
    ketZero (n + m) = tensorKet (ketZero n) (ketZero m) := by
  ext z
  simp only [ketZero_apply, tensorKet_apply]
  by_cases hz : z = fun _ ↦ false
  · subst hz; simp
  · simp only [hz, ↓reduceIte]
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hz
    refine (Fin.addCases (motive := fun k ↦ z k ≠ false →
      (if (fun i ↦ z (Fin.castAdd m i)) = fun _ ↦ false then (1 : ℂ) else 0) *
      (if (fun j ↦ z (Fin.natAdd n j)) = fun _ ↦ false then (1 : ℂ) else 0) = 0)
      (fun i hi ↦ ?_) (fun j hj ↦ ?_) k hk).symm
    · have h1 : (fun i' ↦ z (Fin.castAdd m i')) ≠ fun _ ↦ false := fun h ↦ hi (congrFun h i)
      simp [h1]
    · have h2 : (fun j' ↦ z (Fin.natAdd n j')) ≠ fun _ ↦ false := fun h ↦ hj (congrFun h j)
      simp [h2]

private lemma matAction_bellCnot_tensorKet_ketPlus {n : ℕ}
    {C_bell : Matrix (Fin (n + n) → Bool) (Fin (n + n) → Bool) ℂ}
    (hC_bell : ∀ x : Fin n → Bool,
      matAction C_bell (tensorKet (ket x) (ketZero n)) = tensorKet (ket x) (ket x)) :
    matAction C_bell (tensorKet (ketPlus n) (ketZero n)) = maxEntangledState n := by
  ext z
  rw [matAction_apply, maxEntangledState_apply]
  have hsum :
      (∑ y : Fin (n + n) → Bool,
        C_bell z y * (tensorKet (ketPlus n) (ketZero n)).ofLp y) =
      ∑ y : Fin (n + n) → Bool, ∑ x : Fin n → Bool,
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n *
          (C_bell z y * (tensorKet (ket x) (ketZero n)).ofLp y) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single (fun i ↦ y (Fin.castAdd n i))]
    · rw [tensorKet_apply, tensorKet_apply, ketPlus_apply, ket_apply, ite_eq_left rfl, one_mul]
      ring
    · intro x _ hx; simp [Ne.symm hx]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum, Finset.sum_comm]
  have hterm : ∀ x : Fin n → Bool,
      (∑ y : Fin (n + n) → Bool,
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n *
          (C_bell z y * (tensorKet (ket x) (ketZero n)).ofLp y)) =
      if (fun i ↦ z (Fin.castAdd n i)) = x ∧ (fun j ↦ z (Fin.natAdd n j)) = x then
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n
      else 0 := fun x ↦ by
    rw [← Finset.mul_sum]
    have hact_x :
        (∑ y : Fin (n + n) → Bool,
          C_bell z y * (tensorKet (ket x) (ketZero n)).ofLp y) =
        (tensorKet (ket x) (ket x)).ofLp z :=
      (matAction_apply C_bell (tensorKet (ket x) (ketZero n)) z).symm.trans
        (congrArg (fun φ : QubitSpace (n + n) ↦ φ.ofLp z) (hC_bell x))
    rw [hact_x, tensorKet_apply, ket_apply, ket_apply]
    by_cases h1 : (fun i ↦ z (Fin.castAdd n i)) = x <;> simp [h1]
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x]
  let a : Fin n → Bool := fun i ↦ z (Fin.castAdd n i)
  by_cases hab : a = fun j ↦ z (Fin.natAdd n j)
  · rw [ite_eq_left hab, Finset.sum_eq_single a]
    · simp [a, hab]
    · intro x _ hxa; exact ite_eq_right (fun h ↦ hxa h.1.symm)
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rw [ite_eq_right hab, Finset.sum_eq_zero]
    intro x _
    exact ite_eq_right fun h ↦ hab (h.1.trans h.2.symm)

private lemma isStabilizerState_tensorKet {n m : ℕ} {ψ : QubitSpace n} {φ : QubitSpace m}
    (hψ : IsStabilizerState ψ) (hφ : IsStabilizerState φ) :
    IsStabilizerState (tensorKet ψ φ) := by
  obtain ⟨C₁, hC₁, rfl⟩ := hψ
  obtain ⟨C₂, hC₂, rfl⟩ := hφ
  refine ⟨⟨tensorMat C₁.1 C₂.1, tensorMat_mem_unitaryGroup C₁.2 C₂.2⟩,
    tensorMat_mem_cliffordGroup hC₁ hC₂, ?_⟩
  rw [ketZero_add, matAction_tensorMat_tensorKet]

/-- The $2n$-qubit maximally entangled state $|\Phi^+\rangle_n$ is a stabilizer state for every
$n \in \mathbb{N}$. -/
theorem isStabilizerState_maxEntangledState (n : ℕ) :
    IsStabilizerState (maxEntangledState n) := by
  obtain ⟨C_bell, hC_bell⟩ := exists_bellCnotProd n
  have h_tensor : IsStabilizerState (tensorKet (ketPlus n) (ketZero n)) :=
    isStabilizerState_tensorKet (isStabilizerState_ketPlus n) (isStabilizerState_ketZero n)
  have h_bell := IsStabilizerState.matAction_mem_cliffordGroup C_bell.2 h_tensor
  exact (matAction_bellCnot_tensorKet_ketPlus hC_bell) ▸ h_bell

end TransposeTrickAndMaxEntangled

section EntangledAncillaAdvantageAndOptimality

private lemma iSup_subtype_isStabilizerState_eq_iSup_clifford {N : ℕ}
    (f : QubitSpace N → ℝ) (B : ℝ)
    (hB : ∀ ψ : QubitSpace N, IsStabilizerState ψ → f ψ ≤ B) :
    (⨆ ψ : {ψ : QubitSpace N // IsStabilizerState ψ}, f ψ.1) =
      ⨆ C : cliffordGroup N, f (matAction C.1.1 (ketZero N)) := by
  let _ : Nonempty {ψ : QubitSpace N // IsStabilizerState ψ} :=
    ⟨⟨ketZero N, isStabilizerState_ketZero N⟩⟩
  let _ : Nonempty (cliffordGroup N) := ⟨1⟩
  have hbdd_ψ : BddAbove (Set.range fun ψ : {ψ : QubitSpace N // IsStabilizerState ψ} ↦
      f ψ.1) := ⟨B, by rintro _ ⟨ψ, rfl⟩; exact hB ψ.1 ψ.2⟩
  have hbdd_C : BddAbove (Set.range fun C : cliffordGroup N ↦
      f (matAction C.1.1 (ketZero N))) :=
    ⟨B, by rintro _ ⟨C, rfl⟩; exact hB _ ⟨C.1, C.2, rfl⟩⟩
  refine le_antisymm (ciSup_le fun ψ ↦ ?_) (ciSup_le fun C ↦ ?_)
  · obtain ⟨C, hC, hψ_eq⟩ := ψ.2
    rw [hψ_eq]
    exact le_ciSup hbdd_C ⟨C, hC⟩
  · exact le_ciSup hbdd_ψ ⟨matAction C.1.1 (ketZero N), ⟨C.1, C.2, rfl⟩⟩

/-- For every $n$-qubit unitary $U$, the state stabilizer nullity of
$(I_{2^n} \otimes U)|\Phi^+\rangle_n$ is at least
$\sup_{C \in \mathcal{C}_n} v_s(U C|0\rangle^{\otimes n})$. -/
theorem stateStabilizerNullity_maxEntangled_ge {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (⨆ C : cliffordGroup n, stateStabilizerNullity (matAction (U.1 * C.1.1) (ketZero n))) ≤
      stateStabilizerNullity (matAction (tensorMat 1 U.1) (maxEntangledState n)) := by
  rw [← unitaryStabilizerNullity_eq_stateStabilizerNullity_maxEntangled]
  exact iSup_stateStabilizerNullity_le_unitaryStabilizerNullity U

/-- Subtype-indexed form of maximally entangled dominance: for every $n$-qubit unitary $U$,
$\sup_{|\psi\rangle} v_s(U|\psi\rangle) \le v_s((I_{2^n} \otimes U)|\Phi^+\rangle_n)$ over the
subtype of $n$-qubit stabilizer states. -/
theorem stateStabilizerNullity_maxEntangled_ge_iSup_subtype {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (⨆ ψ : {ψ : QubitSpace n // IsStabilizerState ψ},
      stateStabilizerNullity (matAction U.1 ψ.1)) ≤
    stateStabilizerNullity (matAction (tensorMat 1 U.1) (maxEntangledState n)) := by
  let _ : Nonempty {ψ : QubitSpace n // IsStabilizerState ψ} :=
    ⟨⟨ketZero n, isStabilizerState_ketZero n⟩⟩
  rw [← unitaryStabilizerNullity_eq_stateStabilizerNullity_maxEntangled]
  exact ciSup_le fun ψ ↦ stateStabilizerNullity_le_unitaryStabilizerNullity U ψ.2

/-- For every $n \ge 3$, there exists an $n$-qubit unitary $U$ (witnessed by
$C^{n-1}Z\, H^{\otimes n}\, C^{n-1}Z$) such that
$\sup_{C \in \mathcal{C}_n} v_s(U C|0\rangle^{\otimes n}) <
v_s((I_{2^n} \otimes U)|\Phi^+\rangle_n)$. -/
theorem exists_stateStabilizerNullity_maxEntangled_strict {n : ℕ} (hn : 3 ≤ n) :
    ∃ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      (⨆ C : cliffordGroup n, stateStabilizerNullity (matAction (U.1 * C.1.1) (ketZero n))) <
        stateStabilizerNullity (matAction (tensorMat 1 U.1) (maxEntangledState n)) := by
  obtain ⟨U, hU⟩ := exists_unitaryStabilizerNullity_gt_sup_stateStabilizerNullity hn
  exact ⟨U, by rwa [← unitaryStabilizerNullity_eq_stateStabilizerNullity_maxEntangled]⟩

/-- For every positive qubit count $n > 0$, there exists an $n$-qubit unitary $U$ (witnessed by
$(T H T)^{\otimes n}$) such that
$\sup_{C \in \mathcal{C}_n} v_s(U C|0\rangle^{\otimes n}) <
v_s((I_{2^n} \otimes U)|\Phi^+\rangle_n)$. -/
theorem exists_stateStabilizerNullity_maxEntangled_strict_of_pos {n : ℕ} (hn : 0 < n) :
    ∃ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      (⨆ C : cliffordGroup n, stateStabilizerNullity (matAction (U.1 * C.1.1) (ketZero n))) <
        stateStabilizerNullity (matAction (tensorMat 1 U.1) (maxEntangledState n)) := by
  obtain ⟨U, hU⟩ := exists_unitaryStabilizerNullity_gt_sup_stateStabilizerNullity_of_pos hn
  exact ⟨U, by rwa [← unitaryStabilizerNullity_eq_stateStabilizerNullity_maxEntangled]⟩

/-- Subtype-indexed strict advantage for every positive qubit count $n > 0$: there exists an
$n$-qubit unitary $U$ such that $\sup_{|\psi\rangle} v_s(U|\psi\rangle) <
v_s((I_{2^n} \otimes U)|\Phi^+\rangle_n)$ over the subtype of $n$-qubit stabilizer states. -/
theorem exists_stateStabilizerNullity_maxEntangled_gt_iSup_subtype_of_pos {n : ℕ}
    (hn : 0 < n) :
    ∃ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      (⨆ ψ : {ψ : QubitSpace n // IsStabilizerState ψ},
        stateStabilizerNullity (matAction U.1 ψ.1)) <
      stateStabilizerNullity (matAction (tensorMat 1 U.1) (maxEntangledState n)) := by
  obtain ⟨U, hU⟩ := exists_unitaryStabilizerNullity_gt_iSup_subtype_of_pos hn
  exact ⟨U, by rwa [← unitaryStabilizerNullity_eq_stateStabilizerNullity_maxEntangled]⟩

/-- For every positive qubit count $n > 0$, there exists an $n$-qubit unitary $U$ such that
setting $V = I_{2^n} \otimes U$, for every $n$-qubit Clifford unitary $C \in \mathcal{C}_n$,
$v_s(V (I_{2^n} \otimes C)|0\rangle^{\otimes 2n}) < v_s(V|\Phi^+\rangle_n)$. -/
theorem exists_unitary_maxEntangled_gt_product_clifford {n : ℕ} (hn : 0 < n) :
    ∃ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      let V := tensorMat (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) U.1
      ∀ C : cliffordGroup n,
        stateStabilizerNullity
          (matAction V
            (matAction (tensorMat (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) C.1.1)
              (ketZero (n + n)))) <
        stateStabilizerNullity (matAction V (maxEntangledState n)) := by
  refine ⟨thtTensorUnitary n, fun C ↦ ?_⟩
  set U := thtTensorUnitary n
  have hrhs :
      stateStabilizerNullity
          (matAction (tensorMat (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) U.1)
            (maxEntangledState n)) =
        ((2 * n : ℕ) : ℝ) := by
    rw [← unitaryStabilizerNullity_eq_stateStabilizerNullity_maxEntangled U,
      coe_thtTensorUnitary, unitaryStabilizerNullity_thtTensorMat]
  have hact :
      matAction (tensorMat (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) U.1)
          (matAction (tensorMat (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) C.1.1)
            (ketZero (n + n))) =
        tensorKet (ketZero n) (matAction (U.1 * C.1.1) (ketZero n)) := by
    rw [ketZero_add n n, matAction_tensorMat_tensorKet, matAction_tensorMat_tensorKet,
      matAction_one, LinearMap.id_apply, LinearMap.id_apply,
      ← LinearMap.comp_apply, ← matAction_mul]
  have hnorm : IsNormalizedState (matAction (U.1 * C.1.1) (ketZero n)) :=
    isNormalizedState_matAction_of_mem_unitaryGroup
      (Submonoid.mul_mem _ U.2 C.1.2) (isNormalizedState_ketZero n)
  have hlhs :
      stateStabilizerNullity
          (matAction (tensorMat (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) U.1)
            (matAction (tensorMat (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) C.1.1)
              (ketZero (n + n)))) ≤ (n : ℝ) := by
    rw [hact, stateStabilizerNullity_tensorKet (isNormalizedState_ketZero n) hnorm,
      stateStabilizerNullity_eq_zero_of_isStabilizerState (isStabilizerState_ketZero n), zero_add]
    exact stateStabilizerNullity_le_nat hnorm
  have hlt : (n : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : n < 2 * n)
  rw [hrhs]
  exact lt_of_le_of_lt hlhs hlt

private lemma bddAbove_stateStabilizerNullity_aux {n : ℕ} (d : ℕ)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    BddAbove (Set.range fun C : cliffordGroup (d + n) ↦
      stateStabilizerNullity
        (matAction (tensorMat (1 : Matrix (Fin d → Bool) (Fin d → Bool) ℂ) U.1)
          (matAction C.1.1 (ketZero (d + n))))) := by
  refine ⟨((d + n : ℕ) : ℝ), ?_⟩
  rintro _ ⟨C, rfl⟩
  refine stateStabilizerNullity_le_nat ?_
  have hU_ext : tensorMat (1 : Matrix (Fin d → Bool) (Fin d → Bool) ℂ) U.1 ∈
      Matrix.unitaryGroup (Fin (d + n) → Bool) ℂ :=
    tensorMat_mem_unitaryGroup (Submonoid.one_mem _) U.2
  exact isNormalizedState_matAction_of_mem_unitaryGroup hU_ext
    (isNormalizedState_matAction_of_mem_unitaryGroup C.1.2 (isNormalizedState_ketZero (d + n)))

private lemma stateStabilizerNullity_reindex {N₁ N₂ : ℕ} (hN : N₁ = N₂)
    (Φ : QubitSpace N₁) :
    stateStabilizerNullity
        (WithLp.toLp 2 fun z : Fin N₂ → Bool ↦ Φ.ofLp (z ∘ Fin.cast hN)) =
      stateStabilizerNullity Φ := by
  subst hN; rfl

private lemma exists_reindex_clifford_matAction_ketZero {N₁ N₂ : ℕ} (hN : N₁ = N₂)
    (C₀ : cliffordGroup N₁) :
    ∃ C : cliffordGroup N₂,
      matAction C.1.1 (ketZero N₂) =
        WithLp.toLp 2 fun z : Fin N₂ → Bool ↦
          (matAction C₀.1.1 (ketZero N₁)).ofLp (z ∘ Fin.cast hN) := by
  subst hN
  exact ⟨C₀, rfl⟩

private lemma sum_bitstring_two_assoc {d' n : ℕ}
    (f : (Fin (d' + n) → Bool) → ℂ) :
    (∑ w : Fin (d' + n) → Bool, f w) =
      ∑ b' : Fin d' → Bool, ∑ c' : Fin n → Bool, f (Fin.append b' c') := by
  rw [← Equiv.sum_comp (splitBitEquiv d' n).symm f, Fintype.sum_prod_type]
  rfl

private lemma sum_bitstring_left_assoc {k d' n : ℕ}
    (f : (Fin ((k + d') + n) → Bool) → ℂ) :
    (∑ y : Fin ((k + d') + n) → Bool, f y) =
      ∑ a' : Fin k → Bool, ∑ b' : Fin d' → Bool, ∑ c' : Fin n → Bool,
        f (Fin.append (Fin.append a' b') c') := by
  rw [sum_bitstring_two_assoc f]
  exact sum_bitstring_two_assoc
    (fun ab : Fin (k + d') → Bool ↦ ∑ c' : Fin n → Bool, f (Fin.append ab c'))

private lemma tensorMat_one_double_append_apply {k d' n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x a' : Fin k → Bool) (b b' : Fin d' → Bool) (c c' : Fin n → Bool) :
    (tensorMat (1 : Matrix (Fin (k + d') → Bool) (Fin (k + d') → Bool) ℂ) U)
      (Fin.append (Fin.append x b) c) (Fin.append (Fin.append a' b') c') =
      if a' = x ∧ b' = b then U c c' else 0 := by
  rw [tensorMat_apply, Matrix.one_apply,
    show (fun i : Fin (k + d') ↦ Fin.append (Fin.append x b) c (Fin.castAdd n i)) =
      Fin.append x b from funext (Fin.append_left _ _),
    show (fun i : Fin (k + d') ↦ Fin.append (Fin.append a' b') c' (Fin.castAdd n i)) =
      Fin.append a' b' from funext (Fin.append_left _ _),
    show (fun j : Fin n ↦ Fin.append (Fin.append x b) c (Fin.natAdd (k + d') j)) = c from
      funext (Fin.append_right _ _),
    show (fun j : Fin n ↦ Fin.append (Fin.append a' b') c' (Fin.natAdd (k + d') j)) = c' from
      funext (Fin.append_right _ _)]
  have hiff : Fin.append x b = Fin.append a' b' ↔ a' = x ∧ b' = b := by
    constructor
    · intro h
      exact ⟨funext fun a ↦ by
          have ha := congrFun h (Fin.castAdd d' a)
          rw [Fin.append_left, Fin.append_left] at ha; exact ha.symm,
        funext fun j ↦ by
          have hj := congrFun h (Fin.natAdd k j)
          rw [Fin.append_right, Fin.append_right] at hj; exact hj.symm⟩
    · rintro ⟨rfl, rfl⟩; rfl
  by_cases h : a' = x ∧ b' = b
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, one_mul]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, zero_mul]

private lemma append_comp_cast_assoc {k d' n : ℕ}
    (x : Fin k → Bool) (b : Fin d' → Bool) (c : Fin n → Bool) :
    (Fin.append (Fin.append x b) c ∘ Fin.cast (Nat.add_assoc k d' n).symm) =
      Fin.append x (Fin.append b c) := by
  ext i
  change Fin.append (Fin.append x b) c (Fin.cast (Nat.add_assoc k d' n).symm i) =
    Fin.append x (Fin.append b c) i
  refine Fin.addCases (fun a ↦ ?_) (fun m ↦ ?_) i
  · have hidx :
        Fin.cast (Nat.add_assoc k d' n).symm (Fin.castAdd (d' + n) a) =
          Fin.castAdd n (Fin.castAdd d' a) := by ext; simp
    rw [hidx, Fin.append_left, Fin.append_left, Fin.append_left]
  · refine Fin.addCases (fun j ↦ ?_) (fun l ↦ ?_) m
    · have hidx :
          Fin.cast (Nat.add_assoc k d' n).symm (Fin.natAdd k (Fin.castAdd n j)) =
            Fin.castAdd n (Fin.natAdd k j) := by ext; simp
      rw [hidx, Fin.append_left, Fin.append_right, Fin.append_right, Fin.append_left]
    · have hidx :
          Fin.cast (Nat.add_assoc k d' n).symm (Fin.natAdd k (Fin.natAdd d' l)) =
            Fin.natAdd (k + d') l := by ext; simp [Nat.add_assoc]
      rw [hidx, Fin.append_right, Fin.append_right, Fin.append_right]

private lemma matAction_tensorMat_one_reindex_tensorKet {k d' n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (φ : QubitSpace (d' + n)) :
    let hassoc : k + (d' + n) = (k + d') + n := (Nat.add_assoc k d' n).symm
    let Φ_in : QubitSpace ((k + d') + n) :=
      WithLp.toLp 2 fun z ↦ (tensorKet (ketZero k) φ).ofLp (z ∘ Fin.cast hassoc)
    let Φ_out : QubitSpace ((k + d') + n) :=
      WithLp.toLp 2 fun z ↦
        (tensorKet (ketZero k)
          (matAction (tensorMat (1 : Matrix (Fin d' → Bool) (Fin d' → Bool) ℂ) U.1) φ)).ofLp
          (z ∘ Fin.cast hassoc)
    matAction
        (tensorMat (1 : Matrix (Fin (k + d') → Bool) (Fin (k + d') → Bool) ℂ) U.1) Φ_in =
      Φ_out := by
  dsimp only
  ext z
  let x : Fin k → Bool := fun a ↦ z (Fin.castAdd n (Fin.castAdd d' a))
  let b : Fin d' → Bool := fun j ↦ z (Fin.castAdd n (Fin.natAdd k j))
  let c : Fin n → Bool := fun l ↦ z (Fin.natAdd (k + d') l)
  have hz : z = Fin.append (Fin.append x b) c := by
    ext i
    refine Fin.addCases (fun ab ↦ ?_) (fun l ↦ ?_) i
    · rw [Fin.append_left]
      exact Fin.addCases (fun a ↦ by rw [Fin.append_left]) (fun j ↦ by rw [Fin.append_right]) ab
    · rw [Fin.append_right]
  rw [hz, matAction_apply, sum_bitstring_left_assoc]
  change (∑ a' : Fin k → Bool, ∑ b' : Fin d' → Bool, ∑ c' : Fin n → Bool,
      (tensorMat (1 : Matrix (Fin (k + d') → Bool) (Fin (k + d') → Bool) ℂ) U.1)
        (Fin.append (Fin.append x b) c) (Fin.append (Fin.append a' b') c') *
      (tensorKet (ketZero k) φ).ofLp
        (Fin.append (Fin.append a' b') c' ∘ Fin.cast (Nat.add_assoc k d' n).symm)) =
    (tensorKet (ketZero k)
      (matAction (tensorMat (1 : Matrix (Fin d' → Bool) (Fin d' → Bool) ℂ) U.1) φ)).ofLp
      (Fin.append (Fin.append x b) c ∘ Fin.cast (Nat.add_assoc k d' n).symm)
  rw [append_comp_cast_assoc, tensorKet_apply,
    show (fun a : Fin k ↦ Fin.append x (Fin.append b c) (Fin.castAdd (d' + n) a)) = x from
      funext (Fin.append_left x _),
    show (fun m : Fin (d' + n) ↦ Fin.append x (Fin.append b c) (Fin.natAdd k m)) =
      Fin.append b c from funext (Fin.append_right x _),
    matAction_apply, sum_bitstring_two_assoc]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single b, Finset.sum_eq_single b]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      rw [tensorMat_one_double_append_apply U.1 x x b b c c', ite_eq_left ⟨rfl, rfl⟩,
        append_comp_cast_assoc, tensorKet_apply,
        show (fun a : Fin k ↦ Fin.append x (Fin.append b c') (Fin.castAdd (d' + n) a)) = x from
          funext (Fin.append_left x _),
        show (fun m : Fin (d' + n) ↦ Fin.append x (Fin.append b c') (Fin.natAdd k m)) =
          Fin.append b c' from funext (Fin.append_right x _),
        tensorMat_apply, Matrix.one_apply,
        show (fun j : Fin d' ↦ Fin.append b c (Fin.castAdd n j)) = b from
          funext (Fin.append_left b c),
        show (fun j : Fin d' ↦ Fin.append b c' (Fin.castAdd n j)) = b from
          funext (Fin.append_left b c'),
        show (fun l : Fin n ↦ Fin.append b c (Fin.natAdd d' l)) = c from
          funext (Fin.append_right b c),
        show (fun l : Fin n ↦ Fin.append b c' (Fin.natAdd d' l)) = c' from
          funext (Fin.append_right b c'),
        ite_eq_left rfl, one_mul]
      ring
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun c' _ ↦ ?_
      rw [tensorMat_apply, Matrix.one_apply,
        show (fun j : Fin d' ↦ Fin.append b c (Fin.castAdd n j)) = b from
          funext (Fin.append_left b c),
        show (fun j : Fin d' ↦ Fin.append b' c' (Fin.castAdd n j)) = b' from
          funext (Fin.append_left b' c'),
        ite_eq_right (Ne.symm hb'), zero_mul, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro b' _ hb'
      refine Finset.sum_eq_zero fun c' _ ↦ ?_
      rw [tensorMat_one_double_append_apply U.1 x x b b' c c',
        ite_eq_right (fun h ↦ hb' h.2), zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ ↦ Finset.sum_eq_zero fun c' _ ↦ ?_
    rw [tensorMat_one_double_append_apply U.1 x a' b b' c c',
      ite_eq_right (fun h ↦ ha' h.1), zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private lemma exists_clifford_tensorMat_one_nullity_eq_of_tensorKet {k d' n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (M₀ : Matrix (Fin (k + (d' + n)) → Bool) (Fin (k + (d' + n)) → Bool) ℂ)
    (hM₀_u : M₀ ∈ Matrix.unitaryGroup (Fin (k + (d' + n)) → Bool) ℂ)
    (hM₀_c : ⟨M₀, hM₀_u⟩ ∈ cliffordGroup (k + (d' + n)))
    (φ : QubitSpace (d' + n))
    (hM₀_ket : matAction M₀ (ketZero (k + (d' + n))) = tensorKet (ketZero k) φ) :
    ∃ C : cliffordGroup ((k + d') + n),
      stateStabilizerNullity
        (matAction
          (tensorMat (1 : Matrix (Fin (k + d') → Bool) (Fin (k + d') → Bool) ℂ) U.1)
          (matAction C.1.1 (ketZero ((k + d') + n)))) =
      stateStabilizerNullity
        (matAction
          (tensorMat (1 : Matrix (Fin d' → Bool) (Fin d' → Bool) ℂ) U.1) φ) := by
  let hassoc : k + (d' + n) = (k + d') + n := (Nat.add_assoc k d' n).symm
  obtain ⟨C, hC⟩ := exists_reindex_clifford_matAction_ketZero hassoc ⟨⟨M₀, hM₀_u⟩, hM₀_c⟩
  refine ⟨C, ?_⟩
  have hnorm_rhs :
      IsNormalizedState
        (matAction (tensorMat (1 : Matrix (Fin d' → Bool) (Fin d' → Bool) ℂ) U.1) φ) := by
    have hnorm0 : IsNormalizedState (matAction M₀ (ketZero (k + (d' + n)))) :=
      isNormalizedState_matAction_of_mem_unitaryGroup hM₀_u (isNormalizedState_ketZero _)
    rw [hM₀_ket, isNormalizedState_iff, norm_tensorKet,
      (isNormalizedState_iff (ketZero k)).mp (isNormalizedState_ketZero k), one_mul] at hnorm0
    exact isNormalizedState_matAction_of_mem_unitaryGroup
      (tensorMat_mem_unitaryGroup (Submonoid.one_mem _) U.2)
      ((isNormalizedState_iff _).mpr hnorm0)
  rw [hC, hM₀_ket, matAction_tensorMat_one_reindex_tensorKet,
    stateStabilizerNullity_reindex hassoc,
    stateStabilizerNullity_tensorKet (isNormalizedState_ketZero k) hnorm_rhs,
    stateStabilizerNullity_eq_zero_of_isStabilizerState (isStabilizerState_ketZero k), zero_add]

private lemma exists_clifford_tensorMat_one_nullity_eq {k d' d n : ℕ}
    (hk : k + d' = d) (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (C' : cliffordGroup (d' + n)) :
    ∃ C : cliffordGroup (d + n),
      stateStabilizerNullity
        (matAction (tensorMat (1 : Matrix (Fin d → Bool) (Fin d → Bool) ℂ) U.1)
          (matAction C.1.1 (ketZero (d + n)))) =
      stateStabilizerNullity
        (matAction (tensorMat (1 : Matrix (Fin d' → Bool) (Fin d' → Bool) ℂ) U.1)
          (matAction C'.1.1 (ketZero (d' + n)))) := by
  subst hk
  have hM₀_ket :
      matAction (tensorMat (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) C'.1.1)
        (ketZero (k + (d' + n))) =
        tensorKet (ketZero k) (matAction C'.1.1 (ketZero (d' + n))) := by
    rw [ketZero_add, matAction_tensorMat_tensorKet, matAction_one, LinearMap.id_apply]
  exact exists_clifford_tensorMat_one_nullity_eq_of_tensorKet U
    (tensorMat (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) C'.1.1)
    (tensorMat_mem_unitaryGroup (Submonoid.one_mem _) C'.1.2)
    (tensorMat_mem_cliffordGroup (U := (1 : Matrix.unitaryGroup (Fin k → Bool) ℂ))
      (cliffordGroup k).one_mem C'.2)
    (matAction C'.1.1 (ketZero (d' + n))) hM₀_ket

/-- Increasing the number of auxiliary qubits from $d'$ to $d \ge d'$ cannot decrease the maximum
ancilla-assisted state stabilizer nullity:
$\sup_{C' \in \mathcal{C}_{d'+n}} v_s((I_{2^{d'}} \otimes U) C'|0\rangle^{\otimes (d'+n)}) \le
\sup_{C \in \mathcal{C}_{d+n}} v_s((I_{2^d} \otimes U) C|0\rangle^{\otimes (d+n)})$. -/
theorem iSup_stateStabilizerNullity_aux_mono {n d' d : ℕ} (hdd : d' ≤ d)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    (⨆ C' : cliffordGroup (d' + n),
      stateStabilizerNullity
        (matAction (tensorMat (1 : Matrix (Fin d' → Bool) (Fin d' → Bool) ℂ) U.1)
          (matAction C'.1.1 (ketZero (d' + n))))) ≤
    (⨆ C : cliffordGroup (d + n),
      stateStabilizerNullity
        (matAction (tensorMat (1 : Matrix (Fin d → Bool) (Fin d → Bool) ℂ) U.1)
          (matAction C.1.1 (ketZero (d + n))))) := by
  let _ : Nonempty (cliffordGroup (d' + n)) := ⟨1⟩
  refine ciSup_le fun C' ↦ ?_
  obtain ⟨C, hC⟩ := exists_clifford_tensorMat_one_nullity_eq (Nat.sub_add_cancel hdd) U C'
  rw [← hC]
  exact le_ciSup (bddAbove_stateStabilizerNullity_aux d U) C

/-- For every $n$-qubit unitary $U$, its unitary stabilizer nullity $v(U)$ equals the supremum of
$v_s((I_{2^d} \otimes U) C|0\rangle^{\otimes (d+n)})$ over all positive ancilla qubit counts
$d \in \mathbb{N}^+$ and all $(d + n)$-qubit Clifford unitaries $C \in \mathcal{C}_{d+n}$. -/
theorem unitaryStabilizerNullity_eq_iSup_aux {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryStabilizerNullity U.1 =
      ⨆ d : ℕ+, ⨆ C : cliffordGroup (d.1 + n),
        stateStabilizerNullity
          (matAction (tensorMat (1 : Matrix (Fin d.1 → Bool) (Fin d.1 → Bool) ℂ) U.1)
            (matAction C.1.1 (ketZero (d.1 + n)))) := by
  have hd_le : ∀ d : ℕ+,
      (⨆ C : cliffordGroup (d.1 + n),
        stateStabilizerNullity
          (matAction (tensorMat (1 : Matrix (Fin d.1 → Bool) (Fin d.1 → Bool) ℂ) U.1)
            (matAction C.1.1 (ketZero (d.1 + n))))) ≤ unitaryStabilizerNullity U.1 := by
    intro d
    let _ : Nonempty (cliffordGroup (d.1 + n)) := ⟨1⟩
    refine ciSup_le fun C ↦ ?_
    let U_ext : Matrix.unitaryGroup (Fin (d.1 + n) → Bool) ℂ :=
      ⟨tensorMat (1 : Matrix (Fin d.1 → Bool) (Fin d.1 → Bool) ℂ) U.1,
        tensorMat_mem_unitaryGroup (Submonoid.one_mem _) U.2⟩
    have hstab : IsStabilizerState (matAction C.1.1 (ketZero (d.1 + n))) := ⟨C.1, C.2, rfl⟩
    have hcomp := stateStabilizerNullity_le_unitaryStabilizerNullity U_ext hstab
    have hten := unitaryStabilizerNullity_tensorMat (1 : Matrix.unitaryGroup (Fin d.1 → Bool) ℂ) U
    have hone : unitaryStabilizerNullity (1 : Matrix.unitaryGroup (Fin d.1 → Bool) ℂ).1 = 0 :=
      (unitaryStabilizerNullity_eq_zero_of_mem_cliffordGroup (cliffordGroup d.1).one_mem).2
    have hU_ext : unitaryStabilizerNullity U_ext.1 = unitaryStabilizerNullity U.1 := by
      change unitaryStabilizerNullity
        (tensorMat (1 : Matrix.unitaryGroup (Fin d.1 → Bool) ℂ).1 U.1) = _
      rw [hten, hone, zero_add]
    exact hcomp.trans_eq hU_ext
  have hbdd_d : BddAbove (Set.range fun d : ℕ+ ↦
      ⨆ C : cliffordGroup (d.1 + n),
        stateStabilizerNullity
          (matAction (tensorMat (1 : Matrix (Fin d.1 → Bool) (Fin d.1 → Bool) ℂ) U.1)
            (matAction C.1.1 (ketZero (d.1 + n))))) :=
    ⟨unitaryStabilizerNullity U.1, by rintro _ ⟨d, rfl⟩; exact hd_le d⟩
  refine le_antisymm ?_ (ciSup_le hd_le)
  obtain ⟨C_phi, hC_phi, hphi_eq⟩ := isStabilizerState_maxEntangledState n
  let C_phi' : cliffordGroup (n + n) := ⟨C_phi, hC_phi⟩
  have hn_le :
      unitaryStabilizerNullity U.1 ≤
        ⨆ C : cliffordGroup (n + n),
          stateStabilizerNullity
            (matAction (tensorMat (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) U.1)
              (matAction C.1.1 (ketZero (n + n)))) := by
    rw [unitaryStabilizerNullity_eq_stateStabilizerNullity_maxEntangled U, hphi_eq]
    exact le_ciSup (bddAbove_stateStabilizerNullity_aux n U) C_phi'
  let d₀ : ℕ+ := ⟨max n 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right n 1)⟩
  calc unitaryStabilizerNullity U.1
      ≤ ⨆ C : cliffordGroup (n + n),
          stateStabilizerNullity
            (matAction (tensorMat (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) U.1)
              (matAction C.1.1 (ketZero (n + n)))) := hn_le
    _ ≤ ⨆ C : cliffordGroup (d₀.1 + n),
          stateStabilizerNullity
            (matAction (tensorMat (1 : Matrix (Fin d₀.1 → Bool) (Fin d₀.1 → Bool) ℂ) U.1)
              (matAction C.1.1 (ketZero (d₀.1 + n)))) :=
        iSup_stateStabilizerNullity_aux_mono (le_max_left n 1) U
    _ ≤ ⨆ d : ℕ+, ⨆ C : cliffordGroup (d.1 + n),
          stateStabilizerNullity
            (matAction (tensorMat (1 : Matrix (Fin d.1 → Bool) (Fin d.1 → Bool) ℂ) U.1)
              (matAction C.1.1 (ketZero (d.1 + n)))) :=
        le_ciSup hbdd_d d₀

/-- Subtype-stabilizer-state form of ancilla-size optimality: for every $n$-qubit unitary $U$,
$v(U)$ equals the supremum of $v_s((I_{2^d} \otimes U)|\psi\rangle)$ over all $d \in \mathbb{N}^+$
and the subtype of $(d + n)$-qubit stabilizer states $|\psi\rangle$. -/
theorem unitaryStabilizerNullity_eq_iSup_aux_subtype {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    unitaryStabilizerNullity U.1 =
      ⨆ d : ℕ+, ⨆ ψ : {ψ : QubitSpace (d.1 + n) // IsStabilizerState ψ},
        stateStabilizerNullity
          (matAction (tensorMat (1 : Matrix (Fin d.1 → Bool) (Fin d.1 → Bool) ℂ) U.1) ψ.1) := by
  rw [unitaryStabilizerNullity_eq_iSup_aux U]
  refine iSup_congr fun d ↦ (iSup_subtype_isStabilizerState_eq_iSup_clifford
    (fun ψ : QubitSpace (d.1 + n) ↦
      stateStabilizerNullity
        (matAction (tensorMat (1 : Matrix (Fin d.1 → Bool) (Fin d.1 → Bool) ℂ) U.1) ψ))
    ((d.1 + n : ℕ) : ℝ) fun ψ hψ ↦ ?_).symm
  have hU_ext : tensorMat (1 : Matrix (Fin d.1 → Bool) (Fin d.1 → Bool) ℂ) U.1 ∈
      Matrix.unitaryGroup (Fin (d.1 + n) → Bool) ℂ :=
    tensorMat_mem_unitaryGroup (Submonoid.one_mem _) U.2
  exact stateStabilizerNullity_le_nat
    (isNormalizedState_matAction_of_mem_unitaryGroup hU_ext hψ.isNormalizedState)

end EntangledAncillaAdvantageAndOptimality

end Papers.arxiv_2103_09999
