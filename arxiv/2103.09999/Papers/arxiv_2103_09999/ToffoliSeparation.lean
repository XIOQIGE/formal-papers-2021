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

public import Papers.arxiv_2103_09999.ToffoliMagicCost

/-!
# Toffoli $5$-$T$ Lower Bound and Strict Magic-State Cost Separation

Formalization of the lower-bound half of Appendix B (``, Proposition
``) of Jiaqing Jiang and Xin Wang, "Lower bound for the T count via unitary
stabilizer nullity", `arXiv:2103.09999v2`:

1. Canonical $\pi/8$ Pauli-rotation decomposition of Clifford+$T$ circuits on $3$ qubits.
2. Symplectic centralizer analysis of $\mathrm{CCZ}$ ruling out $t(\mathrm{CCZ}) \le 2$.
3. $2 \times 2$ coset-block determinant invariant establishing $t(\mathrm{CCZ}) =
   t(\mathrm{Toffoli}) \ge 5$ unconditionally under standard Lean axioms
   (`five_le_tCount_cczUnitary`, `five_le_tCount_toffoliUnitary`,
   `cczUnitary_not_mem_cliffordGroup`, `toffoliUnitary_not_mem_cliffordGroup`,
   `one_le_tCount_toffoliUnitary`).
4. Strict separation $\sup_{|\phi\rangle} w_s(\mathrm{Toffoli}|\phi\rangle\langle\phi|
   \mathrm{Toffoli}^\dagger) \le 4 < 5 \le t(\mathrm{Toffoli})$
   (`iSup_magicStateCost_lt_tCount_toffoliUnitary`, `exists_unitary_iSup_magicStateCost_lt_tCount`).

## Main declarations

- `Papers.arxiv_2103_09999.five_le_tCount_cczUnitary`,
  `Papers.arxiv_2103_09999.five_le_tCount_toffoliUnitary`: unconditional $5$-$T$ lower bounds.
- `Papers.arxiv_2103_09999.cczUnitary_not_mem_cliffordGroup`,
  `Papers.arxiv_2103_09999.toffoliUnitary_not_mem_cliffordGroup`,
  `Papers.arxiv_2103_09999.one_le_tCount_toffoliUnitary`: non-Clifford witnesses.
- `Papers.arxiv_2103_09999.iSup_magicStateCost_lt_tCount_toffoliUnitary`,
  `Papers.arxiv_2103_09999.exists_unitary_iSup_magicStateCost_lt_tCount`: strict separation
  between unitary $T$-count and stabilizer magic-state cost.

## Source correspondence

- `final-version-0202.tex` (`arXiv:2103.09999v2`, Appendix B,
  ``): ``.

-/

public section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder Pointwise
open PaperLib PaperLib.QuantumInformation

namespace Papers.arxiv_2103_09999

private noncomputable def eighthRootPhase : ℂ := Complex.exp (Complex.I * Real.pi / 4)
private def boolToInt01 (b : Bool) : ℤ := if b then 1 else 0
private lemma qubitEmbedMat_diagonal {n : ℕ} (j : Fin n) (d : Bool → ℂ) :
    qubitEmbedMat j (Matrix.diagonal d) = Matrix.diagonal fun x ↦ d (x j) := by
  ext x y; rw [qubitEmbedMat_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases ho : ∀ k, k ≠ j → x k = y k
    · simp [eq_true ho, hxy, show x j ≠ y j from fun hj ↦ hxy (funext fun k ↦
        if hk : k = j then hk ▸ hj else ho k hk)]
    · simp [eq_false ho, hxy]
private lemma coe_tGateUnitary_eq_zpow {n : ℕ} (j : Fin n) : (tGateUnitary j).1 =
    Matrix.diagonal fun x : Fin n → Bool ↦ eighthRootPhase ^ boolToInt01 (x j) := by
  rw [coe_tGateUnitary, tGateMat_def, qubitEmbedMat_diagonal]; congr 1; ext x
  cases x j <;> simp [boolToInt01, eighthRootPhase]
private lemma pauliZSingle_diag {N : ℕ} (i : Fin N) :
    pauliStringMat (Function.update (0 : Fin N → Fin 4) i 3) =
      Matrix.diagonal fun v : Fin N → Bool ↦ if v i then (-1 : ℂ) else 1 := by
  have h3 : pauliSingleMat 3 = Matrix.diagonal fun b : Bool ↦ if b then (-1 : ℂ) else 1 := by
    ext a b; cases a <;> cases b <;> simp
  rw [pauliStringMat_single, h3, qubitEmbedMat_diagonal]

section FiveLowerBoundAndSeparation

private lemma eighthRootPhase_mul_star : eighthRootPhase * star eighthRootPhase = 1 := by
  simpa [eighthRootPhase, Matrix.star_eq_conjTranspose, tGateMat_def, Matrix.mul_apply,
    Fintype.sum_bool] using congrFun₂ (Matrix.mem_unitaryGroup_iff.mp tGateMat_mem_unitaryGroup)
      true true
private noncomputable def tCoeffP : ℂ := (1 + eighthRootPhase) / 2
private noncomputable def tCoeffM (s : ℤ) : ℂ := (s : ℂ) * ((1 - eighthRootPhase) / 2)
private noncomputable def pauliTGate (s : ℤ) (u : Fin 3 → Fin 4) :
    Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ := tCoeffP • 1 + tCoeffM s • pauliStringMat u
private lemma linComb_one_pauli_mul {I : Type*} [Fintype I] [DecidableEq I]
    (a₁ b₁ a₂ b₂ : ℂ) {P : Matrix I I ℂ} (hP : P * P = 1) :
    (a₁ • (1 : Matrix I I ℂ) + b₁ • P) * (a₂ • (1 : Matrix I I ℂ) + b₂ • P) =
      (a₁ * a₂ + b₁ * b₂) • 1 + (a₁ * b₂ + b₁ * a₂) • P := by
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    hP, smul_smul]; ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
private lemma pauliTGate_mem_unitaryGroup {s : ℤ} (hs : s = 1 ∨ s = -1) (u : Fin 3 → Fin 4) :
    pauliTGate s u ∈ Matrix.unitaryGroup (Fin 3 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hadj : star (pauliTGate s u) = star tCoeffP • 1 + star (tCoeffM s) • pauliStringMat u := by
    rw [Matrix.star_eq_conjTranspose, pauliTGate, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      pauliStringMat_conjTranspose]
  have hs_star : star (s : ℂ) = (s : ℂ) := by rcases hs with rfl | rfl <;> simp
  have hs_sq : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h1 : tCoeffP * star tCoeffP + tCoeffM s * star (tCoeffM s) = 1 := by
    simp only [tCoeffP, tCoeffM, star_div₀, star_add, star_sub, star_one, star_ofNat, star_mul',
      hs_star]
    linear_combination (1 / 2) * eighthRootPhase_mul_star +
      ((1 - eighthRootPhase) * (1 - star eighthRootPhase) / 4) * hs_sq
  have h0 : tCoeffP * star (tCoeffM s) + tCoeffM s * star tCoeffP = 0 := by
    simp only [tCoeffP, tCoeffM, star_div₀, star_add, star_sub, star_one, star_ofNat, star_mul',
      hs_star]; linear_combination -((s : ℂ) / 2) * eighthRootPhase_mul_star
  rw [hadj, pauliTGate, linComb_one_pauli_mul _ _ _ _ (pauliStringMat_mul_self u),
    h1, h0, zero_smul, add_zero, one_smul]
private lemma tGateUnitary_eq_pauliTGate (j : Fin 3) :
    (tGateUnitary j).1 = pauliTGate 1 (Function.update (0 : Fin 3 → Fin 4) j 3) := by
  rw [coe_tGateUnitary_eq_zpow, pauliTGate, tCoeffP, tCoeffM, pauliZSingle_diag]; ext x y
  by_cases hxy : x = y
  · subst hxy; cases hxj : x j <;> simp [Matrix.diagonal_apply_eq, boolToInt01, hxj] <;> ring
  · simp [Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]
private lemma pauliTGate_mul_clifford {C : Matrix.unitaryGroup (Fin 3 → Bool) ℂ}
    (hC : C ∈ cliffordGroup 3) {s : ℤ} (hs : s = 1 ∨ s = -1) {u : Fin 3 → Fin 4} (hu : u ≠ 0) :
    ∃ (s' : ℤ) (u' : Fin 3 → Fin 4),
      (s' = 1 ∨ s' = -1) ∧ u' ≠ 0 ∧ pauliTGate s u * C.1 = C.1 * pauliTGate s' u' := by
  obtain ⟨c, u', hc_mem, hconj_sub⟩ := (mem_pauliGroup_iff _).mp
    (conj_mem_pauliGroup_of_mem_cliffordGroup ((cliffordGroup 3).inv_mem hC)
      (pauliStringUnitary_mem_pauliGroup u))
  have hCinv_coe : (C⁻¹).1 = C.1ᴴ := Matrix.star_eq_conjTranspose C.1
  have hconj : C.1ᴴ * pauliStringMat u * C.1 = c • pauliStringMat u' := by
    simpa [Subgroup.coe_mul, inv_inv, coe_pauliStringUnitary, hCinv_coe] using hconj_sub
  have hc_ne : c ≠ 0 := by rcases hc_mem with rfl | rfl | rfl | rfl <;> norm_num [Complex.I_ne_zero]
  have hCC : C.1 * C.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp C.2
  have hu' : u' ≠ 0 := fun hu'0 ↦ by
    subst hu'0; have htr := congrArg Matrix.trace hconj
    rw [Matrix.trace_mul_cycle, hCC, Matrix.one_mul, trace_pauliStringMat,
      Matrix.trace_smul, trace_pauliStringMat] at htr
    simp only [hu, ↓reduceIte, smul_eq_mul] at htr; exact mul_ne_zero hc_ne (by norm_num) htr.symm
  have hc_pm : c = 1 ∨ c = -1 := by
    have hadj := congrArg Matrix.conjTranspose hconj
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      pauliStringMat_conjTranspose, ← Matrix.mul_assoc, hconj, Matrix.conjTranspose_smul,
      pauliStringMat_conjTranspose] at hadj
    have htr := congrArg (fun M ↦ (M * pauliStringMat u').trace) hadj
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
      trace_pauliStringMat_mul] at htr; simp only [↓reduceIte, smul_eq_mul] at htr
    have hcs : c = star c := mul_right_cancel₀ (by norm_num : ((2 : ℂ) ^ 3) ≠ 0) htr
    rcases hc_mem with rfl | rfl | rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; norm_num [Complex.ext_iff] at hcs)
  have hP_comm : pauliStringMat u * C.1 = C.1 * (c • pauliStringMat u') := by
    rw [← Matrix.one_mul (pauliStringMat u), ← hCC, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc C.1ᴴ, hconj]
  refine ⟨if c = 1 then s else -s, u', ?_, hu', ?_⟩
  · rcases hc_pm with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num
  · have hsc : ((if c = 1 then s else -s : ℤ) : ℂ) = (s : ℂ) * c := by
      rcases hc_pm with rfl | rfl <;> norm_num
    simp only [pauliTGate, tCoeffM, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hP_comm, smul_smul, hsc]; congr 2; ring
private noncomputable def rotProd :
    ∀ {k : ℕ}, (Fin k → ℤ) → (Fin k → Fin 3 → Fin 4) → Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ
  | 0, _, _ => 1
  | _ + 1, s, u => pauliTGate (s 0) (u 0) * rotProd (fun r ↦ s r.succ) (fun r ↦ u r.succ)
private lemma rotProd_mem_unitaryGroup {k : ℕ} {s : Fin k → ℤ} (hs : ∀ r, s r = 1 ∨ s r = -1)
    (u : Fin k → Fin 3 → Fin 4) : rotProd s u ∈ Matrix.unitaryGroup (Fin 3 → Bool) ℂ := by
  induction k with
  | zero => exact Submonoid.one_mem _
  | succ k ih =>
    exact Submonoid.mul_mem _ (pauliTGate_mem_unitaryGroup (hs 0) (u 0))
      (ih (fun r ↦ hs r.succ) (fun r ↦ u r.succ))
private lemma exists_rotProd_of_hasSynthesisCount {k : ℕ}
    {U : Matrix.unitaryGroup (Fin 3 → Bool) ℂ}
    (h : HasSynthesisCount (cliffordGroup 3) (tGateSet 3) k U) :
    ∃ (C : Matrix.unitaryGroup (Fin 3 → Bool) ℂ) (s : Fin k → ℤ) (u : Fin k → Fin 3 → Fin 4),
      C ∈ cliffordGroup 3 ∧ (∀ r, s r = 1 ∨ s r = -1) ∧ (∀ r, u r ≠ 0) ∧
        U.1 = C.1 * rotProd s u := by
  induction h with
  | zero hc =>
    exact ⟨_, Fin.elim0, Fin.elim0, hc, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, by simp [rotProd]⟩
  | @succ k g c w _ hw hc ih =>
    obtain ⟨cg, s, u, hcg, hs, hu, hg_eq⟩ := ih; obtain ⟨j, rfl⟩ := (mem_tGateSet_iff w).mp hw
    obtain ⟨s₀, u₀, hs₀, hu₀, hcomm⟩ := pauliTGate_mul_clifford hcg (Or.inl rfl)
      (fun h0 : Function.update (0 : Fin 3 → Fin 4) j 3 = 0 ↦ by simpa using congrFun h0 j)
    refine ⟨c * cg, Fin.cons s₀ s, Fin.cons u₀ u, (cliffordGroup 3).mul_mem hc hcg,
      Fin.cases hs₀ hs, Fin.cases hu₀ hu, ?_⟩
    change c.1 * (tGateUnitary j).1 * g.1 = (c.1 * cg.1) * (pauliTGate s₀ u₀ * rotProd s u)
    rw [tGateUnitary_eq_pauliTGate, hg_eq, Matrix.mul_assoc c.1,
      ← Matrix.mul_assoc (pauliTGate _ _), hcomm]; simp only [Matrix.mul_assoc]
private def dot3 (a b : Fin 3 → ZMod 2) : ZMod 2 := a 0 * b 0 + a 1 * b 1 + a 2 * b 2
private lemma dot3_eq_sum (a b : Fin 3 → ZMod 2) : dot3 a b = ∑ i : Fin 3, a i * b i := by
  rw [Fin.sum_univ_three, dot3]
private lemma dot3_comm (a b : Fin 3 → ZMod 2) : dot3 a b = dot3 b a := by simp only [dot3]; ring
private lemma dot3_add_left (a₁ a₂ b : Fin 3 → ZMod 2) : dot3 (a₁ + a₂) b = dot3 a₁ b + dot3 a₂ b :=
  by simp only [dot3, Pi.add_apply]; ring
private lemma dot3_add_right (a b₁ b₂ : Fin 3 → ZMod 2) :
    dot3 a (b₁ + b₂) = dot3 a b₁ + dot3 a b₂ := by simp only [dot3, Pi.add_apply]; ring
private lemma dot3_ite_right (a w : Fin 3 → ZMod 2) (b : Bool) :
    dot3 a (if b then w else 0) = if b then dot3 a w else 0 := by cases b <;> simp [dot3]
private def sympHom {k : ℕ} (u : Fin k → Fin 3 → Fin 4) :
    ((Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) →+ (Fin k → ZMod 2) where
  toFun x r := pauliSymplecticForm x (pauliSymplecticEquiv 3 (u r))
  map_zero' := funext fun _ ↦ by simp [pauliSymplecticForm_def]
  map_add' x y := funext fun _ ↦ by
    simp only [Pi.add_apply, pauliSymplecticForm_def, Prod.fst_add, Prod.snd_add, add_mul,
      ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma card_image_mul_card_ker {A B : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup B]
    [DecidableEq B] (hom : A →+ B) : (Finset.univ.image hom).card *
      (Finset.univ.filter fun a ↦ hom a = 0).card = Fintype.card A := by
  classical
  have hfib (y : B) (hy : y ∈ Finset.univ.image hom) :
      (Finset.univ.filter fun a ↦ hom a = y).card =
        (Finset.univ.filter fun a ↦ hom a = 0).card := by
    obtain ⟨a₀, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.card_bij (fun a _ ↦ a - a₀) (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [map_sub, (Finset.mem_filter.mp ha).2, sub_self]⟩) (fun _ _ _ _ h ↦
        sub_left_injective h) (fun z hz ↦ ⟨z + a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [map_add, (Finset.mem_filter.mp hz).2, zero_add]⟩, add_sub_cancel_right z a₀⟩)
  have hsingle (a : A) : (∑ y ∈ Finset.univ.image hom, if hom a = y then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single (hom a)]
    · simp
    · intro y _ hy; exact ite_eq_right hy.symm
    · exact fun hm ↦ absurd (Finset.mem_image_of_mem hom (Finset.mem_univ a)) hm
  calc (Finset.univ.image hom).card * (Finset.univ.filter fun a ↦ hom a = 0).card
      = ∑ y ∈ Finset.univ.image hom, (Finset.univ.filter fun a ↦ hom a = y).card := by
          rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    _ = ∑ a : A, ∑ y ∈ Finset.univ.image hom, if hom a = y then 1 else 0 := by
          simp_rw [Finset.card_filter]; exact Finset.sum_comm
    _ = Fintype.card A := by simp [hsingle]
private lemma card_image_mul_card_ker_symp {k : ℕ} (u : Fin k → Fin 3 → Fin 4) :
    (Finset.univ.image (sympHom u)).card *
      (Finset.univ.filter fun z ↦ sympHom u z = 0).card = 64 := by
  classical exact (card_image_mul_card_ker (sympHom u)).trans (by decide)
private lemma rotProd_comm_of_forall {k : ℕ} (s : Fin k → ℤ) (u : Fin k → Fin 3 → Fin 4)
    (M : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
    (h : ∀ r : Fin k, pauliStringMat (u r) * M = M * pauliStringMat (u r)) :
    rotProd s u * M = M * rotProd s u := by
  induction k with
  | zero => simp [rotProd]
  | succ k ih =>
    have h0 : pauliTGate (s 0) (u 0) * M = M * pauliTGate (s 0) (u 0) := by
      simp [pauliTGate, add_mul, mul_add, h 0]
    rw [rotProd, Matrix.mul_assoc, ih (fun r ↦ s r.succ) (fun r ↦ u r.succ) (fun r ↦ h r.succ),
      ← Matrix.mul_assoc, h0, Matrix.mul_assoc]
private lemma ccz_not_conj_pauli_of_fst_ne_zero {w : Fin 3 → Fin 4}
    (hw : (pauliSymplecticEquiv 3 w).1 ≠ 0) : ¬ ∃ (c : ℂ) (v : Fin 3 → Fin 4),
      cczUnitary.1 * pauliStringMat w * cczUnitary.1 = c • pauliStringMat v := by
  rintro ⟨c, v, hconj⟩; obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  let p : Fin 3 → Bool := fun i ↦ decide (w i = 1 ∨ w i = 2)
  have hpj : p j = true := by
    rw [pauliSymplecticEquiv_apply_fst, Pi.zero_apply] at hj
    generalize hwi : w j = m at hj ⊢; fin_cases m <;> simp [p, hwi] at hj ⊢
  let g (m : Fin 4) (b : Bool) : ℂ := pauliSingleMat m b (bne b (decide (m = 1 ∨ m = 2)))
  have hg_ne (m : Fin 4) (b : Bool) : g m b ≠ 0 := by
    fin_cases m <;> cases b <;> simp [g, Complex.I_ne_zero]
  let yVec (k : Fin 3) (a b : Bool) (i : Fin 3) : Bool := match k.val, i.val with
    | 0, 0 => false | 0, 1 => a | 0, _ => b
    | 1, 0 => a | 1, 1 => false | 1, _ => b
    | _, 0 => a | _, 1 => b | _, _ => false
  let yFlip (k : Fin 3) (a b : Bool) (i : Fin 3) : Bool := bne (yVec k a b i) (p i)
  let d_ccz (x : Fin 3 → Bool) : ℂ := if x 0 && x 1 && x 2 then -1 else 1
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
  have hd_Y (a b : Bool) : (if yVec j a b 0 && yVec j a b 1 && yVec j a b 2 then (-1 : ℂ) else 1) =
      1 := by rcases hj_cases with rfl | rfl | rfl <;> cases a <;> cases b <;> rfl
  have hlhs (a b : Bool) : (cczUnitary.1 * pauliStringMat w * cczUnitary.1) (yVec j a b)
      (yFlip j a b) = d_ccz (yFlip j a b) * ∏ i : Fin 3, g (w i) (yVec j a b i) := by
    rw [coe_cczUnitary_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, hd_Y, one_mul,
      mul_comm, pauliStringMat_apply]
  have hrel_rhs : (c • pauliStringMat v) (yVec j false false) (yFlip j false false) *
        (c • pauliStringMat v) (yVec j true true) (yFlip j true true) =
      (c • pauliStringMat v) (yVec j false true) (yFlip j false true) *
        (c • pauliStringMat v) (yVec j true false) (yFlip j true false) := by
    rcases hj_cases with rfl | rfl | rfl <;>
      { simp only [Matrix.smul_apply, smul_eq_mul, pauliStringMat_apply, Fin.prod_univ_three,
          yFlip, yVec, Fin.val_zero, Fin.val_one, Fin.val_two]; ring }
  rw [← congrFun₂ hconj _ _, ← congrFun₂ hconj _ _, ← congrFun₂ hconj _ _,
    ← congrFun₂ hconj _ _, hlhs, hlhs, hlhs, hlhs] at hrel_rhs
  set prodG : ℂ :=
    (∏ i : Fin 3, g (w i) (yVec j false false i)) * ∏ i : Fin 3, g (w i) (yVec j true true i)
  have hP_swap : (∏ i : Fin 3, g (w i) (yVec j false true i)) *
      (∏ i : Fin 3, g (w i) (yVec j true false i)) = prodG := by
    rcases hj_cases with rfl | rfl | rfl <;>
      { simp only [prodG, Fin.prod_univ_three, yVec, Fin.val_zero, Fin.val_one, Fin.val_two]; ring }
  have hP_ne : prodG ≠ 0 := mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hg_ne _ _)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hg_ne _ _)
  have hd_sign : d_ccz (yFlip j false false) * d_ccz (yFlip j true true) =
      -(d_ccz (yFlip j false true) * d_ccz (yFlip j true false)) ∧
      d_ccz (yFlip j false false) * d_ccz (yFlip j true true) ≠ 0 := by
    rcases hj_cases with rfl | rfl | rfl
    · cases h1 : p 1 <;> cases h2 : p 2 <;>
        { simp only [d_ccz, yFlip, yVec, Fin.val_zero, Fin.val_one, Fin.val_two, hpj, h1, h2]
          norm_num }
    · cases h0 : p 0 <;> cases h2 : p 2 <;>
        { simp only [d_ccz, yFlip, yVec, Fin.val_zero, Fin.val_one, Fin.val_two, h0, hpj, h2]
          norm_num }
    · cases h0 : p 0 <;> cases h1 : p 1 <;>
        { simp only [d_ccz, yFlip, yVec, Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, hpj]
          norm_num }
  have hzero : 2 * (d_ccz (yFlip j false false) * d_ccz (yFlip j true true)) * prodG = 0 := by
    dsimp only [prodG] at hP_swap ⊢
    linear_combination hrel_rhs + prodG * hd_sign.1 +
      d_ccz (yFlip j false true) * d_ccz (yFlip j true false) * hP_swap
  exact mul_ne_zero (mul_ne_zero (by norm_num) hd_sign.2) hP_ne hzero
private lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide
private def eq3 (u v : Fin 3 → ZMod 2) : Bool := u 0 == v 0 && u 1 == v 1 && u 2 == v 2
private lemma eq3_iff (u v : Fin 3 → ZMod 2) : eq3 u v = true ↔ u = v := by
  simp only [eq3, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨h0, h1⟩, h2⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption,
    fun h ↦ by subst h; exact ⟨⟨rfl, rfl⟩, rfl⟩⟩
private lemma neq3_of_ne {u v : Fin 3 → ZMod 2} (h : u ≠ v) : (!eq3 u v) = true :=
  Bool.not_eq_true' _ |>.mpr (Bool.eq_false_iff.mpr (mt (eq3_iff u v).mp h))
private def nz3 (v : Fin 3 → ZMod 2) : Bool := !eq3 v 0
private lemma nz3_iff (v : Fin 3 → ZMod 2) : nz3 v = true ↔ v ≠ 0 := by
  rw [nz3, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]; exact not_congr (eq3_iff v 0)
private def basisMap (z w₁ w₂ : Fin 3 → ZMod 2) (t : (Bool × Bool) × Bool) : Fin 3 → ZMod 2 :=
  (if t.1.1 then w₁ else 0) + (if t.1.2 then w₂ else 0) + (if t.2 then z else 0)
private lemma card_perp_eq_four {q : Fin 3 → ZMod 2} (hq : q ≠ 0) :
    (Finset.univ.filter fun z : Fin 3 → ZMod 2 ↦ dot3 q z = 0).card = 4 :=
  (by decide : ∀ q, nz3 q = true → (Finset.univ.filter fun z ↦ dot3 q z = 0).card = 4) q
    ((nz3_iff q).mpr hq)
private lemma card_common_perp_eq_two {p₁ p₂ : Fin 3 → ZMod 2} (h1 : p₁ ≠ 0) (h2 : p₂ ≠ 0)
    (h12 : p₁ ≠ p₂) :
    (Finset.univ.filter fun b : Fin 3 → ZMod 2 ↦ dot3 b p₁ = 0 ∧ dot3 b p₂ = 0).card = 2 :=
  (by decide : ∀ p₁ p₂, nz3 p₁ = true → nz3 p₂ = true → !eq3 p₁ p₂ = true →
    (Finset.univ.filter fun b ↦ dot3 b p₁ = 0 ∧ dot3 b p₂ = 0).card = 2)
    p₁ p₂ ((nz3_iff _).mpr h1) ((nz3_iff _).mpr h2) (neq3_of_ne h12)
private lemma exists_perp_generators {z : Fin 3 → ZMod 2} (hz : z ≠ 0) :
    ∃ g₁ g₂ : Fin 3 → ZMod 2, g₁ ≠ 0 ∧ g₂ ≠ 0 ∧ g₁ + g₂ ≠ 0 ∧ g₁ ≠ g₂ ∧ g₁ + g₂ ≠ g₁ ∧
      dot3 g₁ z = 0 ∧ dot3 g₂ z = 0 := by
  obtain ⟨g₁, g₂, h1, h2, h12, hd1, hd2, hz1, hz2⟩ := (by decide : ∀ z, nz3 z = true →
    ∃ g₁ g₂, nz3 g₁ = true ∧ nz3 g₂ = true ∧ nz3 (g₁ + g₂) = true ∧ !eq3 g₁ g₂ = true ∧
      !eq3 (g₁ + g₂) g₁ = true ∧ dot3 g₁ z = 0 ∧ dot3 g₂ z = 0) z ((nz3_iff z).mpr hz)
  exact ⟨g₁, g₂, (nz3_iff _).mp h1, (nz3_iff _).mp h2, (nz3_iff _).mp h12,
    fun h ↦ by simp [(eq3_iff _ _).mpr h] at hd1, fun h ↦ by simp [(eq3_iff _ _).mpr h] at hd2,
    hz1, hz2⟩
private lemma exists_dual_vec {g₁ g₂ : Fin 3 → ZMod 2} (h1 : g₁ ≠ 0) (h2 : g₂ ≠ 0) (hne : g₁ ≠ g₂) :
    ∃ w : Fin 3 → ZMod 2, dot3 g₁ w = 1 ∧ dot3 g₂ w = 0 :=
  (by decide : ∀ g₁ g₂, nz3 g₁ = true → nz3 g₂ = true → !eq3 g₁ g₂ = true →
    ∃ w, dot3 g₁ w = 1 ∧ dot3 g₂ w = 0) g₁ g₂ ((nz3_iff _).mpr h1) ((nz3_iff _).mpr h2)
    (neq3_of_ne hne)
private lemma eq_zero_or_eq_of_perp {z p : Fin 3 → ZMod 2} (hz : z ≠ 0)
    (h : ∀ b : Fin 3 → ZMod 2, dot3 b z = 0 → dot3 b p = 0) : p = 0 ∨ p = z := by
  rcases (by decide : ∀ z p, nz3 z = true → (∀ b, dot3 b z = 0 → dot3 b p = 0) →
    eq3 p 0 = true ∨ eq3 p z = true) z p ((nz3_iff _).mpr hz) h with h0 | hpz
  · exact Or.inl ((eq3_iff _ _).mp h0)
  · exact Or.inr ((eq3_iff _ _).mp hpz)
private lemma exists_perp_sep {z d : Fin 3 → ZMod 2} (hz : z ≠ 0) (hd0 : d ≠ 0) (hdz : d ≠ z) :
    ∃ b : Fin 3 → ZMod 2, dot3 b z = 0 ∧ dot3 b d = 1 :=
  (by decide : ∀ z d, nz3 z = true → nz3 d = true → !eq3 d z = true →
    ∃ b, dot3 b z = 0 ∧ dot3 b d = 1) z d ((nz3_iff _).mpr hz) ((nz3_iff _).mpr hd0)
    (neq3_of_ne hdz)
private lemma zmod3_self_add (x : Fin 3 → ZMod 2) : x + x = 0 := by
  ext i; exact (by decide : ∀ c : ZMod 2, c + c = 0) (x i)
private lemma subset_two_of_card_le_two {z : Fin 3 → ZMod 2} (hz : z ≠ 0)
    {tSet : Finset (Fin 3 → ZMod 2)}
    (hT_sub : tSet ⊆ (Finset.univ.filter fun b : Fin 3 → ZMod 2 ↦ dot3 b z = 0).erase 0)
    (hT_card : tSet.card ≤ 2) :
    ∃ g₁ g₂ : Fin 3 → ZMod 2, g₁ ≠ 0 ∧ g₂ ≠ 0 ∧ g₁ ≠ g₂ ∧ dot3 g₁ z = 0 ∧ dot3 g₂ z = 0 ∧
      ∀ q ∈ tSet, q = g₁ ∨ q = g₂ := by
  classical
  set hSet := (Finset.univ.filter fun b : Fin 3 → ZMod 2 ↦ dot3 b z = 0).erase 0
  have hH_card : hSet.card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [dot3]⟩)]
    have hcomm : (Finset.univ.filter fun b : Fin 3 → ZMod 2 ↦ dot3 b z = 0) =
        Finset.univ.filter fun b : Fin 3 → ZMod 2 ↦ dot3 z b = 0 := by ext b; simp [dot3_comm]
    rw [hcomm, card_perp_eq_four hz]
  obtain ⟨e, he⟩ := Finset.card_pos.mp
    (show 0 < (hSet \ tSet).card by rw [Finset.card_sdiff_of_subset hT_sub]; omega)
  obtain ⟨heH, heT⟩ := Finset.mem_sdiff.mp he
  obtain ⟨g₁, g₂, hne, hpair⟩ := Finset.card_eq_two.mp
    (show (hSet.erase e).card = 2 by rw [Finset.card_erase_of_mem heH, hH_card])
  have hg₁H := Finset.mem_of_mem_erase (hpair ▸ Finset.mem_insert_self g₁ {g₂})
  have hg₂H := Finset.mem_of_mem_erase
    (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self g₂))
  refine ⟨g₁, g₂, (Finset.mem_erase.mp hg₁H).1, (Finset.mem_erase.mp hg₂H).1, hne,
    (Finset.mem_filter.mp (Finset.mem_erase.mp hg₁H).2).2,
    (Finset.mem_filter.mp (Finset.mem_erase.mp hg₂H).2).2, fun q hqT ↦ ?_⟩
  have hq : q ∈ hSet.erase e := Finset.mem_erase.mpr ⟨fun hqe ↦ heT (by subst hqe; exact hqT),
    hT_sub hqT⟩
  rw [hpair] at hq; simpa using hq
private lemma exists_good_basis_of_ker {k : ℕ} (hk : k ≤ 4) {u : Fin k → Fin 3 → Fin 4}
    (hu : ∀ r, u r ≠ 0)
    (hker_fst : ∀ x : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2), sympHom u x = 0 → x.1 = 0) :
    ∃ z w₁ w₂ : Fin 3 → ZMod 2, z ≠ 0 ∧ Function.Bijective (basisMap z w₁ w₂) ∧
      (∀ b : Fin 3 → ZMod 2, dot3 b z = 0 → sympHom u (0, b) = 0) ∧
      (∀ r : Fin k, (pauliSymplecticEquiv 3 (u r)).1 = 0 →
        dot3 ((pauliSymplecticEquiv 3 (u r)).2) z = 0 →
          ¬ (dot3 ((pauliSymplecticEquiv 3 (u r)).2) w₁ = 1 ∧
              dot3 ((pauliSymplecticEquiv 3 (u r)).2) w₂ = 1)) := by
  classical
  let pu (r : Fin k) := pauliSymplecticEquiv 3 (u r)
  let hom := sympHom u; let bk := Finset.univ.filter fun b : Fin 3 → ZMod 2 ↦ hom (0, b) = 0
  have hK_eq_BK : (Finset.univ.filter fun x ↦ hom x = 0).card = bk.card :=
    Finset.card_bij (fun x _ ↦ x.2)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hx_eq : x = (0, x.2) := Prod.ext (hker_fst x (Finset.mem_filter.mp hx).2) rfl
        rw [← hx_eq, (Finset.mem_filter.mp hx).2]⟩)
      (fun x₁ hx₁ x₂ hx₂ h2 ↦ Prod.ext ((hker_fst x₁ (Finset.mem_filter.mp hx₁).2).trans
        (hker_fst x₂ (Finset.mem_filter.mp hx₂).2).symm) h2)
      (fun b hb ↦ ⟨(0, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hb).2⟩, rfl⟩)
  have hmul : (Finset.univ.image hom).card * bk.card = 64 := by
    rw [← hK_eq_BK, card_image_mul_card_ker_symp u]
  have himg_le : (Finset.univ.image hom).card ≤ 2 ^ k :=
    (Finset.card_le_univ _).trans_eq (by simp [ZMod.card, Fintype.card_fin])
  have hb_iff (b : Fin 3 → ZMod 2) : b ∈ bk ↔ ∀ r : Fin k, dot3 b (pu r).1 = 0 := by
    dsimp only [pu]; simp only [bk, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, hom,
      sympHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, pauliSymplecticForm_def, Pi.zero_apply,
      zero_mul, zero_add, ← dot3_eq_sum]
  have hqr_ne (r : Fin k) (hp0 : (pu r).1 = 0) : (pu r).2 ≠ 0 := fun hq0 ↦ by
    have h0' : pauliSymplecticEquiv 3 0 = (0, 0) := by
      ext i <;> simp [pauliSymplecticEquiv_apply_fst, pauliSymplecticEquiv_apply_snd]
    exact hu r ((pauliSymplecticEquiv 3).injective ((Prod.ext hp0 hq0).trans h0'.symm))
  have hzg : ∃ z g₁ g₂ : Fin 3 → ZMod 2, z ≠ 0 ∧ g₁ ≠ 0 ∧ g₂ ≠ 0 ∧ g₁ ≠ g₂ ∧ dot3 g₁ z = 0 ∧
      dot3 g₂ z = 0 ∧ (∀ b : Fin 3 → ZMod 2, dot3 b z = 0 → hom (0, b) = 0) ∧
      (∀ r : Fin k, (pu r).1 = 0 → dot3 (pu r).2 z = 0 → (pu r).2 = g₁ ∨ (pu r).2 = g₂) := by
    by_cases hp_all : ∀ r : Fin k, (pu r).1 = 0
    · let nz := (Finset.univ : Finset (Fin 3 → ZMod 2)).erase 0
      have hNz_card : nz.card = 7 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; decide
      have hNz_perp {q : Fin 3 → ZMod 2} (hq : q ≠ 0) :
          (nz.filter fun z ↦ dot3 q z = 0).card = 3 := by
        have hfeq : (nz.filter fun z ↦ dot3 q z = 0) =
            (Finset.univ.filter fun z ↦ dot3 q z = 0).erase 0 := by ext z; simp [nz, and_comm]
        rw [hfeq, Finset.card_erase_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [dot3]⟩), card_perp_eq_four hq]
      have hsum_le : (∑ z ∈ nz, (Finset.univ.filter fun r ↦ dot3 (pu r).2 z = 0).card) ≤ 12 := by
        have hswap : (∑ z ∈ nz, (Finset.univ.filter fun r ↦ dot3 (pu r).2 z = 0).card) =
            ∑ r : Fin k, (nz.filter fun z ↦ dot3 (pu r).2 z = 0).card := by
          simp only [Finset.card_filter]; exact Finset.sum_comm
        rw [hswap]; simp_rw [fun r ↦ hNz_perp (hqr_ne r (hp_all r))]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; omega
      have hex_z : ∃ z ∈ nz, (Finset.univ.filter fun r ↦ dot3 (pu r).2 z = 0).card ≤ 1 := by
        by_contra hall
        have h14 : 14 ≤ ∑ z ∈ nz, (Finset.univ.filter fun r ↦ dot3 (pu r).2 z = 0).card := by
          calc 14 = ∑ _ ∈ nz, 2 := by rw [Finset.sum_const, hNz_card]; rfl
            _ ≤ _ := Finset.sum_le_sum fun z hz ↦ by by_contra hlt; exact hall ⟨z, hz, by omega⟩
        omega
      obtain ⟨z, hzNz, hz_le1⟩ := hex_z; have hz_ne : z ≠ 0 := (Finset.mem_erase.mp hzNz).1
      let tSet := (Finset.univ.filter fun r ↦ dot3 (pu r).2 z = 0).image fun r ↦ (pu r).2
      have hT_sub : tSet ⊆ (Finset.univ.filter fun b ↦ dot3 b z = 0).erase 0 := by
        intro q hqT; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hqT
        exact Finset.mem_erase.mpr ⟨hqr_ne r (hp_all r),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩⟩
      obtain ⟨g₁, g₂, hg₁, hg₂, hne, hg₁z, hg₂z, hT⟩ := subset_two_of_card_le_two hz_ne hT_sub
        (Finset.card_image_le.trans (hz_le1.trans (by omega)))
      exact ⟨z, g₁, g₂, hz_ne, hg₁, hg₂, hne, hg₁z, hg₂z,
        fun b _ ↦ (Finset.mem_filter.mp ((hb_iff b).mpr fun r ↦ by simp [hp_all r, dot3])).2,
        fun r _ hrz ↦ hT _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrz⟩))⟩
    · push Not at hp_all; obtain ⟨r₀, hr₀⟩ := hp_all; set z := (pu r₀).1
      have hp_col (r : Fin k) : (pu r).1 = 0 ∨ (pu r).1 = z := by
        by_contra hnot; push Not at hnot
        have hsub2 : bk ⊆ Finset.univ.filter fun b ↦ dot3 b z = 0 ∧ dot3 b (pu r).1 = 0 :=
          fun b hb ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hb_iff b).mp hb r₀,
            (hb_iff b).mp hb r⟩
        have hbk2 : bk.card ≤ 2 :=
          (Finset.card_le_card hsub2).trans_eq (card_common_perp_eq_two hr₀ hnot.1 hnot.2.symm)
        have h16 : (Finset.univ.image hom).card ≤ 16 :=
          himg_le.trans (Nat.pow_le_pow_right (by omega) hk)
        nlinarith
      have hbK_z (b : Fin 3 → ZMod 2) (hbz : dot3 b z = 0) : hom (0, b) = 0 :=
        (Finset.mem_filter.mp ((hb_iff b).mpr fun r ↦ by
          rcases hp_col r with hp | hp
          · simp [hp, dot3]
          · rwa [hp])).2
      let pz := Finset.univ.filter fun b : Fin 3 → ZMod 2 ↦ dot3 b z = 0
      have hPz_card : pz.card = 4 := by
        have hcomm : pz = Finset.univ.filter fun b ↦ dot3 z b = 0 := by ext b; simp [pz, dot3_comm]
        rw [hcomm, card_perp_eq_four hr₀]
      have hbk_le4 : bk.card ≤ 4 := (Finset.card_le_card fun b hb ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hb_iff b).mp hb r₀⟩).trans_eq hPz_card
      have h16_le : 16 ≤ (Finset.univ.image hom).card := by
        have hle_prod := Nat.mul_le_mul_left (Finset.univ.image hom).card hbk_le4
        omega
      have h2k_le : 2 ^ k ≤ 16 := Nat.pow_le_pow_right (by omega) hk
      have himg_eq : (Finset.univ.image hom).card = 2 ^ k := by omega
      let sz := Finset.univ.filter fun r : Fin k ↦ (pu r).1 = 0 ∧ dot3 (pu r).2 z = 0
      let tSet := sz.image fun r ↦ (pu r).2
      have hT_sub : tSet ⊆ pz.erase 0 := by
        intro q hqT; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hqT
        obtain ⟨hp0, hqz⟩ := (Finset.mem_filter.mp hr).2
        exact Finset.mem_erase.mpr ⟨hqr_ne r hp0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqz⟩⟩
      have hT_le2 : tSet.card ≤ 2 := by
        by_contra hgt
        have hPz_e3 : (pz.erase 0).card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [dot3]⟩),
            hPz_card]
        have hT_le3 : tSet.card ≤ 3 := (Finset.card_le_card hT_sub).trans_eq hPz_e3
        have hT_eq : tSet = pz.erase 0 := Finset.eq_of_subset_of_card_le hT_sub (by omega)
        obtain ⟨b₁, b₂, hb₁_ne, hb₂_ne, hb12_0, hb12, hb12_1, hb₁z, hb₂z⟩ :=
          exists_perp_generators hr₀
        obtain ⟨r₁, hr₁, hq₁⟩ := Finset.mem_image.mp (hT_eq ▸ Finset.mem_erase.mpr
          ⟨hb₁_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₁z⟩⟩)
        obtain ⟨r₂, hr₂, hq₂⟩ := Finset.mem_image.mp (hT_eq ▸ Finset.mem_erase.mpr
          ⟨hb₂_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₂z⟩⟩)
        obtain ⟨r₃, hr₃, hq₃⟩ := Finset.mem_image.mp (hT_eq ▸ Finset.mem_erase.mpr ⟨hb12_0,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [dot3_add_left, hb₁z, hb₂z, add_zero]⟩⟩)
        have heval (x : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) (r : Fin k) (hr : r ∈ sz) :
            hom x r = dot3 x.1 (pu r).2 := by
          have hp0 : (pauliSymplecticEquiv 3 (u r)).1 = 0 := (Finset.mem_filter.mp hr).2.1
          dsimp only [pu]; simp only [hom, sympHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            pauliSymplecticForm_def, dot3_eq_sum, hp0, Pi.zero_apply, mul_zero, add_zero]
        have himg_univ : Finset.univ.image hom = Finset.univ :=
          Finset.eq_univ_of_card _ (himg_eq.trans (by simp [ZMod.card, Fintype.card_fin]))
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp
          (himg_univ ▸ Finset.mem_univ (Pi.single r₁ (1 : ZMod 2)))
        have hsum0 : hom x r₁ + hom x r₂ + hom x r₃ = 0 := by
          rw [heval x r₁ hr₁, heval x r₂ hr₂, heval x r₃ hr₃, hq₁, hq₂, hq₃, dot3_add_right,
            ← add_assoc]
          exact (by decide : ∀ a b : ZMod 2, a + b + a + b = 0) (dot3 x.1 b₁) (dot3 x.1 b₂)
        have hr12 : r₂ ≠ r₁ := fun h ↦
          hb12 (hq₁.symm.trans ((congrArg (fun r ↦ (pu r).2) h.symm).trans hq₂))
        have hr13 : r₃ ≠ r₁ := fun h ↦
          hb12_1 (hq₃.symm.trans ((congrArg (fun r ↦ (pu r).2) h).trans hq₁))
        rw [hx, Pi.single_eq_same, Pi.single_eq_of_ne hr12, Pi.single_eq_of_ne hr13] at hsum0
        exact absurd hsum0 (by decide)
      obtain ⟨g₁, g₂, hg₁, hg₂, hne, hg₁z, hg₂z, hT⟩ :=
        subset_two_of_card_le_two hr₀ hT_sub hT_le2
      exact ⟨z, g₁, g₂, hr₀, hg₁, hg₂, hne, hg₁z, hg₂z, hbK_z, fun r hp0 hrz ↦
        hT _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0, hrz⟩))⟩
  obtain ⟨z, g₁, g₂, hz_ne, hg₁, hg₂, hne, hg₁z, hg₂z, hbBK, hqr_mem⟩ := hzg
  obtain ⟨w₁, hw₁g₁, hw₁g₂⟩ := exists_dual_vec hg₁ hg₂ hne
  obtain ⟨w₂, hw₂g₂, hw₂g₁⟩ := exists_dual_vec hg₂ hg₁ hne.symm
  have hinj : Function.Injective (basisMap z w₁ w₂) := by
    rintro ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩ heq
    have hd1 := congrArg (dot3 g₁) heq
    simp only [basisMap, dot3_add_right, dot3_ite_right, hw₁g₁, hw₂g₁, hg₁z, ite_self,
      add_zero] at hd1
    have hc1 : a₁ = a₂ := by cases a₁ <;> cases a₂ <;> first | rfl | exact absurd hd1 (by decide)
    have hd2 := congrArg (dot3 g₂) heq
    simp only [basisMap, dot3_add_right, dot3_ite_right, hw₁g₂, hw₂g₂, hg₂z, ite_self, zero_add,
      add_zero] at hd2
    have hc2 : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> first | rfl | exact absurd hd2 (by decide)
    subst hc1 hc2; have hz_eq : (if c₁ then z else 0) = if c₂ then z else 0 := add_left_cancel heq
    cases c₁ <;> cases c₂
    · rfl
    · exact absurd (by simpa using hz_eq.symm) hz_ne
    · exact absurd (by simpa using hz_eq) hz_ne
    · rfl
  refine ⟨z, w₁, w₂, hz_ne, (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by decide⟩,
    hbBK, fun r hp0 hrz ⟨h1, h2⟩ ↦ ?_⟩
  rcases hqr_mem r hp0 hrz with hq1 | hq2
  · rw [hq1, hw₂g₁] at h2; exact absurd h2 (by decide)
  · rw [hq2, hw₁g₂] at h1; exact absurd h1 (by decide)
private def zmodVecToBool (x : Fin 3 → ZMod 2) : Fin 3 → Bool := fun i ↦ x i == 1
private def boolVecToZMod (y : Fin 3 → Bool) : Fin 3 → ZMod 2 := fun i ↦ if y i then 1 else 0
private lemma boolVecToZMod_zmodVecToBool (x : Fin 3 → ZMod 2) :
    boolVecToZMod (zmodVecToBool x) = x := by
  ext i; rcases zmod2_cases (x i) with h | h <;> simp [boolVecToZMod, zmodVecToBool, h]
private lemma zmodVecToBool_boolVecToZMod (y : Fin 3 → Bool) :
    zmodVecToBool (boolVecToZMod y) = y := by
  ext i; cases h : y i <;> simp [zmodVecToBool, boolVecToZMod, h]
private lemma zmodVecToBool_injective : Function.Injective zmodVecToBool := fun x₁ x₂ h ↦ by
  rw [← boolVecToZMod_zmodVecToBool x₁, h, boolVecToZMod_zmodVecToBool]
private lemma zmodVecToBool_add (x y : Fin 3 → ZMod 2) (i : Fin 3) :
    zmodVecToBool (x + y) i = bne (zmodVecToBool x i) (zmodVecToBool y i) := by
  simp only [zmodVecToBool, Pi.add_apply]
  rcases zmod2_cases (x i) with hx | hx <;> rcases zmod2_cases (y i) with hy | hy <;> simp [hx, hy]
private def zmod2Sign (c : ZMod 2) : ℂ := if c = 0 then 1 else -1
private lemma zmod2Sign_one : zmod2Sign 1 = -1 := by rfl
private lemma zmod2Sign_add (a b : ZMod 2) : zmod2Sign (a + b) = zmod2Sign a * zmod2Sign b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [zmod2Sign, show (1 + 1 : ZMod 2) = 0 by decide]
private lemma zmod2Sign_ne_zero (c : ZMod 2) : zmod2Sign c ≠ 0 := by
  rcases zmod2_cases c with rfl | rfl <;> norm_num [zmod2Sign]
private lemma zmod2Sign_sq (c : ZMod 2) : zmod2Sign c * zmod2Sign c = 1 := by
  rcases zmod2_cases c with rfl | rfl <;> norm_num [zmod2Sign]
private lemma pauliZString_apply {n : ℕ} (b : Fin n → ZMod 2) (i : Fin n) :
    pauliZString b i = if b i = 0 then 0 else 3 := by rfl
private lemma pauliXString_apply {n : ℕ} (b : Fin n → ZMod 2) (i : Fin n) :
    pauliXString b i = if b i = 0 then 0 else 1 := by rfl
private lemma pauliStringMat_pauliZString_eq_diagonal (b : Fin 3 → ZMod 2) :
    pauliStringMat (pauliZString b) =
      Matrix.diagonal fun y : Fin 3 → Bool ↦ zmod2Sign (dot3 b (boolVecToZMod y)) := by
  ext x y; rw [pauliStringMat_apply]; by_cases hxy : x = y
  · subst hxy; rw [Fin.prod_univ_three, Matrix.diagonal_apply_eq, dot3, zmod2Sign_add,
      zmod2Sign_add]
    have h1 (i : Fin 3) : pauliSingleMat (pauliZString b i) (x i) (x i) =
        zmod2Sign (b i * boolVecToZMod x i) := by
      rw [pauliZString_apply]; rcases zmod2_cases (b i) with hb | hb <;>
        simp only [hb, boolVecToZMod, zmod2Sign, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte]
      · simp
      · cases x i <;> simp
    rw [h1 0, h1 1, h1 2]
  · rw [Matrix.diagonal_apply_ne _ hxy]; obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_; rw [pauliZString_apply]
    rcases zmod2_cases (b i) with hb | hb <;> simp only [hb] <;>
      cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢
private def IsZCosetDiag (z : Fin 3 → ZMod 2)
    (M : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) : Prop := ∀ x y : Fin 3 → Bool,
  boolVecToZMod y ≠ boolVecToZMod x → boolVecToZMod y ≠ boolVecToZMod x + z → M x y = 0
private lemma isZCosetDiag_conjTranspose {z : Fin 3 → ZMod 2} {M} (hM : IsZCosetDiag z M) :
    IsZCosetDiag z Mᴴ := fun x y hne hnez ↦ by
  rw [Matrix.conjTranspose_apply, hM y x hne.symm (fun h ↦ hnez <| by
    rw [h, add_assoc, zmod3_self_add, add_zero]), star_zero]
private lemma isZCosetDiag_of_comm_perp {z : Fin 3 → ZMod 2} (hz : z ≠ 0)
    {M : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ} (hcomm : ∀ b : Fin 3 → ZMod 2, dot3 b z = 0 →
      M * pauliStringMat (pauliZString b) = pauliStringMat (pauliZString b) * M) :
    IsZCosetDiag z M := by
  intro x y hne hnez; let d := boolVecToZMod x + boolVecToZMod y
  have hd0 : d ≠ 0 := fun h ↦ hne <| by
    have := congrArg (boolVecToZMod x + ·) h; simpa [d, ← add_assoc, zmod3_self_add] using this
  have hdz : d ≠ z := fun h ↦ hnez <| by
    have := congrArg (boolVecToZMod x + ·) h; simpa [d, ← add_assoc, zmod3_self_add] using this
  obtain ⟨b, hbz, hbd⟩ := exists_perp_sep hz hd0 hdz; have hent := congrFun₂ (hcomm b hbz) x y
  rw [pauliStringMat_pauliZString_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
  have hmul : zmod2Sign (dot3 b (boolVecToZMod x)) * zmod2Sign (dot3 b (boolVecToZMod y)) = -1 := by
    rw [← zmod2Sign_add, ← dot3_add_right, hbd, zmod2Sign_one]
  have hsign : zmod2Sign (dot3 b (boolVecToZMod y)) = -zmod2Sign (dot3 b (boolVecToZMod x)) := by
    linear_combination zmod2Sign (dot3 b (boolVecToZMod x)) * hmul -
      zmod2Sign (dot3 b (boolVecToZMod y)) * zmod2Sign_sq (dot3 b (boolVecToZMod x))
  rw [hsign] at hent
  have hzero : 2 * zmod2Sign (dot3 b (boolVecToZMod x)) * M x y = 0 := by linear_combination -hent
  exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by norm_num) (zmod2Sign_ne_zero _))
private def block2Off (z : Fin 3 → ZMod 2) (M : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
    (χ₁ χ₂ : Fin 3 → ZMod 2) : Matrix Bool Bool ℂ := Matrix.of fun a b ↦
  M (zmodVecToBool (χ₁ + if a then z else 0)) (zmodVecToBool (χ₂ + if b then z else 0))
private def block2 (z : Fin 3 → ZMod 2) (M : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ)
    (χ : Fin 3 → ZMod 2) : Matrix Bool Bool ℂ := block2Off z M χ χ
private def det2 (B : Matrix Bool Bool ℂ) : ℂ :=
  B false false * B true true - B false true * B true false
private lemma det2_one : det2 1 = 1 := by simp [det2]
private lemma det2_mul (A B : Matrix Bool Bool ℂ) : det2 (A * B) = det2 A * det2 B := by
  simp only [det2, Matrix.mul_apply, Fintype.sum_bool]; ring
private lemma det2_smul (c : ℂ) (A : Matrix Bool Bool ℂ) : det2 (c • A) = c ^ 2 * det2 A := by
  simp only [det2, Matrix.smul_apply, smul_eq_mul]; ring
private lemma det2_conjTranspose (A : Matrix Bool Bool ℂ) : det2 Aᴴ = star (det2 A) := by
  simp only [det2, Matrix.conjTranspose_apply, star_sub, star_mul']; ring
private lemma coset_elem_eq_iff {z : Fin 3 → ZMod 2} (hz : z ≠ 0) (χ : Fin 3 → ZMod 2)
    (a b : Bool) :
    zmodVecToBool (χ + if a then z else 0) = zmodVecToBool (χ + if b then z else 0) ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩; have hz' := add_left_cancel (zmodVecToBool_injective h)
  cases a <;> cases b
  · rfl
  · simp only [↓reduceIte, Bool.false_eq_true] at hz'; exact absurd hz'.symm hz
  · simp only [↓reduceIte, Bool.false_eq_true] at hz'; exact absurd hz' hz
  · rfl
private lemma block2_one {z : Fin 3 → ZMod 2} (hz : z ≠ 0) (χ : Fin 3 → ZMod 2) :
    block2 z 1 χ = 1 := by
  ext a b; simp [block2, block2Off, Matrix.one_apply, coset_elem_eq_iff hz χ a b]
private lemma block2Off_mul {z : Fin 3 → ZMod 2} (hz : z ≠ 0)
    {M N : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ} (hM : IsZCosetDiag z M)
    (χ₁ χ₂ : Fin 3 → ZMod 2) : block2Off z (M * N) χ₁ χ₂ = block2 z M χ₁ * block2Off z N χ₁ χ₂ := by
  ext a b; simp only [block2, block2Off, Matrix.of_apply, Matrix.mul_apply]
  let f (c : Bool) : Fin 3 → Bool := zmodVecToBool (χ₁ + if c then z else 0)
  rw [← Finset.sum_subset (s₁ := Finset.univ.image f) (Finset.subset_univ _)]
  · rw [Finset.sum_image fun c₁ _ c₂ _ hc ↦ (coset_elem_eq_iff hz χ₁ c₁ c₂).mp hc]
  · intro y _ hy
    have hy0 : boolVecToZMod y ≠ χ₁ := fun h ↦ hy <| Finset.mem_image.mpr
      ⟨false, Finset.mem_univ _, by simp [f, ← h, zmodVecToBool_boolVecToZMod]⟩
    have hyz : boolVecToZMod y ≠ χ₁ + z := fun h ↦ hy <| Finset.mem_image.mpr
      ⟨true, Finset.mem_univ _, by simp [f, ← h, zmodVecToBool_boolVecToZMod]⟩
    cases a
    · rw [hM (f false) y (by simpa [f, boolVecToZMod_zmodVecToBool] using hy0)
        (by simpa [f, boolVecToZMod_zmodVecToBool] using hyz), zero_mul]
    · rw [hM (f true) y (by simpa [f, boolVecToZMod_zmodVecToBool] using hyz)
        (by simpa [f, boolVecToZMod_zmodVecToBool, add_assoc, zmod3_self_add] using hy0), zero_mul]
private lemma block2_mul {z : Fin 3 → ZMod 2} (hz : z ≠ 0)
    {M N : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ} (hM : IsZCosetDiag z M)
    (χ : Fin 3 → ZMod 2) : block2 z (M * N) χ = block2 z M χ * block2 z N χ :=
  block2Off_mul hz hM χ χ
private lemma det2_pauliTGate_of_traceless {s : ℤ} (hs : s = 1 ∨ s = -1) {A : Matrix Bool Bool ℂ}
    (hA2 : A * A = 1) (htr : A false false + A true true = 0) :
    det2 (tCoeffP • (1 : Matrix Bool Bool ℂ) + tCoeffM s • A) = eighthRootPhase := by
  have hent := congrFun₂ hA2 false false
  simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply_eq] at hent
  have hs2 : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  simp only [det2, tCoeffP, tCoeffM, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, smul_eq_mul, mul_one, mul_zero, zero_add]
  linear_combination ((1 + eighthRootPhase) / 2 * (s : ℂ) * ((1 - eighthRootPhase) / 2) +
    ((s : ℂ) * ((1 - eighthRootPhase) / 2)) ^ 2 * A false false) * htr -
    ((s : ℂ) * ((1 - eighthRootPhase) / 2)) ^ 2 * hent - ((1 - eighthRootPhase) / 2) ^ 2 * hs2
private lemma pauliSymplecticEquiv_pauliZString (b : Fin 3 → ZMod 2) :
    pauliSymplecticEquiv 3 (pauliZString b) = (0, b) := by
  apply Prod.ext <;> ext i
  · rw [pauliSymplecticEquiv_apply_fst]; dsimp only; rw [pauliZString_apply]
    rcases zmod2_cases (b i) with h | h <;> simp [h]
  · rw [pauliSymplecticEquiv_apply_snd]; dsimp only; rw [pauliZString_apply]
    rcases zmod2_cases (b i) with h | h <;> simp [h]
private lemma isZCosetDiag_and_det2_pauliTGate {z w₁ w₂ : Fin 3 → ZMod 2} (hz : z ≠ 0)
    {s : ℤ} (hs : s = 1 ∨ s = -1) {u₀ : Fin 3 → Fin 4}
    (hb : ∀ b : Fin 3 → ZMod 2, dot3 b z = 0 →
      pauliSymplecticForm (0, b) (pauliSymplecticEquiv 3 u₀) = 0)
    (hq : (pauliSymplecticEquiv 3 u₀).1 = 0 → dot3 ((pauliSymplecticEquiv 3 u₀).2) z = 0 →
      ¬ (dot3 ((pauliSymplecticEquiv 3 u₀).2) w₁ = 1 ∧
          dot3 ((pauliSymplecticEquiv 3 u₀).2) w₂ = 1)) :
    IsZCosetDiag z (pauliTGate s u₀) ∧
      det2 (block2 z (pauliTGate s u₀) w₁) * det2 (block2 z (pauliTGate s u₀) w₂) =
        det2 (block2 z (pauliTGate s u₀) 0) * det2 (block2 z (pauliTGate s u₀) (w₁ + w₂)) := by
  have hP_comm : ∀ b : Fin 3 → ZMod 2, dot3 b z = 0 →
      pauliStringMat u₀ * pauliStringMat (pauliZString b) =
        pauliStringMat (pauliZString b) * pauliStringMat u₀ := fun b hbz ↦ by
    rw [pauliStringMat_mul_comm_symplectic, pauliSymplecticEquiv_pauliZString,
      pauliSymplecticForm_comm, hb b hbz]; simp
  have hP_coset : IsZCosetDiag z (pauliStringMat u₀) := isZCosetDiag_of_comm_perp hz hP_comm
  refine ⟨isZCosetDiag_of_comm_perp hz fun b hbz ↦ by
    simp [pauliTGate, add_mul, mul_add, hP_comm b hbz], ?_⟩
  have hBP_sq (χ : Fin 3 → ZMod 2) :
      block2 z (pauliStringMat u₀) χ * block2 z (pauliStringMat u₀) χ = 1 := by
    rw [← block2_mul hz hP_coset, pauliStringMat_mul_self, block2_one hz]
  have hBR_eq (χ : Fin 3 → ZMod 2) : block2 z (pauliTGate s u₀) χ =
      tCoeffP • 1 + tCoeffM s • block2 z (pauliStringMat u₀) χ := by
    rw [← block2_one hz χ]; ext a b; rfl
  rcases eq_zero_or_eq_of_perp hz (fun b hbz ↦ by
    simpa [pauliSymplecticForm_def, dot3_eq_sum] using hb b hbz) with hp0 | hpz
  · set q₀ := (pauliSymplecticEquiv 3 u₀).2
    have hu₀_eq : u₀ = pauliZString q₀ := (pauliSymplecticEquiv 3).injective <| by
      rw [pauliSymplecticEquiv_pauliZString]; exact Prod.ext hp0 rfl
    rcases zmod2_cases (dot3 q₀ z) with hqz0 | hqz1
    · have hBP_eq (χ : Fin 3 → ZMod 2) :
          block2 z (pauliStringMat u₀) χ = zmod2Sign (dot3 q₀ χ) • 1 := by
        ext a b; rw [hu₀_eq, pauliStringMat_pauliZString_eq_diagonal, block2, block2Off,
          Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hab : a = b
        · subst hab; rw [Matrix.diagonal_apply_eq, ite_eq_left rfl, mul_one,
            boolVecToZMod_zmodVecToBool, dot3_add_right, dot3_ite_right, hqz0]; cases a <;> simp
        · rw [Matrix.diagonal_apply_ne _ (mt (coset_elem_eq_iff hz χ a b).mp hab),
            ite_eq_right hab, mul_zero]
      have hf (χ : Fin 3 → ZMod 2) : det2 (block2 z (pauliTGate s u₀) χ) =
          (tCoeffP + tCoeffM s * zmod2Sign (dot3 q₀ χ)) ^ 2 := by
        rw [hBR_eq χ, hBP_eq χ, smul_smul, ← add_smul, det2_smul, det2_one, mul_one]
      rw [hf w₁, hf w₂, hf 0, hf (w₁ + w₂), dot3_add_right, show dot3 q₀ 0 = 0 by simp [dot3]]
      have hnot11 := hq hp0 hqz0
      rcases zmod2_cases (dot3 q₀ w₁) with h1 | h1 <;> rcases zmod2_cases (dot3 q₀ w₂) with h2 | h2
      · rw [h1, h2, add_zero]
      · rw [h1, h2, zero_add]
      · rw [h1, h2, add_zero]; ring
      · exact absurd ⟨h1, h2⟩ hnot11
    · have hdet_eq (χ : Fin 3 → ZMod 2) :
          det2 (block2 z (pauliTGate s u₀) χ) = eighthRootPhase := by
        rw [hBR_eq χ]; refine det2_pauliTGate_of_traceless hs (hBP_sq χ) ?_
        rw [hu₀_eq, pauliStringMat_pauliZString_eq_diagonal, block2, block2Off]
        simp only [Matrix.of_apply, ↓reduceIte, Bool.false_eq_true, add_zero,
          Matrix.diagonal_apply_eq, boolVecToZMod_zmodVecToBool, dot3_add_right, hqz1,
          zmod2Sign_add, zmod2Sign_one]; ring
      rw [hdet_eq, hdet_eq, hdet_eq, hdet_eq]
  · have hdet_eq (χ : Fin 3 → ZMod 2) :
        det2 (block2 z (pauliTGate s u₀) χ) = eighthRootPhase := by
      rw [hBR_eq χ]; refine det2_pauliTGate_of_traceless hs (hBP_sq χ) ?_
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
      have hdiag0 (y : Fin 3 → Bool) : pauliStringMat u₀ y y = 0 := by
        have hfst : (pauliSymplecticEquiv1 (u₀ i)).1 ≠ 0 := congrFun hpz i ▸ hi
        have h0 : pauliSingleMat (u₀ i) (y i) (y i) = 0 := by
          generalize hm : u₀ i = m at hfst ⊢; fin_cases m <;> cases y i <;> simp at hfst ⊢
        rw [pauliStringMat_apply]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0
      rw [block2, block2Off]; simp only [Matrix.of_apply, hdiag0, add_zero]
    rw [hdet_eq, hdet_eq, hdet_eq, hdet_eq]
private lemma isZCosetDiag_and_det2_rotProd {k : ℕ} {z w₁ w₂ : Fin 3 → ZMod 2} (hz : z ≠ 0)
    {s : Fin k → ℤ} (hs : ∀ r, s r = 1 ∨ s r = -1) {u : Fin k → Fin 3 → Fin 4}
    (hb : ∀ b : Fin 3 → ZMod 2, dot3 b z = 0 → sympHom u (0, b) = 0)
    (hq : ∀ r : Fin k, (pauliSymplecticEquiv 3 (u r)).1 = 0 →
      dot3 ((pauliSymplecticEquiv 3 (u r)).2) z = 0 →
        ¬ (dot3 ((pauliSymplecticEquiv 3 (u r)).2) w₁ = 1 ∧
            dot3 ((pauliSymplecticEquiv 3 (u r)).2) w₂ = 1)) :
    IsZCosetDiag z (rotProd s u) ∧
      det2 (block2 z (rotProd s u) w₁) * det2 (block2 z (rotProd s u) w₂) =
        det2 (block2 z (rotProd s u) 0) * det2 (block2 z (rotProd s u) (w₁ + w₂)) := by
  induction k with
  | zero => exact ⟨fun _ _ hne _ ↦ Matrix.one_apply_ne fun h ↦ hne (h ▸ rfl),
      by simp [rotProd, block2_one hz, det2_one]⟩
  | succ k ih =>
    obtain ⟨hR0_coset, hR0_det⟩ := isZCosetDiag_and_det2_pauliTGate hz (hs 0)
      (fun b hbz ↦ congrFun (hb b hbz) 0) (hq 0)
    obtain ⟨hD_coset, hD_det⟩ := ih (fun r ↦ hs r.succ)
      (fun b hbz ↦ funext fun r ↦ congrFun (hb b hbz) r.succ) (fun r ↦ hq r.succ)
    refine ⟨fun x y hne hnez ↦ ?_, ?_⟩
    · rw [rotProd, Matrix.mul_apply]; refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases ht0 : boolVecToZMod t = boolVecToZMod x
      · rw [hD_coset t y (ht0 ▸ hne) (ht0 ▸ hnez), mul_zero]
      · by_cases htz : boolVecToZMod t = boolVecToZMod x + z
        · rw [hD_coset t y (htz ▸ hnez)
            (by rw [htz, add_assoc, zmod3_self_add, add_zero]; exact hne), mul_zero]
        · rw [hR0_coset x t ht0 htz, zero_mul]
    · simp only [rotProd, block2_mul hz hR0_coset, det2_mul]
      linear_combination
        det2 (block2 z (rotProd (fun r ↦ s r.succ) (fun r ↦ u r.succ)) w₁) *
          det2 (block2 z (rotProd (fun r ↦ s r.succ) (fun r ↦ u r.succ)) w₂) * hR0_det +
        det2 (block2 z (pauliTGate (s 0) (u 0)) 0) *
          det2 (block2 z (pauliTGate (s 0) (u 0)) (w₁ + w₂)) * hD_det
private lemma pauliStringMat_pauliXString_mul (w : Fin 3 → ZMod 2)
    (M : Matrix (Fin 3 → Bool) (Fin 3 → Bool) ℂ) (x y : Fin 3 → Bool) :
    (pauliStringMat (pauliXString w) * M) x y = M (zmodVecToBool (boolVecToZMod x + w)) y := by
  have hent (a b : Fin 3 → Bool) : pauliStringMat (pauliXString w) a b =
      if b = zmodVecToBool (boolVecToZMod a + w) then 1 else 0 := by
    rw [pauliStringMat_apply]
    have hbit (i : Fin 3) : pauliSingleMat (pauliXString w i) (a i) (b i) =
        if b i = zmodVecToBool (boolVecToZMod a + w) i then 1 else 0 := by
      rw [zmodVecToBool_add, zmodVecToBool_boolVecToZMod, pauliXString_apply]
      simp only [zmodVecToBool]
      rcases zmod2_cases (w i) with hw | hw <;> simp only [hw] <;> cases a i <;> cases b i <;> simp
    by_cases h : b = zmodVecToBool (boolVecToZMod a + w)
    · subst h; rw [ite_eq_left rfl]
      exact Finset.prod_eq_one fun i _ ↦ by rw [hbit i, ite_eq_left rfl]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h; rw [ite_eq_right h]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hbit i, ite_eq_right hi])
  rw [Matrix.mul_apply, Finset.sum_eq_single (zmodVecToBool (boolVecToZMod x + w))]
  · rw [hent, ite_eq_left rfl, one_mul]
  · intro t _ ht; rw [hent, ite_eq_right ht, zero_mul]
  · exact fun hm ↦ absurd (Finset.mem_univ _) hm
private lemma det2_clifford_rel {z : Fin 3 → ZMod 2} (hz : z ≠ 0) (w₁ w₂ : Fin 3 → ZMod 2)
    {C : Matrix.unitaryGroup (Fin 3 → Bool) ℂ} (hC : C ∈ cliffordGroup 3)
    (hC_coset : IsZCosetDiag z C.1) : det2 (block2 z C.1 w₁) * det2 (block2 z C.1 w₂) =
      det2 (block2 z C.1 0) * det2 (block2 z C.1 (w₁ + w₂)) := by
  obtain ⟨c, v, _, hconj_sub⟩ := (mem_pauliGroup_iff _).mp
    (conj_mem_pauliGroup_of_mem_cliffordGroup ((cliffordGroup 3).inv_mem hC)
      (pauliStringUnitary_mem_pauliGroup (pauliXString w₁)))
  have hCinv_coe : (C⁻¹).1 = C.1ᴴ := Matrix.star_eq_conjTranspose C.1
  have hconj : C.1ᴴ * (pauliStringMat (pauliXString w₁) * C.1) = c • pauliStringMat v := by
    simpa [Subgroup.coe_mul, inv_inv, coe_pauliStringUnitary, hCinv_coe, Matrix.mul_assoc]
      using hconj_sub
  have hshift_block (χ : Fin 3 → ZMod 2) :
      block2Off z (pauliStringMat (pauliXString w₁) * C.1) χ (χ + w₁) = block2 z C.1 (χ + w₁) := by
    ext a b; simp only [block2, block2Off, Matrix.of_apply, pauliStringMat_pauliXString_mul,
      boolVecToZMod_zmodVecToBool]
    rw [show χ + (if a then z else 0) + w₁ = χ + w₁ + (if a then z else 0) by abel]
  have hblk_conj (χ : Fin 3 → ZMod 2) : (block2 z C.1 χ)ᴴ * block2 z C.1 (χ + w₁) =
      block2Off z (c • pauliStringMat v) χ (χ + w₁) := by
    have hadj : (block2 z C.1 χ)ᴴ = block2 z C.1ᴴ χ := by ext a b; rfl
    rw [hadj, ← hshift_block, ← block2Off_mul hz (isZCosetDiag_conjTranspose hC_coset), hconj]
  let psign (m : Fin 4) (β : Bool) : ℂ := if β && (m == 2 || m == 3) then -1 else 1
  have hpsign (m : Fin 4) (β α₁ α₂ : Bool) :
      pauliSingleMat m (bne β α₁) (bne β α₂) = psign m β * pauliSingleMat m α₁ α₂ := by
    fin_cases m <;> cases β <;> cases α₁ <;> cases α₂ <;> simp [psign]
  let signS : ℂ := ∏ i : Fin 3, psign (v i) (zmodVecToBool w₂ i)
  have hS2 : signS ^ 2 = 1 := by
    dsimp only [signS]; rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun i _ ↦ ?_; dsimp only [psign]; split_ifs <;> norm_num
  have hP_shift : block2Off z (c • pauliStringMat v) w₂ (w₂ + w₁) =
      signS • block2Off z (c • pauliStringMat v) 0 w₁ := by
    ext a b; simp only [block2Off, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      pauliStringMat_apply, zero_add]
    have hrew (i : Fin 3) : pauliSingleMat (v i) (zmodVecToBool (w₂ + if a then z else 0) i)
        (zmodVecToBool (w₂ + w₁ + if b then z else 0) i) = psign (v i) (zmodVecToBool w₂ i) *
          pauliSingleMat (v i) (zmodVecToBool (if a then z else 0) i)
            (zmodVecToBool (w₁ + if b then z else 0) i) := by
      rw [show w₂ + w₁ + (if b then z else 0) = w₂ + (w₁ + if b then z else 0) by abel,
        zmodVecToBool_add, zmodVecToBool_add, hpsign]
    simp_rw [hrew, Finset.prod_mul_distrib]; dsimp only [signS]; ring
  have hdet_eq : det2 ((block2 z C.1 w₂)ᴴ * block2 z C.1 (w₂ + w₁)) =
      det2 ((block2 z C.1 0)ᴴ * block2 z C.1 (0 + w₁)) := by
    rw [hblk_conj w₂, hblk_conj 0, zero_add, hP_shift, det2_smul, hS2, one_mul]
  rw [zero_add, add_comm w₂ w₁, det2_mul, det2_mul, det2_conjTranspose, det2_conjTranspose]
    at hdet_eq
  have hunit_det (χ : Fin 3 → ZMod 2) :
      det2 (block2 z C.1 χ) * star (det2 (block2 z C.1 χ)) = 1 := by
    have hC1 : C.1ᴴ * C.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp C.2
    have hadj : (block2 z C.1 χ)ᴴ = block2 z C.1ᴴ χ := by ext a b; rfl
    have hb1 : (block2 z C.1 χ)ᴴ * block2 z C.1 χ = 1 := by
      rw [hadj, ← block2_mul hz (isZCosetDiag_conjTranspose hC_coset), hC1, block2_one hz]
    have hd := congrArg det2 hb1
    rw [det2_mul, det2_conjTranspose, det2_one, mul_comm] at hd; exact hd
  linear_combination -det2 (block2 z C.1 w₁) * det2 (block2 z C.1 w₂) * hunit_det 0 -
    det2 (block2 z C.1 0) * det2 (block2 z C.1 w₂) * hdet_eq +
    det2 (block2 z C.1 0) * det2 (block2 z C.1 (w₁ + w₂)) * hunit_det w₂

/-- The $3$-qubit $\mathrm{CCZ}$ gate has unitary $T$-count at least $5$:
$t(\mathrm{CCZ}) \ge 5$. -/
theorem five_le_tCount_cczUnitary : (5 : WithTop ℕ) ≤ tCount cczUnitary := by
  cases hk_opt : tCount cczUnitary with
  | top => exact le_top
  | coe k =>
    have hk5 : 5 ≤ k := by
      by_contra hlt; have hk_le : k ≤ 4 := by omega
      obtain ⟨cClif, s, u, hC, hs, hu, hccz_eq⟩ := exists_rotProd_of_hasSynthesisCount
        (exists_hasSynthesisCount_of_gateSynthesisCount_eq_coe (tCount_def cczUnitary ▸ hk_opt))
      have hDD_adj : rotProd s u * (rotProd s u)ᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff.mp (rotProd_mem_unitaryGroup hs u)
      have hccz_self : cczUnitary.1ᴴ = cczUnitary.1 := by
        rw [coe_cczUnitary, multiCtrlZMat_conjTranspose]
      have hker_fst (x : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)) (hx : sympHom u x = 0) :
          x.1 = 0 := by
        by_contra hx1; let w := (pauliSymplecticEquiv 3).symm x
        have hwx : pauliSymplecticEquiv 3 w = x := (pauliSymplecticEquiv 3).apply_symm_apply x
        have hD_comm : rotProd s u * pauliStringMat w = pauliStringMat w * rotProd s u := by
          refine rotProd_comm_of_forall s u _ fun r ↦ ?_
          have hxr : pauliSymplecticForm x (pauliSymplecticEquiv 3 (u r)) = 0 := congrFun hx r
          rw [pauliStringMat_mul_comm_symplectic, hwx, pauliSymplecticForm_comm, hxr]; simp
        obtain ⟨c, v, _, hconj_sub⟩ := (mem_pauliGroup_iff _).mp
          (conj_mem_pauliGroup_of_mem_cliffordGroup hC (pauliStringUnitary_mem_pauliGroup w))
        have hCinv_coe : (cClif⁻¹).1 = cClif.1ᴴ := Matrix.star_eq_conjTranspose cClif.1
        have hconj_C : cClif.1 * pauliStringMat w * cClif.1ᴴ = c • pauliStringMat v := by
          simpa [Subgroup.coe_mul, coe_pauliStringUnitary, hCinv_coe] using hconj_sub
        have hconj_ccz : cczUnitary.1 * pauliStringMat w * cczUnitary.1 = c • pauliStringMat v :=
          calc cczUnitary.1 * pauliStringMat w * cczUnitary.1
              = (cClif.1 * rotProd s u) * pauliStringMat w * (cClif.1 * rotProd s u)ᴴ := by
                  rw [← hccz_eq, hccz_self]
            _ = cClif.1 * pauliStringMat w * (rotProd s u * (rotProd s u)ᴴ) * cClif.1ᴴ := by
                  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc cClif.1, hD_comm]
                  simp only [Matrix.mul_assoc]
            _ = c • pauliStringMat v := by rw [hDD_adj, Matrix.mul_one, hconj_C]
        exact ccz_not_conj_pauli_of_fst_ne_zero (hwx.symm ▸ hx1) ⟨c, v, hconj_ccz⟩
      obtain ⟨z, w₁, w₂, hz, hbij, hbK, hq⟩ := exists_good_basis_of_ker hk_le hu hker_fst
      obtain ⟨hD_coset, hD_det⟩ := isZCosetDiag_and_det2_rotProd hz hs hbK hq
      have hC_eq : cClif.1 = cczUnitary.1 * (rotProd s u)ᴴ := by
        rw [← Matrix.mul_one cClif.1, ← hDD_adj, ← Matrix.mul_assoc, ← hccz_eq]
      have hC_coset : IsZCosetDiag z cClif.1 := fun x y hne hnez ↦ by
        rw [hC_eq, coe_cczUnitary_eq_diagonal, Matrix.diagonal_mul,
          isZCosetDiag_conjTranspose hD_coset x y hne hnez, mul_zero]
      have hC_det := det2_clifford_rel hz w₁ w₂ hC hC_coset
      have hccz_det_rel : det2 (block2 z cczUnitary.1 w₁) * det2 (block2 z cczUnitary.1 w₂) =
          det2 (block2 z cczUnitary.1 0) * det2 (block2 z cczUnitary.1 (w₁ + w₂)) := by
        have hblk (χ : Fin 3 → ZMod 2) : det2 (block2 z cczUnitary.1 χ) =
            det2 (block2 z cClif.1 χ) * det2 (block2 z (rotProd s u) χ) := by
          rw [hccz_eq, block2_mul hz hC_coset, det2_mul]
        rw [hblk, hblk, hblk, hblk]
        linear_combination
          det2 (block2 z (rotProd s u) w₁) * det2 (block2 z (rotProd s u) w₂) * hC_det +
          det2 (block2 z cClif.1 0) * det2 (block2 z cClif.1 (w₁ + w₂)) * hD_det
      let ones3 : Fin 3 → ZMod 2 := fun _ ↦ 1
      obtain ⟨⟨⟨c₁, c₂⟩, a₀⟩, hones⟩ := hbij.surjective ones3
      have hdet_ccz (b₁ b₂ : Bool) :
          det2 (block2 z cczUnitary.1 ((if b₁ then w₁ else 0) + (if b₂ then w₂ else 0))) =
            if b₁ = c₁ ∧ b₂ = c₂ then -1 else 1 := by
        set χ := (if b₁ then w₁ else 0) + (if b₂ then w₂ else 0)
        have hhit (a : Bool) : (zmodVecToBool (χ + if a then z else 0) 0 &&
            zmodVecToBool (χ + if a then z else 0) 1 &&
            zmodVecToBool (χ + if a then z else 0) 2) = true ↔ (b₁ = c₁ ∧ b₂ = c₂) ∧ a = a₀ := by
          have hv (v : Fin 3 → ZMod 2) :
              (zmodVecToBool v 0 && zmodVecToBool v 1 && zmodVecToBool v 2) = true ↔ v = ones3 := by
            simp only [zmodVecToBool, Bool.and_eq_true, beq_iff_eq]
            exact ⟨fun ⟨⟨h0, h1⟩, h2⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption,
              fun h ↦ h ▸ ⟨⟨rfl, rfl⟩, rfl⟩⟩
          rw [hv, ← hones]
          change basisMap z w₁ w₂ ((b₁, b₂), a) = basisMap z w₁ w₂ ((c₁, c₂), a₀) ↔ _
          rw [hbij.injective.eq_iff, Prod.ext_iff, Prod.ext_iff]
        have hoff (a b : Bool) (hab : a ≠ b) : block2 z cczUnitary.1 χ a b = 0 := by
          change cczUnitary.1 (zmodVecToBool (χ + if a then z else 0))
            (zmodVecToBool (χ + if b then z else 0)) = 0
          rw [coe_cczUnitary_eq_diagonal]
          exact Matrix.diagonal_apply_ne _ (mt (coset_elem_eq_iff hz χ a b).mp hab)
        have hdiag (a : Bool) : block2 z cczUnitary.1 χ a a =
            if (b₁ = c₁ ∧ b₂ = c₂) ∧ a = a₀ then -1 else 1 := by
          change cczUnitary.1 (zmodVecToBool (χ + if a then z else 0))
            (zmodVecToBool (χ + if a then z else 0)) = _
          rw [coe_cczUnitary_eq_diagonal, Matrix.diagonal_apply_eq]
          exact ite_congr (propext (hhit a)) (fun _ ↦ rfl) (fun _ ↦ rfl)
        rw [det2, hdiag false, hdiag true, hoff false true Bool.false_ne_true,
          hoff true false Bool.false_ne_true.symm, mul_zero, sub_zero]
        by_cases hbc : b₁ = c₁ ∧ b₂ = c₂ <;> cases a₀ <;> simp [hbc]
      have hw1_eq := hdet_ccz true false; have hw2_eq := hdet_ccz false true
      have h0_eq := hdet_ccz false false; have hw12_eq := hdet_ccz true true
      simp only [↓reduceIte, Bool.false_eq_true, add_zero, zero_add] at hw1_eq hw2_eq h0_eq hw12_eq
      rw [hw1_eq, hw2_eq, h0_eq, hw12_eq] at hccz_det_rel
      cases c₁ <;> cases c₂ <;> norm_num at hccz_det_rel
    exact WithTop.coe_le_coe.mpr hk5

/-- The $3$-qubit Toffoli gate has unitary $T$-count at least $5$: $t(\mathrm{Toffoli}) \ge 5$. -/
theorem five_le_tCount_toffoliUnitary : (5 : WithTop ℕ) ≤ tCount toffoliUnitary := by
  rw [tCount_toffoliUnitary_eq_tCount_cczUnitary]; exact five_le_tCount_cczUnitary

/-- The $3$-qubit $\mathrm{CCZ}$ gate does not belong to the $3$-qubit Clifford group
$\mathcal{C}_3$. -/
theorem cczUnitary_not_mem_cliffordGroup : cczUnitary ∉ cliffordGroup 3 := by
  intro h; have h5 := five_le_tCount_cczUnitary
  rw [(tCount_eq_zero_iff cczUnitary).mpr h] at h5; exact absurd h5 (by decide)

/-- The $3$-qubit Toffoli gate does not belong to the $3$-qubit Clifford group
$\mathcal{C}_3$. -/
theorem toffoliUnitary_not_mem_cliffordGroup : toffoliUnitary ∉ cliffordGroup 3 := by
  intro h; have h5 := five_le_tCount_toffoliUnitary
  rw [(tCount_eq_zero_iff toffoliUnitary).mpr h] at h5; exact absurd h5 (by decide)

/-- The $3$-qubit Toffoli gate has positive unitary $T$-count $t(\mathrm{Toffoli}) \ge 1$. -/
theorem one_le_tCount_toffoliUnitary : (1 : WithTop ℕ) ≤ tCount toffoliUnitary :=
  le_trans (by decide : (1 : WithTop ℕ) ≤ 5) five_le_tCount_toffoliUnitary

/-- On the $3$-qubit Toffoli gate, the supremum of the operational magic-state cost over all
$3$-qubit stabilizer inputs is strictly smaller than the unitary $T$-count:
$\sup_{|\phi\rangle \in \mathrm{Stab}_3}
  w_s(\mathrm{Toffoli}|\phi\rangle\langle\phi|\mathrm{Toffoli}^\dagger) < t(\mathrm{Toffoli})$. -/
theorem iSup_magicStateCost_lt_tCount_toffoliUnitary :
    (⨆ φ : {φ : QubitSpace 3 // IsStabilizerState φ},
      magicStateCost (ketProj (matAction toffoliUnitary.1 φ.1))) < tCount toffoliUnitary :=
  lt_of_le_of_lt iSup_magicStateCost_toffoliUnitary_le_four
    (lt_of_lt_of_le (by decide : (4 : WithTop ℕ) < 5) five_le_tCount_toffoliUnitary)

/-- There exists a $3$-qubit unitary $U$ whose worst-case operational magic-state cost over all
$3$-qubit stabilizer inputs is strictly smaller than its unitary $T$-count:
$\sup_{|\phi\rangle \in \mathrm{Stab}_3} w_s(U|\phi\rangle\langle\phi|U^\dagger) < t(U)$. -/
theorem exists_unitary_iSup_magicStateCost_lt_tCount :
    ∃ U : Matrix.unitaryGroup (Fin 3 → Bool) ℂ,
      (⨆ φ : {φ : QubitSpace 3 // IsStabilizerState φ},
        magicStateCost (ketProj (matAction U.1 φ.1))) < tCount U :=
  ⟨toffoliUnitary, iSup_magicStateCost_lt_tCount_toffoliUnitary⟩

end FiveLowerBoundAndSeparation

end Papers.arxiv_2103_09999
