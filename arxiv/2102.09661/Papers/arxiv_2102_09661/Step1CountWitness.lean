module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Mickelin, Sertac Karaman, "Recovering
   orthogonal tensors under arbitrarily strong, but locally correlated, noise",
   arXiv:2102.09661, https://arxiv.org/abs/2102.09661. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09661.Defs
public import Papers.arxiv_2102_09661.Genericity
public import Papers.arxiv_2102_09661.Step1Sylvester

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Generic Orthogonal Factor Matrix Witness for `lemma:count` Part 1

Constructs the single generic factor matrix `B_star : Matrix (Fin n) (Fin r) ℝ` with
orthonormal columns used in `Step1Count.lean` to simultaneously make all `K × K` minors of its
three `K`-column blocks nonsingular and force triviality of coupled `Bad0, Bad2, Bad4` blocks.
-/

public section

namespace Papers.arxiv_2102_09661

open scoped BigOperators Matrix

section WitnessHelpers

theorem natDist_le_iff {x y d : ℕ} : natDist x y ≤ d ↔ x ≤ y + d ∧ y ≤ x + d := by
  simp only [natDist_def]; omega

theorem mem_nbr_bounds {n d : ℕ} {J : Finset (Fin n)} {lo hi : ℕ}
    (hJ : ∀ j ∈ J, lo ≤ j.1 ∧ j.1 ≤ hi) {p : Fin n}
    (hp : ∃ j ∈ J, natDist p.1 j.1 ≤ d) :
    lo - d ≤ p.1 ∧ p.1 ≤ hi + d := by
  obtain ⟨j, hj, hdist⟩ := hp
  have h := hJ j hj
  rw [natDist_le_iff] at hdist
  omega

/-- Matrix with orthonormal standard basis columns given by an embedding `φ : Fin r ↪ Fin n`. -/
noncomputable def permColMatS1 {n r : ℕ} (φ : Fin r ↪ Fin n) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i k ↦ if i = φ k then 1 else 0

@[simp, grind =] theorem permColMatS1_apply {n r : ℕ} (φ : Fin r ↪ Fin n)
    (i : Fin n) (k : Fin r) :
    permColMatS1 φ i k = if i = φ k then 1 else 0 := by rfl

theorem isOrthonormalCols_permColMatS1 {n r : ℕ} (φ : Fin r ↪ Fin n) :
    (permColMatS1 φ).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext k₁ k₂
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (φ k₁)]
  · by_cases hk : k₁ = k₂
    · subst hk; simp [permColMatS1_apply]
    · have hne : φ k₁ ≠ φ k₂ := fun h ↦ hk (φ.injective h)
      simp [permColMatS1_apply, hk, hne]
  · intro i _ hi; simp [permColMatS1_apply, hi]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem exists_permCol_ext {n r : ℕ} {ι : Type*} [Finite ι]
    (hr : r ≤ n) (α : ι ↪ Fin r) (u : ι ↪ Fin n) :
    ∃ φ : Fin r ↪ Fin n, ∀ x : ι, φ (α x) = u x := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let sR : Finset (Fin r) := Finset.univ.image α
  let sN : Finset (Fin n) := Finset.univ.image u
  have hsR : sR.card = Fintype.card ι := by
    simpa [sR] using Finset.card_image_of_injective Finset.univ α.injective
  have hsN : sN.card = Fintype.card ι := by
    simpa [sN] using Finset.card_image_of_injective Finset.univ u.injective
  have hcR : Fintype.card {k : Fin r // k ∉ sR} = r - Fintype.card ι := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hsR]
  have hcN : Fintype.card {i : Fin n // i ∉ sN} = n - Fintype.card ι := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hsN]
  have hle : Fintype.card {k : Fin r // k ∉ sR} ≤ Fintype.card {i : Fin n // i ∉ sN} := by omega
  obtain ⟨ψ⟩ := Function.Embedding.nonempty_of_card_le hle
  let φFun : Fin r → Fin n := fun k ↦
    if hk : ∃ x : ι, α x = k then u (Classical.choose hk)
    else (ψ ⟨k, fun hmem ↦ by
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem; exact hk ⟨x, hx⟩⟩).1
  have hφ_inj : Function.Injective φFun := by
    intro k₁ k₂ h12
    by_cases h₁ : ∃ x : ι, α x = k₁ <;> by_cases h₂ : ∃ x : ι, α x = k₂
    · simp only [φFun, h₁, h₂, ↓reduceDIte] at h12
      rw [← Classical.choose_spec h₁, ← Classical.choose_spec h₂, u.injective h12]
    · simp only [φFun, h₁, h₂, ↓reduceDIte] at h12
      have hmem : u (Classical.choose h₁) ∈ sN :=
        Finset.mem_image.mpr ⟨Classical.choose h₁, Finset.mem_univ _, rfl⟩
      have hk₂ : k₂ ∉ sR := fun hmem' ↦ by
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem'; exact h₂ ⟨x, hx⟩
      exact absurd (h12 ▸ hmem) (ψ ⟨k₂, hk₂⟩).2
    · simp only [φFun, h₁, h₂, ↓reduceDIte] at h12
      have hmem : u (Classical.choose h₂) ∈ sN :=
        Finset.mem_image.mpr ⟨Classical.choose h₂, Finset.mem_univ _, rfl⟩
      have hk₁ : k₁ ∉ sR := fun hmem' ↦ by
        obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem'; exact h₁ ⟨x, hx⟩
      exact absurd (h12.symm ▸ hmem) (ψ ⟨k₁, hk₁⟩).2
    · simp only [φFun, h₁, h₂, ↓reduceDIte] at h12
      exact congrArg Subtype.val (ψ.injective (Subtype.ext h12))
  refine ⟨⟨φFun, hφ_inj⟩, fun x ↦ ?_⟩
  have hx : ∃ y : ι, α y = α x := ⟨x, rfl⟩
  simp only [Function.Embedding.coeFn_mk, φFun, hx, ↓reduceDIte]
  rw [α.injective (Classical.choose_spec hx)]

private lemma exists_so_truncCols_eq {n r : ℕ} (hr : r < n)
    {A : Matrix (Fin n) (Fin r) ℝ} (hA : A.IsOrthonormalCols) :
    ∃ Q : Matrix.specialOrthogonalGroup (Fin n) ℝ, truncCols hr.le Q.1 = A := by
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦
    if hk : k.1 < r then WithLp.toLp 2 (fun i ↦ A i ⟨k.1, hk⟩) else 0
  let s : Set (Fin n) := {k : Fin n | k.1 < r}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    have hk₁' : k₁.1 < r := hk₁
    have hk₂' : k₂.1 < r := hk₂
    simp only [Set.domRestrict_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    dsimp only [v]
    rw [dite_eq_left hk₁', dite_eq_left hk₂']
    have hAA := congrArg (fun M : Matrix (Fin r) (Fin r) ℝ ↦
      M ⟨k₂.1, hk₂⟩ ⟨k₁.1, hk₁⟩) (Matrix.isOrthonormalCols_iff.mp hA)
    rw [Matrix.mul_apply, Matrix.one_apply] at hAA
    simp only [Matrix.transpose_apply] at hAA
    have heq : (⟨k₂.1, hk₂⟩ : Fin r) = ⟨k₁.1, hk₁⟩ ↔ (⟨k₁, hk₁⟩ : s) = ⟨k₂, hk₂⟩ := by
      simp [Subtype.ext_iff, Fin.ext_iff, eq_comm]
    simpa [heq] using hAA
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let Q₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ b j i
  have hQ₀_orth : Q₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext j k; rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [Q₀, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, eq_comm] using
      orthonormal_iff_ite.mp b.orthonormal k j
  have hQ₀_trunc : truncCols hr.le Q₀ = A := by
    ext i j
    have hj : (⟨j.1, j.2.trans hr⟩ : Fin n) ∈ s := j.2
    have hbv := congrFun (congrArg WithLp.ofLp (hb ⟨j.1, j.2.trans hr⟩ hj)) i
    simpa [truncCols_apply, Q₀, v, j.2] using hbv
  have hdet_sq : Q₀.det * Q₀.det = 1 := by
    have h1 := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ₀_orth)
    simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using h1
  rcases mul_self_eq_one_iff.mp hdet_sq with hpos | hneg
  · exact ⟨⟨Q₀, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hQ₀_orth, hpos⟩⟩, hQ₀_trunc⟩
  · let last : Fin n := ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le r) hr) zero_lt_one⟩
    let D := diagSign ({last} : Finset (Fin n))
    let Q := Q₀ * D
    have hD_tr : Dᵀ = D := by
      ext a c; simp only [Matrix.transpose_apply, D, diagSign_apply]
      by_cases hac : a = c <;> simp [hac, eq_comm]
    have hD_orth : D ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff', hD_tr, diagSign_mul_self]
    have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := mul_mem hQ₀_orth hD_orth
    have hD_det : D.det = -1 := by
      dsimp only [D]; rw [det_diagSign, Finset.card_singleton]; simp
    have hQ_det : Q.det = 1 := by rw [Matrix.det_mul, hneg, hD_det]; norm_num
    refine ⟨⟨Q, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hQ_orth, hQ_det⟩⟩, ?_⟩
    ext i j; simp only [truncCols_apply]; dsimp only [Q]
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨j.1, j.2.trans hr⟩]
    · have hj_lt : j.1 < n - 1 := by have := j.2; omega
      have hne : (⟨j.1, j.2.trans hr⟩ : Fin n) ≠ last := fun h ↦ by
        have hv' := congrArg Fin.val h; dsimp [last] at hv'; omega
      simp only [D, diagSign_apply, Finset.mem_singleton, hne, ↓reduceIte, mul_one]
      simpa [truncCols_apply] using
        congrFun (congrArg (fun M : Matrix (Fin n) (Fin r) ℝ ↦ M i) hQ₀_trunc) j
    · intro k _ hk; simp [D, diagSign_apply, hk]
    · intro h; exact (h (Finset.mem_univ _)).elim

private lemma exists_all_minors_ne_zero {m K : ℕ} (hKm : K < m) :
    ∃ U : Matrix (Fin m) (Fin K) ℝ, U.IsOrthonormalCols ∧
      ∀ (S : Finset (Fin m)) (hS : S.card = K),
        (U.submatrix (fun i ↦ ((S.orderIsoOfFin hS).toEquiv i).1) id).det ≠ 0 := by
  classical
  let ι := {S : Finset (Fin m) // S.card = K}
  have hgen : IsGenericOnStiefel m K fun x ↦
      ∀ S : ι, (x.1.submatrix (fun i ↦ ((S.1.orderIsoOfFin S.2).toEquiv i).1) id).det ≠ 0 := by
    refine (IsGenericOnStiefel.iInter_finset (Finset.univ : Finset ι) fun S _ ↦ ?_).mono
      fun x _ h S ↦ h S (Finset.mem_univ S)
    let eS : Fin K ≃ S.1 := (S.1.orderIsoOfFin S.2).toEquiv
    let P : Matrix (Fin K) (Fin K) (MvPolynomial (FactorVar m K) ℝ) :=
      Matrix.of fun i j ↦ varA (eS i).1 j
    have hP_eval : ∀ x : FactorTriple m K,
        evalFactorPoly P.det x = (x.1.submatrix (fun i ↦ (eS i).1) id).det := fun x ↦ by
      rw [← evalFactorPoly_matrix_det]; congr 1; ext i j; simp [P, Matrix.submatrix_apply]
    let uS : Fin K ↪ Fin m := ⟨fun i ↦ (eS i).1, fun a b h ↦ eS.injective (Subtype.ext h)⟩
    obtain ⟨φ, hφ⟩ := exists_permCol_ext hKm.le (Equiv.refl (Fin K)).toEmbedding uS
    let A₀ : Matrix (Fin m) (Fin K) ℝ := permColMatS1 φ
    let B₀ : Matrix (Fin m) (Fin K) ℝ := permColMatS1 ⟨fun j ↦ ⟨j.1, j.2.trans hKm⟩,
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hdet1 : (A₀.submatrix (fun i ↦ (eS i).1) id).det = 1 := by
      have hsub : A₀.submatrix (fun i ↦ (eS i).1) id = 1 := by
        ext i j; simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply, A₀, permColMatS1_apply]
        have heq : (eS i).1 = φ j ↔ i = j := by
          have hj := hφ j
          change φ j = (eS j).1 at hj
          rw [hj]
          exact ⟨fun h ↦ eS.injective (Subtype.ext h), fun h ↦ by subst h; rfl⟩
        by_cases hij : i = j
        · subst hij
          have hij' : (eS i).1 = φ i := heq.mpr rfl
          simp only [hij', ↓reduceIte]
        · have hij' : (eS i).1 ≠ φ j := heq.not.mpr hij
          simp only [hij', hij, ↓reduceIte]
      rw [hsub, Matrix.det_one]
    refine (isGenericOnStiefel_evalFactorPoly_ne_zero_of_lt hKm ⟨(A₀, B₀, 0),
      assumpON_iff.mpr ⟨isOrthonormalCols_permColMatS1 _, isOrthonormalCols_permColMatS1 _⟩,
      by rw [hP_eval, hdet1]; exact one_ne_zero⟩).mono fun x _ hx ↦ by rwa [← hP_eval]
  obtain ⟨x, hxON, hxall⟩ := hgen.exists hKm.le
  exact ⟨x.1, hxON.left, fun S hS ↦ by simpa using hxall ⟨S, hS⟩⟩

private lemma sum_sub_eq_univ {n : ℕ} (S : Finset (Fin n)) (f : ↥S → ℝ) (g : Fin n → ℝ)
    (hg : ∀ c, c ∉ S → g c = 0) (heq : ∀ c : ↥S, g c.1 = f c) :
    (∑ c : ↥S, f c) = ∑ c : Fin n, g c := by
  have h1 : (∑ c : ↥S, f c) = ∑ c ∈ S.attach, g c.1 := by
    simp only [Finset.univ_eq_attach]
    exact Finset.sum_congr rfl fun c _ ↦ (heq c).symm
  rw [h1, Finset.sum_attach (f := g)]
  exact Finset.sum_subset (Finset.subset_univ S) fun c _ hc ↦ hg c hc

private lemma mulVec_transpose_eq_zero_of_all_minors {n m K : ℕ}
    {Bad : Finset (Fin n)} (hKm : K < m) (eB : Fin m ≃ Bad)
    {U_raw : Matrix (Fin m) (Fin K) ℝ}
    (hU : ∀ (S : Finset (Fin m)) (hS : S.card = K),
      (U_raw.submatrix (fun i ↦ ((S.orderIsoOfFin hS).toEquiv i).1) id).det ≠ 0)
    (U : Matrix (Fin n) (Fin K) ℝ)
    (hU_eq : ∀ r c, U r c = if hr : r ∈ Bad then U_raw (eB.symm ⟨r, hr⟩) c else 0)
    {S' : Finset (Fin n)} (hS'Bad : S' ⊆ Bad) (hS'K : S'.card ≤ K)
    {v : Fin n → ℝ} (hv_supp : ∀ r, r ∉ S' → v r = 0) (hv_mul : Uᵀ *ᵥ v = 0) :
    v = 0 := by
  classical
  let T₀ : Finset (Fin m) := S'.attach.image fun r ↦ eB.symm ⟨r.1, hS'Bad r.2⟩
  have hT₀_card : T₀.card = S'.card := by
    dsimp only [T₀]
    rw [Finset.card_image_of_injective S'.attach (fun a b h ↦
      Subtype.ext (congrArg (Subtype.val : ↥Bad → Fin n) (eB.symm.injective h))),
      Finset.card_attach]
  have hK_le_univ : K ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]; exact hKm.le
  obtain ⟨T, hT₀_sub, hT_card⟩ :=
    Finset.exists_superset_card_eq (hT₀_card.trans_le hS'K) hK_le_univ
  let iso : Fin K ≃ ↥T := (T.orderIsoOfFin hT_card).toEquiv
  let M_T : Matrix (Fin K) (Fin K) ℝ := U_raw.submatrix (fun i ↦ (iso i).1) id
  have hM_T_inj : Function.Injective M_Tᵀ.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (hU T hT_card)
  let w : Fin K → ℝ := fun i ↦ v (eB (iso i).1).1
  have hw_zero : M_Tᵀ *ᵥ w = 0 := by
    ext c
    have hc := congrFun hv_mul c
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at hc ⊢
    have hsum_Bad : (∑ r : Fin n, Uᵀ c r * v r) = ∑ q : Fin m, U_raw q c * v (eB q).1 := by
      have hBad : (∑ r : ↥Bad, U_raw (eB.symm r) c * v r.1) = ∑ r : Fin n, Uᵀ c r * v r :=
        sum_sub_eq_univ Bad (fun r ↦ U_raw (eB.symm r) c * v r.1) (fun r ↦ Uᵀ c r * v r)
          (fun r hr ↦ by rw [hv_supp r (fun hs ↦ hr (hS'Bad hs)), mul_zero])
          (fun r ↦ by simp [Matrix.transpose_apply, hU_eq r.1 c, r.2])
      rw [← hBad]
      exact (Fintype.sum_equiv eB (fun q ↦ U_raw q c * v (eB q).1)
        (fun r ↦ U_raw (eB.symm r) c * v r.1) fun q ↦ by simp).symm
    have hsum_T : (∑ q : Fin m, U_raw q c * v (eB q).1) = ∑ i : Fin K, M_Tᵀ c i * w i := by
      have hT : (∑ q : ↥T, M_Tᵀ c (iso.symm q) * w (iso.symm q)) =
          ∑ q : Fin m, U_raw q c * v (eB q).1 :=
        sum_sub_eq_univ T _ _
          (fun q hq ↦ by
            have hns : (eB q).1 ∉ S' := fun hs ↦ hq (hT₀_sub
              (Finset.mem_image.mpr ⟨⟨(eB q).1, hs⟩, Finset.mem_attach _ _, by simp⟩))
            simp [hv_supp _ hns])
          (fun q ↦ by simp [M_T, w])
      rw [← hT]
      exact (Fintype.sum_equiv iso (fun i ↦ M_Tᵀ c i * w i)
        (fun q ↦ M_Tᵀ c (iso.symm q) * w (iso.symm q)) fun i ↦ by simp).symm
    rwa [hsum_Bad, hsum_T] at hc
  have hw0 : w = 0 := hM_T_inj (hw_zero.trans (Matrix.mulVec_zero _).symm)
  ext r
  by_cases hrS : r ∈ S'
  · have hqT : eB.symm ⟨r, hS'Bad hrS⟩ ∈ T :=
      hT₀_sub (Finset.mem_image.mpr ⟨⟨r, hrS⟩, Finset.mem_attach _ _, rfl⟩)
    have h0 := congrFun hw0 (iso.symm ⟨eB.symm ⟨r, hS'Bad hrS⟩, hqT⟩)
    dsimp only [w] at h0
    rwa [iso.apply_symm_apply, eB.apply_symm_apply] at h0
  · exact hv_supp r hrS

theorem mul_transpose_col_eq_zero_of_submatrix_det_ne_zero {n r K : ℕ}
    (B : Matrix (Fin n) (Fin r) ℝ) (bu : ℕ) (hbu : bu + K ≤ r)
    (hdet : ∀ (S : Finset (Fin n)) (hS : S.card = K),
      ((Matrix.of fun (i : Fin K) (c : Fin n) ↦ B c ⟨bu + i.1, by omega⟩).submatrix
        id (fun j ↦ ((S.orderIsoOfFin hS).toEquiv j).1)).det ≠ 0)
    (hKn : K ≤ n) {S₀ : Finset (Fin n)} (hS₀ : S₀.card ≤ K)
    {x : Fin n → ℝ} (hx_supp : ∀ c, c ∉ S₀ → x c = 0)
    (hx_eq : ∀ i : Fin K, (∑ c : Fin n, B c ⟨bu + i.1, by omega⟩ * x c) = 0) :
    x = 0 := by
  classical
  have hK_le : K ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hKn
  obtain ⟨S, hS₀S, hScard⟩ := Finset.exists_superset_card_eq hS₀ hK_le
  let iso : Fin K ≃ ↥S := (S.orderIsoOfFin hScard).toEquiv
  let M_S : Matrix (Fin K) (Fin K) ℝ :=
    (Matrix.of fun (i : Fin K) (c : Fin n) ↦ B c ⟨bu + i.1, by omega⟩).submatrix
      id (fun j ↦ (iso j).1)
  have hM_inj : Function.Injective M_S.mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (hdet S hScard)
  let v : Fin K → ℝ := fun j ↦ x (iso j).1
  have hv0 : M_S *ᵥ v = 0 := by
    ext i; have hi := hx_eq i; rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hS : (∑ c : ↥S, M_S i (iso.symm c) * v (iso.symm c)) =
        ∑ c : Fin n, B c ⟨bu + i.1, by omega⟩ * x c :=
      sum_sub_eq_univ S _ _
        (fun c hc ↦ by rw [hx_supp c (fun hs ↦ hc (hS₀S hs)), mul_zero])
        (fun c ↦ by simp [M_S, v])
    rw [← hi, ← hS]
    exact (Fintype.sum_equiv iso.symm _ _ fun _ ↦ rfl).symm
  have hv_zero : v = 0 := hM_inj (hv0.trans (Matrix.mulVec_zero _).symm)
  ext c
  by_cases hc : c ∈ S
  · simpa [v] using congrFun hv_zero (iso.symm ⟨c, hc⟩)
  · exact hx_supp c fun hs ↦ hc (hS₀S hs)

private lemma embed_orthonormal {n mB K : ℕ} (Bad : Finset (Fin n))
    (eB : Fin mB ≃ Bad) {U_raw : Matrix (Fin mB) (Fin K) ℝ} (hUr : U_raw.IsOrthonormalCols) :
    (Matrix.of fun r c ↦
      if hr : r ∈ Bad then U_raw (eB.symm ⟨r, hr⟩) c else 0).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hUr ⊢
  ext c₁ c₂
  have hUr' := congrArg (fun M : Matrix (Fin K) (Fin K) ℝ ↦ M c₁ c₂) hUr
  rw [Matrix.mul_apply, Matrix.one_apply] at hUr' ⊢
  let U : Matrix (Fin n) (Fin K) ℝ :=
    Matrix.of fun r c ↦ if hr : r ∈ Bad then U_raw (eB.symm ⟨r, hr⟩) c else 0
  have hsum : (∑ r : ↥Bad, U_raw (eB.symm r) c₁ * U_raw (eB.symm r) c₂) =
      ∑ r : Fin n, Uᵀ c₁ r * U r c₂ :=
    sum_sub_eq_univ Bad _ _ (fun r hr ↦ by simp [U, hr])
      (fun r ↦ by simp [U, r.2, Matrix.transpose_apply])
  have hsum2 : (∑ r : ↥Bad, U_raw (eB.symm r) c₁ * U_raw (eB.symm r) c₂) =
      ∑ q : Fin mB, U_raw q c₁ * U_raw q c₂ :=
    (Fintype.sum_equiv eB.symm _ _ fun _ ↦ rfl)
  change (∑ r : Fin n, Uᵀ c₁ r * U r c₂) = _
  rw [← hsum, hsum2]
  simpa [Matrix.transpose_apply] using hUr'

end WitnessHelpers

section GenericBStar

private abbrev SpecVar (n K : ℕ) (S0 S2 S4 : Fin K → Finset (Fin n)) : Type :=
  (Σ q : Fin K, ↥(S0 q)) ⊕ (Σ q : Fin K, ↥(S2 q)) ⊕ (Σ q : Fin K, ↥(S4 q))

private noncomputable def specMatPoly {n r K : ℕ} (hKr : 3 * K ≤ r)
    (S0 S2 S4 : Fin K → Finset (Fin n)) :
    Matrix (Fin 3 × Fin K × Fin K) (SpecVar n K S0 S2 S4) (MvPolynomial (FactorVar n r) ℝ) :=
  Matrix.of fun ⟨eq, a, q⟩ v ↦
    match v with
    | Sum.inl ⟨qv, c⟩ =>
      if eq = 0 then (if qv = q then varB c.1 ⟨K + a.1, by omega⟩ else 0)
      else if eq = 1 then (if qv = q then varB c.1 ⟨2 * K + a.1, by omega⟩ else 0)
      else 0
    | Sum.inr (Sum.inl ⟨av, c⟩) =>
      if eq = 0 then (if av = a then varB c.1 ⟨q.1, by omega⟩ else 0)
      else if eq = 2 then (if av = q then varB c.1 ⟨2 * K + a.1, by omega⟩ else 0)
      else 0
    | Sum.inr (Sum.inr ⟨av, c⟩) =>
      if eq = 1 then (if av = a then varB c.1 ⟨q.1, by omega⟩ else 0)
      else if eq = 2 then (if av = a then varB c.1 ⟨K + q.1, by omega⟩ else 0)
      else 0

private noncomputable def evalSpecMat {n r K : ℕ} (hKr : 3 * K ≤ r)
    (S0 S2 S4 : Fin K → Finset (Fin n)) (B : Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin 3 × Fin K × Fin K) (SpecVar n K S0 S2 S4) ℝ :=
  (specMatPoly hKr S0 S2 S4).map (fun p ↦ evalFactorPoly p (0, B, 0))

private lemma evalFactorPoly_zero_val {n r : ℕ} (x : FactorTriple n r) :
    evalFactorPoly (0 : MvPolynomial (FactorVar n r) ℝ) x = 0 := by
  simp [evalFactorPoly_def]

private lemma evalSpecMat_map_eq {n r K : ℕ} (hKr : 3 * K ≤ r)
    (S0 S2 S4 : Fin K → Finset (Fin n)) (x : FactorTriple n r) :
    (specMatPoly hKr S0 S2 S4).map (fun p ↦ evalFactorPoly p x) =
      evalSpecMat hKr S0 S2 S4 x.2.1 := by
  ext ⟨eq, a, q⟩ v
  dsimp only [Matrix.map_apply, evalSpecMat, specMatPoly, Matrix.of_apply]
  fin_cases eq <;> rcases v with ⟨qv, c⟩ | (⟨qv, c⟩ | ⟨qv, c⟩) <;>
    simp [evalFactorPoly_zero_val] <;> split_ifs <;>
    simp [evalFactorPoly_varB, evalFactorPoly_zero_val]

private lemma evalSpecMat_mulVec_0 {n r K : ℕ} (hKr : 3 * K ≤ r)
    (S0 S2 S4 : Fin K → Finset (Fin n)) (B : Matrix (Fin n) (Fin r) ℝ)
    (d : SpecVar n K S0 S2 S4 → ℝ) (a q : Fin K) :
    (evalSpecMat hKr S0 S2 S4 B *ᵥ d) (0, a, q) =
      (∑ c : ↥(S0 q), B c.1 ⟨K + a.1, by omega⟩ * d (Sum.inl ⟨q, c⟩)) +
      (∑ c : ↥(S2 a), B c.1 ⟨q.1, by omega⟩ * d (Sum.inr (Sum.inl ⟨a, c⟩))) := by
  rw [Matrix.mulVec, dotProduct]
  have h01 : ¬ ((0 : Fin 3) = 1) := by decide
  have h02 : ¬ ((0 : Fin 3) = 2) := by decide
  simp only [evalSpecMat, Matrix.map_apply, specMatPoly, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_sigma, h01, h02, ↓reduceIte]
  have h1 : (∑ qv : Fin K, ∑ c : ↥(S0 qv),
      evalFactorPoly (if qv = q then varB c.1 ⟨K + a.1, by omega⟩ else 0) (0, B, 0) *
        d (Sum.inl ⟨qv, c⟩)) =
      ∑ c : ↥(S0 q), B c.1 ⟨K + a.1, by omega⟩ * d (Sum.inl ⟨q, c⟩) := by
    rw [Finset.sum_eq_single q (fun qv _ hqv ↦ Finset.sum_eq_zero fun c _ ↦ by
      simp [hqv, evalFactorPoly_zero_val]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [evalFactorPoly_varB]
  have h2 : (∑ av : Fin K, ∑ c : ↥(S2 av),
      evalFactorPoly (if av = a then varB c.1 ⟨q.1, by omega⟩ else 0) (0, B, 0) *
        d (Sum.inr (Sum.inl ⟨av, c⟩))) =
      ∑ c : ↥(S2 a), B c.1 ⟨q.1, by omega⟩ * d (Sum.inr (Sum.inl ⟨a, c⟩)) := by
    rw [Finset.sum_eq_single a (fun av _ hav ↦ Finset.sum_eq_zero fun c _ ↦ by
      simp [hav, evalFactorPoly_zero_val]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [evalFactorPoly_varB]
  have h3 : (∑ av : Fin K, ∑ c : ↥(S4 av),
      evalFactorPoly (0 : MvPolynomial (FactorVar n r) ℝ) (0, B, 0) *
        d (Sum.inr (Sum.inr ⟨av, c⟩))) = 0 := by
    simp [evalFactorPoly_zero_val]
  rw [h1, h2, h3, add_zero]

private lemma evalSpecMat_mulVec_1 {n r K : ℕ} (hKr : 3 * K ≤ r)
    (S0 S2 S4 : Fin K → Finset (Fin n)) (B : Matrix (Fin n) (Fin r) ℝ)
    (d : SpecVar n K S0 S2 S4 → ℝ) (a q : Fin K) :
    (evalSpecMat hKr S0 S2 S4 B *ᵥ d) (1, a, q) =
      (∑ c : ↥(S0 q), B c.1 ⟨2 * K + a.1, by omega⟩ * d (Sum.inl ⟨q, c⟩)) +
      (∑ c : ↥(S4 a), B c.1 ⟨q.1, by omega⟩ * d (Sum.inr (Sum.inr ⟨a, c⟩))) := by
  rw [Matrix.mulVec, dotProduct]
  have h10 : ¬ ((1 : Fin 3) = 0) := by decide
  have h12 : ¬ ((1 : Fin 3) = 2) := by decide
  simp only [evalSpecMat, Matrix.map_apply, specMatPoly, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_sigma, h10, h12, ↓reduceIte]
  have h1 : (∑ qv : Fin K, ∑ c : ↥(S0 qv),
      evalFactorPoly (if qv = q then varB c.1 ⟨2 * K + a.1, by omega⟩ else 0) (0, B, 0) *
        d (Sum.inl ⟨qv, c⟩)) =
      ∑ c : ↥(S0 q), B c.1 ⟨2 * K + a.1, by omega⟩ * d (Sum.inl ⟨q, c⟩) := by
    rw [Finset.sum_eq_single q (fun qv _ hqv ↦ Finset.sum_eq_zero fun c _ ↦ by
      simp [hqv, evalFactorPoly_zero_val]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [evalFactorPoly_varB]
  have h2 : (∑ av : Fin K, ∑ c : ↥(S2 av),
      evalFactorPoly (0 : MvPolynomial (FactorVar n r) ℝ) (0, B, 0) *
        d (Sum.inr (Sum.inl ⟨av, c⟩))) = 0 := by
    simp [evalFactorPoly_zero_val]
  have h3 : (∑ av : Fin K, ∑ c : ↥(S4 av),
      evalFactorPoly (if av = a then varB c.1 ⟨q.1, by omega⟩ else 0) (0, B, 0) *
        d (Sum.inr (Sum.inr ⟨av, c⟩))) =
      ∑ c : ↥(S4 a), B c.1 ⟨q.1, by omega⟩ * d (Sum.inr (Sum.inr ⟨a, c⟩)) := by
    rw [Finset.sum_eq_single a (fun av _ hav ↦ Finset.sum_eq_zero fun c _ ↦ by
      simp [hav, evalFactorPoly_zero_val]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [evalFactorPoly_varB]
  rw [h1, h2, h3, zero_add]

private lemma evalSpecMat_mulVec_2 {n r K : ℕ} (hKr : 3 * K ≤ r)
    (S0 S2 S4 : Fin K → Finset (Fin n)) (B : Matrix (Fin n) (Fin r) ℝ)
    (d : SpecVar n K S0 S2 S4 → ℝ) (a q : Fin K) :
    (evalSpecMat hKr S0 S2 S4 B *ᵥ d) (2, a, q) =
      (∑ c : ↥(S2 q), B c.1 ⟨2 * K + a.1, by omega⟩ * d (Sum.inr (Sum.inl ⟨q, c⟩))) +
      (∑ c : ↥(S4 a), B c.1 ⟨K + q.1, by omega⟩ * d (Sum.inr (Sum.inr ⟨a, c⟩))) := by
  rw [Matrix.mulVec, dotProduct]
  have h20 : ¬ ((2 : Fin 3) = 0) := by decide
  have h21 : ¬ ((2 : Fin 3) = 1) := by decide
  simp only [evalSpecMat, Matrix.map_apply, specMatPoly, Matrix.of_apply, Fintype.sum_sum_type,
    Fintype.sum_sigma, h20, h21, ↓reduceIte]
  have h1 : (∑ qv : Fin K, ∑ c : ↥(S0 qv),
      evalFactorPoly (0 : MvPolynomial (FactorVar n r) ℝ) (0, B, 0) *
        d (Sum.inl ⟨qv, c⟩)) = 0 := by
    simp [evalFactorPoly_zero_val]
  have h2 : (∑ qv : Fin K, ∑ c : ↥(S2 qv),
      evalFactorPoly (if qv = q then varB c.1 ⟨2 * K + a.1, by omega⟩ else 0) (0, B, 0) *
        d (Sum.inr (Sum.inl ⟨qv, c⟩))) =
      ∑ c : ↥(S2 q), B c.1 ⟨2 * K + a.1, by omega⟩ * d (Sum.inr (Sum.inl ⟨q, c⟩)) := by
    rw [Finset.sum_eq_single q (fun qv _ hqv ↦ Finset.sum_eq_zero fun c _ ↦ by
      simp [hqv, evalFactorPoly_zero_val]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [evalFactorPoly_varB]
  have h3 : (∑ av : Fin K, ∑ c : ↥(S4 av),
      evalFactorPoly (if av = a then varB c.1 ⟨K + q.1, by omega⟩ else 0) (0, B, 0) *
        d (Sum.inr (Sum.inr ⟨av, c⟩))) =
      ∑ c : ↥(S4 a), B c.1 ⟨K + q.1, by omega⟩ * d (Sum.inr (Sum.inr ⟨a, c⟩)) := by
    rw [Finset.sum_eq_single a (fun av _ hav ↦ Finset.sum_eq_zero fun c _ ↦ by
      simp [hav, evalFactorPoly_zero_val]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [evalFactorPoly_varB]
  rw [h1, h2, h3, zero_add]

private lemma evalSpecMat_injective_of_blocks {n r K : ℕ} (hKr : 3 * K ≤ r)
    {Bad0 Bad2 Bad4 : Finset (Fin n)} (hd24 : Disjoint Bad2 Bad4)
    (hK0 : K < Bad0.card) (hK2 : K < Bad2.card) (hK4 : K < Bad4.card)
    (eB0 : Fin Bad0.card ≃ Bad0) (eB2 : Fin Bad2.card ≃ Bad2) (eB4 : Fin Bad4.card ≃ Bad4)
    {U0_raw : Matrix (Fin Bad0.card) (Fin K) ℝ}
    {U2_raw : Matrix (Fin Bad2.card) (Fin K) ℝ}
    {U4_raw : Matrix (Fin Bad4.card) (Fin K) ℝ}
    (hU0_min : ∀ (S : Finset (Fin Bad0.card)) (hS : S.card = K),
      (U0_raw.submatrix (fun i ↦ ((S.orderIsoOfFin hS).toEquiv i).1) id).det ≠ 0)
    (hU2_min : ∀ (S : Finset (Fin Bad2.card)) (hS : S.card = K),
      (U2_raw.submatrix (fun i ↦ ((S.orderIsoOfFin hS).toEquiv i).1) id).det ≠ 0)
    (hU4_min : ∀ (S : Finset (Fin Bad4.card)) (hS : S.card = K),
      (U4_raw.submatrix (fun i ↦ ((S.orderIsoOfFin hS).toEquiv i).1) id).det ≠ 0)
    (U0 U2 U4 : Matrix (Fin n) (Fin K) ℝ)
    (hU0_eq : ∀ r c, U0 r c = if hr : r ∈ Bad0 then U0_raw (eB0.symm ⟨r, hr⟩) c else 0)
    (hU2_eq : ∀ r c, U2 r c = if hr : r ∈ Bad2 then U2_raw (eB2.symm ⟨r, hr⟩) c else 0)
    (hU4_eq : ∀ r c, U4 r c = if hr : r ∈ Bad4 then U4_raw (eB4.symm ⟨r, hr⟩) c else 0)
    (B : Matrix (Fin n) (Fin r) ℝ)
    (hB4 : ∀ c (a : Fin K), B c ⟨a.1, by omega⟩ = U4 c a)
    (hB0 : ∀ c (a : Fin K), B c ⟨K + a.1, by omega⟩ = U0 c a)
    (hB2 : ∀ c (a : Fin K), B c ⟨2 * K + a.1, by omega⟩ = U2 c a)
    {S0 S2 S4 : Fin K → Finset (Fin n)}
    (hS0 : ∀ q, S0 q ⊆ Bad0 ∧ (S0 q).card ≤ K)
    (hS2 : ∀ q, S2 q ⊆ Bad2 ∧ (S2 q).card ≤ K)
    (hS4 : ∀ q, S4 q ⊆ Bad4 ∧ (S4 q).card ≤ K) :
    Function.Injective (evalSpecMat hKr S0 S2 S4 B).mulVec := by
  intro v w hvw
  let d := v - w
  have hd_val : ∀ k, (evalSpecMat hKr S0 S2 S4 B *ᵥ d) k = 0 := fun k ↦
    congrFun (by rw [Matrix.mulVec_sub, hvw, sub_self] : evalSpecMat hKr S0 S2 S4 B *ᵥ d = 0) k
  have hd_1 : ∀ (q : Fin K) (c : ↥(S0 q)), d (Sum.inl ⟨q, c⟩) = 0 := by
    intro q
    let vq : Fin n → ℝ := fun c ↦ if hc : c ∈ S0 q then d (Sum.inl ⟨q, ⟨c, hc⟩⟩) else 0
    have hvq0 : vq = 0 := by
      refine mulVec_transpose_eq_zero_of_all_minors hK0 eB0 hU0_min U0 hU0_eq
        (hS0 q).1 (hS0 q).2 (fun c hc ↦ by simp [vq, hc]) ?_
      ext a
      have heq := hd_val (0, a, q)
      rw [evalSpecMat_mulVec_0] at heq
      have ht2 : (∑ c : ↥(S2 a), B c.1 ⟨q.1, by omega⟩ * d (Sum.inr (Sum.inl ⟨a, c⟩))) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ by
          have hc4 : c.1 ∉ Bad4 := Finset.disjoint_left.mp hd24 ((hS2 a).1 c.2)
          rw [hB4, hU4_eq, dite_eq_right hc4, zero_mul]
      rw [ht2, add_zero] at heq
      have ht1 : (∑ c : ↥(S0 q), B c.1 ⟨K + a.1, by omega⟩ * d (Sum.inl ⟨q, c⟩)) =
          (U0ᵀ *ᵥ vq) a := by
        rw [Matrix.mulVec, dotProduct]
        exact sum_sub_eq_univ (S0 q) _ _ (fun c hc ↦ by simp [vq, hc])
          (fun c ↦ by simp [hB0, vq, c.2, Matrix.transpose_apply])
      rw [ht1] at heq; exact heq
    intro c; simpa [vq, c.2] using congrFun hvq0 c.1
  have hd_3 : ∀ (a : Fin K) (c : ↥(S4 a)), d (Sum.inr (Sum.inr ⟨a, c⟩)) = 0 := by
    intro a
    let va : Fin n → ℝ := fun c ↦ if hc : c ∈ S4 a then d (Sum.inr (Sum.inr ⟨a, ⟨c, hc⟩⟩)) else 0
    have hva0 : va = 0 := by
      refine mulVec_transpose_eq_zero_of_all_minors hK4 eB4 hU4_min U4 hU4_eq
        (hS4 a).1 (hS4 a).2 (fun c hc ↦ by simp [va, hc]) ?_
      ext q
      have heq := hd_val (1, a, q)
      rw [evalSpecMat_mulVec_1] at heq
      have ht1 : (∑ c : ↥(S0 q), B c.1 ⟨2 * K + a.1, by omega⟩ * d (Sum.inl ⟨q, c⟩)) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ by rw [hd_1 q c, mul_zero]
      rw [ht1, zero_add] at heq
      have ht3 : (∑ c : ↥(S4 a), B c.1 ⟨q.1, by omega⟩ * d (Sum.inr (Sum.inr ⟨a, c⟩))) =
          (U4ᵀ *ᵥ va) q := by
        rw [Matrix.mulVec, dotProduct]
        exact sum_sub_eq_univ (S4 a) _ _ (fun c hc ↦ by simp [va, hc])
          (fun c ↦ by simp [hB4, va, c.2, Matrix.transpose_apply])
      rw [ht3] at heq; exact heq
    intro c; simpa [va, c.2] using congrFun hva0 c.1
  have hd_2 : ∀ (q : Fin K) (c : ↥(S2 q)), d (Sum.inr (Sum.inl ⟨q, c⟩)) = 0 := by
    intro q
    let vq : Fin n → ℝ := fun c ↦ if hc : c ∈ S2 q then d (Sum.inr (Sum.inl ⟨q, ⟨c, hc⟩⟩)) else 0
    have hvq0 : vq = 0 := by
      refine mulVec_transpose_eq_zero_of_all_minors hK2 eB2 hU2_min U2 hU2_eq
        (hS2 q).1 (hS2 q).2 (fun c hc ↦ by simp [vq, hc]) ?_
      ext a
      have heq := hd_val (2, a, q)
      rw [evalSpecMat_mulVec_2] at heq
      have ht3 : (∑ c : ↥(S4 a), B c.1 ⟨K + q.1, by omega⟩ * d (Sum.inr (Sum.inr ⟨a, c⟩))) = 0 :=
        Finset.sum_eq_zero fun c _ ↦ by rw [hd_3 a c, mul_zero]
      rw [ht3, add_zero] at heq
      have ht2 : (∑ c : ↥(S2 q), B c.1 ⟨2 * K + a.1, by omega⟩ * d (Sum.inr (Sum.inl ⟨q, c⟩))) =
          (U2ᵀ *ᵥ vq) a := by
        rw [Matrix.mulVec, dotProduct]
        exact sum_sub_eq_univ (S2 q) _ _ (fun c hc ↦ by simp [vq, hc])
          (fun c ↦ by simp [hB2, vq, c.2, Matrix.transpose_apply])
      rw [ht2] at heq; exact heq
    intro c; simpa [vq, c.2] using congrFun hvq0 c.1
  ext x₀
  have hx₀ : d x₀ = 0 := by
    rcases x₀ with ⟨q, c⟩ | (⟨q, c⟩ | ⟨q, c⟩)
    · exact hd_1 q c
    · exact hd_2 q c
    · exact hd_3 q c
  exact sub_eq_zero.mp hx₀

private lemma inter_open_dense_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (U : ι → Set α) (hU : ∀ i ∈ s, IsOpen (U i) ∧ Dense (U i)) :
    IsOpen (⋂ i ∈ s, U i) ∧ Dense (⋂ i ∈ s, U i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [isOpen_univ, dense_univ]
  | @insert a t ha ih =>
    have h1 := hU a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi)
    have heq : (⋂ i ∈ insert a t, U i) = U a ∩ ⋂ i ∈ t, U i := by ext x; simp
    rw [heq]
    exact ⟨h1.1.inter h2.1, h1.2.inter_of_isOpen_left h2.2 h1.1⟩

theorem u_mul_add_lt {K : ℕ} (u : Fin 3) (i : Fin K) : u.1 * K + i.1 < 3 * K := by
  have hi := i.2
  fin_cases u <;> dsimp <;> omega

private lemma blocks_orthonormal {n K : ℕ} {Bad0 Bad2 Bad4 : Finset (Fin n)}
    (hd02 : Disjoint Bad0 Bad2) (hd04 : Disjoint Bad0 Bad4) (hd24 : Disjoint Bad2 Bad4)
    (U0 U2 U4 : Matrix (Fin n) (Fin K) ℝ)
    (h0n : ∀ r c, r ∉ Bad0 → U0 r c = 0)
    (h2n : ∀ r c, r ∉ Bad2 → U2 r c = 0)
    (h4n : ∀ r c, r ∉ Bad4 → U4 r c = 0)
    (hU0 : U0.IsOrthonormalCols) (hU2 : U2.IsOrthonormalCols) (hU4 : U4.IsOrthonormalCols) :
    (Matrix.of fun row (col : Fin (3 * K)) ↦
      if h1 : col.1 < K then U4 row ⟨col.1, h1⟩
      else if h2 : col.1 < 2 * K then U0 row ⟨col.1 - K, by omega⟩
      else U2 row ⟨col.1 - 2 * K, by omega⟩).IsOrthonormalCols := by
  let W0 : Matrix (Fin n) (Fin (3 * K)) ℝ := Matrix.of fun row col ↦
    if h1 : col.1 < K then U4 row ⟨col.1, h1⟩
    else if h2 : col.1 < 2 * K then U0 row ⟨col.1 - K, by omega⟩
    else U2 row ⟨col.1 - 2 * K, by omega⟩
  change W0.IsOrthonormalCols
  rw [Matrix.isOrthonormalCols_iff]
  ext c₁ c₂; rw [Matrix.mul_apply, Matrix.one_apply]
  have hdot_disj : ∀ (Ua Ub : Matrix (Fin n) (Fin K) ℝ) (Ba Bb : Finset (Fin n)),
      Disjoint Ba Bb → (∀ r c, r ∉ Ba → Ua r c = 0) → (∀ r c, r ∉ Bb → Ub r c = 0) →
      ∀ ca cb, (∑ r : Fin n, Ua r ca * Ub r cb) = 0 := fun Ua Ub Ba Bb hd ha hb ca cb ↦
    Finset.sum_eq_zero fun r _ ↦ by
      by_cases h : r ∈ Ba
      · rw [hb r cb (Finset.disjoint_left.mp hd h), mul_zero]
      · rw [ha r ca h, zero_mul]
  have hU0_m := fun ca cb ↦ congrArg (fun M : Matrix (Fin K) (Fin K) ℝ ↦ M ca cb)
    (Matrix.isOrthonormalCols_iff.mp hU0)
  have hU2_m := fun ca cb ↦ congrArg (fun M : Matrix (Fin K) (Fin K) ℝ ↦ M ca cb)
    (Matrix.isOrthonormalCols_iff.mp hU2)
  have hU4_m := fun ca cb ↦ congrArg (fun M : Matrix (Fin K) (Fin K) ℝ ↦ M ca cb)
    (Matrix.isOrthonormalCols_iff.mp hU4)
  have hc₁ := c₁.2; have hc₂ := c₂.2
  have hcol : ∀ (row : Fin n) (c : Fin (3 * K)),
      W0 row c = if h1 : c.1 < K then U4 row ⟨c.1, h1⟩
      else if h2 : c.1 < 2 * K then U0 row ⟨c.1 - K, by omega⟩
      else U2 row ⟨c.1 - 2 * K, by omega⟩ := fun _ _ ↦ rfl
  by_cases h11 : c₁.1 < K <;> by_cases h12 : c₁.1 < 2 * K <;>
    by_cases h21 : c₂.1 < K <;> by_cases h22 : c₂.1 < 2 * K <;> try omega
  · have hc : c₁ = c₂ ↔ (⟨c₁.1, h11⟩ : Fin K) = ⟨c₂.1, h21⟩ := by simp [Fin.ext_iff]
    have hU := hU4_m ⟨c₁.1, h11⟩ ⟨c₂.1, h21⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at hU
    simp only [Matrix.transpose_apply, hcol, h11, h21, ↓reduceDIte, hc]
    exact hU
  · have hne : c₁ ≠ c₂ := fun h ↦ by subst h; omega
    simp only [Matrix.transpose_apply, hcol, h11, h21, h22, ↓reduceDIte, hne, ↓reduceIte]
    exact hdot_disj U4 U0 Bad4 Bad0 hd04.symm h4n h0n ⟨c₁.1, h11⟩ ⟨c₂.1 - K, by omega⟩
  · have hne : c₁ ≠ c₂ := fun h ↦ by subst h; omega
    simp only [Matrix.transpose_apply, hcol, h11, h21, h22, ↓reduceDIte, hne, ↓reduceIte]
    exact hdot_disj U4 U2 Bad4 Bad2 hd24.symm h4n h2n ⟨c₁.1, h11⟩ ⟨c₂.1 - 2 * K, by omega⟩
  · have hne : c₁ ≠ c₂ := fun h ↦ by subst h; omega
    simp only [Matrix.transpose_apply, hcol, h11, h12, h21, ↓reduceDIte, hne, ↓reduceIte]
    exact hdot_disj U0 U4 Bad0 Bad4 hd04 h0n h4n ⟨c₁.1 - K, by omega⟩ ⟨c₂.1, h21⟩
  · have hc : c₁ = c₂ ↔ (⟨c₁.1 - K, by omega⟩ : Fin K) = ⟨c₂.1 - K, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have hU := hU0_m ⟨c₁.1 - K, by omega⟩ ⟨c₂.1 - K, by omega⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at hU
    simp only [Matrix.transpose_apply, hcol, h11, h12, h21, h22, ↓reduceDIte, hc]
    exact hU
  · have hne : c₁ ≠ c₂ := fun h ↦ by subst h; omega
    simp only [Matrix.transpose_apply, hcol, h11, h12, h21, h22, ↓reduceDIte, hne, ↓reduceIte]
    exact hdot_disj U0 U2 Bad0 Bad2 hd02 h0n h2n ⟨c₁.1 - K, by omega⟩ ⟨c₂.1 - 2 * K, by omega⟩
  · have hne : c₁ ≠ c₂ := fun h ↦ by subst h; omega
    simp only [Matrix.transpose_apply, hcol, h11, h12, h21, ↓reduceDIte, hne, ↓reduceIte]
    exact hdot_disj U2 U4 Bad2 Bad4 hd24 h2n h4n ⟨c₁.1 - 2 * K, by omega⟩ ⟨c₂.1, h21⟩
  · have hne : c₁ ≠ c₂ := fun h ↦ by subst h; omega
    simp only [Matrix.transpose_apply, hcol, h11, h12, h21, h22, ↓reduceDIte, hne, ↓reduceIte]
    exact hdot_disj U2 U0 Bad2 Bad0 hd02.symm h2n h0n ⟨c₁.1 - 2 * K, by omega⟩
      ⟨c₂.1 - K, by omega⟩
  · have hc : c₁ = c₂ ↔ (⟨c₁.1 - 2 * K, by omega⟩ : Fin K) = ⟨c₂.1 - 2 * K, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have hU := hU2_m ⟨c₁.1 - 2 * K, by omega⟩ ⟨c₂.1 - 2 * K, by omega⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at hU
    simp only [Matrix.transpose_apply, hcol, h11, h12, h21, h22, ↓reduceDIte, hc]
    exact hU

theorem exists_B_star_generic {n r K : ℕ} (h3Kn : 3 * K < n)
    (hr1 : 3 * K ≤ r) (hr2 : r ≤ n) {Bad0 Bad2 Bad4 : Finset (Fin n)}
    (hd02 : Disjoint Bad0 Bad2) (hd04 : Disjoint Bad0 Bad4) (hd24 : Disjoint Bad2 Bad4)
    (hK0 : K < Bad0.card) (hK2 : K < Bad2.card) (hK4 : K < Bad4.card) :
    ∃ B_star : Matrix (Fin n) (Fin r) ℝ, B_star.IsOrthonormalCols ∧
      (∀ (u : Fin 3) (S : Finset (Fin n)) (hS : S.card = K),
        ((Matrix.of fun (i : Fin K) (c : Fin n) ↦
          B_star c ⟨u.1 * K + i.1, (u_mul_add_lt u i).trans_le hr1⟩).submatrix
          id (fun j ↦ ((S.orderIsoOfFin hS).toEquiv j).1)).det ≠ 0) ∧
      (∀ (S0 S2 S4 : Fin K → Finset (Fin n)),
        (∀ q, S0 q ⊆ Bad0 ∧ (S0 q).card ≤ K) →
        (∀ q, S2 q ⊆ Bad2 ∧ (S2 q).card ≤ K) →
        (∀ q, S4 q ⊆ Bad4 ∧ (S4 q).card ≤ K) →
        ∀ (x0 x2 x4 : Fin K → Fin n → ℝ),
        (∀ q c, c ∉ S0 q → x0 q c = 0) →
        (∀ q c, c ∉ S2 q → x2 q c = 0) →
        (∀ q c, c ∉ S4 q → x4 q c = 0) →
        (∀ a q : Fin K,
          (∑ c : Fin n, B_star c ⟨K + a.1, by omega⟩ * x0 q c) +
          (∑ c : Fin n, B_star c ⟨q.1, by omega⟩ * x2 a c) = 0) →
        (∀ a q : Fin K,
          (∑ c : Fin n, B_star c ⟨2 * K + a.1, by omega⟩ * x0 q c) +
          (∑ c : Fin n, B_star c ⟨q.1, by omega⟩ * x4 a c) = 0) →
        (∀ a q : Fin K,
          (∑ c : Fin n, B_star c ⟨2 * K + a.1, by omega⟩ * x2 q c) +
          (∑ c : Fin n, B_star c ⟨K + q.1, by omega⟩ * x4 a c) = 0) →
        x0 = 0 ∧ x2 = 0 ∧ x4 = 0) := by
  classical
  obtain ⟨U0_raw, hU0_orth, hU0_min⟩ := exists_all_minors_ne_zero hK0
  obtain ⟨U2_raw, hU2_orth, hU2_min⟩ := exists_all_minors_ne_zero hK2
  obtain ⟨U4_raw, hU4_orth, hU4_min⟩ := exists_all_minors_ne_zero hK4
  let eB0 : Fin Bad0.card ≃ Bad0 := (Bad0.orderIsoOfFin rfl).toEquiv
  let eB2 : Fin Bad2.card ≃ Bad2 := (Bad2.orderIsoOfFin rfl).toEquiv
  let eB4 : Fin Bad4.card ≃ Bad4 := (Bad4.orderIsoOfFin rfl).toEquiv
  let U0 : Matrix (Fin n) (Fin K) ℝ :=
    Matrix.of fun r c ↦ if hr : r ∈ Bad0 then U0_raw (eB0.symm ⟨r, hr⟩) c else 0
  let U2 : Matrix (Fin n) (Fin K) ℝ :=
    Matrix.of fun r c ↦ if hr : r ∈ Bad2 then U2_raw (eB2.symm ⟨r, hr⟩) c else 0
  let U4 : Matrix (Fin n) (Fin K) ℝ :=
    Matrix.of fun r c ↦ if hr : r ∈ Bad4 then U4_raw (eB4.symm ⟨r, hr⟩) c else 0
  have hU0_orth' := embed_orthonormal Bad0 eB0 hU0_orth
  have hU2_orth' := embed_orthonormal Bad2 eB2 hU2_orth
  have hU4_orth' := embed_orthonormal Bad4 eB4 hU4_orth
  let W0 : Matrix (Fin n) (Fin (3 * K)) ℝ := Matrix.of fun row col ↦
    if h1 : col.1 < K then U4 row ⟨col.1, h1⟩
    else if h2 : col.1 < 2 * K then U0 row ⟨col.1 - K, by omega⟩
    else U2 row ⟨col.1 - 2 * K, by omega⟩
  have hW0_orth : W0.IsOrthonormalCols :=
    blocks_orthonormal hd02 hd04 hd24 U0 U2 U4
      (fun r c hr ↦ by simp [U0, hr]) (fun r c hr ↦ by simp [U2, hr])
      (fun r c hr ↦ by simp [U4, hr]) hU0_orth' hU2_orth' hU4_orth'
  obtain ⟨Q_wit, hQ_wit⟩ := exists_so_truncCols_eq h3Kn hW0_orth
  have hQ_wit_inj : ∀ S0 S2 S4,
      (∀ q, S0 q ⊆ Bad0 ∧ (S0 q).card ≤ K) →
      (∀ q, S2 q ⊆ Bad2 ∧ (S2 q).card ≤ K) →
      (∀ q, S4 q ⊆ Bad4 ∧ (S4 q).card ≤ K) →
      Function.Injective (evalSpecMat hr1 S0 S2 S4 (truncCols hr2 Q_wit.1)).mulVec := by
    intro S0 S2 S4 hS0 hS2 hS4
    refine evalSpecMat_injective_of_blocks hr1 hd24 hK0 hK2 hK4 eB0 eB2 eB4
      hU0_min hU2_min hU4_min U0 U2 U4 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (truncCols hr2 Q_wit.1) ?_ ?_ ?_ hS0 hS2 hS4
    · intro c a
      have h := congrArg (fun M : Matrix (Fin n) (Fin (3 * K)) ℝ ↦ M c ⟨a.1, by omega⟩) hQ_wit
      simpa [truncCols_apply, W0, a.2] using h
    · intro c a
      have h := congrArg (fun M : Matrix (Fin n) (Fin (3 * K)) ℝ ↦
        M c ⟨K + a.1, by omega⟩) hQ_wit
      have h1 : ¬ (K + a.1 < K) := by omega
      have h2 : K + a.1 < 2 * K := by have := a.2; omega
      simpa [truncCols_apply, W0, h1, h2] using h
    · intro c a
      have h := congrArg (fun M : Matrix (Fin n) (Fin (3 * K)) ℝ ↦
        M c ⟨2 * K + a.1, by omega⟩) hQ_wit
      have h1 : ¬ (2 * K + a.1 < K) := by omega
      have h2 : ¬ (2 * K + a.1 < 2 * K) := by omega
      simpa [truncCols_apply, W0, h1, h2] using h
  let IdxA := Fin 3 × {S : Finset (Fin n) // S.card = K}
  let IdxB := {sp : (Fin K → Finset (Fin n)) × (Fin K → Finset (Fin n)) ×
      (Fin K → Finset (Fin n)) //
    (∀ q, sp.1 q ⊆ Bad0 ∧ (sp.1 q).card ≤ K) ∧
    (∀ q, sp.2.1 q ⊆ Bad2 ∧ (sp.2.1 q).card ≤ K) ∧
    (∀ q, sp.2.2 q ⊆ Bad4 ∧ (sp.2.2 q).card ≤ K)}
  let polyA : IdxA → MvPolynomial (FactorVar n r) ℝ := fun ⟨u, S⟩ ↦
    let eS := (S.1.orderIsoOfFin S.2).toEquiv
    (Matrix.of fun i j : Fin K ↦
      varB (eS i).1 ⟨u.1 * K + j.1, (u_mul_add_lt u j).trans_le hr1⟩).det
  choose eB heB_inj heB_det using fun sp : IdxB ↦
    (mulVec_injective_iff_exists_submatrix_det_ne_zero _).mp
      (hQ_wit_inj sp.1.1 sp.1.2.1 sp.1.2.2 sp.2.1 sp.2.2.1 sp.2.2.2)
  let polyB : IdxB → MvPolynomial (FactorVar n r) ℝ := fun sp ↦
    let eV := Fintype.equivFin (SpecVar n K sp.1.1 sp.1.2.1 sp.1.2.2)
    (Matrix.reindex eV eV
      ((specMatPoly hr1 sp.1.1 sp.1.2.1 sp.1.2.2).submatrix (eB sp) id)).det
  let poly : IdxA ⊕ IdxB → MvPolynomial (FactorVar n r) ℝ := Sum.elim polyA polyB
  let Uset : IdxA ⊕ IdxB → Set (Matrix.specialOrthogonalGroup (Fin n) ℝ ×
      Matrix.specialOrthogonalGroup (Fin n) ℝ × Matrix (Fin n) (Fin r) ℝ) := fun s ↦
    {z | evalFactorPoly (poly s) (truncCols hr2 z.1.1, truncCols hr2 z.2.1.1, z.2.2) ≠ 0}
  have hSO_all : ∀ s ∈ (Finset.univ : Finset (IdxA ⊕ IdxB)), IsOpen (Uset s) ∧ Dense (Uset s) := by
    intro s _
    refine isOpen_dense_evalFactorPoly_specialOrthogonal hr2 ?_
    rcases s with ⟨u, S⟩ | sp
    · let eS := (S.1.orderIsoOfFin S.2).toEquiv
      let uMap : Fin K ↪ Fin n :=
        ⟨fun j ↦ ⟨u.1 * K + j.1, (u_mul_add_lt u j).trans h3Kn⟩,
          fun _ _ h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
      let vMap : Fin K ↪ Fin n := ⟨fun i ↦ (eS i).1, fun _ _ h ↦ eS.injective (Subtype.ext h)⟩
      obtain ⟨φn, hφn⟩ := exists_permCol_ext (le_refl n) uMap vMap
      let P₀ : Matrix (Fin n) (Fin n) ℝ := permColMatS1 φn
      have hP₀_orth : P₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
        (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr
          (Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_permColMatS1 φn))
      have hdet_sq : P₀.det * P₀.det = 1 := by
        have h1 := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hP₀_orth)
        simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using h1
      let Q₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ :=
        if hpos : P₀.det = 1 then
          ⟨P₀, Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hP₀_orth, hpos⟩⟩
        else
          let last : Fin n := ⟨n - 1, by omega⟩
          let D := diagSign ({last} : Finset (Fin n))
          have hD_tr : Dᵀ = D := by
            ext a c; simp only [Matrix.transpose_apply, D, diagSign_apply]
            by_cases hac : a = c <;> simp [hac, eq_comm]
          have hD_orth : D ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
            rw [Matrix.mem_orthogonalGroup_iff', hD_tr, diagSign_mul_self]
          have hneg : P₀.det = -1 := (mul_self_eq_one_iff.mp hdet_sq).resolve_left hpos
          have hD_det : D.det = -1 := by
            dsimp only [D]; rw [det_diagSign, Finset.card_singleton]; simp
          ⟨P₀ * D, Matrix.mem_specialOrthogonalGroup_iff.mpr
            ⟨mul_mem hP₀_orth hD_orth, by rw [Matrix.det_mul, hneg, hD_det]; norm_num⟩⟩
      have hQ₂_col : ∀ (i j : Fin K),
          Q₂.1 (eS i).1 ⟨u.1 * K + j.1, (u_mul_add_lt u j).trans h3Kn⟩ =
            if i = j then 1 else 0 := fun i j ↦ by
        have hlt := (u_mul_add_lt u j).trans h3Kn
        have hu_lt : u.1 * K + j.1 < n - 1 := by have := u_mul_add_lt u j; omega
        have hφ_eq : φn ⟨u.1 * K + j.1, hlt⟩ = (eS j).1 := hφn j
        have heq : (eS i).1 = (eS j).1 ↔ i = j :=
          ⟨fun h ↦ eS.injective (Subtype.ext h), fun h ↦ by subst h; rfl⟩
        by_cases hpos : P₀.det = 1
        · simp [Q₂, hpos, P₀, permColMatS1_apply, hφ_eq, heq]
        · simp only [Q₂, hpos, ↓reduceDIte]
          rw [Matrix.mul_apply, Finset.sum_eq_single ⟨u.1 * K + j.1, hlt⟩]
          · have hne : (⟨u.1 * K + j.1, hlt⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
              fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
            simp [diagSign_apply, hne, P₀, permColMatS1_apply, hφ_eq, heq]
          · intro k _ hk; simp [diagSign_apply, hk]
          · intro h; exact (h (Finset.mem_univ _)).elim
      refine ⟨1, Q₂, 0, ?_⟩
      dsimp only [poly, Sum.elim_inl, polyA]
      simp only [OneMemClass.coe_one]
      rw [← evalFactorPoly_matrix_det]
      have h1 : (Matrix.of fun i j : Fin K ↦
          varB (eS i).1 ⟨u.1 * K + j.1, (u_mul_add_lt u j).trans_le hr1⟩).map
          (fun p ↦ evalFactorPoly p (truncCols hr2 1, truncCols hr2 Q₂.1, 0)) = 1 := by
        ext i j
        simp [Matrix.map_apply, evalFactorPoly_varB, truncCols_apply, hQ₂_col i j, Matrix.one_apply]
      rw [h1, Matrix.det_one]; exact one_ne_zero
    · refine ⟨1, Q_wit, 0, ?_⟩
      dsimp only [poly, Sum.elim_inr, polyB]
      simp only [OneMemClass.coe_one]
      rw [← evalFactorPoly_matrix_det]
      let eV := Fintype.equivFin (SpecVar n K sp.1.1 sp.1.2.1 sp.1.2.2)
      have hmap : (Matrix.reindex eV eV
            ((specMatPoly hr1 sp.1.1 sp.1.2.1 sp.1.2.2).submatrix (eB sp) id)).map
          (fun p ↦ evalFactorPoly p (truncCols hr2 1, truncCols hr2 Q_wit.1, 0)) =
          Matrix.reindex eV eV
            ((evalSpecMat hr1 sp.1.1 sp.1.2.1 sp.1.2.2 (truncCols hr2 Q_wit.1)).submatrix
              (eB sp) id) := by
        ext a b
        simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, id_eq]
        exact congrArg (fun M : Matrix (Fin 3 × Fin K × Fin K)
          (SpecVar n K sp.1.1 sp.1.2.1 sp.1.2.2) ℝ ↦ M (eB sp (eV.symm a)) (eV.symm b))
          (evalSpecMat_map_eq hr1 sp.1.1 sp.1.2.1 sp.1.2.2
            (truncCols hr2 1, truncCols hr2 Q_wit.1, 0))
      rw [hmap, Matrix.det_reindex_self]; exact heB_det sp
  obtain ⟨_, hd_SO⟩ := inter_open_dense_finset Finset.univ Uset hSO_all
  have : Nonempty (Matrix.specialOrthogonalGroup (Fin n) ℝ ×
      Matrix.specialOrthogonalGroup (Fin n) ℝ × Matrix (Fin n) (Fin r) ℝ) := ⟨(1, 1, 0)⟩
  obtain ⟨z_star, hz_star⟩ := hd_SO.inter_open_nonempty Set.univ isOpen_univ Set.univ_nonempty
  have hz_all : ∀ s, z_star ∈ Uset s := fun s ↦ (Set.mem_iInter₂.mp hz_star.2) s (Finset.mem_univ s)
  let B_star : Matrix (Fin n) (Fin r) ℝ := truncCols hr2 z_star.2.1.1
  refine ⟨B_star, isOrthonormalCols_truncCols hr2
    (Matrix.mem_specialOrthogonalGroup_iff.mp z_star.2.1.2).1, ?_, ?_⟩
  · intro u S hS
    have hpa := hz_all (Sum.inl (u, ⟨S, hS⟩))
    dsimp only [Uset, Set.mem_ofPred_eq, poly, Sum.elim_inl, polyA] at hpa
    rw [← evalFactorPoly_matrix_det] at hpa
    have htr : ((Matrix.of fun (i : Fin K) (c : Fin n) ↦
          B_star c ⟨u.1 * K + i.1, (u_mul_add_lt u i).trans_le hr1⟩).submatrix
          id (fun j ↦ ((S.orderIsoOfFin hS).toEquiv j).1))ᵀ =
        (Matrix.of fun i j : Fin K ↦
          varB ((S.orderIsoOfFin hS).toEquiv i).1
            ⟨u.1 * K + j.1, (u_mul_add_lt u j).trans_le hr1⟩).map
          (fun p ↦ evalFactorPoly p (truncCols hr2 z_star.1.1, B_star, z_star.2.2)) := by
      ext i j; simp [evalFactorPoly_varB, B_star]
    rw [← Matrix.det_transpose, htr]; exact hpa
  · intro S0 S2 S4 hS0 hS2 hS4 x0 x2 x4 hx0 hx2 hx4 heq01 heq02 heq12
    let sp : IdxB := ⟨(S0, S2, S4), hS0, hS2, hS4⟩
    have hpb := hz_all (Sum.inr sp)
    dsimp only [Uset, Set.mem_ofPred_eq, poly, Sum.elim_inr, polyB] at hpb
    rw [← evalFactorPoly_matrix_det] at hpb
    let eV := Fintype.equivFin (SpecVar n K S0 S2 S4)
    have hmap : (Matrix.reindex eV eV
          ((specMatPoly hr1 S0 S2 S4).submatrix (eB sp) id)).map
        (fun p ↦ evalFactorPoly p (truncCols hr2 z_star.1.1, B_star, z_star.2.2)) =
        Matrix.reindex eV eV
          ((evalSpecMat hr1 S0 S2 S4 B_star).submatrix (eB sp) id) := by
      ext a b
      simp only [Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply, id_eq]
      exact congrArg (fun M : Matrix (Fin 3 × Fin K × Fin K) (SpecVar n K S0 S2 S4) ℝ ↦
        M (eB sp (eV.symm a)) (eV.symm b))
        (evalSpecMat_map_eq hr1 S0 S2 S4 (truncCols hr2 z_star.1.1, B_star, z_star.2.2))
    rw [hmap, Matrix.det_reindex_self] at hpb
    have hinj := (mulVec_injective_iff_exists_submatrix_det_ne_zero _).mpr ⟨eB sp, heB_inj sp, hpb⟩
    let v : SpecVar n K S0 S2 S4 → ℝ
      | Sum.inl ⟨q, c⟩ => x0 q c.1
      | Sum.inr (Sum.inl ⟨q, c⟩) => x2 q c.1
      | Sum.inr (Sum.inr ⟨q, c⟩) => x4 q c.1
    have hv_zero : evalSpecMat hr1 S0 S2 S4 B_star *ᵥ v = 0 := by
      ext ⟨eq, a, q⟩
      fin_cases eq <;> dsimp only [Fin.isValue, Pi.zero_apply]
      · change (evalSpecMat hr1 S0 S2 S4 B_star *ᵥ v) (0, a, q) = 0
        rw [evalSpecMat_mulVec_0]
        have s0 : (∑ c : ↥(S0 q), B_star c.1 ⟨K + a.1, by omega⟩ * v (Sum.inl ⟨q, c⟩)) =
            ∑ c : Fin n, B_star c ⟨K + a.1, by omega⟩ * x0 q c :=
          sum_sub_eq_univ (S0 q) _ _ (fun c hc ↦ by rw [hx0 q c hc, mul_zero]) fun _ ↦ rfl
        have s2 : (∑ c : ↥(S2 a), B_star c.1 ⟨q.1, by omega⟩ *
              v (Sum.inr (Sum.inl ⟨a, c⟩))) =
            ∑ c : Fin n, B_star c ⟨q.1, by omega⟩ * x2 a c :=
          sum_sub_eq_univ (S2 a) _ _ (fun c hc ↦ by rw [hx2 a c hc, mul_zero]) fun _ ↦ rfl
        rw [s0, s2]; exact heq01 a q
      · change (evalSpecMat hr1 S0 S2 S4 B_star *ᵥ v) (1, a, q) = 0
        rw [evalSpecMat_mulVec_1]
        have s0 : (∑ c : ↥(S0 q), B_star c.1 ⟨2 * K + a.1, by omega⟩ * v (Sum.inl ⟨q, c⟩)) =
            ∑ c : Fin n, B_star c ⟨2 * K + a.1, by omega⟩ * x0 q c :=
          sum_sub_eq_univ (S0 q) _ _ (fun c hc ↦ by rw [hx0 q c hc, mul_zero]) fun _ ↦ rfl
        have s4 : (∑ c : ↥(S4 a), B_star c.1 ⟨q.1, by omega⟩ *
              v (Sum.inr (Sum.inr ⟨a, c⟩))) =
            ∑ c : Fin n, B_star c ⟨q.1, by omega⟩ * x4 a c :=
          sum_sub_eq_univ (S4 a) _ _ (fun c hc ↦ by rw [hx4 a c hc, mul_zero]) fun _ ↦ rfl
        rw [s0, s4]; exact heq02 a q
      · change (evalSpecMat hr1 S0 S2 S4 B_star *ᵥ v) (2, a, q) = 0
        rw [evalSpecMat_mulVec_2]
        have s2 : (∑ c : ↥(S2 q), B_star c.1 ⟨2 * K + a.1, by omega⟩ *
              v (Sum.inr (Sum.inl ⟨q, c⟩))) =
            ∑ c : Fin n, B_star c ⟨2 * K + a.1, by omega⟩ * x2 q c :=
          sum_sub_eq_univ (S2 q) _ _ (fun c hc ↦ by rw [hx2 q c hc, mul_zero]) fun _ ↦ rfl
        have s4 : (∑ c : ↥(S4 a), B_star c.1 ⟨K + q.1, by omega⟩ *
              v (Sum.inr (Sum.inr ⟨a, c⟩))) =
            ∑ c : Fin n, B_star c ⟨K + q.1, by omega⟩ * x4 a c :=
          sum_sub_eq_univ (S4 a) _ _ (fun c hc ↦ by rw [hx4 a c hc, mul_zero]) fun _ ↦ rfl
        rw [s2, s4]; exact heq12 a q
    have hv0 : v = 0 := hinj (hv_zero.trans (Matrix.mulVec_zero _).symm)
    refine ⟨funext fun q ↦ funext fun c ↦ ?_, funext fun q ↦ funext fun c ↦ ?_,
        funext fun q ↦ funext fun c ↦ ?_⟩
    · by_cases hc : c ∈ S0 q
      · exact congrFun hv0 (Sum.inl ⟨q, ⟨c, hc⟩⟩)
      · exact hx0 q c hc
    · by_cases hc : c ∈ S2 q
      · exact congrFun hv0 (Sum.inr (Sum.inl ⟨q, ⟨c, hc⟩⟩))
      · exact hx2 q c hc
    · by_cases hc : c ∈ S4 q
      · exact congrFun hv0 (Sum.inr (Sum.inr ⟨q, ⟨c, hc⟩⟩))
      · exact hx4 q c hc

end GenericBStar

end Papers.arxiv_2102_09661
