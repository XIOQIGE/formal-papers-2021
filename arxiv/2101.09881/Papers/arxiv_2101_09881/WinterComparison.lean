module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingzhai Fan, Xiaochun Fang, "Comparison
   properties of asymptotically tracially approximation C*-algebras", arXiv:2101.09881v1,
   https://arxiv.org/abs/2101.09881v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2101_09881.BetaComparison

/-!
# Winter's $n$-Comparison, Almost Unperforation, and Non-Vacuity (Theorem 3.2 & Corollary 3.3)

Formalization of the common strict-subequivalence exponent reduction, Theorem 3.2
(`\label{thm:3.2}`, `HasWinterComparison.of_inATAClass`), Corollary 3.3 (`\label{thm:3.5}`,
`IsAlmostUnperforated.of_inATAClass` and `IsAlmostUnperforated.of_inATAClass_via_winter`), the
order-additive isomorphism $\mathrm{W}(\mathbb{C}) \simeq_{+o} \mathbb{N}$
(`cuntzSemigroupComplexOrderIso`), and joint non-vacuity on noncommutative matrix $C^*$-algebras
$\mathrm{M}_m(\mathbb{C})$ ($m \ge 2$), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.09881».exists_common_strictSubequiv_exponent`: common-exponent reduction
  (`main.tex`, line 603) turning $x <_s y_j$ ($0 \le j \le n$) into $(k + 1) x \le k y_j$ via
  $k = \prod_{j=0}^n (k_j + 1) - 1 \ge 1$.
- `Papers.«arxiv-2101.09881».HasWinterComparison.of_inATAClass`: Theorem 3.2 (`\label{thm:3.2}`) of
  `arXiv:2101.09881v1` — if $\mathcal{P}$ is a class of stably finite unital $C^*$-algebras with
  Winter's $n$-comparison, then every simple unital $A \in \mathrm{ATA}\mathcal{P}$ has Winter's
  $n$-comparison.
- `Papers.«arxiv-2101.09881».IsAlmostUnperforated.of_inATAClass` and
  `Papers.«arxiv-2101.09881».IsAlmostUnperforated.of_inATAClass_via_winter`: Corollary 3.3
  (`\label{thm:3.5}`) deduced both as the $\beta = 1$ case of Theorem 3.1 and as the $n = 0$ case
  of Theorem 3.2.
- `Papers.«arxiv-2101.09881».cuntzSemigroupComplexOrderIso`,
  `Papers.«arxiv-2101.09881».isAlmostUnperforated_complex`, and
  `Papers.«arxiv-2101.09881».noncommutative_matrix_inATAClass_comparison_witness`: explicit
  calculation $\mathrm{W}(\mathbb{C}) \simeq_{+o} \mathbb{N}$ and joint non-vacuity of Theorems 3.1
  and 3.2 and Corollary 3.3 on noncommutative simple unital matrix algebras
  $\mathrm{M}_m(\mathbb{C})$ ($m \ge 2$).

## Source correspondence

Source: Qingzhai Fan and Xiaochun Fang, `arXiv:2101.09881v1`
(`main.tex`).
- Section 3, Theorem 3.2 (`\label{thm:3.2}`, lines 594--1115):
  `exists_common_strictSubequiv_exponent`, `HasWinterComparison.of_inATAClass`.
- Section 3, Corollary 3.3 (`\label{thm:3.5}`, lines 1117--1122):
  `IsAlmostUnperforated.of_inATAClass`, `IsAlmostUnperforated.of_inATAClass_via_winter`.

## Implementation notes

- In Corollary 3.3 (`\label{thm:3.5}`, line 1119), the printed notation `{\rm TA}\mathcal{P}`
  omits the leading `A` of `{\rm ATA}\mathcal{P}` (the notation `TA` is never defined in the paper,
  and the one-line proof states *"This is a special case of Theorem 3.1 and also of Theorem 3.2"*).
  Both `IsAlmostUnperforated.of_inATAClass` and `IsAlmostUnperforated.of_inATAClass_via_winter` are
  stated on `InATAClass P A`.
-/

public section
noncomputable section

open scoped CStarAlgebra ComplexOrder Matrix

universe u

namespace Papers.arxiv_2101_09881

section WinterAndAlmostUnperforated

/-- Common-exponent reduction for finite families of strict Cuntz subequivalences: if
$x <_s y_j$ in $\mathrm{W}(A)$ for every $j \in \mathrm{Fin}(n + 1)$, then there exists $k \ge 1$
such that $(k + 1) x \le k y_j$ for all $j$. -/
theorem exists_common_strictSubequiv_exponent
    {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {n : ℕ} {x : CuntzSemigroup A} {y : Fin (n + 1) → CuntzSemigroup A}
    (h : ∀ j : Fin (n + 1), CuntzSemigroup.StrictSubequiv x (y j)) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ j : Fin (n + 1), (k + 1) • x ≤ k • y j := by
  choose ks hks_one hks using fun j : Fin (n + 1) ↦
    CuntzSemigroup.strictSubequiv_iff_exists_one_le.mp (h j)
  let P_prod : ℕ := ∏ j : Fin (n + 1), (ks j + 1)
  have hP_ge2 : 2 ≤ P_prod := by
    have hdiv : ks 0 + 1 ∣ P_prod := Finset.dvd_prod_of_mem (fun j ↦ ks j + 1) (Finset.mem_univ 0)
    have hP_pos : 0 < P_prod := Finset.prod_pos fun j _ ↦ by omega
    have hle := Nat.le_of_dvd hP_pos hdiv
    have h0 := hks_one 0
    omega
  refine ⟨P_prod - 1, by omega, fun j ↦ ?_⟩
  have hsub1 : P_prod - 1 + 1 = P_prod := Nat.sub_add_cancel (by omega)
  let Q : ℕ := ∏ i ∈ Finset.univ.erase j, (ks i + 1)
  have hQ_pos : 1 ≤ Q := Finset.one_le_prod fun i _ ↦ by omega
  have hP_eq : P_prod = Q * (ks j + 1) := by
    dsimp [P_prod, Q]
    rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun i ↦ ks i + 1) (Finset.mem_univ j)]
  have hle_mul : Q * ks j ≤ P_prod - 1 := by
    have h1 : Q * (ks j + 1) = Q * ks j + Q := by ring
    omega
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hle_mul
  calc (P_prod - 1 + 1) • x
      = (Q * (ks j + 1)) • x := by rw [hsub1, hP_eq]
    _ = Q • ((ks j + 1) • x) := mul_smul Q (ks j + 1) x
    _ ≤ Q • (ks j • y j) := nsmul_le_nsmul_right (hks j) Q
    _ = (Q * ks j) • y j := (mul_smul Q (ks j) (y j)).symm
    _ ≤ (P_prod - 1) • y j := by
        rw [hc, add_smul (Q * ks j) c]
        exact le_add_of_nonneg_right (CuntzSemigroup.zero_le _)

/-- Inheritance of Winter's $n$-comparison: if $\mathcal{P}$ is a class of stably finite unital
$C^*$-algebras with Winter's $n$-comparison, then every simple unital $C^*$-algebra
$A \in \mathrm{ATA}\mathcal{P}$ has Winter's $n$-comparison. -/
theorem HasWinterComparison.of_inATAClass
    {P : CStarProperty.{u}} {n : ℕ}
    (hP_sf : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P B → StarProjection.IsStablyFinite B)
    (hP_win : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P B → HasWinterComparison B n)
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : InATAClass P A) :
    HasWinterComparison A n := by
  let P' : CStarProperty.{u} := fun B _ _ _ ↦
    StarProjection.IsStablyFinite B ∧ HasWinterComparison B n
  have hA' : InATAClass P' A :=
    hA.mono fun B _ _ _ hPB ↦ ⟨hP_sf B hPB, hP_win B hPB⟩
  have hP'_mat : ∀ (m : ℕ) (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      1 ≤ m → P' B → P' (CStarMatrix (Fin m) (Fin m) B) :=
    fun m B _ _ _ _ ⟨hsf, hwin⟩ ↦ ⟨isStablyFinite_cstarMatrix hsf m, hwin.cstarMatrix m⟩
  have hP'_her : ∀ (B D : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
      [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Nontrivial D]
      (ι : D →⋆ₙₐ[ℂ] B), Function.Injective ι → (NonUnitalStarAlgHom.range ι).IsHereditary →
      P' B → P' D :=
    fun _ _ _ _ _ _ _ _ _ ι hinj hher ⟨hsf, hwin⟩ ↦
      ⟨isStablyFinite_of_injective_nonUnitalStarAlgHom hsf ι hinj,
        hwin.of_isHereditary_embedding ι hinj hher⟩
  have hP'_sf : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P' B → StarProjection.IsStablyFinite B :=
    fun _ _ _ _ h ↦ h.1
  rw [hasWinterComparison_def]
  intro x y hstrict
  obtain ⟨k, _, hk⟩ := exists_common_strictSubequiv_exponent hstrict
  exact cuntzSemigroup_le_sum_of_inATAClass hP'_mat hP'_her hP'_sf
    (Nat.succ_le_succ (Nat.zero_le n)) (Nat.lt_succ_self k)
    (fun B _ _ _ ⟨_, hwin⟩ x₀ y₀ h₀ ↦ hwin x₀ y₀ fun j ↦ ⟨k, h₀ j⟩)
    hA' x y hk

/-- Inheritance of almost unperforation of the Cuntz semigroup (deduced from $\beta$-comparison at
$\beta = 1$): if $\mathcal{P}$ is a class of stably finite unital $C^*$-algebras whose Cuntz
semigroups are almost unperforated, then $\mathrm{W}(A)$ is almost unperforated for every simple
unital $C^*$-algebra $A \in \mathrm{ATA}\mathcal{P}$. -/
theorem IsAlmostUnperforated.of_inATAClass
    {P : CStarProperty.{u}}
    (hP_sf : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P B → StarProjection.IsStablyFinite B)
    (hP_au : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P B → IsAlmostUnperforated B)
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : InATAClass P A) :
    IsAlmostUnperforated A :=
  isAlmostUnperforated_iff_hasBetaComparison_one.mpr <|
    HasBetaComparison.of_inATAClass le_rfl hP_sf
      (fun B _ _ _ hPB ↦ isAlmostUnperforated_iff_hasBetaComparison_one.mp (hP_au B hPB)) hA

/-- Inheritance of almost unperforation of the Cuntz semigroup deduced as the $n = 0$
specialization of Winter's $n$-comparison. -/
theorem IsAlmostUnperforated.of_inATAClass_via_winter
    {P : CStarProperty.{u}}
    (hP_sf : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P B → StarProjection.IsStablyFinite B)
    (hP_au : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P B → IsAlmostUnperforated B)
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : InATAClass P A) :
    IsAlmostUnperforated A :=
  isAlmostUnperforated_iff_hasWinterComparison_zero.mpr <|
    HasWinterComparison.of_inATAClass hP_sf
      (fun B _ _ _ hPB ↦ isAlmostUnperforated_iff_hasWinterComparison_zero.mp (hP_au B hPB)) hA

end WinterAndAlmostUnperforated

section NonVacuity

private lemma exists_eq_nsmul_unit_complex (x : CuntzSemigroup ℂ) :
    ∃ r : ℕ, x = r • CuntzSemigroup.ofLevelOne (1 : ℂ) zero_le_one := by
  classical
  obtain ⟨X, rfl⟩ := CuntzSemigroup.mk_surjective x
  let m : ℕ := X.size
  let M_cs : CStarMatrix (Fin m) (Fin m) ℂ := X.mat
  have hM_nn : 0 ≤ M_cs := X.nonneg
  let M : Matrix (Fin m) (Fin m) ℂ := CStarMatrix.ofMatrix.symm M_cs
  have hM_herm : M.IsHermitian := by
    change Mᴴ = M
    rw [← CStarMatrix.ofMatrix_symm_star, hM_nn.isSelfAdjoint.star_eq]
  let U_u := hM_herm.eigenvectorUnitary
  let U_mat : Matrix (Fin m) (Fin m) ℂ := U_u.1
  let D_mat : Matrix (Fin m) (Fin m) ℂ := Matrix.diagonal fun i ↦ (hM_herm.eigenvalues i : ℂ)
  have hconj1 : star U_mat * M * U_mat = D_mat := by
    simpa [U_mat, D_mat, Function.comp_def, Unitary.conjStarAlgAut_apply] using
      hM_herm.conjStarAlgAut_star_eigenvectorUnitary
  have hconj2 : U_mat * D_mat * star U_mat = M := by
    simpa [U_mat, D_mat, Function.comp_def, Unitary.conjStarAlgAut_apply] using
      hM_herm.spectral_theorem.symm
  let U_cs : CStarMatrix (Fin m) (Fin m) ℂ := CStarMatrix.ofMatrix U_mat
  let D_cs : CStarMatrix (Fin m) (Fin m) ℂ := CStarMatrix.ofMatrix D_mat
  have hD_eq : star U_cs * M_cs * U_cs = D_cs := by
    apply CStarMatrix.ofMatrix.symm.injective
    simpa only [U_cs, M_cs, D_cs, M, CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star,
      Equiv.symm_apply_apply, Matrix.star_eq_conjTranspose] using hconj1
  have hM_eq : star (star U_cs) * D_cs * star U_cs = M_cs := by
    rw [star_star]
    apply CStarMatrix.ofMatrix.symm.injective
    simpa only [U_cs, M_cs, D_cs, M, CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star,
      Equiv.symm_apply_apply, Matrix.star_eq_conjTranspose] using hconj2
  have hd_nn (i : Fin m) : (0 : ℂ) ≤ (hM_herm.eigenvalues i : ℂ) := by
    have hquad := (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hM_nn) (fun a ↦ U_mat a i)
    have hdiag : (∑ a : Fin m, ∑ b : Fin m, star (U_mat a i) * M_cs a b * U_mat b i) =
        (star U_mat * M * U_mat) i i := by
      simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ rfl
    rw [hdiag, hconj1] at hquad
    simpa [D_mat] using hquad
  have hD_nn : 0 ≤ D_cs := MatrixPositive.nonneg_ofMatrix_diagonal hd_nn
  have hcuntz : CStarAlgebra.CuntzEquiv M_cs D_cs :=
    ⟨hM_eq ▸ CStarAlgebra.cuntzSubequiv_star_mul_mul D_cs (star U_cs),
      hD_eq ▸ CStarAlgebra.cuntzSubequiv_star_mul_mul M_cs U_cs⟩
  have hX_eq : CuntzSemigroup.mk X =
      ∑ i : Fin m, CuntzSemigroup.ofLevelOne (hM_herm.eigenvalues i : ℂ) (hd_nn i) := by
    have hmk : CuntzSemigroup.mk X = CuntzSemigroup.ofMatrixPos M_cs hM_nn := rfl
    rw [hmk, (CuntzSemigroup.ofMatrixPos_eq_ofMatrixPos_iff hM_nn hD_nn).mpr hcuntz]
    exact (CuntzSemigroup.sum_ofLevelOne (fun i ↦ (hM_herm.eigenvalues i : ℂ)) hd_nn).symm
  let u := CuntzSemigroup.ofLevelOne (1 : ℂ) zero_le_one
  have hterm (i : Fin m) :
      CuntzSemigroup.ofLevelOne (hM_herm.eigenvalues i : ℂ) (hd_nn i) =
        if 0 < hM_herm.eigenvalues i then u else 0 := by
    have ht0 : 0 ≤ hM_herm.eigenvalues i := by
      simpa using (Complex.nonneg_iff.mp (hd_nn i)).1
    split_ifs with hpos
    · have hsmul : ((hM_herm.eigenvalues i : ℝ) : ℂ) = hM_herm.eigenvalues i • (1 : ℂ) := by
        simp [Complex.real_smul]
      have hsub : (⟨(hM_herm.eigenvalues i : ℂ), hd_nn i⟩ : {z : ℂ // 0 ≤ z}) =
          ⟨hM_herm.eigenvalues i • (1 : ℂ), smul_nonneg ht0 zero_le_one⟩ :=
        Subtype.ext hsmul
      exact (congrArg (fun w : {z : ℂ // 0 ≤ z} ↦ CuntzSemigroup.ofLevelOne w.1 w.2) hsub).trans
        (ofLevelOne_smul_eq hpos zero_le_one)
    · have ht_eq : hM_herm.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) ht0
      exact (CuntzSemigroup.ofLevelOne_eq_zero_iff (hd_nn i)).mpr (by simp [ht_eq])
  refine ⟨(Finset.univ.filter fun i : Fin m ↦ 0 < hM_herm.eigenvalues i).card, ?_⟩
  rw [hX_eq, Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_filter, Finset.sum_const]

private lemma nsmul_unit_complex_le_iff {r s : ℕ} :
    r • CuntzSemigroup.ofLevelOne (1 : ℂ) zero_le_one ≤
      s • CuntzSemigroup.ofLevelOne (1 : ℂ) zero_le_one ↔ r ≤ s := by
  let u := CuntzSemigroup.ofLevelOne (1 : ℂ) zero_le_one
  refine ⟨fun hle ↦ ?_, fun hrs ↦ ?_⟩
  · by_contra hlt
    have hs1 : s + 1 ≤ r := Nat.succ_le_of_lt (not_le.mp hlt)
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hs1
    have hsmul : (s + 1) • u ≤ (s + 1 + c) • u := by
      rw [add_smul (s + 1) c]
      exact le_add_of_nonneg_right (CuntzSemigroup.zero_le _)
    have h0 : (1 : ℂ) = 0 :=
      eq_zero_of_succ_nsmul_ofLevelOne_proj_le inATAClass_complex_and_not_inLiteralATAClass.1
        (.one ℂ) s (hsmul.trans hle)
    exact one_ne_zero h0
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hrs
    rw [add_smul r c]
    exact le_add_of_nonneg_right (CuntzSemigroup.zero_le _)

/-- Ordered additive monoid isomorphism $\mathrm{W}(\mathbb{C}) \simeq_{+o} \mathbb{N}$ sending
$r \cdot \langle 1_{\mathbb{C}} \rangle$ to $r$. -/
def cuntzSemigroupComplexOrderIso : CuntzSemigroup ℂ ≃+o ℕ :=
  let u := CuntzSemigroup.ofLevelOne (1 : ℂ) zero_le_one
  let fwd : ℕ → CuntzSemigroup ℂ := fun r ↦ r • u
  have hinj : Function.Injective fwd := fun _ _ h ↦
    le_antisymm (nsmul_unit_complex_le_iff.mp h.le) (nsmul_unit_complex_le_iff.mp h.ge)
  have hsurj : Function.Surjective fwd := fun x ↦
    let ⟨r, hr⟩ := exists_eq_nsmul_unit_complex x
    ⟨r, hr.symm⟩
  let e : ℕ ≃ CuntzSemigroup ℂ := Equiv.ofBijective fwd ⟨hinj, hsurj⟩
  OrderAddMonoidIso.symm
    { e with
      map_add' := fun r s ↦ add_smul r s u
      map_le_map_iff' := nsmul_unit_complex_le_iff }

/-- Evaluating `cuntzSemigroupComplexOrderIso.symm` at $r \in \mathbb{N}$ gives
$r \cdot \langle 1_{\mathbb{C}} \rangle$. -/
@[simp] theorem cuntzSemigroupComplexOrderIso_symm_apply (r : ℕ) :
    cuntzSemigroupComplexOrderIso.symm r = r • CuntzSemigroup.ofLevelOne (1 : ℂ) zero_le_one := by
  rfl

/-- The Cuntz semigroup $\mathrm{W}(\mathbb{C})$ is almost unperforated. -/
theorem isAlmostUnperforated_complex : IsAlmostUnperforated ℂ := by
  let e := cuntzSemigroupComplexOrderIso
  rw [isAlmostUnperforated_def]
  intro x y k hk
  have hnat : (k + 1) * e x ≤ k * e y := by
    simpa only [map_nsmul, smul_eq_mul] using (OrderIsoClass.map_le_map_iff e).mpr hk
  have hxy : e x ≤ e y := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [zero_add, one_mul, zero_mul, Nat.le_zero] at hnat
      omega
    · by_contra hlt
      have h1 : e y + 1 ≤ e x := Nat.succ_le_of_lt (not_le.mp hlt)
      have h2 : (k + 1) * (e y + 1) ≤ (k + 1) * e x := Nat.mul_le_mul_left (k + 1) h1
      nlinarith
  exact (OrderIsoClass.map_le_map_iff e).mp hxy

/-- Every unital $C^*$-algebra isomorphic to $\mathrm{M}_k(\mathbb{C})$ ($k \ge 1$) is stably
finite and has almost unperforated Cuntz semigroup, hence satisfies $\beta$-comparison
($1 \le \beta$) and Winter's $n$-comparison for all $n \in \mathbb{N}$. -/
theorem isAlmostUnperforated_cstarMatrix_complex (k : ℕ) :
    IsAlmostUnperforated (CStarMatrix (Fin k) (Fin k) ℂ) :=
  isAlmostUnperforated_complex.cstarMatrix k

/-- Joint non-vacuity witness on noncommutative simple unital matrix $C^*$-algebras
$A = \mathrm{M}_m(\mathbb{C})$ ($m \ge 2$) over the class $\mathcal{P}_{\mathrm{mat}}(B) \coloneqq
\exists k \ge 1,\, \mathrm{Nonempty}(B \simeq_{\star} \mathrm{M}_k(\mathbb{C}))$, inhabiting stable
finiteness, $\beta$-comparison, Winter's $n$-comparison, almost unperforation, and
`InATAClass` simultaneously. -/
theorem noncommutative_matrix_inATAClass_comparison_witness
    {m : ℕ} (hm : 2 ≤ m) {β : ℝ} (hβ : 1 ≤ β) (n : ℕ) :
    let P_mat : CStarProperty.{0} := fun B _ _ _ ↦
      ∃ k : ℕ, 1 ≤ k ∧ Nonempty (B ≃⋆ₐ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ)
    (∃ X Y : CStarMatrix (Fin m) (Fin m) ℂ, X * Y ≠ Y * X) ∧
    (∀ (B : Type) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P_mat B → StarProjection.IsStablyFinite B) ∧
    (∀ (B : Type) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P_mat B → HasBetaComparison B β) ∧
    (∀ (B : Type) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P_mat B → HasWinterComparison B n) ∧
    (∀ (B : Type) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P_mat B → IsAlmostUnperforated B) ∧
    InATAClass P_mat (CStarMatrix (Fin m) (Fin m) ℂ) ∧
    HasBetaComparison (CStarMatrix (Fin m) (Fin m) ℂ) β ∧
    HasWinterComparison (CStarMatrix (Fin m) (Fin m) ℂ) n ∧
    IsAlmostUnperforated (CStarMatrix (Fin m) (Fin m) ℂ) := by
  intro P_mat
  have hm1 : 1 ≤ m := by omega
  have hnoncomm : ∃ X Y : CStarMatrix (Fin m) (Fin m) ℂ, X * Y ≠ Y * X := by
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
    refine ⟨CStarMatrix.ofMatrix (Matrix.single i0 i1 (1 : ℂ)),
      CStarMatrix.ofMatrix (Matrix.single i1 i0 (1 : ℂ)), fun hcomm ↦ ?_⟩
    have happ := congrArg (fun Z : CStarMatrix (Fin m) (Fin m) ℂ ↦ Z i0 i0) hcomm
    simp only [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply] at happ
    rw [Finset.sum_eq_single i1 (fun b _ hb ↦ by simp [hb.symm]) (by simp),
      Finset.sum_eq_zero (fun b _ ↦ by
        have h0 : Matrix.single i1 i0 (1 : ℂ) i0 b = 0 := by simp [hi01.symm]
        rw [h0, zero_mul])] at happ
    simp at happ
  have hP_sf : ∀ (B : Type) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P_mat B → StarProjection.IsStablyFinite B := by
    rintro B _ _ _ ⟨k, _, ⟨e⟩⟩
    exact isStablyFinite_of_injective_nonUnitalStarAlgHom
      (isStablyFinite_cstarMatrix inATAClass_complex_and_not_inLiteralATAClass.1 k)
      e.toNonUnitalStarAlgHom e.injective
  have hP_au : ∀ (B : Type) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P_mat B → IsAlmostUnperforated B := by
    rintro B _ _ _ ⟨k, _, ⟨e⟩⟩
    let φ := CuntzSemigroup.congr e
    rw [isAlmostUnperforated_def]
    intro x y m_exp hm_le
    refine (OrderIsoClass.map_le_map_iff φ).mp ?_
    refine isAlmostUnperforated_cstarMatrix_complex k (φ x) (φ y) m_exp ?_
    simpa only [map_nsmul] using (OrderIsoClass.map_le_map_iff φ).mpr hm_le
  have hP_beta : ∀ (B : Type) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P_mat B → HasBetaComparison B β :=
    fun B _ _ _ hB ↦
      HasBetaComparison.mono hβ (isAlmostUnperforated_iff_hasBetaComparison_one.mp (hP_au B hB))
  have hP_win : ∀ (B : Type) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P_mat B → HasWinterComparison B n := by
    intro B _ _ _ hB x y hstrict
    have hau := isAlmostUnperforated_iff_forall_strictSubequiv.mp (hP_au B hB)
    exact (hau x (y 0) (hstrict 0)).trans
      (Finset.single_le_sum (fun j _ ↦ CuntzSemigroup.zero_le (y j)) (Finset.mem_univ 0))
  have hSimple_mat : CStarAlgebra.IsSimpleCStarAlgebra (CStarMatrix (Fin m) (Fin m) ℂ) :=
    isSimpleCStarAlgebra_cstarMatrix_of_isSimple hm1 CStarAlgebra.isSimpleCStarAlgebra_complex
  have hATA : InATAClass P_mat (CStarMatrix (Fin m) (Fin m) ℂ) :=
    inATAClass_of_self hSimple_mat ⟨m, hm1, ⟨StarAlgEquiv.refl ℂ _⟩⟩
  exact ⟨hnoncomm, hP_sf, hP_beta, hP_win, hP_au, hATA,
    HasBetaComparison.of_inATAClass hβ hP_sf hP_beta hATA,
    HasWinterComparison.of_inATAClass hP_sf hP_win hATA,
    IsAlmostUnperforated.of_inATAClass hP_sf hP_au hATA⟩

end NonVacuity

end Papers.arxiv_2101_09881
