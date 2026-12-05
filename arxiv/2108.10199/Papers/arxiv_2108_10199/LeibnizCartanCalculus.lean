module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tekin Dereli, Keremcan Doğan,
   "'Anti-Commutable' Pre-Leibniz Algebroids and Admissible Connections", arXiv:2108.10199,
   https://arxiv.org/abs/2108.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.DifferentialGraded.Derivation.Basic
public import Papers.arxiv_2108_10199.GradedEFormCalculus
public import Papers.arxiv_2108_10199.HigherCourant
public import Papers.arxiv_2108_10199.LeviCivitaKoszul
public import Papers.arxiv_2108_10199.ProjectedCartan

/-!
# `E`-Leibniz Derivatives, Cartan Magic Formulas, and Graded Derivation Calculus

Formalizes the Cartan calculus for `E`-Leibniz derivatives and graded derivations on `Ω(E)` from
Section 3 of `arXiv:2108.10199` (`ec59`–`ec67`, `pc15`–`pc17`, `cc4`, `main.tex:1030–1169`):

1. **`E`-Leibniz derivatives (`ec59`–`ec60`, `pc15`)**: `leibnizLieDeriv`, `modifiedLieDeriv`,
   `projModifiedLieDeriv` (agreeing on smooth functions with `ρ(v)(f)`, `ec59`), and the
   bilinear-form derivative `leibnizLieDerivBilin` / `modifiedLieDerivBilin` satisfying
   `modifiedLieDerivBilin_eMetric_of_isELeviCivita` (`pc15`, `ec60`).
2. **Cartan magic formulas & Leibniz identities (`pc16`–`pc17`, `cc4`, `ec61`–`ec64`)**:
   `modified_cartan_magic`, `projModified_cartan_magic`, `modifiedLieDeriv_smul_left`,
   `projModifiedLieDeriv_smul_left`, `leibnizLieDeriv_interior_sub`, `leibnizLieDeriv_eWedge`,
   `modifiedLieDeriv_interior_self`, `projModifiedLieDeriv_interior_self`, and vanishing-associator
   commutators (`ec64`).
3. **Graded derivations on `EFormAlgebra` (`ec65`–`ec67`)**: `eInteriorAlg` (degree `-1`),
   `leibnizLieDerivAlg` (degree `0`), and `bracketExtDerivAlg` / `eExtDerivAlg` /
   `projEExtDerivAlg` (degree `1`), verifying all `TauCeti.IsGradedDerivation` instances and the
   `TauCeti.gradedEndBracket` identities (`ec67`).

## Source correspondence

* `main.tex` (`arXiv:2108.10199`, Section 3, lines 1030–1169,
  `pc15`–`pc17`, `cc4`, `ec59`–`ec67`).
-/

public section

noncomputable section

open Bundle FiberBundle Manifold Module VectorField TauCeti
open scoped ContDiff DirectSum Topology

namespace Papers.arxiv_2108_10199

/-! ### 1. `E`-Leibniz derivatives on `E`-forms and bilinear forms (`ec59`–`ec60`, `pc15`) -/

section LeibnizLieDeriv

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V] {A : AnchoredBundle I F V}

private lemma sum_map_update_eq_zero_leibniz (B : AlmostLeibnizAlgebroid A) (u : Cₛ^∞⟮I; F, V⟯)
    {p : ℕ} (Ω : EForm I F V p) (v : Fin p → Cₛ^∞⟮I; F, V⟯) {a b : Fin p}
    (hv : v a = v b) (hab : a ≠ b) :
    ∑ i : Fin p, Ω (Function.update v i (B.bracket u (v i))) = 0 := by
  classical
  rw [Fintype.sum_eq_add a b hab]
  · have hswap : Function.update v b (B.bracket u (v b)) =
        Function.update v a (B.bracket u (v a)) ∘ Equiv.swap a b := by
      rw [Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_left, ← hv]
      congr 1; ext j
      rcases eq_or_ne j a with rfl | hja
      · simp [hv]
      rcases eq_or_ne j b with rfl | hjb
      · simp [hv]
      · simp [Equiv.swap_apply_of_ne_of_ne hja hjb]
    rw [hswap, add_comm]; exact Ω.map_swap_add _ hab
  · rintro i ⟨hia, hib⟩
    exact Ω.map_eq_zero_of_eq _ (by simp [Function.update_of_ne hia.symm,
      Function.update_of_ne hib.symm, hv]) hab

/-- `E`-Leibniz derivative `\mathcal{L}_u \Omega` of an `E`-`p`-form along `u : \Gamma(E)` for
any `AlmostLeibnizAlgebroid A` (`main.tex:1030`, `ec59`, `pc17`). -/
def leibnizLieDeriv (B : AlmostLeibnizAlgebroid A) (u : Cₛ^∞⟮I; F, V⟯) {p : ℕ} :
    EForm I F V p →ₗ[ℝ] EForm I F V p where
  toFun Ω :=
    { toFun v := A.anchorDeriv u (Ω v) - ∑ i : Fin p, Ω (Function.update v i (B.bracket u (v i)))
      map_update_add' v k x y := by
        obtain rfl : ‹DecidableEq (Fin p)› = instDecidableEqFin p := Subsingleton.elim _ _
        rw [Ω.map_update_add, AnchoredBundle.anchorDeriv_add_right]
        have hterm (i : Fin p) : Ω (Function.update (Function.update v k (x + y)) i
              (B.bracket u (Function.update v k (x + y) i))) =
            Ω (Function.update (Function.update v k x) i
              (B.bracket u (Function.update v k x i))) +
            Ω (Function.update (Function.update v k y) i
              (B.bracket u (Function.update v k y i))) := by
          rcases eq_or_ne i k with rfl | hik
          · simp only [Function.update_self, Function.update_idem, map_add, Ω.map_update_add]
          · simp only [Function.update_of_ne hik, Function.update_comm hik.symm, Ω.map_update_add]
        simp_rw [hterm, Finset.sum_add_distrib]; abel
      map_update_smul' v k f x := by
        obtain rfl : ‹DecidableEq (Fin p)› = instDecidableEqFin p := Subsingleton.elim _ _
        rw [Ω.map_update_smul, smul_eq_mul, AnchoredBundle.anchorDeriv_mul_right]
        have hrest : ∀ i ∈ Finset.univ.erase k,
            Ω (Function.update (Function.update v k (f • x)) i
              (B.bracket u (Function.update v k (f • x) i))) =
              f * Ω (Function.update (Function.update v k x) i
                (B.bracket u (Function.update v k x i))) := fun i hi ↦ by
          have hik := Finset.ne_of_mem_erase hi
          simp only [Function.update_of_ne hik, Function.update_comm hik.symm,
            Ω.map_update_smul, smul_eq_mul]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase Finset.univ
            (fun i ↦ Ω (Function.update (Function.update v k x) i
              (B.bracket u (Function.update v k x i)))) (Finset.mem_univ k),
          Finset.sum_congr rfl hrest, ← Finset.mul_sum]
        simp only [Function.update_self, Function.update_idem, B.bracket_smul_right,
          Ω.map_update_add, Ω.map_update_smul, smul_eq_mul, RingHom.id_apply]; ring
      map_eq_zero_of_eq' v i j hv hij := by
        rw [Ω.map_eq_zero_of_eq v hv hij, AnchoredBundle.anchorDeriv_zero_right, zero_sub,
          sum_map_update_eq_zero_leibniz B u Ω v hv hij, neg_zero] }
  map_add' _ _ := by
    ext v x
    simp only [AlternatingMap.coe_mk, MultilinearMap.coe_mk, add_apply, ContMDiffMap.coe_add,
      ContMDiffMap.coe_sub, ContMDiffMap.coe_sum, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
      AnchoredBundle.anchorDeriv_add_right, Finset.sum_add_distrib]; ring
  map_smul' _ _ := by
    ext v x
    simp only [AlternatingMap.coe_mk, MultilinearMap.coe_mk, smul_apply, ContMDiffMap.coe_sub,
      ContMDiffMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
      AnchoredBundle.anchorDeriv_const_smul_right, RingHom.id_apply, ← Finset.smul_sum,
      smul_eq_mul]; ring

@[simp]
theorem leibnizLieDeriv_apply (B : AlmostLeibnizAlgebroid A) (u : Cₛ^∞⟮I; F, V⟯) {p : ℕ}
    (Ω : EForm I F V p) (v : Fin p → Cₛ^∞⟮I; F, V⟯) :
    leibnizLieDeriv B u Ω v =
      A.anchorDeriv u (Ω v) - ∑ i : Fin p, Ω (Function.update v i (B.bracket u (v i))) := by
  rw [leibnizLieDeriv]; rfl

theorem leibnizLieDeriv_eq_bracketLieDeriv (B : AlmostLieAlgebroid A) (u : Cₛ^∞⟮I; F, V⟯)
    {p : ℕ} (Ω : EForm I F V p) :
    leibnizLieDeriv B.toAlmostLeibnizAlgebroid u Ω = bracketLieDeriv B u Ω := by
  ext v; rw [leibnizLieDeriv_apply, bracketLieDeriv_apply]

theorem leibnizLieDeriv_add_left (B : AlmostLeibnizAlgebroid A) (u₁ u₂ : Cₛ^∞⟮I; F, V⟯)
    {p : ℕ} (Ω : EForm I F V p) :
    leibnizLieDeriv B (u₁ + u₂) Ω = leibnizLieDeriv B u₁ Ω + leibnizLieDeriv B u₂ Ω := by
  ext v x
  simp only [leibnizLieDeriv_apply, add_apply, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
    ContMDiffMap.coe_sum, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
    AnchoredBundle.anchorDeriv_add_left, map_add, LinearMap.add_apply, Ω.map_update_add,
    Finset.sum_add_distrib]; ring

theorem leibnizLieDeriv_zero_form (B : AlmostLeibnizAlgebroid A) (v : Cₛ^∞⟮I; F, V⟯)
    (Ω : EForm I F V 0) :
    leibnizLieDeriv B v Ω = eFormZeroEquiv.symm (A.anchorDeriv v (eFormZeroEquiv Ω)) := by
  ext w
  rw [Subsingleton.elim w 0]
  simp only [leibnizLieDeriv_apply, Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
    eFormZeroEquiv_symm_apply, eFormZeroEquiv_apply]

omit [IsManifold I ∞ M] in
private lemma eInterior_eq_curryLeft_lc (u : Cₛ^∞⟮I; F, V⟯) {p : ℕ} (Ω : EForm I F V (p + 1)) :
    eInterior u Ω = Ω.curryLeft u := by
  ext w; rw [eInterior_apply, AlternatingMap.curryLeft_apply_apply]

omit [IsManifold I ∞ M] in
private lemma domDomCongr_sub_lc {a b : ℕ} (σ : Fin a ≃ Fin b) (η₁ η₂ : EForm I F V a) :
    (η₁ - η₂).domDomCongr σ = η₁.domDomCongr σ - η₂.domDomCongr σ := by
  ext v; simp [sub_apply]

private lemma leibnizLieDeriv_domDomCongr (B : AlmostLeibnizAlgebroid A) (u : Cₛ^∞⟮I; F, V⟯)
    {a b : ℕ} (h : a = b) (η : EForm I F V a) :
    leibnizLieDeriv B u (η.domDomCongr (finCongr h)) =
      (leibnizLieDeriv B u η).domDomCongr (finCongr h) := by
  subst h; rfl

/-- **Proposition `pc17` (`ec62`, first identity)** for any `AlmostLeibnizAlgebroid`:
`\mathcal{L}_u \iota_v - \iota_v \mathcal{L}_u = \iota_{[u, v]_E}`. -/
theorem leibnizLieDeriv_interior_sub (B : AlmostLeibnizAlgebroid A) (u v : Cₛ^∞⟮I; F, V⟯)
    {p : ℕ} (Ω : EForm I F V (p + 1)) :
    leibnizLieDeriv B u (eInterior v Ω) - eInterior v (leibnizLieDeriv B u Ω) =
      eInterior (B.bracket u v) Ω := by
  ext w x
  simp only [sub_apply, eInterior_apply, leibnizLieDeriv_apply, ContMDiffMap.coe_sub,
    ContMDiffMap.coe_add, Pi.sub_apply, Pi.add_apply, Fin.sum_univ_succ, Matrix.vecCons,
    ← Fin.cons_update, Fin.update_cons_zero, Fin.cons_zero, Fin.cons_succ]
  ring

/-- **Proposition `pc17` (`ec62`, second identity)** for any `AlmostLeibnizAlgebroid`:
`\mathcal{L}_v (\Omega_1 \wedge \Omega_2) =`
`\mathcal{L}_v \Omega_1 \wedge \Omega_2 + \Omega_1 \wedge \mathcal{L}_v \Omega_2`. -/
theorem leibnizLieDeriv_eWedge (B : AlmostLeibnizAlgebroid A) (v : Cₛ^∞⟮I; F, V⟯) :
    ∀ {n k l : ℕ}, k + l = n → ∀ (Ω₁ : EForm I F V k) (Ω₂ : EForm I F V l),
      leibnizLieDeriv B v (eWedge Ω₁ Ω₂) =
        eWedge (leibnizLieDeriv B v Ω₁) Ω₂ + eWedge Ω₁ (leibnizLieDeriv B v Ω₂) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k l hkl Ω₁ Ω₂
    cases k with
    | zero =>
      ext w x
      let e := finCongr (Nat.zero_add l)
      have hsum : ∑ i : Fin (0 + l), Ω₁ 0 * Ω₂ (Function.update w i (B.bracket v (w i)) ∘
            Fin.natAdd 0) =
          Ω₁ 0 * ∑ i : Fin l, Ω₂ (Function.update (w ∘ Fin.natAdd 0) i
            (B.bracket v ((w ∘ Fin.natAdd 0) i))) := by
        rw [← Finset.mul_sum]; congr 1
        refine Fintype.sum_equiv e _ _ fun i ↦ congrArg Ω₂ (funext fun j ↦ ?_)
        rcases eq_or_ne i (e.symm j) with rfl | hij
        · simp [e]
        · have hj1 : e i ≠ j := fun h ↦ hij ((Equiv.symm_apply_eq e).2 h.symm).symm
          have hj2 : Fin.natAdd 0 j ≠ i := fun h ↦ hij (Fin.ext (by simp [e, ← h]))
          dsimp only [Function.comp_apply]
          rw [Function.update_of_ne hj2, Function.update_of_ne hj1.symm]; rfl
      simp only [leibnizLieDeriv_apply, eWedge_apply_zero_left,
        AnchoredBundle.anchorDeriv_mul_right, hsum, add_apply, Finset.univ_eq_empty,
        Finset.sum_empty, sub_zero, ContMDiffMap.coe_add, ContMDiffMap.coe_sub,
        ContMDiffMap.coe_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring
    | succ k =>
      cases l with
      | zero =>
        ext w x
        simp only [leibnizLieDeriv_apply, eWedge_apply_zero_right,
          AnchoredBundle.anchorDeriv_mul_right, add_apply, Finset.univ_eq_empty,
          Finset.sum_empty, sub_zero, ← Finset.sum_mul, ContMDiffMap.coe_add,
          ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
        ring
      | succ l =>
        apply AlternatingMap.curryLeft_injective; refine LinearMap.ext fun u ↦ ?_
        have ih1 := congrArg (AlternatingMap.domDomCongr
            (finCongr (show k + (l + 1) = k + 1 + l by omega)))
          (ih (k + (l + 1)) (by omega) (k := k) (l := l + 1) rfl (eInterior u Ω₁) Ω₂)
        have ih2 := ih ((k + 1) + l) (by omega) (k := k + 1) (l := l) rfl Ω₁ (eInterior u Ω₂)
        have hint (x : Cₛ^∞⟮I; F, V⟯) {q : ℕ} (η : EForm I F V (q + 1)) :
            eInterior x (leibnizLieDeriv B v η) =
              leibnizLieDeriv B v (eInterior x η) - eInterior (B.bracket v x) η := by
          rw [← leibnizLieDeriv_interior_sub B v x η]; abel
        rw [← eInterior_eq_curryLeft_lc, ← eInterior_eq_curryLeft_lc]
        simp_rw [map_add, hint u, eInterior_eWedge, hint u, map_add, LinearMap.map_smul_of_tower]
        simp_rw [eWedge_def, AlternatingMap.wedge_sub_left, AlternatingMap.wedge_sub_right,
          ← eWedge_def]
        rw [leibnizLieDeriv_domDomCongr, ih2, domDomCongr_sub_lc, smul_add, smul_sub]
        rw [AlternatingMap.domDomCongr_add] at ih1
        rw [ih1]; abel

/-- `E`-Leibniz derivative `\mathcal{L}_v` on symmetric bilinear forms `EBilinearForm I F V`
(`main.tex:1056–1057`). -/
def leibnizLieDerivBilin (B : AlmostLeibnizAlgebroid A) (h : EBilinearForm I F V)
    (v : Cₛ^∞⟮I; F, V⟯) : EBilinearForm I F V where
  toFun := LinearMap.mk₂ C^∞⟮I, M; ℝ⟯
    (fun u w ↦ A.anchorDeriv v (h u w) - h (B.bracket v u) w - h u (B.bracket v w))
    (fun u₁ u₂ w ↦ by
      simp only [AnchoredBundle.anchorDeriv_add_right, map_add, LinearMap.add_apply]; abel)
    (fun f u w ↦ by
      simp only [EBilinearForm.map_smul_left, AnchoredBundle.anchorDeriv_mul_right,
        B.bracket_smul_right, EBilinearForm.map_add_left, smul_eq_mul]; ring)
    (fun u w₁ w₂ ↦ by
      simp only [AnchoredBundle.anchorDeriv_add_right, map_add]; abel)
    (fun f u w ↦ by
      simp only [EBilinearForm.map_smul_right, AnchoredBundle.anchorDeriv_mul_right,
        B.bracket_smul_right, EBilinearForm.map_add_right, smul_eq_mul]; ring)
  symm' u w := by
    simp only [LinearMap.mk₂_apply]
    have hs (a b : Cₛ^∞⟮I; F, V⟯) : h.toFun a b = h.toFun b a := h.symm a b
    rw [hs u w, hs (B.bracket v u) w, hs u (B.bracket v w)]; ring

@[simp]
theorem leibnizLieDerivBilin_apply (B : AlmostLeibnizAlgebroid A) (h : EBilinearForm I F V)
    (v u w : Cₛ^∞⟮I; F, V⟯) :
    leibnizLieDerivBilin B h v u w =
      A.anchorDeriv v (h u w) - h (B.bracket v u) w - h u (B.bracket v w) := by
  rw [leibnizLieDerivBilin]; rfl

end LeibnizLieDeriv

section ModifiedAndProjected

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] {A : AnchoredBundle I F V}

/-- Modified `E`-Leibniz derivative `\mathcal{L}_u^\nabla` associated with the modified bracket
`[\cdot, \cdot]_E^\nabla` (`main.tex:1030`). -/
def modifiedLieDeriv (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (u : Cₛ^∞⟮I; F, V⟯) {p : ℕ} : EForm I F V p →ₗ[ℝ] EForm I F V p :=
  leibnizLieDeriv (modifiedAlmostDull B conn).toAlmostLeibnizAlgebroid u

theorem modifiedLieDeriv_def (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (u : Cₛ^∞⟮I; F, V⟯) {p : ℕ} (Ω : EForm I F V p) :
    modifiedLieDeriv B conn u Ω =
      leibnizLieDeriv (modifiedAlmostDull B conn).toAlmostLeibnizAlgebroid u Ω := by
  rw [modifiedLieDeriv]

theorem modifiedLieDeriv_eq_bracketLieDeriv (B : LocalAlmostLeibnizAlgebroid A)
    (conn : A.LinearEConn) (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn)
    (u : Cₛ^∞⟮I; F, V⟯) {p : ℕ} (Ω : EForm I F V p) :
    modifiedLieDeriv B conn u Ω = bracketLieDeriv (modifiedAlmostLie B conn hadm) u Ω := by
  ext v
  simp only [modifiedLieDeriv_def, leibnizLieDeriv_apply, bracketLieDeriv_apply,
    AlmostDullAlgebroid.toAlmostLeibnizAlgebroid_bracket, modifiedAlmostDull_bracket,
    modifiedAlmostLie_bracket]

/-- Projected modified `E`-Leibniz derivative `\hat{\mathcal{L}}_u^\nabla` associated with
`[\cdot, \cdot]_E^{\hat{\nabla}}` (`main.tex:1030`). -/
def projModifiedLieDeriv (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (u : Cₛ^∞⟮I; F, V⟯) {p : ℕ} : EForm I F V p →ₗ[ℝ] EForm I F V p :=
  leibnizLieDeriv (projModifiedPreDull B P conn).toPreLeibnizAlgebroid.toAlmostLeibnizAlgebroid u

theorem projModifiedLieDeriv_def (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (u : Cₛ^∞⟮I; F, V⟯) {p : ℕ} (Ω : EForm I F V p) :
    projModifiedLieDeriv B P conn u Ω =
      leibnizLieDeriv
        (projModifiedPreDull B P conn).toPreLeibnizAlgebroid.toAlmostLeibnizAlgebroid u Ω := by
  rw [projModifiedLieDeriv]

theorem projModifiedLieDeriv_eq_bracketLieDeriv (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn)
    (u : Cₛ^∞⟮I; F, V⟯) {p : ℕ} (Ω : EForm I F V p) :
    projModifiedLieDeriv B P conn u Ω =
      bracketLieDeriv (projModifiedPreLie B P conn hadm).toAlmostLieAlgebroid u Ω := by
  ext v
  simp only [projModifiedLieDeriv_def, leibnizLieDeriv_apply, bracketLieDeriv_apply,
    PreDullAlgebroid.toPreLeibnizAlgebroid_bracket, projModifiedPreDull_bracket,
    projModifiedPreLie_bracket]

/-- **Eq. `ec59`** (`main.tex:1032`): on smooth functions (`EForm I F V 0`),
`\mathcal{L}_v f = \mathcal{L}_v^\nabla f = \hat{\mathcal{L}}_v^\nabla f = \rho(v)(f)`. -/
theorem leibnizLieDeriv_zero_agree (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (v : Cₛ^∞⟮I; F, V⟯) (f : C^∞⟮I, M; ℝ⟯) :
    leibnizLieDeriv B.toAlmostLeibnizAlgebroid v (eFormZeroEquiv.symm f) =
        eFormZeroEquiv.symm (A.anchorDeriv v f) ∧
      modifiedLieDeriv B.toLocalAlmostLeibnizAlgebroid conn v (eFormZeroEquiv.symm f) =
        eFormZeroEquiv.symm (A.anchorDeriv v f) ∧
      projModifiedLieDeriv B P conn v (eFormZeroEquiv.symm f) =
        eFormZeroEquiv.symm (A.anchorDeriv v f) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [leibnizLieDeriv_zero_form, eFormZeroEquiv.apply_symm_apply]
  · rw [modifiedLieDeriv_def, leibnizLieDeriv_zero_form, eFormZeroEquiv.apply_symm_apply]
  · rw [projModifiedLieDeriv_def, leibnizLieDeriv_zero_form, eFormZeroEquiv.apply_symm_apply]

/-- Modified `E`-Leibniz derivative `\mathcal{L}_v^\nabla` on symmetric bilinear forms
(`main.tex:1037`). -/
def modifiedLieDerivBilin (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (h : EBilinearForm I F V) (v : Cₛ^∞⟮I; F, V⟯) : EBilinearForm I F V :=
  leibnizLieDerivBilin (modifiedAlmostDull B conn).toAlmostLeibnizAlgebroid h v

@[simp]
theorem modifiedLieDerivBilin_apply (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (h : EBilinearForm I F V) (v u w : Cₛ^∞⟮I; F, V⟯) :
    modifiedLieDerivBilin B conn h v u w =
      A.anchorDeriv v (h u w) -
        h (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn v u) w -
        h u (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn v w) := by
  rw [modifiedLieDerivBilin, leibnizLieDerivBilin_apply,
    AlmostDullAlgebroid.toAlmostLeibnizAlgebroid_bracket, modifiedAlmostDull_bracket]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] A in
private lemma eq_of_two_smul_eq_lc {f₁ f₂ : C^∞⟮I, M; ℝ⟯} (h : 2 • f₁ = 2 • f₂) : f₁ = f₂ := by
  have h' := congrArg ((2⁻¹ : ℝ) • ·) h
  have h1 : (2⁻¹ : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
  simp_rw [← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul, h1, one_smul] at h'
  exact h'

/-- **Proposition `pc15` (`ec60`)**: for an `E`-Levi-Civita connection `∇` of an `E`-metric `g`,
`(\mathcal{L}_v^\nabla g)(u, w) = g(\nabla_u v, w) + g(u, \nabla_w v)`. -/
theorem modifiedLieDerivBilin_eMetric_of_isELeviCivita (B : LocalAlmostLeibnizAlgebroid A)
    (g : EMetric I F V) (conn : A.LinearEConn) (hLC : IsELeviCivita B g conn)
    (u v w : Cₛ^∞⟮I; F, V⟯) :
    modifiedLieDerivBilin B conn g.toEBilinearForm v u w =
      g.toEBilinearForm (conn u v) w + g.toEBilinearForm u (conn w v) := by
  obtain ⟨hadm, hK⟩ := (isELeviCivita_iff_isAdmissible_and_isEKoszul B g conn).mp hLC
  have hanti := (modifiedBracket_antisymm_iff B.toAlmostLeibnizAlgebroid B.locality conn).2 hadm
  have h1 := (isEKoszul_iff B g conn).mp hK u v w
  have h2 := (isEKoszul_iff B g conn).mp hK w v u
  rw [eKoszulRHS_def] at h1 h2
  have hs (a b : Cₛ^∞⟮I; F, V⟯) :
      g.toEBilinearForm.toFun a b = g.toEBilinearForm.toFun b a := g.toEBilinearForm.symm a b
  apply eq_of_two_smul_eq_lc
  rw [smul_add, two_smul ℕ (modifiedLieDerivBilin B conn g.toEBilinearForm v u w),
    g.toEBilinearForm.symm u (conn w v), h1, h2]
  simp only [modifiedLieDerivBilin_apply, EBilinearForm.apply_eq] at *
  rw [hs w v, hs u v, hs w u, hanti v u, hanti w u, hanti w v,
    show g.toEBilinearForm.toFun (-modifiedBracket _ _ _ u v) w =
      -g.toEBilinearForm.toFun (modifiedBracket _ _ _ u v) w from
      g.toEBilinearForm.map_neg_left _ _,
    show g.toEBilinearForm.toFun (-modifiedBracket _ _ _ u w) v =
      -g.toEBilinearForm.toFun (modifiedBracket _ _ _ u w) v from
      g.toEBilinearForm.map_neg_left _ _,
    show g.toEBilinearForm.toFun (-modifiedBracket _ _ _ v w) u =
      -g.toEBilinearForm.toFun (modifiedBracket _ _ _ v w) u from
      g.toEBilinearForm.map_neg_left _ _,
    hs u (modifiedBracket _ _ _ v w)]
  abel

/-! ### 2. Cartan magic formulas (`pc16`, `ec61`, `cc4`), `pc17`, `ec63`, `ec64` -/

/-- **Proposition `pc16` (`ec61`, degree `0`)**: `\mathcal{L}_v^\nabla f = \iota_v(d(\nabla) f)`. -/
theorem modified_cartan_magic_zero (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) (v : Cₛ^∞⟮I; F, V⟯)
    (Ω : EForm I F V 0) :
    modifiedLieDeriv B conn v Ω = eInterior v (eExtDeriv B conn hadm Ω) := by
  rw [modifiedLieDeriv_eq_bracketLieDeriv B conn hadm, eExtDeriv_def,
    eInterior_bracketExtDeriv_zero]

/-- **Proposition `pc16` (`ec61`, positive degrees)**:
`\mathcal{L}_v^\nabla \Omega = d(\nabla)(\iota_v \Omega) + \iota_v(d(\nabla) \Omega)`. -/
theorem modified_cartan_magic (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) (v : Cₛ^∞⟮I; F, V⟯)
    {p : ℕ} (Ω : EForm I F V (p + 1)) :
    modifiedLieDeriv B conn v Ω =
      eExtDeriv B conn hadm (eInterior v Ω) + eInterior v (eExtDeriv B conn hadm Ω) := by
  simp only [modifiedLieDeriv_eq_bracketLieDeriv B conn hadm, eExtDeriv_def,
    eInterior_bracketExtDeriv_succ]
  abel

/-- **Proposition `pc16` (`ec61`, projected degree `0`)**:
`\hat{\mathcal{L}}_v^\nabla f = \iota_v(\hat{d}(\nabla) f)`. -/
theorem projModified_cartan_magic_zero (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) (v : Cₛ^∞⟮I; F, V⟯)
    (Ω : EForm I F V 0) :
    projModifiedLieDeriv B P conn v Ω = eInterior v (projEExtDeriv B P conn hadm Ω) := by
  rw [projModifiedLieDeriv_eq_bracketLieDeriv B P conn hadm, projEExtDeriv_def,
    eInterior_bracketExtDeriv_zero]

/-- **Proposition `pc16` (`ec61`, projected positive degrees)**:
`\hat{\mathcal{L}}_v^\nabla \Omega =`
`\hat{d}(\nabla)(\iota_v \Omega) + \iota_v(\hat{d}(\nabla) \Omega)`. -/
theorem projModified_cartan_magic (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) (v : Cₛ^∞⟮I; F, V⟯)
    {p : ℕ} (Ω : EForm I F V (p + 1)) :
    projModifiedLieDeriv B P conn v Ω =
      projEExtDeriv B P conn hadm (eInterior v Ω) +
        eInterior v (projEExtDeriv B P conn hadm Ω) := by
  simp only [projModifiedLieDeriv_eq_bracketLieDeriv B P conn hadm, projEExtDeriv_def,
    eInterior_bracketExtDeriv_succ]
  abel

/-- **Corollary `cc4` (degree `0`)**: `\mathcal{L}_{f v}^\nabla g = f \mathcal{L}_v^\nabla g` and
`\hat{\mathcal{L}}_{f v}^\nabla g = f \hat{\mathcal{L}}_v^\nabla g`. -/
theorem modifiedLieDeriv_smul_left_zero (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (f : C^∞⟮I, M; ℝ⟯) (v : Cₛ^∞⟮I; F, V⟯) (Ω : EForm I F V 0) :
    modifiedLieDeriv B.toLocalAlmostLeibnizAlgebroid conn (f • v) Ω =
        f • modifiedLieDeriv B.toLocalAlmostLeibnizAlgebroid conn v Ω ∧
      projModifiedLieDeriv B P conn (f • v) Ω = f • projModifiedLieDeriv B P conn v Ω := by
  refine ⟨?_, ?_⟩ <;>
    · ext w; rw [Subsingleton.elim w 0]
      simp [modifiedLieDeriv_def, projModifiedLieDeriv_def, leibnizLieDeriv_zero_form]

/-- **Corollary `cc4` (unprojected, positive degrees)**:
`\mathcal{L}_{f v}^\nabla \Omega = f \mathcal{L}_v^\nabla \Omega +`
`d(\nabla) f \wedge \iota_v \Omega`. -/
theorem modifiedLieDeriv_smul_left (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) (f : C^∞⟮I, M; ℝ⟯)
    (v : Cₛ^∞⟮I; F, V⟯) {p : ℕ} (Ω : EForm I F V (p + 1)) :
    modifiedLieDeriv B conn (f • v) Ω = f • modifiedLieDeriv B conn v Ω +
      (eWedge (eExtDeriv B conn hadm (eFormZeroEquiv.symm f)) (eInterior v Ω)).domDomCongr
        (finCongr (Nat.add_comm 1 p)) := by
  simp only [modified_cartan_magic B conn hadm (f • v) Ω, LinearMap.map_smul,
    LinearMap.smul_apply, modified_cartan_magic B conn hadm v Ω, eExtDeriv_def,
    bracketExtDeriv_smul_fun, bracketExtDeriv_zero, eFormZeroEquiv.apply_symm_apply f]
  simp only [smul_add]; abel

/-- **Corollary `cc4` (projected, positive degrees)**:
`\mathcal{L}_{f v}^{\hat{\nabla}} \Omega = f \mathcal{L}_v^{\hat{\nabla}} \Omega +`
`\hat{d}(\nabla) f \wedge \iota_v \Omega`. -/
theorem projModifiedLieDeriv_smul_left (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) (f : C^∞⟮I, M; ℝ⟯)
    (v : Cₛ^∞⟮I; F, V⟯) {p : ℕ} (Ω : EForm I F V (p + 1)) :
    projModifiedLieDeriv B P conn (f • v) Ω = f • projModifiedLieDeriv B P conn v Ω +
      (eWedge (projEExtDeriv B P conn hadm (eFormZeroEquiv.symm f))
        (eInterior v Ω)).domDomCongr (finCongr (Nat.add_comm 1 p)) := by
  simp only [projModified_cartan_magic B P conn hadm (f • v) Ω, LinearMap.map_smul,
    LinearMap.smul_apply, projModified_cartan_magic B P conn hadm v Ω, projEExtDeriv_def,
    bracketExtDeriv_smul_fun, bracketExtDeriv_zero, eFormZeroEquiv.apply_symm_apply f]
  simp only [smul_add]; abel

/-- **Proposition `pc17` (`ec62`) for `modifiedLieDeriv` and `projModifiedLieDeriv`**
(`main.tex:1131`). -/
theorem modifiedAndProj_pc17 (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (u v : Cₛ^∞⟮I; F, V⟯) {p k l : ℕ} (Ω : EForm I F V (p + 1))
    (Ω₁ : EForm I F V k) (Ω₂ : EForm I F V l) :
    (modifiedLieDeriv B.toLocalAlmostLeibnizAlgebroid conn u (eInterior v Ω) -
        eInterior v (modifiedLieDeriv B.toLocalAlmostLeibnizAlgebroid conn u Ω) =
      eInterior (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn u v) Ω) ∧
    (projModifiedLieDeriv B P conn u (eInterior v Ω) -
        eInterior v (projModifiedLieDeriv B P conn u Ω) =
      eInterior (projModifiedBracket P conn u v) Ω) ∧
    (modifiedLieDeriv B.toLocalAlmostLeibnizAlgebroid conn v (eWedge Ω₁ Ω₂) =
      eWedge (modifiedLieDeriv B.toLocalAlmostLeibnizAlgebroid conn v Ω₁) Ω₂ +
        eWedge Ω₁ (modifiedLieDeriv B.toLocalAlmostLeibnizAlgebroid conn v Ω₂)) ∧
    (projModifiedLieDeriv B P conn v (eWedge Ω₁ Ω₂) =
      eWedge (projModifiedLieDeriv B P conn v Ω₁) Ω₂ +
        eWedge Ω₁ (projModifiedLieDeriv B P conn v Ω₂)) :=
  ⟨by simpa only [modifiedLieDeriv_def, AlmostDullAlgebroid.toAlmostLeibnizAlgebroid_bracket,
      modifiedAlmostDull_bracket] using
      leibnizLieDeriv_interior_sub (modifiedAlmostDull _ conn).toAlmostLeibnizAlgebroid u v Ω,
   by simpa only [projModifiedLieDeriv_def, PreDullAlgebroid.toPreLeibnizAlgebroid_bracket,
      projModifiedPreDull_bracket] using
      leibnizLieDeriv_interior_sub
        (projModifiedPreDull B P conn).toPreLeibnizAlgebroid.toAlmostLeibnizAlgebroid u v Ω,
   leibnizLieDeriv_eWedge _ v rfl Ω₁ Ω₂, leibnizLieDeriv_eWedge _ v rfl Ω₁ Ω₂⟩

/-- **Eq. `ec63`** (`main.tex:1133–1134`): for an admissible linear `E`-connection `∇`,
`\mathcal{L}_v^\nabla \iota_v = \iota_v \mathcal{L}_v^\nabla` and
`\hat{\mathcal{L}}_v^\nabla \iota_v = \iota_v \hat{\mathcal{L}}_v^\nabla`. -/
theorem modifiedLieDeriv_interior_self (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) (v : Cₛ^∞⟮I; F, V⟯)
    {p : ℕ} (Ω : EForm I F V (p + 1)) :
    modifiedLieDeriv B.toLocalAlmostLeibnizAlgebroid conn v (eInterior v Ω) =
        eInterior v (modifiedLieDeriv B.toLocalAlmostLeibnizAlgebroid conn v Ω) ∧
      projModifiedLieDeriv B P conn v (eInterior v Ω) =
        eInterior v (projModifiedLieDeriv B P conn v Ω) := by
  have h1 := leibnizLieDeriv_interior_sub
    (modifiedAlmostDull B.toLocalAlmostLeibnizAlgebroid conn).toAlmostLeibnizAlgebroid v v Ω
  have h2 := leibnizLieDeriv_interior_sub
    (projModifiedPreDull B P conn).toPreLeibnizAlgebroid.toAlmostLeibnizAlgebroid v v Ω
  have hbr1 : (modifiedAlmostLie B.toLocalAlmostLeibnizAlgebroid conn hadm).bracket v v = 0 :=
    (modifiedAlmostLie B.toLocalAlmostLeibnizAlgebroid conn hadm).bracket_self v
  have hbr2 : (projModifiedPreLie B P conn hadm).toAlmostLieAlgebroid.bracket v v = 0 :=
    (projModifiedPreLie B P conn hadm).toAlmostLieAlgebroid.bracket_self v
  rw [modifiedAlmostLie_bracket] at hbr1
  rw [projModifiedPreLie_bracket] at hbr2
  simp only [AlmostDullAlgebroid.toAlmostLeibnizAlgebroid_bracket, modifiedAlmostDull_bracket,
    hbr1, map_zero, LinearMap.zero_apply, sub_eq_zero] at h1
  simp only [PreDullAlgebroid.toPreLeibnizAlgebroid_bracket, projModifiedPreDull_bracket,
    hbr2, map_zero, LinearMap.zero_apply, sub_eq_zero] at h2
  exact ⟨h1, h2⟩

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
theorem preLeibniz_anchorDeriv_bracket (B : PreLeibnizAlgebroid A) (u v : Cₛ^∞⟮I; F, V⟯)
    (f : C^∞⟮I, M; ℝ⟯) :
    A.anchorDeriv (B.bracket u v) f =
      A.anchorDeriv u (A.anchorDeriv v f) - A.anchorDeriv v (A.anchorDeriv u f) := by
  have had (w : Cₛ^∞⟮I; F, V⟯) (g : C^∞⟮I, M; ℝ⟯) :
      (TauCeti.LieAlgebroid.tangent I M).anchorDeriv (A.anchorField w) g = A.anchorDeriv w g := by
    ext x; rw [LieAlgebroid.anchorDeriv_apply, LieAlgebroid.tangent_anchor_apply,
      AnchoredBundle.anchorDeriv_apply, AnchoredBundle.anchorField_apply]
  have hbr := (TauCeti.LieAlgebroid.tangent I M).anchorDeriv_bracket
    (A.anchorField u) (A.anchorField v) f
  rw [had u, had v, had u, had v] at hbr
  rw [← hbr, AnchoredBundle.anchorDeriv_def, B.anchor_bracket u v]
  ext x; rw [ContMDiffSection.vectorFieldDerivation_apply_apply, LieAlgebroid.anchorDeriv_apply,
    LieAlgebroid.tangent_anchor_apply]

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- General Lie-derivative commutator `[L_u, L_v] - L_{[u, v]}` on any `PreLeibnizAlgebroid`
in terms of `bracketAssoc` (`ec64`, `main.tex:1140–1144`). -/
theorem preLeibniz_leibnizLieDeriv_comm (B : PreLeibnizAlgebroid A) (u v : Cₛ^∞⟮I; F, V⟯) :
    ∀ {p : ℕ} (Ω : EForm I F V p) (w : Fin p → Cₛ^∞⟮I; F, V⟯),
      (leibnizLieDeriv B.toAlmostLeibnizAlgebroid u
          (leibnizLieDeriv B.toAlmostLeibnizAlgebroid v Ω) -
        leibnizLieDeriv B.toAlmostLeibnizAlgebroid v
          (leibnizLieDeriv B.toAlmostLeibnizAlgebroid u Ω) -
        leibnizLieDeriv B.toAlmostLeibnizAlgebroid (B.bracket u v) Ω) w =
        -∑ i : Fin p, Ω (Function.update w i (bracketAssoc B.bracket u v (w i))) := by
  intro p; induction p with
  | zero =>
    intro Ω w; simp [leibnizLieDeriv_apply, preLeibniz_anchorDeriv_bracket]
  | succ p ih =>
    intro Ω w
    obtain ⟨x, t, rfl⟩ : ∃ x t, w = Matrix.vecCons x t :=
      ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    have hassoc : B.bracket v (B.bracket u x) - B.bracket u (B.bracket v x) +
        B.bracket (B.bracket u v) x = -bracketAssoc B.bracket u v x := by
      rw [bracketAssoc_def]; abel
    have hneg : -(Ω (Matrix.vecCons (bracketAssoc B.bracket u v x) t)) =
        Ω (Matrix.vecCons (B.bracket v (B.bracket u x)) t) -
          Ω (Matrix.vecCons (B.bracket u (B.bracket v x)) t) +
          Ω (Matrix.vecCons (B.bracket (B.bracket u v) x) t) := by
      have hm := congrArg (fun s ↦ eInterior s Ω t) hassoc
      simp only [map_add, map_sub, map_neg, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.neg_apply, add_apply, sub_apply, neg_apply, eInterior_apply] at hm
      exact hm.symm
    have hlhs :
        (leibnizLieDeriv B.toAlmostLeibnizAlgebroid u
            (leibnizLieDeriv B.toAlmostLeibnizAlgebroid v Ω) -
          leibnizLieDeriv B.toAlmostLeibnizAlgebroid v
            (leibnizLieDeriv B.toAlmostLeibnizAlgebroid u Ω) -
          leibnizLieDeriv B.toAlmostLeibnizAlgebroid (B.bracket u v) Ω) (Matrix.vecCons x t) =
        (eInterior x
          (leibnizLieDeriv B.toAlmostLeibnizAlgebroid u
              (leibnizLieDeriv B.toAlmostLeibnizAlgebroid v Ω) -
            leibnizLieDeriv B.toAlmostLeibnizAlgebroid v
              (leibnizLieDeriv B.toAlmostLeibnizAlgebroid u Ω) -
            leibnizLieDeriv B.toAlmostLeibnizAlgebroid (B.bracket u v) Ω)) t :=
      (eInterior_apply _ _ _).symm
    have hint (a b : Cₛ^∞⟮I; F, V⟯) {q : ℕ} (η : EForm I F V (q + 1)) :
        eInterior b (leibnizLieDeriv B.toAlmostLeibnizAlgebroid a η) =
          leibnizLieDeriv B.toAlmostLeibnizAlgebroid a (eInterior b η) -
            eInterior (B.bracket a b) η := by
      rw [← leibnizLieDeriv_interior_sub B.toAlmostLeibnizAlgebroid a b η]; abel
    have ihx := ih (eInterior x Ω) t
    simp only [sub_apply] at ihx
    rw [hlhs]
    simp only [map_sub, hint]
    simp only [sub_apply, eInterior_apply]
    rw [Fin.sum_univ_succ, neg_add]
    simp only [Matrix.vecCons, Fin.cons_zero, Fin.cons_succ, ← Fin.cons_update,
      Fin.update_cons_zero]
    have hgroup :
        (leibnizLieDeriv B.toAlmostLeibnizAlgebroid u
            (leibnizLieDeriv B.toAlmostLeibnizAlgebroid v (eInterior x Ω)) t -
          leibnizLieDeriv B.toAlmostLeibnizAlgebroid u (eInterior (B.bracket v x) Ω) t -
          (leibnizLieDeriv B.toAlmostLeibnizAlgebroid v (eInterior (B.bracket u x) Ω) t -
            Ω (Fin.cons (B.bracket v (B.bracket u x)) t)) -
          (leibnizLieDeriv B.toAlmostLeibnizAlgebroid v
              (leibnizLieDeriv B.toAlmostLeibnizAlgebroid u (eInterior x Ω)) t -
            leibnizLieDeriv B.toAlmostLeibnizAlgebroid v (eInterior (B.bracket u x) Ω) t -
            (leibnizLieDeriv B.toAlmostLeibnizAlgebroid u (eInterior (B.bracket v x) Ω) t -
              Ω (Fin.cons (B.bracket u (B.bracket v x)) t))) -
          (leibnizLieDeriv B.toAlmostLeibnizAlgebroid (B.bracket u v) (eInterior x Ω) t -
            Ω (Fin.cons (B.bracket (B.bracket u v) x) t))) =
        (leibnizLieDeriv B.toAlmostLeibnizAlgebroid u
            (leibnizLieDeriv B.toAlmostLeibnizAlgebroid v (eInterior x Ω)) t -
          leibnizLieDeriv B.toAlmostLeibnizAlgebroid v
            (leibnizLieDeriv B.toAlmostLeibnizAlgebroid u (eInterior x Ω)) t -
          leibnizLieDeriv B.toAlmostLeibnizAlgebroid (B.bracket u v) (eInterior x Ω) t) +
        (Ω (Fin.cons (B.bracket v (B.bracket u x)) t) -
          Ω (Fin.cons (B.bracket u (B.bracket v x)) t) +
          Ω (Fin.cons (B.bracket (B.bracket u v) x) t)) := by
      abel
    rw [hgroup, ihx]
    change _ = -(Ω (Matrix.vecCons (bracketAssoc B.bracket u v x) t)) + _
    rw [hneg]
    simp only [Matrix.vecCons, eInterior_apply]
    abel

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- **Eq. `ec64` (`[L_u, L_v] = L_{[u, v]}`)** when the associator vanishes (`main.tex:1140, 1144`).
-/
theorem leibnizLieDeriv_comm_of_assoc_zero (B : PreLeibnizAlgebroid A)
    (hassoc : ∀ a b c : Cₛ^∞⟮I; F, V⟯, bracketAssoc B.bracket a b c = 0)
    (u v : Cₛ^∞⟮I; F, V⟯) {p : ℕ} (Ω : EForm I F V p) :
    leibnizLieDeriv B.toAlmostLeibnizAlgebroid u
        (leibnizLieDeriv B.toAlmostLeibnizAlgebroid v Ω) -
      leibnizLieDeriv B.toAlmostLeibnizAlgebroid v
        (leibnizLieDeriv B.toAlmostLeibnizAlgebroid u Ω) =
      leibnizLieDeriv B.toAlmostLeibnizAlgebroid (B.bracket u v) Ω := by
  rw [← sub_eq_zero]; ext w x
  rw [preLeibniz_leibnizLieDeriv_comm B u v Ω w]
  have hzero (i : Fin p) : Ω (Function.update w i (bracketAssoc B.bracket u v (w i))) = 0 := by
    rw [hassoc]; exact Ω.map_coord_zero i (Function.update_self _ _ _)
  simp [hzero]

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- Specialization of `ec64` (`[L_u, L_v] = L_{[u, v]}`) to any `LeibnizAlgebroid A`. -/
theorem leibnizAlgebroid_leibnizLieDeriv_comm (B : LeibnizAlgebroid A)
    (u v : Cₛ^∞⟮I; F, V⟯) {p : ℕ} (Ω : EForm I F V p) :
    leibnizLieDeriv B.toAlmostLeibnizAlgebroid u
        (leibnizLieDeriv B.toAlmostLeibnizAlgebroid v Ω) -
      leibnizLieDeriv B.toAlmostLeibnizAlgebroid v
        (leibnizLieDeriv B.toAlmostLeibnizAlgebroid u Ω) =
      leibnizLieDeriv B.toAlmostLeibnizAlgebroid (B.bracket u v) Ω := by
  have heq : B.toPreLeibnizAlgebroid.toAlmostLeibnizAlgebroid = B.toAlmostLeibnizAlgebroid := by
    ext a b x; simp
  have hassoc : ∀ a b c : Cₛ^∞⟮I; F, V⟯,
      bracketAssoc B.toPreLeibnizAlgebroid.bracket a b c = 0 := by
    intro a b c
    simpa only [LeibnizAlgebroid.toPreLeibnizAlgebroid_bracket] using
      LeibnizAlgebroid.bracketAssoc_eq_zero B a b c
  have h := leibnizLieDeriv_comm_of_assoc_zero B.toPreLeibnizAlgebroid hassoc u v Ω
  simpa only [heq, LeibnizAlgebroid.toPreLeibnizAlgebroid_bracket] using h

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
/-- **Eq. `ec64` (`L_v d_B = d_B L_v`)** in all degrees `p : ℕ` on a `PreLieAlgebroid A` whose
associator vanishes (`main.tex:1141, 1144`). -/
theorem preLie_bracketLieDeriv_bracketExtDeriv_comm_of_assoc_zero (B : PreLieAlgebroid A)
    (hassoc : ∀ a b c : Cₛ^∞⟮I; F, V⟯, bracketAssoc B.bracket a b c = 0)
    (v : Cₛ^∞⟮I; F, V⟯) :
    ∀ {p : ℕ} (Ω : EForm I F V p),
      bracketLieDeriv B.toAlmostLieAlgebroid v (bracketExtDeriv B.toAlmostLieAlgebroid Ω) =
        bracketExtDeriv B.toAlmostLieAlgebroid (bracketLieDeriv B.toAlmostLieAlgebroid v Ω)
  | 0, Ω => sub_eq_zero.mp (preLie_bracketLieDeriv_bracketExtDeriv_sub_zero B v Ω)
  | p + 1, Ω => by
    rw [← sub_eq_zero]; ext w x
    rw [preLie_bracketLieDeriv_bracketExtDeriv_sub B v Ω w]
    have hzero (i j : Fin (p + 1)) :
        Ω (Matrix.vecCons (bracketAssoc B.bracket v (w i.castSucc) (w j.succ))
          (j.removeNth (i.castSucc.removeNth w))) = 0 := by
      rw [hassoc]; exact Ω.map_coord_zero 0 rfl
    simp [hzero]

/-- **Eq. `ec64` for `\hat{\mathcal{L}}_v^\nabla` and `\hat{d}(\nabla)`** when the associator of
`projModifiedBracket P conn` vanishes (`main.tex:1144`). -/
theorem projModifiedLieDeriv_projEExtDeriv_comm_of_assoc_zero (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn)
    (hassoc : ∀ a b c : Cₛ^∞⟮I; F, V⟯, bracketAssoc (projModifiedBracket P conn) a b c = 0)
    (v : Cₛ^∞⟮I; F, V⟯) {p : ℕ} (Ω : EForm I F V p) :
    projModifiedLieDeriv B P conn v (projEExtDeriv B P conn hadm Ω) =
      projEExtDeriv B P conn hadm (projModifiedLieDeriv B P conn v Ω) := by
  rw [projModifiedLieDeriv_eq_bracketLieDeriv B P conn hadm,
    projModifiedLieDeriv_eq_bracketLieDeriv B P conn hadm, projEExtDeriv_def, projEExtDeriv_def]
  exact preLie_bracketLieDeriv_bracketExtDeriv_comm_of_assoc_zero
    (projModifiedPreLie B P conn hadm) (by simpa using hassoc) v Ω

end ModifiedAndProjected

/-! ### 3. Graded derivations on `Ω(E)` and graded Lie brackets (`ec65`–`ec67`) -/

section GradedDerivations

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

omit [IsManifold I ∞ M] in
private lemma eFormAlgebra_gradedMonoid_mk_eq {i j : ℕ} (h : i = j) (η₁ : EForm I F V i)
    (η₂ : EForm I F V j)
    (hη : ∀ v : Fin i → Cₛ^∞⟮I; F, V⟯, η₁ v = η₂ (v ∘ Fin.cast h.symm)) :
    GradedMonoid.mk i η₁ = GradedMonoid.mk j η₂ := by
  subst h; congr 1; ext v x; simpa using congrArg (· x) (hη v)

omit [IsManifold I ∞ M] in
private lemma eFormAlgebra_of_cast_eq {i j : ℕ} (h : i = j) (η₁ : EForm I F V i)
    (η₂ : EForm I F V j)
    (hη : ∀ v : Fin i → Cₛ^∞⟮I; F, V⟯, η₁ v = η₂ (v ∘ Fin.cast h.symm)) :
    DirectSum.of (EForm I F V) i η₁ = DirectSum.of (EForm I F V) j η₂ :=
  DirectSum.of_eq_of_gradedMonoid_eq (eFormAlgebra_gradedMonoid_mk_eq h η₁ η₂ hη)

omit [IsManifold I ∞ M] in
private lemma eInterior_smul_real (v : Cₛ^∞⟮I; F, V⟯) (c : ℝ) {p : ℕ}
    (Ω : EForm I F V (p + 1)) : eInterior v (c • Ω) = c • eInterior v Ω := by
  ext w x
  simp only [eInterior_apply, smul_apply, ContMDiffMap.coe_smul, Pi.smul_apply]

/-- Graded interior product `\iota_v : \Omega(E) \to \Omega(E)` of degree `-1` (`ec66`). -/
def eInteriorAlg (v : Cₛ^∞⟮I; F, V⟯) : EFormAlgebra I F V →ₗ[ℝ] EFormAlgebra I F V :=
  DirectSum.toModule ℝ ℕ (EFormAlgebra I F V) fun p ↦
    match p with
    | 0 => 0
    | p + 1 =>
      { toFun Ω := DirectSum.of (EForm I F V) p (eInterior v Ω)
        map_add' Ω₁ Ω₂ := by rw [map_add, map_add]
        map_smul' c Ω := by
          rw [RingHom.id_apply, eInterior_smul_real,
            ← DirectSum.lof_eq_of (R := ℝ), LinearMap.map_smul, DirectSum.lof_eq_of] }

omit [IsManifold I ∞ M] in
@[simp]
theorem eInteriorAlg_of_zero (v : Cₛ^∞⟮I; F, V⟯) (Ω : EForm I F V 0) :
    eInteriorAlg v (DirectSum.of (EForm I F V) 0 Ω) = 0 := by
  rw [eInteriorAlg, ← DirectSum.lof_eq_of (R := ℝ), DirectSum.toModule_lof]; rfl

omit [IsManifold I ∞ M] in
@[simp]
theorem eInteriorAlg_of_succ (v : Cₛ^∞⟮I; F, V⟯) {p : ℕ} (Ω : EForm I F V (p + 1)) :
    eInteriorAlg v (DirectSum.of (EForm I F V) (p + 1) Ω) =
      DirectSum.of (EForm I F V) p (eInterior v Ω) := by
  rw [eInteriorAlg, ← DirectSum.lof_eq_of (R := ℝ), DirectSum.toModule_lof]; rfl

private lemma zsmul_negOnePow_nat (p : ℕ) {M' : Type*} [AddCommGroup M'] (m : M') :
    ((-1 : ℤ) * (p : ℤ)).negOnePow • m = (-1 : ℤ) ^ p • m := by
  rw [Units.smul_def, neg_one_mul, Int.negOnePow_neg, Int.coe_negOnePow_natCast]

private lemma zsmul_one_mul_nat (p : ℕ) {M' : Type*} [AddCommGroup M'] (m : M') :
    ((1 : ℤ) * (p : ℤ)).negOnePow • m = (-1 : ℤ) ^ p • m := by
  rw [Units.smul_def, one_mul, Int.coe_negOnePow_natCast]

omit [IsManifold I ∞ M] in
private lemma isGradedDerivation_eFormAlgebra (k₀ : ℤ)
    (D : EFormAlgebra I F V →ₗ[ℝ] EFormAlgebra I F V)
    (hmem : ∀ (p : ℕ) (α : EForm I F V p),
      D (DirectSum.of (EForm I F V) p α) ∈ eFormGrading I F V ((p : ℤ) + k₀))
    (hleib : ∀ (p q : ℕ) (α : EForm I F V p) (β : EForm I F V q),
      D (DirectSum.of (EForm I F V) p α * DirectSum.of (EForm I F V) q β) =
        D (DirectSum.of (EForm I F V) p α) * DirectSum.of (EForm I F V) q β +
          (k₀ * (p : ℤ)).negOnePow •
            (DirectSum.of (EForm I F V) p α * D (DirectSum.of (EForm I F V) q β))) :
    TauCeti.IsGradedDerivation (R := ℝ) (A := EFormAlgebra I F V) (eFormGrading I F V) k₀ D where
  map_mem {p a} ha := by
    rcases lt_or_ge p 0 with hp | hp
    · have ha' : a ∈ (⊥ : Submodule ℝ (EFormAlgebra I F V)) := by
        simpa only [TauCeti.Graded.extendByZero_of_neg _ hp] using ha
      rw [Submodule.mem_bot] at ha'; simp [ha']
    · lift p to ℕ using hp
      have ha' : a ∈ DirectSum.summand ℝ (EForm I F V) p := by
        simpa only [TauCeti.Graded.extendByZero_natCast] using ha
      obtain ⟨α, rfl⟩ := (DirectSum.mem_summand (R := ℝ)).mp ha'
      exact hmem p α
  leibniz {p a} ha b := by
    rcases lt_or_ge p 0 with hp | hp
    · have ha' : a ∈ (⊥ : Submodule ℝ (EFormAlgebra I F V)) := by
        simpa only [TauCeti.Graded.extendByZero_of_neg _ hp] using ha
      rw [Submodule.mem_bot] at ha'; simp [ha']
    · lift p to ℕ using hp
      have ha' : a ∈ DirectSum.summand ℝ (EForm I F V) p := by
        simpa only [TauCeti.Graded.extendByZero_natCast] using ha
      obtain ⟨α, rfl⟩ := (DirectSum.mem_summand (R := ℝ)).mp ha'
      induction b using DirectSum.induction_on with
      | zero => simp
      | add b₁ b₂ ih₁ ih₂ => simp only [mul_add, map_add, ih₁, ih₂, smul_add]; abel
      | of q β => exact hleib p q α β

omit [IsManifold I ∞ M] in
/-- **`ec66` (`\iota_v \in Der^{-1}(\Omega(E))`)**: `eInteriorAlg v` is a graded derivation of
degree `-1` on `EFormAlgebra I F V`. -/
theorem isGradedDerivation_eInteriorAlg (v : Cₛ^∞⟮I; F, V⟯) :
    TauCeti.IsGradedDerivation (R := ℝ) (A := EFormAlgebra I F V) (eFormGrading I F V) (-1)
      (eInteriorAlg v) :=
  isGradedDerivation_eFormAlgebra (-1) (eInteriorAlg v)
    (fun p α ↦ by
      cases p with
      | zero => rw [eInteriorAlg_of_zero]; exact zero_mem _
      | succ p =>
        rw [eInteriorAlg_of_succ, show ((p + 1 : ℕ) : ℤ) + (-1 : ℤ) = (p : ℤ) by omega]
        exact mem_eFormGrading_of _)
    (fun p q α β ↦ by
      rw [eFormAlgebra_of_mul_of]
      cases p with
      | zero =>
        conv_rhs =>
          rw [eInteriorAlg_of_zero, zero_mul, zero_add, Nat.cast_zero, mul_zero,
            Int.negOnePow_zero, one_smul]
        cases q with
        | zero =>
          change eInteriorAlg v (DirectSum.of (EForm I F V) 0 (eWedge α β)) = _
          rw [eInteriorAlg_of_zero, eInteriorAlg_of_zero, mul_zero]
        | succ q =>
          change eInteriorAlg v (DirectSum.of (EForm I F V) ((0 + q) + 1) (eWedge α β)) = _
          rw [eInteriorAlg_of_succ, eInterior_eWedge_zero_succ,
            eInteriorAlg_of_succ, eFormAlgebra_of_mul_of]
      | succ p =>
        cases q with
        | zero =>
          conv_rhs => rw [eInteriorAlg_of_zero, mul_zero, smul_zero, add_zero]
          change eInteriorAlg v (DirectSum.of (EForm I F V) ((p + 0) + 1) (eWedge α β)) = _
          rw [eInteriorAlg_of_succ, eInterior_eWedge_succ_zero,
            eInteriorAlg_of_succ, eFormAlgebra_of_mul_of]; rfl
        | succ q =>
          change eInteriorAlg v (DirectSum.of (EForm I F V) ((p + 1 + q) + 1) (eWedge α β)) = _
          rw [eInteriorAlg_of_succ, eInterior_eWedge, map_add, DirectSum.of_smul,
            eInteriorAlg_of_succ, eInteriorAlg_of_succ, eFormAlgebra_of_mul_of,
            eFormAlgebra_of_mul_of, zsmul_negOnePow_nat]
          congr 1
          refine eFormAlgebra_of_cast_eq (by omega) _ _ fun w ↦ ?_
          rw [AlternatingMap.domDomCongr_apply]
          congr 1)

omit [IsManifold I ∞ M] in
theorem eInteriorAlg_mem_gradedDerivationSubmodule (v : Cₛ^∞⟮I; F, V⟯) :
    eInteriorAlg v ∈
      TauCeti.gradedDerivationSubmodule (R := ℝ) (A := EFormAlgebra I F V)
        (eFormGrading I F V) (-1) :=
  isGradedDerivation_eInteriorAlg v

section AlgWithAnchor

variable {A : AnchoredBundle I F V}

/-- Graded `E`-Leibniz derivative `\mathcal{L}_v : \Omega(E) \to \Omega(E)` of degree `0` (`ec66`).
-/
def leibnizLieDerivAlg (B : AlmostLeibnizAlgebroid A) (v : Cₛ^∞⟮I; F, V⟯) :
    EFormAlgebra I F V →ₗ[ℝ] EFormAlgebra I F V :=
  DirectSum.toModule ℝ ℕ (EFormAlgebra I F V) fun p ↦
    (DirectSum.lof ℝ ℕ (EForm I F V) p).comp (leibnizLieDeriv B v)

@[simp]
theorem leibnizLieDerivAlg_of (B : AlmostLeibnizAlgebroid A) (v : Cₛ^∞⟮I; F, V⟯) {p : ℕ}
    (Ω : EForm I F V p) :
    leibnizLieDerivAlg B v (DirectSum.of (EForm I F V) p Ω) =
      DirectSum.of (EForm I F V) p (leibnizLieDeriv B v Ω) := by
  rw [leibnizLieDerivAlg, ← DirectSum.lof_eq_of (R := ℝ), DirectSum.toModule_lof,
    LinearMap.comp_apply, DirectSum.lof_eq_of]

/-- **`ec66` (`\mathcal{L}_v \in Der^0(\Omega(E))`)**: `leibnizLieDerivAlg B v` is a graded
derivation of degree `0` on `EFormAlgebra I F V`. -/
theorem isGradedDerivation_leibnizLieDerivAlg (B : AlmostLeibnizAlgebroid A)
    (v : Cₛ^∞⟮I; F, V⟯) :
    TauCeti.IsGradedDerivation (R := ℝ) (A := EFormAlgebra I F V) (eFormGrading I F V) 0
      (leibnizLieDerivAlg B v) :=
  isGradedDerivation_eFormAlgebra 0 (leibnizLieDerivAlg B v)
    (fun _ α ↦ by rw [leibnizLieDerivAlg_of, add_zero]; exact mem_eFormGrading_of _)
    (fun _ _ α β ↦ by
      rw [eFormAlgebra_of_mul_of, leibnizLieDerivAlg_of, leibnizLieDeriv_eWedge B v rfl, map_add,
        leibnizLieDerivAlg_of, leibnizLieDerivAlg_of, eFormAlgebra_of_mul_of,
        eFormAlgebra_of_mul_of, zero_mul, Int.negOnePow_zero, one_smul])

theorem leibnizLieDerivAlg_mem_gradedDerivationSubmodule (B : AlmostLeibnizAlgebroid A)
    (v : Cₛ^∞⟮I; F, V⟯) :
    leibnizLieDerivAlg B v ∈
      TauCeti.gradedDerivationSubmodule (R := ℝ) (A := EFormAlgebra I F V)
        (eFormGrading I F V) 0 :=
  isGradedDerivation_leibnizLieDerivAlg B v

/-- Graded `E`-exterior derivative `d_B : \Omega(E) \to \Omega(E)` of degree `1` (`ec66`). -/
def bracketExtDerivAlg (B : AlmostLieAlgebroid A) :
    EFormAlgebra I F V →ₗ[ℝ] EFormAlgebra I F V :=
  DirectSum.toModule ℝ ℕ (EFormAlgebra I F V) fun p ↦
    (DirectSum.lof ℝ ℕ (EForm I F V) (p + 1)).comp (bracketExtDeriv B)

@[simp]
theorem bracketExtDerivAlg_of (B : AlmostLieAlgebroid A) {p : ℕ} (Ω : EForm I F V p) :
    bracketExtDerivAlg B (DirectSum.of (EForm I F V) p Ω) =
      DirectSum.of (EForm I F V) (p + 1) (bracketExtDeriv B Ω) := by
  rw [bracketExtDerivAlg, ← DirectSum.lof_eq_of (R := ℝ), DirectSum.toModule_lof,
    LinearMap.comp_apply, DirectSum.lof_eq_of]

/-- **`ec66` (`d_B \in Der^1(\Omega(E))`)**: `bracketExtDerivAlg B` is a graded derivation of
degree `1` on `EFormAlgebra I F V`. -/
theorem isGradedDerivation_bracketExtDerivAlg (B : AlmostLieAlgebroid A) :
    TauCeti.IsGradedDerivation (R := ℝ) (A := EFormAlgebra I F V) (eFormGrading I F V) 1
      (bracketExtDerivAlg B) :=
  isGradedDerivation_eFormAlgebra 1 (bracketExtDerivAlg B)
    (fun _ α ↦ by rw [bracketExtDerivAlg_of, ← Int.natCast_succ]; exact mem_eFormGrading_of _)
    (fun _ _ α β ↦ by
      rw [eFormAlgebra_of_mul_of, bracketExtDerivAlg_of, bracketExtDeriv_wedge B rfl, map_add,
        DirectSum.of_smul, bracketExtDerivAlg_of, bracketExtDerivAlg_of, eFormAlgebra_of_mul_of,
        eFormAlgebra_of_mul_of, zsmul_one_mul_nat]
      congr 1
      refine eFormAlgebra_of_cast_eq (by omega) _ _ fun w ↦ ?_
      rw [AlternatingMap.domDomCongr_apply]
      congr 1)

theorem bracketExtDerivAlg_mem_gradedDerivationSubmodule (B : AlmostLieAlgebroid A) :
    bracketExtDerivAlg B ∈
      TauCeti.gradedDerivationSubmodule (R := ℝ) (A := EFormAlgebra I F V)
        (eFormGrading I F V) 1 :=
  isGradedDerivation_bracketExtDerivAlg B

/-- **Eq. `ec67` (third line, `main.tex:1163`)**:
`[\mathcal{L}_u, \iota_v]_{der} = \mathcal{L}_u \iota_v - \iota_v \mathcal{L}_u = \iota_{[u, v]_E}`.
-/
theorem leibnizLieDerivAlg_gradedEndBracket_eInteriorAlg (B : AlmostLeibnizAlgebroid A)
    (u v : Cₛ^∞⟮I; F, V⟯) :
    TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V) 0 (-1)
        (leibnizLieDerivAlg B u) (eInteriorAlg v) =
        leibnizLieDerivAlg B u ∘ₗ eInteriorAlg v - eInteriorAlg v ∘ₗ leibnizLieDerivAlg B u ∧
      TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V) 0 (-1)
          (leibnizLieDerivAlg B u) (eInteriorAlg v) =
        eInteriorAlg (B.bracket u v) := by
  have hbr : TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V) 0 (-1)
      (leibnizLieDerivAlg B u) (eInteriorAlg v) =
      leibnizLieDerivAlg B u ∘ₗ eInteriorAlg v - eInteriorAlg v ∘ₗ leibnizLieDerivAlg B u := by
    rw [TauCeti.gradedEndBracket_def]; simp
  refine ⟨hbr, ?_⟩
  rw [hbr]
  refine DirectSum.linearMap_ext ℝ fun p ↦ LinearMap.ext fun Ω ↦ ?_
  cases p with
  | zero =>
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, DirectSum.lof_eq_of,
      eInteriorAlg_of_zero, map_zero, zero_sub, leibnizLieDerivAlg_of, neg_zero]
  | succ p =>
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, DirectSum.lof_eq_of,
      eInteriorAlg_of_succ, leibnizLieDerivAlg_of, ← map_sub, leibnizLieDeriv_interior_sub]

end AlgWithAnchor

omit [IsManifold I ∞ M] in
/-- **`ec65`** (`main.tex:1146–1150`): `Der(\Omega(E))` is closed under `TauCeti.gradedEndBracket`,
which satisfies Koszul skew-symmetry and the graded Jacobi identity. -/
theorem eFormAlgebra_gradedEndBracket_lie {k₁ k₂ k₃ : ℤ}
    {D₁ D₂ D₃ : EFormAlgebra I F V →ₗ[ℝ] EFormAlgebra I F V}
    (h₁ : TauCeti.IsGradedDerivation (R := ℝ) (A := EFormAlgebra I F V)
      (eFormGrading I F V) k₁ D₁)
    (h₂ : TauCeti.IsGradedDerivation (R := ℝ) (A := EFormAlgebra I F V)
      (eFormGrading I F V) k₂ D₂) :
    TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V) k₁ k₂ D₁ D₂ ∈
        TauCeti.gradedDerivationSubmodule (R := ℝ) (A := EFormAlgebra I F V)
          (eFormGrading I F V) (k₁ + k₂) ∧
      TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V) k₁ k₂ D₁ D₂ =
        -((k₁ * k₂).negOnePow •
          TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V) k₂ k₁ D₂ D₁) ∧
      (k₁ * k₃).negOnePow • TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V)
          k₁ (k₂ + k₃) D₁
          (TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V) k₂ k₃ D₂ D₃) +
        (k₂ * k₁).negOnePow • TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V)
          k₂ (k₃ + k₁) D₂
          (TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V) k₃ k₁ D₃ D₁) +
        (k₃ * k₂).negOnePow • TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V)
          k₃ (k₁ + k₂) D₃
          (TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V) k₁ k₂ D₁ D₂) = 0 :=
  ⟨h₁.gradedEndBracket h₂, TauCeti.gradedEndBracket_skew k₁ k₂ D₁ D₂,
    TauCeti.gradedEndBracket_jacobi k₁ k₂ k₃ D₁ D₂ D₃⟩

section AlgWithFrame

variable [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] {A : AnchoredBundle I F V}

/-- Graded modified `E`-Leibniz derivative `\mathcal{L}_v^\nabla` on `EFormAlgebra` (`ec66`). -/
def modifiedLieDerivAlg (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (v : Cₛ^∞⟮I; F, V⟯) : EFormAlgebra I F V →ₗ[ℝ] EFormAlgebra I F V :=
  leibnizLieDerivAlg (modifiedAlmostDull B conn).toAlmostLeibnizAlgebroid v

@[simp]
theorem modifiedLieDerivAlg_of (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (v : Cₛ^∞⟮I; F, V⟯) {p : ℕ} (Ω : EForm I F V p) :
    modifiedLieDerivAlg B conn v (DirectSum.of (EForm I F V) p Ω) =
      DirectSum.of (EForm I F V) p (modifiedLieDeriv B conn v Ω) :=
  leibnizLieDerivAlg_of _ v Ω

/-- Graded projected modified `E`-Leibniz derivative `\hat{\mathcal{L}}_v^\nabla` on `EFormAlgebra`
(`ec66`). -/
def projModifiedLieDerivAlg (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (v : Cₛ^∞⟮I; F, V⟯) : EFormAlgebra I F V →ₗ[ℝ] EFormAlgebra I F V :=
  leibnizLieDerivAlg
    (projModifiedPreDull B P conn).toPreLeibnizAlgebroid.toAlmostLeibnizAlgebroid v

@[simp]
theorem projModifiedLieDerivAlg_of (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (v : Cₛ^∞⟮I; F, V⟯) {p : ℕ} (Ω : EForm I F V p) :
    projModifiedLieDerivAlg B P conn v (DirectSum.of (EForm I F V) p Ω) =
      DirectSum.of (EForm I F V) p (projModifiedLieDeriv B P conn v Ω) :=
  leibnizLieDerivAlg_of _ v Ω

/-- Graded `E`-exterior derivative `d(\nabla)` on `EFormAlgebra` (`ec66`). -/
def eExtDerivAlg (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) :
    EFormAlgebra I F V →ₗ[ℝ] EFormAlgebra I F V :=
  bracketExtDerivAlg (modifiedAlmostLie B conn hadm)

@[simp]
theorem eExtDerivAlg_of (B : LocalAlmostLeibnizAlgebroid A) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) {p : ℕ}
    (Ω : EForm I F V p) :
    eExtDerivAlg B conn hadm (DirectSum.of (EForm I F V) p Ω) =
      DirectSum.of (EForm I F V) (p + 1) (eExtDeriv B conn hadm Ω) := by
  rw [eExtDerivAlg, bracketExtDerivAlg_of, eExtDeriv_def]

/-- Graded projected `E`-exterior derivative `\hat{d}(\nabla)` on `EFormAlgebra` (`ec66`). -/
def projEExtDerivAlg (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) :
    EFormAlgebra I F V →ₗ[ℝ] EFormAlgebra I F V :=
  bracketExtDerivAlg (projModifiedPreLie B P conn hadm).toAlmostLieAlgebroid

@[simp]
theorem projEExtDerivAlg_of (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) {p : ℕ}
    (Ω : EForm I F V p) :
    projEExtDerivAlg B P conn hadm (DirectSum.of (EForm I F V) p Ω) =
      DirectSum.of (EForm I F V) (p + 1) (projEExtDeriv B P conn hadm Ω) := by
  rw [projEExtDerivAlg, bracketExtDerivAlg_of, projEExtDeriv_def]

/-- **`ec66`** for `\mathcal{L}_v^\nabla`, `\hat{\mathcal{L}}_v^\nabla`, `d(\nabla)`, and
`\hat{d}(\nabla)`. -/
theorem modifiedAndProjAlg_isGradedDerivation (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) (v : Cₛ^∞⟮I; F, V⟯) :
    TauCeti.IsGradedDerivation (R := ℝ) (A := EFormAlgebra I F V) (eFormGrading I F V) 0
        (modifiedLieDerivAlg B.toLocalAlmostLeibnizAlgebroid conn v) ∧
      TauCeti.IsGradedDerivation (R := ℝ) (A := EFormAlgebra I F V) (eFormGrading I F V) 0
        (projModifiedLieDerivAlg B P conn v) ∧
      TauCeti.IsGradedDerivation (R := ℝ) (A := EFormAlgebra I F V) (eFormGrading I F V) 1
        (eExtDerivAlg B.toLocalAlmostLeibnizAlgebroid conn hadm) ∧
      TauCeti.IsGradedDerivation (R := ℝ) (A := EFormAlgebra I F V) (eFormGrading I F V) 1
        (projEExtDerivAlg B P conn hadm) :=
  ⟨isGradedDerivation_leibnizLieDerivAlg _ v, isGradedDerivation_leibnizLieDerivAlg _ v,
    isGradedDerivation_bracketExtDerivAlg _, isGradedDerivation_bracketExtDerivAlg _⟩

/-- **Eq. `ec67` (first line, `main.tex:1161`)**:
`\hat{d}(\nabla)^2 = \frac{1}{2} [\hat{d}(\nabla), \hat{d}(\nabla)]_{der}` and
`\hat{d}(\nabla)^2 = 0 \iff \frac{1}{2} [\hat{d}(\nabla), \hat{d}(\nabla)]_{der} = 0`. -/
theorem projEExtDerivAlg_sq_eq_zero_iff (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) :
    (projEExtDerivAlg B P conn hadm ∘ₗ projEExtDerivAlg B P conn hadm =
      (2⁻¹ : ℝ) • TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V) 1 1
        (projEExtDerivAlg B P conn hadm) (projEExtDerivAlg B P conn hadm)) ∧
    (projEExtDerivAlg B P conn hadm ∘ₗ projEExtDerivAlg B P conn hadm = 0 ↔
      (2⁻¹ : ℝ) • TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V) 1 1
        (projEExtDerivAlg B P conn hadm) (projEExtDerivAlg B P conn hadm) = 0) := by
  have hodd : TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V) 1 1
      (projEExtDerivAlg B P conn hadm) (projEExtDerivAlg B P conn hadm) =
      2 • (projEExtDerivAlg B P conn hadm ∘ₗ projEExtDerivAlg B P conn hadm) :=
    TauCeti.gradedEndBracket_self_of_odd (by decide : Odd (1 : ℤ)) _
  have hhalf : projEExtDerivAlg B P conn hadm ∘ₗ projEExtDerivAlg B P conn hadm =
      (2⁻¹ : ℝ) • TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V) 1 1
        (projEExtDerivAlg B P conn hadm) (projEExtDerivAlg B P conn hadm) := by
    rw [hodd, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]
    norm_num
  exact ⟨hhalf, by rw [hhalf]⟩

/-- **Eq. `ec67` (second line, `main.tex:1162`)**:
`[\hat{d}(\nabla), \iota_v]_{der} = \hat{d}(\nabla) \iota_v + \iota_v \hat{d}(\nabla)`
`= \hat{\mathcal{L}}_v^\nabla`, together with its unprojected counterpart
`[d(\nabla), \iota_v]_{der} = \mathcal{L}_v^\nabla`. -/
theorem projEExtDerivAlg_gradedEndBracket_eInteriorAlg (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) (v : Cₛ^∞⟮I; F, V⟯) :
    (TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V) 1 (-1)
        (projEExtDerivAlg B P conn hadm) (eInteriorAlg v) =
      projEExtDerivAlg B P conn hadm ∘ₗ eInteriorAlg v +
        eInteriorAlg v ∘ₗ projEExtDerivAlg B P conn hadm) ∧
    TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V) 1 (-1)
        (projEExtDerivAlg B P conn hadm) (eInteriorAlg v) =
      projModifiedLieDerivAlg B P conn v ∧
    TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V) 1 (-1)
        (eExtDerivAlg B.toLocalAlmostLeibnizAlgebroid conn hadm) (eInteriorAlg v) =
      modifiedLieDerivAlg B.toLocalAlmostLeibnizAlgebroid conn v := by
  have hbr (D₁ D₂ : EFormAlgebra I F V →ₗ[ℝ] EFormAlgebra I F V) :
      TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V) 1 (-1) D₁ D₂ =
        D₁ ∘ₗ D₂ + D₂ ∘ₗ D₁ := by
    rw [TauCeti.gradedEndBracket_def]
    simp [Int.negOnePow_def, sub_eq_add_neg]
  refine ⟨hbr _ _, ?_, ?_⟩
  · rw [hbr]; refine DirectSum.linearMap_ext ℝ fun p ↦ LinearMap.ext fun Ω ↦ ?_
    cases p with
    | zero =>
      simp only [LinearMap.add_apply, LinearMap.comp_apply, DirectSum.lof_eq_of,
        eInteriorAlg_of_zero, map_zero, zero_add, projEExtDerivAlg_of, eInteriorAlg_of_succ,
        projModifiedLieDerivAlg_of]
      congr 1; exact (projModified_cartan_magic_zero B P conn hadm v Ω).symm
    | succ p =>
      simp only [LinearMap.add_apply, LinearMap.comp_apply, DirectSum.lof_eq_of,
        eInteriorAlg_of_succ, projEExtDerivAlg_of, projModifiedLieDerivAlg_of, ← map_add]
      congr 1; exact (projModified_cartan_magic B P conn hadm v Ω).symm
  · rw [hbr]; refine DirectSum.linearMap_ext ℝ fun p ↦ LinearMap.ext fun Ω ↦ ?_
    cases p with
    | zero =>
      simp only [LinearMap.add_apply, LinearMap.comp_apply, DirectSum.lof_eq_of,
        eInteriorAlg_of_zero, map_zero, zero_add, eExtDerivAlg_of, eInteriorAlg_of_succ,
        modifiedLieDerivAlg_of]
      congr 1
      exact (modified_cartan_magic_zero B.toLocalAlmostLeibnizAlgebroid conn hadm v Ω).symm
    | succ p =>
      simp only [LinearMap.add_apply, LinearMap.comp_apply, DirectSum.lof_eq_of,
        eInteriorAlg_of_succ, eExtDerivAlg_of, modifiedLieDerivAlg_of, ← map_add]
      congr 1
      exact (modified_cartan_magic B.toLocalAlmostLeibnizAlgebroid conn hadm v Ω).symm

/-- **Eq. `ec67` (fourth line, `main.tex:1164`)**: for an admissible linear `E`-connection `∇`,
`[\mathcal{L}_v^\nabla, \iota_v]_{der} = 0` and
`[\hat{\mathcal{L}}_v^\nabla, \iota_v]_{der} = 0`. -/
theorem modifiedLieDerivAlg_gradedEndBracket_eInteriorAlg_self (B : LocalPreLeibnizAlgebroid A)
    (P : LocalityProjector B.toLocalAlmostLeibnizAlgebroid) (conn : A.LinearEConn)
    (hadm : IsAdmissibleConn B.toAlmostLeibnizAlgebroid B.locality conn) (v : Cₛ^∞⟮I; F, V⟯) :
    TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V) 0 (-1)
        (modifiedLieDerivAlg B.toLocalAlmostLeibnizAlgebroid conn v) (eInteriorAlg v) = 0 ∧
      TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V) 0 (-1)
        (projModifiedLieDerivAlg B P conn v) (eInteriorAlg v) = 0 := by
  have h1 := (leibnizLieDerivAlg_gradedEndBracket_eInteriorAlg
    (modifiedAlmostDull B.toLocalAlmostLeibnizAlgebroid conn).toAlmostLeibnizAlgebroid v v).2
  have h2 := (leibnizLieDerivAlg_gradedEndBracket_eInteriorAlg
    (projModifiedPreDull B P conn).toPreLeibnizAlgebroid.toAlmostLeibnizAlgebroid v v).2
  have hbr1 : (modifiedAlmostLie B.toLocalAlmostLeibnizAlgebroid conn hadm).bracket v v = 0 :=
    (modifiedAlmostLie B.toLocalAlmostLeibnizAlgebroid conn hadm).bracket_self v
  have hbr2 : (projModifiedPreLie B P conn hadm).toAlmostLieAlgebroid.bracket v v = 0 :=
    (projModifiedPreLie B P conn hadm).toAlmostLieAlgebroid.bracket_self v
  rw [modifiedAlmostLie_bracket] at hbr1
  rw [projModifiedPreLie_bracket] at hbr2
  have h1' : TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V) 0 (-1)
      (modifiedLieDerivAlg B.toLocalAlmostLeibnizAlgebroid conn v) (eInteriorAlg v) =
      eInteriorAlg (modifiedBracket B.toAlmostLeibnizAlgebroid B.locality conn v v) := by
    simpa only [modifiedLieDerivAlg, AlmostDullAlgebroid.toAlmostLeibnizAlgebroid_bracket,
      modifiedAlmostDull_bracket] using h1
  have h2' : TauCeti.gradedEndBracket (R := ℝ) (A := EFormAlgebra I F V) 0 (-1)
      (projModifiedLieDerivAlg B P conn v) (eInteriorAlg v) =
      eInteriorAlg (projModifiedBracket P conn v v) := by
    simpa only [projModifiedLieDerivAlg, PreDullAlgebroid.toPreLeibnizAlgebroid_bracket,
      projModifiedPreDull_bracket] using h2
  have hzero : eInteriorAlg (I := I) (F := F) (V := V) (0 : Cₛ^∞⟮I; F, V⟯) = 0 := by
    refine DirectSum.linearMap_ext ℝ fun p ↦ LinearMap.ext fun Ω ↦ ?_
    cases p with
    | zero =>
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, DirectSum.lof_eq_of,
        eInteriorAlg_of_zero]
    | succ p =>
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, DirectSum.lof_eq_of,
        eInteriorAlg_of_succ, map_zero]
  rw [hbr1, hzero] at h1'
  rw [hbr2, hzero] at h2'
  exact ⟨h1', h2'⟩

end AlgWithFrame

end GradedDerivations

end Papers.arxiv_2108_10199

