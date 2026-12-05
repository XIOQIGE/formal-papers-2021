module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin J. Evans, "Dependency in DAG models
   with Hidden Variables", arXiv:2106.07523v1, https://arxiv.org/abs/2106.07523. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07523.AridMarkovBridge

/-!
# General Finite-Alphabet Pairwise Independence under Non-Adjacency in `aridProjection`

Formalizes the general finite-alphabet Section 4 Corollary 4.6 (``, lines 629–635)
under non-adjacency in the maximal arid projection `G.aridProjection`
(`isNestedMarkov_indep_of_not_aridProjection_adj`,
`inMarginalModel_indep_of_not_aridProjection_adj_discrete_pos`).

Source correspondence: Section 4 Corollary 4.6 (``, lines 629–635) and Proof of
Theorem 6.4 (`arXiv:2106.07523v1`).
-/

public section

namespace Papers.arxiv_2106_07523

open MeasureTheory ProbabilityTheory ProbabilityTheory.MixedGraph Relation Set
open scoped BigOperators ENNReal ProbabilityTheory

universe u w

private lemma cylinderMarginal_mul_left_of_dependsOn {V : Type*} [Fintype V] {α : V → Type*}
    [∀ v, Fintype (α v)] {f g : (∀ v, α v) → ℝ} {A : Set V} (hg : DependsOn g A)
    (x : ∀ v, α v) :
    cylinderMarginal (fun y ↦ g y * f y) A x = g x * cylinderMarginal f A x := by
  classical
  rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : ∀ v ∈ A, y v = x v
  · rw [ite_eq_left hy, ite_eq_left hy, hg hy]
  · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]

private lemma cylinderMarginal_split_notMem {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] (f : (∀ v, α v) → ℝ) {A : Set V} {r : V}
    (hr : r ∉ A) (x : ∀ v, α v) :
    cylinderMarginal f A x =
      ∑ b : α r, cylinderMarginal f (insert r A) (Function.update x r b) := by
  classical
  rw [cylinderMarginal_eq_sum]; simp_rw [cylinderMarginal_eq_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hiff (b : α r) :
      (∀ v ∈ insert r A, y v = Function.update x r b v) ↔ y r = b ∧ ∀ v ∈ A, y v = x v := by
    simp only [Set.mem_insert_iff, forall_eq_or_imp, Function.update_self]
    exact and_congr_right' (forall₂_congr fun v hv ↦ by
      rw [Function.update_of_ne fun h ↦ hr (by rwa [← h])])
  simp_rw [hiff]; rw [Finset.sum_eq_single (y r)]
  exacts [by simp, fun _ _ hne ↦ ite_eq_right fun h ↦ hne h.1.symm,
    fun hmem ↦ False.elim (hmem (Finset.mem_univ _))]

/-! ### 4. General-alphabet pairwise independence under non-adjacency in `aridProjection` -/

section GenPairHelpers

private noncomputable def setFinset {V : Type*} [Fintype V] (R : Set V) : Finset V :=
  @Finset.filter V (· ∈ R) (Classical.decPred _) Finset.univ

@[simp] private lemma mem_setFinset {V : Type*} [Fintype V] {R : Set V} {v : V} :
    v ∈ setFinset R ↔ v ∈ R := by simp [setFinset]

@[simp] private lemma coe_setFinset {V : Type*} [Fintype V] (R : Set V) :
    ((setFinset R : Finset V) : Set V) = R := by ext v; simp

private lemma setFinset_sdiff_singleton {V : Type*} [DecidableEq V] [Fintype V] (R : Set V)
    (r : V) : setFinset (R \ {r}) = (setFinset R).erase r := by ext v; simp [and_comm]

private lemma cylinderMarginal_update_eq_of_dependsOn_compl {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] {g : (∀ v, α v) → ℝ} {r : V}
    (hg : DependsOn g ({r}ᶜ)) {A : Set V} (hr : r ∉ A) (x : ∀ v, α v) (b : α r) :
    cylinderMarginal g (insert r A) (Function.update x r b) =
      cylinderMarginal g (insert r A) x := by
  classical
  rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum]
  let τ : α r ≃ α r := Equiv.swap b (x r)
  let e : (∀ v, α v) ≃ (∀ v, α v) :=
    { toFun := fun y ↦ Function.update y r (τ (y r))
      invFun := fun y ↦ Function.update y r (τ.symm (y r))
      left_inv := fun y ↦ by simp
      right_inv := fun y ↦ by simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hge : g (e y) = g y :=
    hg fun v hv ↦ Function.update_of_ne (Set.mem_compl_singleton_iff.mp hv) _ _
  have hcond : (∀ v ∈ insert r A, e y v = Function.update x r b v) ↔
      (∀ v ∈ insert r A, y v = x v) := by
    simp only [Set.mem_insert_iff, forall_eq_or_imp]
    have her : e y r = τ (y r) := by simp [e]
    have hτ : τ (y r) = b ↔ y r = x r := by rw [← Equiv.eq_symm_apply]; simp [τ]
    rw [her, Function.update_self]
    exact and_congr hτ (forall₂_congr fun v hv ↦ by
      have hvr : v ≠ r := fun h ↦ hr (by rwa [← h]); simp [e, hvr])
  by_cases hc : ∀ v ∈ insert r A, y v = x v
  · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc, hge]
  · rw [ite_eq_right (mt hcond.mp hc), ite_eq_right hc]

private lemma mul_cylinderMarginal_insert_eq {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] {φ g : (∀ v, α v) → ℝ} {A : Set V} {r : V}
    (hr : r ∉ A) (hφ : DependsOn φ (insert r A)) (hg : DependsOn g ({r}ᶜ))
    (hsum : ∀ z, ∑ b : α r, φ (Function.update z r b) = 1) (x : ∀ v, α v) :
    g x * cylinderMarginal (fun y ↦ φ y * g y) (insert r A) x =
      (φ x * g x) * cylinderMarginal (fun y ↦ φ y * g y) A x := by
  classical
  have hstep : cylinderMarginal (fun y ↦ φ y * g y) A x = cylinderMarginal g (insert r A) x := by
    rw [cylinderMarginal_split_notMem _ hr x]
    simp_rw [cylinderMarginal_mul_left_of_dependsOn hφ,
      cylinderMarginal_update_eq_of_dependsOn_compl hg hr x]
    rw [← Finset.sum_mul, hsum x, one_mul]
  rw [cylinderMarginal_mul_left_of_dependsOn hφ, hstep]; ring

private def genMargLeft {V : Type*} {α : V → Type*} [∀ v, Fintype (α v)] {v w : V}
    (p_vw : α v × α w → ℝ) (a : α v) : ℝ := ∑ b : α w, p_vw (a, b)

private def genMargRight {V : Type*} {α : V → Type*} [∀ v, Fintype (α v)] {v w : V}
    (p_vw : α v × α w → ℝ) (b : α w) : ℝ := ∑ a : α v, p_vw (a, b)

private lemma genMargLeft_pos {V : Type*} {α : V → Type*} [∀ v, Fintype (α v)] {v w : V}
    [Nonempty (α w)] {p_vw : α v × α w → ℝ} (hpos : ∀ ab, 0 < p_vw ab) (a : α v) :
    0 < genMargLeft p_vw a :=
  Finset.sum_pos (fun b _ ↦ hpos (a, b)) Finset.univ_nonempty

private lemma genMargRight_pos {V : Type*} {α : V → Type*} [∀ v, Fintype (α v)] {v w : V}
    [Nonempty (α v)] {p_vw : α v × α w → ℝ} (hpos : ∀ ab, 0 < p_vw ab) (b : α w) :
    0 < genMargRight p_vw b :=
  Finset.sum_pos (fun a _ ↦ hpos (a, b)) Finset.univ_nonempty

private lemma sum_genMargLeft {V : Type*} {α : V → Type*} [∀ v, Fintype (α v)] {v w : V}
    {p_vw : α v × α w → ℝ} (hp : IsProbDist p_vw) :
    ∑ a : α v, genMargLeft p_vw a = 1 := by
  simpa [genMargLeft, Fintype.sum_prod_type] using hp.sum_eq_one

private lemma sum_genMargRight {V : Type*} {α : V → Type*} [∀ v, Fintype (α v)] {v w : V}
    {p_vw : α v × α w → ℝ} (hp : IsProbDist p_vw) :
    ∑ b : α w, genMargRight p_vw b = 1 := by
  rw [← hp.sum_eq_one, Fintype.sum_prod_type, Finset.sum_comm]; rfl

private noncomputable def genDirPairFactor {V : Type*} [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] {v w : V} (p_vw : α v × α w → ℝ) (r : ∀ z : V, α z → ℝ)
    (z : V) (x : ∀ y, α y) : ℝ :=
  if z = w then
    if genMargLeft p_vw (x v) = 0 then (Fintype.card (α w) : ℝ)⁻¹
    else p_vw (x v, x w) / genMargLeft p_vw (x v)
  else if z = v then genMargLeft p_vw (x v)
  else r z (x z)

private lemma dependsOn_genDirPairFactor {V : Type*} [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] {v w : V} {p_vw : α v × α w → ℝ} {r : ∀ z : V, α z → ℝ} {z : V}
    {B : Set V} (hz : z ∈ B) (hvw : z = w → v ∈ B) :
    DependsOn (genDirPairFactor p_vw r z) B := by
  intro y₁ y₂ hy
  by_cases hzw : z = w
  · subst z; simp [genDirPairFactor, hy v (hvw rfl), hy w hz]
  · by_cases hzv : z = v
    · subst z; simp [genDirPairFactor, hzw, hy v hz]
    · simp [genDirPairFactor, hzw, hzv, hy z hz]

private lemma sum_genDirPairFactor {V : Type*} [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)] {v w : V} (hne : v ≠ w) {p_vw : α v × α w → ℝ}
    (hp : IsProbDist p_vw) {r : ∀ z : V, α z → ℝ} (hr : ∀ z, IsProbDist (r z)) (z : V)
    (x : ∀ y, α y) :
    ∑ b : α z, genDirPairFactor p_vw r z (Function.update x z b) = 1 := by
  classical
  by_cases hzw : z = w
  · subst z
    by_cases h0 : genMargLeft p_vw (x v) = 0
    · simp [genDirPairFactor, Function.update_of_ne hne, h0]
    · have hterm (b : α w) :
          genDirPairFactor p_vw r w (Function.update x w b) =
            p_vw (x v, b) / genMargLeft p_vw (x v) := by
        simp [genDirPairFactor, Function.update_of_ne hne, h0]
      simp_rw [hterm, ← Finset.sum_div]
      exact div_self h0
  · by_cases hzv : z = v
    · subst z; simpa [genDirPairFactor, hne] using sum_genMargLeft hp
    · simp only [genDirPairFactor, hzw, hzv, ↓reduceIte, Function.update_self]
      exact (hr z).sum_eq_one

private noncomputable def genDirPairKernel {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] {v w : V} (p_vw : α v × α w → ℝ) (r : ∀ z : V, α z → ℝ)
    (R : Set V) (x : ∀ y, α y) : ℝ :=
  ∏ z ∈ setFinset R, genDirPairFactor p_vw r z x

private lemma dependsOn_genDirPairKernel {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] {v w : V} {p_vw : α v × α w → ℝ} {r : ∀ z : V, α z → ℝ}
    {R B : Set V} (hRB : ∀ z ∈ R, z ∈ B) (hvw : w ∈ R → v ∈ B) :
    DependsOn (genDirPairKernel p_vw r R) B :=
  fun _ _ hy ↦ Finset.prod_congr rfl fun z hz ↦
    dependsOn_genDirPairFactor (hRB z (mem_setFinset.mp hz))
      (fun hzw ↦ hvw (by simpa [hzw] using mem_setFinset.mp hz)) hy

private lemma dependsOn_genDirPairKernel_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] {v w : V} {p_vw : α v × α w → ℝ}
    {r : ∀ z : V, α z → ℝ} {T : Set V} {u : V} (hw : w ∈ T \ {u} → v ≠ u) :
    DependsOn (genDirPairKernel p_vw r (T \ {u})) ({u}ᶜ) :=
  dependsOn_genDirPairKernel
    (fun _ hz ↦ Set.mem_compl_singleton_iff.mpr (Set.mem_sdiff_singleton.mp hz).2)
    fun h ↦ Set.mem_compl_singleton_iff.mpr (hw h)

private lemma genDirPairKernel_pos {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)] {v w : V} {p_vw : α v × α w → ℝ}
    (hpos_vw : ∀ ab, 0 < p_vw ab) {r : ∀ z : V, α z → ℝ} (hpos_r : ∀ z c, 0 < r z c)
    (R : Set V) (x : ∀ y, α y) : 0 < genDirPairKernel p_vw r R x := by
  refine Finset.prod_pos fun z _ ↦ ?_
  by_cases hzw : z = w
  · subst z; have h0 := (genMargLeft_pos hpos_vw (x v)).ne'
    simp only [genDirPairFactor, ↓reduceIte, h0]
    exact div_pos (hpos_vw _) (genMargLeft_pos hpos_vw _)
  · by_cases hzv : z = v
    · subst z; simp only [genDirPairFactor, hzw, ↓reduceIte]; exact genMargLeft_pos hpos_vw _
    · simp only [genDirPairFactor, hzw, hzv, ↓reduceIte]; exact hpos_r z (x z)

private lemma genDirPairKernel_split {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] {v w : V} (p_vw : α v × α w → ℝ) (r : ∀ z : V, α z → ℝ)
    {S : Set V} {u₀ : V} (hu₀ : u₀ ∈ S) :
    genDirPairKernel p_vw r S =
      fun y ↦ genDirPairFactor p_vw r u₀ y * genDirPairKernel p_vw r (S \ {u₀}) y := by
  classical ext y; rw [genDirPairKernel, genDirPairKernel, setFinset_sdiff_singleton,
    ← Finset.mul_prod_erase _ _ (mem_setFinset.mpr hu₀)]

private lemma cylinderMarginal_genDirPairKernel_strip_w {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)] {v w : V} (hne : v ≠ w)
    {p_vw : α v × α w → ℝ} (hp : IsProbDist p_vw) {r : ∀ z : V, α z → ℝ}
    (hr : ∀ z, IsProbDist (r z)) {S B : Set V} (hwS : w ∈ S) (hwnB : w ∉ B)
    (hvB : v ∈ insert w B) (z : ∀ y, α y) :
    cylinderMarginal (genDirPairKernel p_vw r S) B z =
      cylinderMarginal (genDirPairKernel p_vw r (S \ {w})) (insert w B) z := by
  classical
  rw [genDirPairKernel_split p_vw r hwS, cylinderMarginal_split_notMem _ hwnB z]
  have hterm (b : α w) :
      cylinderMarginal (fun y ↦ genDirPairFactor p_vw r w y *
          genDirPairKernel p_vw r (S \ {w}) y) (insert w B) (Function.update z w b) =
        genDirPairFactor p_vw r w (Function.update z w b) *
          cylinderMarginal (genDirPairKernel p_vw r (S \ {w})) (insert w B) z := by
    rw [cylinderMarginal_mul_left_of_dependsOn
          (dependsOn_genDirPairFactor (Set.mem_insert _ _) fun _ ↦ hvB),
        cylinderMarginal_update_eq_of_dependsOn_compl
          (dependsOn_genDirPairKernel_sdiff fun hw ↦
            False.elim ((Set.mem_sdiff_singleton.mp hw).2 rfl)) hwnB z b]
  simp_rw [hterm]; rw [← Finset.sum_mul, sum_genDirPairFactor hne hp hr w z, one_mul]

private lemma genDirPairKernel_eq_of_mem_mem {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] {v w : V} (hne : v ≠ w) {p_vw : α v × α w → ℝ}
    (hp : IsProbDist p_vw) (r : ∀ z : V, α z → ℝ) {R : Set V} (hvR : v ∈ R) (hwR : w ∈ R)
    (x : ∀ y, α y) :
    genDirPairKernel p_vw r R x =
      p_vw (x v, x w) * ∏ z ∈ ((setFinset R).erase w).erase v, r z (x z) := by
  have hw_mem : w ∈ setFinset R := mem_setFinset.mpr hwR
  have hv_mem : v ∈ (setFinset R).erase w := Finset.mem_erase.mpr ⟨hne, mem_setFinset.mpr hvR⟩
  rw [genDirPairKernel, ← Finset.mul_prod_erase _ _ hw_mem, ← Finset.mul_prod_erase _ _ hv_mem]
  have hrest : (∏ z ∈ ((setFinset R).erase w).erase v, genDirPairFactor p_vw r z x) =
      ∏ z ∈ ((setFinset R).erase w).erase v, r z (x z) :=
    Finset.prod_congr rfl fun z hz ↦ by
      have hzv : z ≠ v := (Finset.mem_erase.mp hz).1
      have hzw : z ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      simp [genDirPairFactor, hzw, hzv]
  rw [hrest]
  by_cases h0 : genMargLeft p_vw (x v) = 0
  · have hpx : p_vw (x v, x w) = 0 := by
      have hle : p_vw (x v, x w) ≤ genMargLeft p_vw (x v) :=
        Finset.single_le_sum (fun b _ ↦ hp.nonneg (x v, b)) (Finset.mem_univ (x w))
      linarith [hp.nonneg (x v, x w)]
    simp [genDirPairFactor, hne, h0, hpx]
  · have hv_fac : genDirPairFactor p_vw r v x = genMargLeft p_vw (x v) := by
      simp [genDirPairFactor, hne]
    have hw_fac : genDirPairFactor p_vw r w x = p_vw (x v, x w) / genMargLeft p_vw (x v) := by
      simp [genDirPairFactor, h0]
    rw [hv_fac, hw_fac]; field_simp [h0]

private lemma genDirPairKernel_univ {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] {v w : V} (hne : v ≠ w) {p_vw : α v × α w → ℝ}
    (hp : IsProbDist p_vw) (r : ∀ z : V, α z → ℝ) (x : ∀ y, α y) :
    genDirPairKernel p_vw r Set.univ x =
      p_vw (x v, x w) * ∏ z ∈ ((Finset.univ : Finset V).erase w).erase v, r z (x z) := by
  have huniv : setFinset (Set.univ : Set V) = Finset.univ := by ext z; simp
  rw [genDirPairKernel_eq_of_mem_mem hne hp r trivial trivial x, huniv]

private lemma genDirPairKernel_swap_of_mem_mem {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] {v w : V} (hne : v ≠ w) {p_vw : α v × α w → ℝ}
    (hp : IsProbDist p_vw) (r : ∀ z : V, α z → ℝ) {R : Set V} (hvR : v ∈ R) (hwR : w ∈ R) :
    genDirPairKernel (v := w) (w := v) (p_vw ∘ Prod.swap) r R =
      genDirPairKernel p_vw r R := by
  classical
  ext x
  have hp_sw : IsProbDist (p_vw ∘ Prod.swap) := hp.comp_equiv (Equiv.prodComm (α w) (α v))
  rw [genDirPairKernel_eq_of_mem_mem hne.symm hp_sw r hwR hvR x,
    genDirPairKernel_eq_of_mem_mem hne hp r hvR hwR x, Finset.erase_right_comm]
  rfl

private lemma genDirPairKernel_fix_step {V : Type*} [Fintype V] [DecidableEq V] {α : V → Type*}
    [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)] {G : MixedGraph V} {v w : V} (hne : v ≠ w)
    {p_vw : α v × α w → ℝ} (hp : IsProbDist p_vw) {r : ∀ z : V, α z → ℝ}
    (hr : ∀ z, IsProbDist (r z)) {S : Set V} {u : V} (huS : u ∈ S)
    (hcond : (u = w ∧ v ∈ (G.fixSet Sᶜ).markovBlanket u) ∨
      (u = v ∧ (w ∉ S ∨ w ∉ (G.fixSet Sᶜ).markovBlanket u)) ∨ (u ≠ v ∧ u ≠ w))
    (x : ∀ y, α y) :
    genDirPairKernel p_vw r (S \ {u}) x *
        cylinderMarginal (genDirPairKernel p_vw r S)
          (Sᶜ ∪ insert u ((G.fixSet Sᶜ).markovBlanket u)) x =
      genDirPairKernel p_vw r S x *
        cylinderMarginal (genDirPairKernel p_vw r S)
          (Sᶜ ∪ (G.fixSet Sᶜ).markovBlanket u) x := by
  classical
  let M := (G.fixSet Sᶜ).markovBlanket u
  let A := Sᶜ ∪ M
  have hunA : u ∉ A := fun h ↦
    h.elim (fun hc ↦ hc huS) ((G.fixSet Sᶜ).notMem_markovBlanket_self u)
  have hA_ins : Sᶜ ∪ insert u M = insert u A := by ext z; simp [A]
  rcases hcond with ⟨huw, hvM⟩ | ⟨huv, hvw_case⟩ | ⟨huv, huw⟩
  · subst u; rw [hA_ins, genDirPairKernel_split p_vw r huS]
    exact mul_cylinderMarginal_insert_eq hunA
      (dependsOn_genDirPairFactor (Set.mem_insert _ _) fun _ ↦ Set.mem_insert_of_mem _ (.inr hvM))
      (dependsOn_genDirPairKernel_sdiff fun hw ↦ False.elim ((Set.mem_sdiff_singleton.mp hw).2 rfl))
      (sum_genDirPairFactor hne hp hr w) x
  · subst u
    by_cases hwS : w ∈ S
    · have hwnM : w ∉ M := hvw_case.resolve_left (not_not.mpr hwS)
      have hstrip (z : ∀ y, α y) := cylinderMarginal_genDirPairKernel_strip_w hne hp hr hwS
        (B := insert v A) (by simp [A, hne.symm, hwS, hwnM])
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) z
      have h2 : cylinderMarginal (genDirPairKernel p_vw r S) A x =
          cylinderMarginal (genDirPairKernel p_vw r (S \ {w})) (insert w A) x := by
        rw [cylinderMarginal_split_notMem _ hunA x]; simp_rw [hstrip]
        rw [Set.insert_comm w v A, ← cylinderMarginal_split_notMem _ (by simp [hunA, hne]) x]
      have hcomm_diff : (S \ {w}) \ {v} = (S \ {v}) \ {w} := by ext z; simp [and_right_comm]
      have hid := mul_cylinderMarginal_insert_eq
        (φ := genDirPairFactor p_vw r v) (g := genDirPairKernel p_vw r ((S \ {w}) \ {v}))
        (A := insert w A) (by simp [hne, hunA])
        (dependsOn_genDirPairFactor (Set.mem_insert _ _) fun hvw ↦ absurd hvw hne)
        (dependsOn_genDirPairKernel_sdiff (v := v) (w := w) (p_vw := p_vw) (r := r)
          (T := S \ {w}) fun hw ↦
          False.elim ((Set.mem_sdiff_singleton.mp (Set.mem_sdiff_singleton.mp hw).1).2 rfl))
        (sum_genDirPairFactor hne hp hr v) x
      rw [hA_ins, hstrip x, h2, Set.insert_comm w v A,
        genDirPairKernel_split p_vw r (S := S \ {w}) ⟨huS, hne⟩,
        congrFun (genDirPairKernel_split p_vw r (S := S \ {v}) ⟨hwS, hne.symm⟩) x,
        ← hcomm_diff, mul_assoc (genDirPairFactor p_vw r w x), hid,
        ← mul_assoc (genDirPairFactor p_vw r w x),
        ← congrFun (genDirPairKernel_split p_vw r (S := S \ {w}) ⟨huS, hne⟩) x,
        ← congrFun (genDirPairKernel_split p_vw r hwS) x]
    · rw [hA_ins, genDirPairKernel_split p_vw r huS]
      exact mul_cylinderMarginal_insert_eq hunA
        (dependsOn_genDirPairFactor (Set.mem_insert _ _) fun hvw ↦ absurd hvw hne)
        (dependsOn_genDirPairKernel_sdiff fun hw ↦ False.elim (hwS hw.1))
        (sum_genDirPairFactor hne hp hr v) x
  · rw [hA_ins, genDirPairKernel_split p_vw r huS]
    exact mul_cylinderMarginal_insert_eq hunA
      (dependsOn_genDirPairFactor (Set.mem_insert _ _) fun h ↦ absurd h huw)
      (dependsOn_genDirPairKernel_sdiff fun hw ↦ huv.symm)
      (sum_genDirPairFactor hne hp hr u) x

private lemma exists_reachable_no_fixable_eq_genDirPairKernel {V : Type*} [Fintype V]
    [DecidableEq V] {α : V → Type*} [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
    {G : MixedGraph V} {v w : V} (hne : v ≠ w) {p_vw : α v × α w → ℝ} (hp : IsProbDist p_vw)
    (hpos_vw : ∀ ab, 0 < p_vw ab) {r : ∀ z : V, α z → ℝ}
    (hr : ∀ z, IsProbDist (r z)) (hpos_r : ∀ z c, 0 < r z c) {q : Set V → (∀ y, α y) → ℝ}
    (hstep : ∀ ⦃S : Set V⦄, G.IsReachableSet S → ∀ ⦃u : V⦄, G.IsFixableIn S u → ∀ x : ∀ y, α y,
      q (S \ {u}) x * cylinderMarginal (q S) (Sᶜ ∪ insert u ((G.fixSet Sᶜ).markovBlanket u)) x =
        q S x * cylinderMarginal (q S) (Sᶜ ∪ (G.fixSet Sᶜ).markovBlanket u) x)
    {B U₀ : Set V} (hU₀ : G.IsReachableSet U₀) (hBU₀ : B ⊆ U₀)
    (hB_disj : ∀ u ∈ U₀ \ B, u ≠ v ∧ u ≠ w) (hq₀ : q U₀ = genDirPairKernel p_vw r U₀) :
    ∃ R : Set V, G.IsReachableSet R ∧ B ⊆ R ∧ R ⊆ U₀ ∧
      (∀ u ∈ R \ B, ¬ G.IsFixableIn R u) ∧ q R = genDirPairKernel p_vw r R := by
  classical
  let Goal := ∃ R : Set V, G.IsReachableSet R ∧ B ⊆ R ∧ R ⊆ U₀ ∧
    (∀ u ∈ R \ B, ¬ G.IsFixableIn R u) ∧ q R = genDirPairKernel p_vw r R
  suffices ∀ (n : ℕ) (U : Finset V), U.card ≤ n → G.IsReachableSet (U : Set V) →
      B ⊆ (U : Set V) → (U : Set V) ⊆ U₀ → q (U : Set V) = genDirPairKernel p_vw r (U : Set V) →
      Goal by
    have hcoe := coe_setFinset U₀
    exact this (setFinset U₀).card (setFinset U₀) le_rfl (hcoe.symm ▸ hU₀) (hcoe.symm ▸ hBU₀)
      hcoe.subset (hcoe.symm ▸ hq₀)
  intro n; induction n with
  | zero =>
    intro U hcard hU hBU hUU₀ hqU
    exact ⟨(U : Set V), hU, hBU, hUU₀,
      fun u hu ↦ False.elim (Finset.card_ne_zero_of_mem hu.1 (Nat.le_zero.mp hcard)), hqU⟩
  | succ m ih =>
    intro U hcard hU hBU hUU₀ hqU
    by_cases hex : ∃ u ∈ (U : Set V) \ B, G.IsFixableIn (U : Set V) u
    · obtain ⟨u, ⟨huU, hunB⟩, hfix⟩ := hex
      have hcard' : (U.erase u).card ≤ m := by
        have hlt := Finset.card_erase_lt_of_mem huU; omega
      have hcoe : ((U.erase u : Finset V) : Set V) = (U : Set V) \ {u} := Finset.coe_erase u U
      have heq1 := (G.eq_fixKernel_iff_of_pos (U : Set V) u
        (hqU ▸ genDirPairKernel_pos hpos_vw hpos_r (U : Set V))).mpr (hstep hU hfix)
      have heq2 := (G.eq_fixKernel_iff_of_pos (U : Set V) u
        (genDirPairKernel_pos hpos_vw hpos_r (U : Set V))).mpr
        (genDirPairKernel_fix_step hne hp hr huU (.inr (.inr (hB_disj u ⟨hUU₀ huU, hunB⟩))))
      exact ih (U.erase u) hcard' (hcoe ▸ hU.sdiff_singleton hfix)
        (hcoe ▸ Set.subset_sdiff_singleton hBU hunB) (hcoe ▸ Set.sdiff_subset.trans hUU₀)
        (hcoe ▸ funext fun x ↦ (heq1 x).trans (hqU ▸ (heq2 x).symm))
    · push Not at hex; exact ⟨(U : Set V), hU, hBU, hUU₀, hex, hqU⟩

private lemma gen_indep_of_children_left_empty {V : Type*} [Fintype V] [DecidableEq V]
    {α : V → Type*} [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)] {G : MixedGraph V} (hG : G.IsADMG)
    {v w : V} (hne : v ≠ w) (hnd : ¬ G.DenselyConnected v w) {p_vw : α v × α w → ℝ}
    (hp : IsProbDist p_vw) (hpos_vw : ∀ ab, 0 < p_vw ab) {r : ∀ z : V, α z → ℝ}
    (hr : ∀ z, IsProbDist (r z)) (hpos_r : ∀ z c, 0 < r z c) {q : Set V → (∀ y, α y) → ℝ}
    (hkern : ∀ ⦃R : Set V⦄, G.IsReachableSet R →
      IsCADMGKernel R (q R) ∧ DependsOn (q R) (R ∪ G.parentSet R))
    (hstep : ∀ ⦃S : Set V⦄, G.IsReachableSet S → ∀ ⦃u : V⦄, G.IsFixableIn S u → ∀ x : ∀ y, α y,
      q (S \ {u}) x * cylinderMarginal (q S) (Sᶜ ∪ insert u ((G.fixSet Sᶜ).markovBlanket u)) x =
        q S x * cylinderMarginal (q S) (Sᶜ ∪ (G.fixSet Sᶜ).markovBlanket u) x)
    {R : Set V} (hR : G.IsReachableSet R) (hvw : ({v, w} : Set V) ⊆ R)
    (hno : ∀ u ∈ R \ {v, w}, ¬ G.IsFixableIn R u) (hqR : q R = genDirPairKernel p_vw r R)
    (hch_v : (G.induce R).children ⟨v, hvw (by simp)⟩ = ∅) :
    ∀ (a : α v) (b : α w), p_vw (a, b) = genMargLeft p_vw a * genMargRight p_vw b := by
  classical
  have hvR : v ∈ R := hvw (by simp); have hwR : w ∈ R := hvw (by simp)
  obtain ⟨_, hdisj, _, _, _, _, _, hfix_w, hvcl, hnwpa⟩ :=
    hG.pair_dichotomy_of_not_denselyConnected hne hnd hR hvw hno
  have hp_sw : IsProbDist (p_vw ∘ Prod.swap) := hp.comp_equiv (Equiv.prodComm (α w) (α v))
  have hpos_sw : ∀ ba, 0 < (p_vw ∘ Prod.swap) ba := fun ba ↦ hpos_vw ba.swap
  have hqR_sw : q R = genDirPairKernel (v := w) (w := v) (p_vw ∘ Prod.swap) r R :=
    hqR.trans (genDirPairKernel_swap_of_mem_mem hne hp r hvR hwR).symm
  have hvnM_w : v ∉ (G.fixSet Rᶜ).markovBlanket w := fun hmb ↦ by
    rcases (mem_markovBlanket_iff.mp hmb).1 with hvD | hvP
    · rcases mem_district_iff.mp hvD with ⟨p⟩
      suffices ∀ {a b : V} (ha : a ∈ R) (hb : b ∈ R), (G.fixSet Rᶜ).bidir.Walk a b →
          (G.induce R).bidir.Reachable ⟨a, ha⟩ ⟨b, hb⟩ from
        Set.disjoint_left.mp hdisj ((G.induce R).self_mem_district ⟨v, hvR⟩)
          (mem_district_iff.mpr (this hwR hvR p))
      intro a b ha hb q'; induction q' with
      | nil => exact .refl _
      | @cons a c _ hadj _ ihq =>
        have hc := (G.bidir_fixSet_adj Rᶜ a c).mp hadj
        have hcR : c ∈ R := notMem_compl_iff.mp hc.2.1
        have hac : (G.induce R).bidir.Adj ⟨a, ha⟩ ⟨c, hcR⟩ := by rw [bidir_induce]; exact hc.2.2
        exact hac.reachable.trans (ihq hcR hb)
    · obtain ⟨z, _, hvz⟩ := mem_parentSet_iff.mp hvP
      rw [dir_fixSet, Digraph.deleteInEdges_adj] at hvz
      refine Set.eq_empty_iff_forall_notMem.mp hch_v ⟨z, notMem_compl_iff.mp hvz.1⟩
        (mem_children_iff.mpr ?_)
      rw [dir_induce, Digraph.induce_adj]; exact hvz.2
  have heq1 := (G.eq_fixKernel_iff_of_pos R w
    (hqR_sw ▸ genDirPairKernel_pos hpos_sw hpos_r R)).mpr (hstep hR hfix_w)
  have heq2 := (G.eq_fixKernel_iff_of_pos R w
    (genDirPairKernel_pos hpos_sw hpos_r R)).mpr
    (genDirPairKernel_fix_step hne.symm hp_sw hr hwR (.inr (.inl ⟨rfl, .inr hvnM_w⟩)))
  obtain ⟨C, hC_reach, hvC, _, hnoC, hqC⟩ :=
    exists_reachable_no_fixable_eq_genDirPairKernel (B := {v}) hne.symm hp_sw hpos_sw hr hpos_r
      hstep (hR.sdiff_singleton hfix_w) (Set.singleton_subset_iff.mpr ⟨hvR, hne⟩)
      (fun u hu ↦ ⟨(Set.mem_sdiff_singleton.mp hu.1).2, (Set.mem_sdiff_singleton.mp hu).2⟩)
      (funext fun x ↦ (heq1 x).trans (hqR_sw ▸ (heq2 x).symm))
  have hC_eq : C = G.vertexClosure v :=
    hG.eq_vertexClosure_of_forall_not_isFixableIn hC_reach (hvC rfl) hnoC
  subst hC_eq
  have hwn_supp : w ∉ G.vertexClosure v ∪ G.parentSet (G.vertexClosure v) :=
    fun h ↦ h.elim (fun hwcl ↦ (Set.mem_sdiff_singleton.mp (hvcl hwcl)).2 rfl) hnwpa
  let x₀ : ∀ z, α z := fun z ↦ Classical.arbitrary (α z)
  intro a b₁
  let x_b (b : α w) : ∀ z, α z := fun z ↦
    if hzv : z = v then hzv ▸ a else if hzw : z = w then hzw ▸ b else x₀ z
  have hx_v (b : α w) : x_b b v = a := by simp [x_b]
  have hx_w (b : α w) : x_b b w = b := by simp [x_b, hne.symm]
  have hx_other (b : α w) {z : V} (hzv : z ≠ v) (hzw : z ≠ w) : x_b b z = x₀ z := by
    simp [x_b, hzv, hzw]
  let c_rest : ℝ := ∏ u ∈ (setFinset (G.vertexClosure v)).erase v, r u (x₀ u)
  have hc_pos : 0 < c_rest := Finset.prod_pos fun u _ ↦ hpos_r u (x₀ u)
  have heval (b : α w) :
      genDirPairKernel (v := w) (w := v) (p_vw ∘ Prod.swap) r (G.vertexClosure v) (x_b b) =
        (p_vw (a, b) / genMargRight p_vw b) * c_rest := by
    have hvF : v ∈ setFinset (G.vertexClosure v) := mem_setFinset.mpr (G.self_mem_vertexClosure v)
    rw [genDirPairKernel, ← Finset.mul_prod_erase _ _ hvF]
    have hrest : (∏ u ∈ (setFinset (G.vertexClosure v)).erase v,
        genDirPairFactor (v := w) (w := v) (p_vw ∘ Prod.swap) r u (x_b b)) = c_rest :=
      Finset.prod_congr rfl fun u hu ↦ by
        have huv : u ≠ v := (Finset.mem_erase.mp hu).1
        have huw : u ≠ w := (Set.mem_sdiff_singleton.mp
          (hvcl (mem_setFinset.mp (Finset.mem_erase.mp hu).2))).2
        simp [genDirPairFactor, huv, huw, hx_other b huv huw]
    have hm_eq : genMargLeft (p_vw ∘ Prod.swap) (x_b b w) = genMargRight p_vw b := by
      simp [genMargLeft, genMargRight, hx_w b]
    have hm0 : genMargLeft (p_vw ∘ Prod.swap) (x_b b w) ≠ 0 :=
      hm_eq ▸ (genMargRight_pos hpos_vw b).ne'
    rw [hrest]
    rw [hx_w b] at hm_eq hm0
    rw [hm_eq] at hm0
    simp only [genDirPairFactor, ↓reduceIte, hx_v b, hx_w b, hm_eq, hm0,
      Function.comp_apply, Prod.swap_prod_mk]
  have hdiv_eq (b₂ : α w) :
      p_vw (a, b₁) / genMargRight p_vw b₁ = p_vw (a, b₂) / genMargRight p_vw b₂ := by
    have heq : q (G.vertexClosure v) (x_b b₁) = q (G.vertexClosure v) (x_b b₂) :=
      (hkern hC_reach).2 fun u hu ↦ by
        have huw : u ≠ w := fun h ↦ hwn_supp (h ▸ hu)
        by_cases huv : u = v
        · subst huv; simp [hx_v]
        · rw [hx_other b₁ huv huw, hx_other b₂ huv huw]
    rw [hqC, heval b₁, heval b₂] at heq
    exact mul_right_cancel₀ hc_pos.ne' heq
  have hsum_cross : ∑ b₂ : α w, p_vw (a, b₁) * genMargRight p_vw b₂ =
      ∑ b₂ : α w, p_vw (a, b₂) * genMargRight p_vw b₁ :=
    Finset.sum_congr rfl fun b₂ _ ↦
      (div_eq_div_iff (genMargRight_pos hpos_vw b₁).ne' (genMargRight_pos hpos_vw b₂).ne').mp
        (hdiv_eq b₂)
  rw [← Finset.mul_sum, ← Finset.sum_mul, sum_genMargRight hp, mul_one] at hsum_cross
  exact hsum_cross

private lemma isNestedMarkov_indep_of_not_denselyConnected_gen {V : Type u} {α : V → Type w}
    [Fintype V] [DecidableEq V] [∀ u, Fintype (α u)] {G : MixedGraph V} (hG : G.IsADMG) {v w : V}
    (hne : v ≠ w) (hnd : ¬ G.DenselyConnected v w) {p_vw : α v × α w → ℝ}
    (hp : IsProbDist p_vw) (hpos_vw : ∀ ab, 0 < p_vw ab) {r : ∀ z : V, α z → ℝ}
    (hr : ∀ z, IsProbDist (r z)) (hpos_r : ∀ z c, 0 < r z c)
    (hnm : G.IsNestedMarkov (fun x ↦
      p_vw (x v, x w) * ∏ z ∈ ((Finset.univ : Finset V).erase w).erase v, r z (x z))) :
    ∀ (a : α v) (b : α w), p_vw (a, b) = genMargLeft p_vw a * genMargRight p_vw b := by
  obtain ⟨_, q, hq_univ, hkern, hstep, _⟩ := isNestedMarkov_iff.mp hnm
  have _ : ∀ z, Nonempty (α z) := fun z ↦ ⟨Classical.arbitrary (∀ y, α y) z⟩
  obtain ⟨R, hR, hvw, _, hno, hqR⟩ :=
    exists_reachable_no_fixable_eq_genDirPairKernel (B := {v, w}) hne hp hpos_vw hr hpos_r hstep
      G.isReachableSet_univ (Set.subset_univ _)
      (fun u hu ↦ ⟨fun h ↦ hu.2 (by simp [h]), fun h ↦ hu.2 (by simp [h])⟩)
      (hq_univ.trans (funext (genDirPairKernel_univ hne hp r)).symm)
  obtain ⟨_, _, _, _, _, hsink, _, _, _, _⟩ :=
    hG.pair_dichotomy_of_not_denselyConnected hne hnd hR hvw hno
  rcases hsink with hch_v | hch_w
  · exact gen_indep_of_children_left_empty hG hne hnd hp hpos_vw hr hpos_r hkern hstep
      hR hvw hno hqR hch_v
  · intro a b
    have hp_sw : IsProbDist (p_vw ∘ Prod.swap) := hp.comp_equiv (Equiv.prodComm (α w) (α v))
    have hpos_sw : ∀ ba, 0 < (p_vw ∘ Prod.swap) ba := fun ba ↦ hpos_vw ba.swap
    have heq := gen_indep_of_children_left_empty hG hne.symm (fun h ↦ hnd h.symm)
      hp_sw hpos_sw hr hpos_r hkern hstep hR (Set.pair_comm v w ▸ hvw)
      (Set.pair_comm v w ▸ hno)
      (hqR.trans (genDirPairKernel_swap_of_mem_mem hne hp r (hvw (by simp)) (hvw (by simp))).symm)
      hch_w b a
    have hmL : genMargLeft (p_vw ∘ Prod.swap) b = genMargRight p_vw b := rfl
    have hmR : genMargRight (p_vw ∘ Prod.swap) a = genMargLeft p_vw a := rfl
    rw [Function.comp_apply, Prod.swap_prod_mk, hmL, hmR] at heq
    exact heq.trans (mul_comm _ _)

private def pairComplEquiv {V : Type*} [DecidableEq V] {α : V → Type*} {v w : V} (hne : v ≠ w) :
    (∀ z, α z) ≃ (α v × α w) × (∀ u : ({v, w}ᶜ : Set V), α u.1) where
  toFun x := ((x v, x w), fun u ↦ x u.1)
  invFun q z :=
    if hzv : z = v then by subst hzv; exact q.1.1
    else if hzw : z = w then by subst hzw; exact q.1.2
    else q.2 ⟨z, fun h ↦ h.elim hzv hzw⟩
  left_inv x := funext fun z ↦ by
    by_cases hzv : z = v
    · subst hzv; simp
    · by_cases hzw : z = w
      · subst hzw; simp [hzv]
      · simp [hzv, hzw]
  right_inv := fun ⟨⟨a, b⟩, y⟩ ↦ Prod.ext (Prod.ext (by simp) (by simp [hne.symm]))
    (funext fun ⟨z, hz⟩ ↦ by
      have hzv : z ≠ v := fun h ↦ hz (.inl h)
      have hzw : z ≠ w := fun h ↦ hz (.inr h)
      simp [hzv, hzw])

end GenPairHelpers

/-- **Corollary 4.6** (general finite state spaces, nested Markov form): if `G` is a finite ADMG,
`v ≠ w` are not adjacent in `G.aridProjection`, and a strictly positive distribution `p` in
`G.IsNestedMarkov` factors as `p x = p_vw (x v, x w) * ∏ u : ({v, w}ᶜ : Set V), r u (x u.1)` with
each `r u` a probability distribution, then `p_vw` factors as the product of its marginals
`p_vw (a, b) = (∑ b', p_vw (a, b')) * (∑ a', p_vw (a', b))`.

Source correspondence: Corollary 4.6 (lines 629–635) and Proof of Theorem 6.4 (lines 1287–1294) of
`arXiv:2106.07523v1`. -/
theorem isNestedMarkov_indep_of_not_aridProjection_adj {V : Type u} {α : V → Type w} [Fintype V]
    [DecidableEq V] [∀ u, Fintype (α u)] {G : MixedGraph V} (hG : G.IsADMG) {v w : V}
    (hne : v ≠ w) (hnadj : ¬ G.aridProjection.Adj v w) {p : (∀ u, α u) → ℝ}
    {p_vw : α v × α w → ℝ} {r : ∀ u : ({v, w}ᶜ : Set V), α u.1 → ℝ}
    (hr : ∀ u, IsProbDist (r u))
    (hp_eq : ∀ x, p x = p_vw (x v, x w) * ∏ u : ({v, w}ᶜ : Set V), r u (x u.1))
    (hp_pos : ∀ x, 0 < p x) (hnm : G.IsNestedMarkov p) :
    ∀ (a : α v) (b : α w),
      p_vw (a, b) = (∑ b' : α w, p_vw (a, b')) * (∑ a' : α v, p_vw (a', b)) := by
  classical
  have hne_cfg : Nonempty (∀ z, α z) := (isNestedMarkov_iff.mp hnm).1
  let x₀ : ∀ z, α z := Classical.arbitrary (∀ z, α z)
  have _ : ∀ z, Nonempty (α z) := fun z ↦ ⟨x₀ z⟩
  have hpos_r : ∀ (z : ({v, w}ᶜ : Set V)) (c : α z.1), 0 < r z c := by
    intro z c
    refine lt_of_le_of_ne ((hr z).nonneg c) fun h0 ↦ ?_
    have hpx := hp_pos (Function.update x₀ z.1 c)
    rw [hp_eq, Finset.prod_eq_zero (Finset.mem_univ z) (by simp [← h0]), mul_zero] at hpx
    exact lt_irrefl 0 hpx
  have hpos_vw : ∀ ab : α v × α w, 0 < p_vw ab := by
    rintro ⟨a, b⟩
    let x : ∀ z, α z := Function.update (Function.update x₀ v a) w b
    have hpx := hp_pos x
    rw [hp_eq, show x v = a by simp [x, hne], show x w = b by simp [x]] at hpx
    exact pos_of_mul_pos_left hpx (Finset.prod_nonneg fun z _ ↦ (hpos_r z (x z.1)).le)
  let rExt : ∀ z : V, α z → ℝ := fun z c ↦
    if h : z = v ∨ z = w then (Fintype.card (α z) : ℝ)⁻¹ else r ⟨z, h⟩ c
  have hrExt : ∀ z, IsProbDist (rExt z) := by
    intro z
    by_cases h : z = v ∨ z = w
    · have hcard : (Fintype.card (α z) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      refine ⟨fun _ ↦ by simp only [rExt, h, ↓reduceDIte]; positivity, ?_⟩
      simp only [rExt, h, ↓reduceDIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hcard]
    · simp only [rExt, h, ↓reduceDIte]; exact hr ⟨z, h⟩
  have hpos_rExt : ∀ z c, 0 < rExt z c := by
    intro z c
    by_cases h : z = v ∨ z = w
    · simp only [rExt, h, ↓reduceDIte]; exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    · simp only [rExt, h, ↓reduceDIte]; exact hpos_r ⟨z, h⟩ c
  have hprod_eq (x : ∀ z, α z) :
      (∏ u : ({v, w}ᶜ : Set V), r u (x u.1)) =
        ∏ z ∈ ((Finset.univ : Finset V).erase w).erase v, rExt z (x z) := by
    refine Finset.prod_bij (fun (u : ({v, w}ᶜ : Set V)) _ ↦ u.1)
      (fun u _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ u.2 (.inl h),
        Finset.mem_erase.mpr ⟨fun h ↦ u.2 (.inr h), Finset.mem_univ _⟩⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun z hz ↦ ?_)
      (fun u _ ↦ ?_)
    · have hzv : z ≠ v := (Finset.mem_erase.mp hz).1
      have hzw : z ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      exact ⟨⟨z, fun h ↦ h.elim hzv hzw⟩, Finset.mem_univ _, rfl⟩
    · have hu : ¬ (u.1 = v ∨ u.1 = w) := u.2
      simp only [rExt, hu, ↓reduceDIte]
  have hp_vw : IsProbDist p_vw := by
    refine ⟨fun ab ↦ (hpos_vw ab).le, ?_⟩
    let e := pairComplEquiv (α := α) hne
    have hsum1 : ∑ x : ∀ z, α z, p x = 1 := hnm.isProbDist.sum_eq_one
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type] at hsum1
    have hinner (ab : α v × α w) :
        (∑ y : ∀ u : ({v, w}ᶜ : Set V), α u.1, p (e.symm (ab, y))) = p_vw ab := by
      have hterm (y : ∀ u : ({v, w}ᶜ : Set V), α u.1) :
          p (e.symm (ab, y)) = p_vw ab * ∏ u : ({v, w}ᶜ : Set V), r u (y u) := by
        rw [hp_eq]
        have hv1 : e.symm (ab, y) v = ab.1 := by simp [e, pairComplEquiv]
        have hw1 : e.symm (ab, y) w = ab.2 := by simp [e, pairComplEquiv, hne.symm]
        have hu1 (u : ({v, w}ᶜ : Set V)) : e.symm (ab, y) u.1 = y u := by
          have huv : u.1 ≠ v := fun h ↦ u.2 (.inl h)
          have huw : u.1 ≠ w := fun h ↦ u.2 (.inr h)
          simp [e, pairComplEquiv, huv, huw]
        simp_rw [hv1, hw1, hu1]
      simp_rw [hterm, ← Finset.mul_sum, ← Fintype.prod_sum, (hr _).sum_eq_one,
        Finset.prod_const_one, mul_one]
    simp_rw [hinner] at hsum1
    exact hsum1
  have hnm' : G.aridProjection.IsNestedMarkov
      (fun x ↦ p_vw (x v, x w) * ∏ z ∈ ((Finset.univ : Finset V).erase w).erase v,
        rExt z (x z)) := by
    have h := hnm.aridProjection hG hp_pos
    have hpeq : p = fun x ↦
        p_vw (x v, x w) * ∏ z ∈ ((Finset.univ : Finset V).erase w).erase v, rExt z (x z) :=
      funext fun x ↦ (hp_eq x).trans (by convert congrArg (p_vw (x v, x w) * ·) (hprod_eq x))
    rwa [hpeq] at h
  have hnd' : ¬ G.aridProjection.DenselyConnected v w := fun h ↦
    hnadj (G.aridProjection_adj_iff_denselyConnected.mpr
      (G.denselyConnected_aridProjection_iff.mp h))
  exact isNestedMarkov_indep_of_not_denselyConnected_gen hG.aridProjection hne hnd'
    hp_vw hpos_vw hrExt hpos_rExt hnm'

/-- **Corollary 4.6** (general finite state spaces, marginal model form): if `G` is a finite ADMG,
`v ≠ w` are not adjacent in `G.aridProjection`, and a strictly positive discrete measure
`P : Measure (∀ u, α u)` in `InMarginalModel G P` has `(X_v, X_w)` independent of
`(X_u)_{u ∉ {v, w}}` with `(X_u)_{u ∉ {v, w}}` mutually independent under `P`, then `X_v` and
`X_w` are independent under `P`.

Source correspondence: Corollary 4.6 (lines 629–635) and Proof of Theorem 6.4 (lines 1287–1294) of
`arXiv:2106.07523v1`. -/
theorem inMarginalModel_indep_of_not_aridProjection_adj_discrete_pos {V : Type u} {α : V → Type w}
    [Finite V] [∀ u, Finite (α u)] [∀ u, MeasurableSpace (α u)]
    [∀ u, MeasurableSingletonClass (α u)] {G : MixedGraph V} (hG : G.IsADMG) {v w : V}
    (hne : v ≠ w) (hnadj : ¬ G.aridProjection.Adj v w) {P : Measure (∀ u, α u)}
    (hM : InMarginalModel G P) (hpos : ∀ x, 0 < (P {x}).toReal)
    (hIndRest : IndepFun (fun x : ∀ u, α u ↦ (x v, x w)) (fun x (u : ({v, w}ᶜ : Set V)) ↦ x u.1) P)
    (hiIndRest : iIndepFun (fun (u : ({v, w}ᶜ : Set V)) (x : ∀ z, α z) ↦ x u.1) P) :
    IndepFun (fun x ↦ x v) (fun x ↦ x w) P := by
  cases nonempty_fintype V
  have _ : ∀ u, Fintype (α u) := fun u ↦ Fintype.ofFinite (α u)
  classical
  have _ : IsProbabilityMeasure P := hM.isProbabilityMeasure
  let π_vw : (∀ u, α u) → α v × α w := fun x ↦ (x v, x w)
  let π_rest : (∀ u, α u) → ∀ u : ({v, w}ᶜ : Set V), α u.1 := fun x u ↦ x u.1
  have hπ_vw : Measurable π_vw := (measurable_pi_apply v).prodMk (measurable_pi_apply w)
  have hπ_rest : Measurable π_rest := measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1
  let p_vw : α v × α w → ℝ := fun ab ↦ (P.map π_vw {ab}).toReal
  have hp_vw_nn (ab : α v × α w) : 0 ≤ p_vw ab := ENNReal.toReal_nonneg
  let r : ∀ u : ({v, w}ᶜ : Set V), α u.1 → ℝ :=
    fun u c ↦ (P.map (fun x : ∀ z, α z ↦ x u.1) {c}).toReal
  have hr : ∀ u, IsProbDist (r u) := fun u ↦ by
    let μu := P.map (fun x : ∀ z, α z ↦ x u.1)
    have _ : IsProbabilityMeasure μu :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_pi_apply u.1).aemeasurable).mpr inferInstance
    refine ⟨fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
    rw [← ENNReal.toReal_sum (fun c _ ↦ measure_ne_top μu {c}),
      ← measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
        (fun _ _ ↦ MeasurableSet.singleton _)]
    have huniv : (⋃ c ∈ (Finset.univ : Finset (α u.1)), ({c} : Set (α u.1))) = Set.univ := by
      ext c; simp
    rw [huniv, measure_univ, ENNReal.toReal_one]
  have hp_eq : ∀ x : ∀ u, α u,
      (P {x}).toReal = p_vw (x v, x w) * ∏ u : ({v, w}ᶜ : Set V), r u (x u.1) := fun x ↦ by
    have hpre : ({x} : Set (∀ z, α z)) =
        (π_vw ⁻¹' {(x v, x w)}) ∩ (π_rest ⁻¹' {fun u : ({v, w}ᶜ : Set V) ↦ x u.1}) := by
      ext y
      simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_preimage, π_vw, π_rest,
        Prod.mk.injEq, funext_iff]
      refine ⟨fun h ↦ ⟨⟨by rw [h], by rw [h]⟩, fun u ↦ by rw [h]⟩, fun ⟨⟨hv, hw⟩, hrest⟩ z ↦ ?_⟩
      by_cases hzv : z = v
      · subst hzv; exact hv
      · by_cases hzw : z = w
        · subst hzw; exact hw
        · exact hrest ⟨z, fun h ↦ h.elim hzv hzw⟩
    have hInd_mul : P ((π_vw ⁻¹' {(x v, x w)}) ∩
          (π_rest ⁻¹' {fun u : ({v, w}ᶜ : Set V) ↦ x u.1})) =
        P (π_vw ⁻¹' {(x v, x w)}) * P (π_rest ⁻¹' {fun u : ({v, w}ᶜ : Set V) ↦ x u.1}) :=
      (indepFun_iff_measure_inter_preimage_eq_mul.mp hIndRest)
        {(x v, x w)} {fun u : ({v, w}ᶜ : Set V) ↦ x u.1}
        (MeasurableSet.singleton _) (MeasurableSet.singleton _)
    have hrest_eq : (π_rest ⁻¹' {fun u : ({v, w}ᶜ : Set V) ↦ x u.1}) =
        ⋂ u ∈ (Finset.univ : Finset ({v, w}ᶜ : Set V)),
          (fun y : ∀ z, α z ↦ y u.1) ⁻¹' {x u.1} := by
      ext y; simp [π_rest, funext_iff]
    have hiInd_mul : P (π_rest ⁻¹' {fun u : ({v, w}ᶜ : Set V) ↦ x u.1}) =
        ∏ u : ({v, w}ᶜ : Set V), P ((fun y : ∀ z, α z ↦ y u.1) ⁻¹' {x u.1}) := by
      rw [hrest_eq]
      exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hiIndRest) Finset.univ
        (sets := fun u ↦ {x u.1}) (fun u _ ↦ MeasurableSet.singleton _)
    rw [hpre, hInd_mul, hiInd_mul, ENNReal.toReal_mul, ENNReal.toReal_prod]
    simp only [p_vw, r, Measure.map_apply hπ_vw (MeasurableSet.singleton _),
      Measure.map_apply (measurable_pi_apply _) (MeasurableSet.singleton _)]
  have hfac := isNestedMarkov_indep_of_not_aridProjection_adj hG hne hnadj hr hp_eq hpos
    hM.isNestedMarkov
  let μ_vw := P.map π_vw
  have _ : IsProbabilityMeasure μ_vw :=
    (Measure.isProbabilityMeasure_map_iff hπ_vw.aemeasurable).mpr inferInstance
  have hμ_rect : ∀ A : Set (α v), ∀ B : Set (α w),
      P ((fun x : ∀ u, α u ↦ x v) ⁻¹' A ∩ (fun x : ∀ u, α u ↦ x w) ⁻¹' B) =
        ENNReal.ofReal (∑ a : α v, ∑ b : α w,
          (if a ∈ A then (1 : ℝ) else 0) * (if b ∈ B then 1 else 0) * p_vw (a, b)) := by
    intro A B
    have hpre : ((fun x : ∀ u, α u ↦ x v) ⁻¹' A ∩ (fun x : ∀ u, α u ↦ x w) ⁻¹' B) =
        π_vw ⁻¹' (A ×ˢ B) := by ext x; simp [π_vw]
    rw [hpre, ← Measure.map_apply hπ_vw (MeasurableSet.of_discrete)]
    have hS : (A ×ˢ B : Set (α v × α w)) =
        ⋃ ab ∈ Finset.univ.filter (· ∈ A ×ˢ B), ({ab} : Set (α v × α w)) := by ext; simp
    conv_lhs => rw [hS]
    rw [measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
      (fun _ _ ↦ MeasurableSet.singleton _)]
    have hsum : ∑ ab ∈ Finset.univ.filter (· ∈ A ×ˢ B), μ_vw {ab} =
        ∑ ab : α v × α w, ENNReal.ofReal
          ((if ab.1 ∈ A then (1 : ℝ) else 0) * (if ab.2 ∈ B then 1 else 0) * p_vw ab) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
      by_cases ha : a ∈ A <;> by_cases hb : b ∈ B <;>
        simp [ha, hb, p_vw, μ_vw, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hsum, ← ENNReal.ofReal_sum_of_nonneg (fun ⟨a, b⟩ _ ↦ by
      by_cases ha : a ∈ A <;> by_cases hb : b ∈ B <;> simp [ha, hb, hp_vw_nn]),
      Fintype.sum_prod_type]
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t _ _ ↦ ?_
  have hS_eq : (fun x : ∀ u, α u ↦ x v) ⁻¹' s =
      (fun x ↦ x v) ⁻¹' s ∩ (fun x ↦ x w) ⁻¹' Set.univ := by ext; simp
  have hT_eq : (fun x : ∀ u, α u ↦ x w) ⁻¹' t =
      (fun x ↦ x v) ⁻¹' Set.univ ∩ (fun x ↦ x w) ⁻¹' t := by ext; simp
  rw [hS_eq, hT_eq]
  have hST_eq : ((fun x : ∀ u, α u ↦ x v) ⁻¹' s ∩ (fun x ↦ x w) ⁻¹' Set.univ) ∩
      ((fun x ↦ x v) ⁻¹' Set.univ ∩ (fun x ↦ x w) ⁻¹' t) =
      (fun x ↦ x v) ⁻¹' s ∩ (fun x ↦ x w) ⁻¹' t := by ext; simp
  rw [hST_eq, hμ_rect s t, hμ_rect s Set.univ, hμ_rect Set.univ t,
    ← ENNReal.ofReal_mul (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      by_cases ha : a ∈ s <;> simp [ha, hp_vw_nn])]
  congr 1
  simp only [Set.mem_univ, ↓reduceIte, one_mul, mul_one]
  have hlhs : (∑ a : α v, ∑ b : α w,
      (if a ∈ s then (1 : ℝ) else 0) * (if b ∈ t then 1 else 0) * p_vw (a, b)) =
      (∑ a : α v, (if a ∈ s then (1 : ℝ) else 0) * ∑ b' : α w, p_vw (a, b')) *
        (∑ b : α w, (if b ∈ t then (1 : ℝ) else 0) * ∑ a' : α v, p_vw (a', b)) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by rw [hfac a b]; ring
  have hrhs1 : (∑ a : α v, ∑ b : α w, (if a ∈ s then (1 : ℝ) else 0) * p_vw (a, b)) =
      ∑ a : α v, (if a ∈ s then (1 : ℝ) else 0) * ∑ b' : α w, p_vw (a, b') :=
    Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
  have hrhs2 : (∑ a : α v, ∑ b : α w, (if b ∈ t then (1 : ℝ) else 0) * p_vw (a, b)) =
      ∑ b : α w, (if b ∈ t then (1 : ℝ) else 0) * ∑ a' : α v, p_vw (a', b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hlhs, hrhs1, hrhs2]

end Papers.arxiv_2106_07523
