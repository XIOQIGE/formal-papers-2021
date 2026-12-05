module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Peltre, "Belief Propagation as
   Diffusion", arXiv:2107.12230v1, https://arxiv.org/abs/2107.12230, DOI:
   https://doi.org/10.1007/978-3-030-80209-7. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12230.Algorithms

/-!
# Concrete Counterexamples: $1$-Simplex and $3$-Cycle Obstructions

Concrete counterexamples and obstruction witnesses for *Belief Propagation as Diffusion*
(`arXiv:2107.12230v1`, Olivier Peltre):

- `Papers.arxiv_2107_12230.simplex1`: the $1$-simplex $\Delta^1$ on `Fin 2`, witnessing
  inconsistency (`¬ IsConsistentFlux`) and non-zero divergence (`¬ IsDiffusionConsistent`) of the
  unnormalized GBP flux `gbpFluxRaw`.
- `Papers.arxiv_2107_12230.triangleGraph`, `triangleComplex`, `vorobevBelief`: the $3$-cycle
  hypergraph witnessing Vorob'ev's obstruction of a strictly positive consistent belief in $\Gamma$
  with no global probability preimage in $\Delta_\Omega$, together with unbounded normalization
  drift of literal unnormalized Algorithm B `algBRaw`.

## Main declarations

- `Papers.arxiv_2107_12230.gbpFluxRaw_simplex1_not_isConsistentFlux`,
  `gbpFluxRaw_simplex1_not_isDiffusionConsistent`: counterexamples for unnormalized `gbpFluxRaw`.
- `Papers.arxiv_2107_12230.vorobevBelief_isConsistent`, `vorobevBelief_pos`,
  `vorobevBelief_not_exists_probDist`: Vorob'ev $3$-cycle non-extendability example.
- `Papers.arxiv_2107_12230.algBIterRaw_triangleGraph_zeta0`,
  `algBRaw_triangleGraph_not_isBelief`, `algBRaw_triangleComplex_step_one_not_isBelief`:
  normalization drift of literal unnormalized Algorithm B (`algBRaw`).

## Source correspondence

- Section 2 (`main.tex`, footnote 5, lines 276–282):
  `triangleComplex`, `vorobevBelief`, `vorobevBelief_pos`, `vorobevBelief_isConsistent`,
  `vorobevBelief_not_exists_probDist`.
- Section 4 (`main.tex`, line 510): `simplex1`,
  `gbpFluxRaw_simplex1_not_isConsistentFlux`, `gbpFluxRaw_simplex1_not_isDiffusionConsistent`.
- Algorithm B (`algorithms.tex`, lines 74–83): `triangleGraph`,
  `algBIterRaw_triangleGraph_zeta0`, `algBRaw_triangleGraph_not_isBelief`,
  `algBRaw_triangleComplex_step_one_not_isBelief`.

## Formalization Notes

See `README.md#formalization-notes` for full documentation of the unnormalized `gbpFluxRaw`
and `algBRaw` counterexamples formalized here.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2107_12230

/-! ### 1. Unnormalized GBP Flux Counterexample on the $1$-Simplex $\Delta^1$ -/

section Simplex1UnnormalizedGBP

/-- The full $1$-simplex $\Delta^1$ on `Fin 2`, consisting of `∅, {0}, {1}, {0,1}`. -/
def simplex1 : Finset (Finset (Fin 2)) := Finset.univ

/-- `simplex1` is a simplicial complex. -/
lemma simplex1_isSimplicialComplex : IsSimplicialComplex simplex1 := by
  rw [isSimplicialComplex_iff]
  intro _ _ _ _
  exact Finset.mem_univ _

/-- `simplex1` is intersection-closed. -/
lemma simplex1_isInterClosed : IsInterClosed simplex1 :=
  simplex1_isSimplicialComplex.isInterClosed

private lemma gibbsBelief_zero_isConsistent {Ω : Type*} [DecidableEq Ω] [Finite Ω]
    (K : Finset (Finset Ω)) (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)] :
    IsConsistentBelief K E (gibbsBelief K E (0 : Potential0 K E)) := by
  classical
  let _ := Fintype.ofFinite Ω
  let _ : Fintype (GlobalMicrostate E) := Pi.instFintype
  let _ : ∀ α : K, Fintype (Microstate E α.1) := fun _ ↦ Pi.instFintype
  let p : GlobalObservable E := fun _ ↦ (Fintype.card (GlobalMicrostate E) : ℝ)⁻¹
  have hp : ProbabilityTheory.IsProbDist p := by
    refine ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
    change ∑ _ : GlobalMicrostate E, (Fintype.card (GlobalMicrostate E) : ℝ)⁻¹ = 1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have hcons := marginalFamilyGlobal_isConsistent K E hp
  have hEq : gibbsBelief K E (0 : Potential0 K E) = marginalFamilyGlobal K E p := by
    ext α x
    rw [gibbsBelief_apply, map_zero, localGibbsDist_apply, marginalFamilyGlobal_apply,
      marginalGlobal_apply]
    simp only [Pi.zero_apply, neg_zero, Real.exp_zero, mul_one]
    have hZ : localPartitionFn α.1 (0 : Observable E α.1) =
        (Fintype.card (Microstate E α.1) : ℝ) := by
      rw [localPartitionFn_def]; simp [Finset.card_univ]
    have hfib : (∑ y : GlobalMicrostate E, if restrictGlobal α.1 y = x then p y else 0) =
        (Fintype.card (Microstate E (Finset.univ \ α.1)) : ℝ) *
          (Fintype.card (GlobalMicrostate E) : ℝ)⁻¹ := by
      let S := Finset.univ.filter (fun y : GlobalMicrostate E ↦ restrictGlobal α.1 y = x)
      have hfilt : (∑ y : GlobalMicrostate E, if restrictGlobal α.1 y = x then p y else 0) =
          (S.card : ℝ) * (Fintype.card (GlobalMicrostate E) : ℝ)⁻¹ := by
        rw [← Finset.sum_filter]; simp [p, S]
      have hcard : S.card = Fintype.card (Microstate E (Finset.univ \ α.1)) := by
        have hsub : (S : Type _) ≃
            {y : Microstate E Finset.univ // restrict (Finset.subset_univ α.1) y = x} :=
          { toFun := fun y ↦ ⟨globalEquivUniv E y.1, by
              ext i; exact congrFun (Finset.mem_filter.mp y.2).2 i⟩
            invFun := fun y ↦ ⟨(globalEquivUniv E).symm y.1, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by ext i; exact congrFun y.2 i⟩⟩
            left_inv := fun y ↦ by ext i; rfl
            right_inv := fun y ↦ by ext i; rfl }
        exact (Fintype.card_coe S).symm.trans (Fintype.card_congr (hsub.trans (fiberEquiv _ x)))
      rw [hfilt, hcard]
    have hprod : Fintype.card (GlobalMicrostate E) =
        Fintype.card (Microstate E α.1) * Fintype.card (Microstate E (Finset.univ \ α.1)) := by
      have he : GlobalMicrostate E ≃ Microstate E α.1 × Microstate E (Finset.univ \ α.1) :=
        (globalEquivUniv E).trans (splitMicrostateEquiv E (Finset.subset_univ α.1))
      rw [Fintype.card_congr he, Fintype.card_prod]
    rw [hZ, hfib, hprod, Nat.cast_mul]
    have ha : (Fintype.card (Microstate E α.1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hb : (Fintype.card (Microstate E (Finset.univ \ α.1)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [ha, hb]
  simpa [hEq] using hcons

/-- Counterexample to consistency of unnormalized `gbpFluxRaw`: on `simplex1` with `E _ = Bool`,
the zero potential produces a consistent uniform belief in $\Gamma$, yet
`gbpFluxRaw simplex1 (fun _ ↦ Bool) 0 ≠ 0`. -/
theorem gbpFluxRaw_simplex1_not_isConsistentFlux :
    IsConsistentBelief simplex1 (fun _ ↦ Bool) (gibbsBelief simplex1 (fun _ ↦ Bool) 0) ∧
      ¬ IsConsistentFlux simplex1 (fun _ ↦ Bool) (gbpFluxRaw simplex1 (fun _ ↦ Bool)) := by
  refine ⟨gibbsBelief_zero_isConsistent simplex1 (fun _ ↦ Bool), fun hcon ↦ ?_⟩
  have hz : gbpFluxRaw simplex1 (fun _ ↦ Bool) 0 = 0 :=
    hcon 0 (gibbsBelief_zero_isConsistent simplex1 (fun _ ↦ Bool))
  let α : simplex1 := ⟨{0, 1}, Finset.mem_univ _⟩
  let β : simplex1 := ⟨{0}, Finset.mem_univ _⟩
  let p : Chain1 simplex1 := ⟨(α, β), by decide⟩
  let x : Microstate (fun _ : Fin 2 ↦ Bool) β.1 := fun _ ↦ false
  have hx := congrFun (congrFun hz p) x
  have hcard : Fintype.card (Microstate (fun _ : Fin 2 ↦ Bool) (p.1.1.1 \ p.1.2.1)) = 2 := by
    have hsdiff : p.1.1.1 \ p.1.2.1 = {1} := by decide
    rw [Fintype.card_pi]; simp [Fintype.card_bool, hsdiff]
  simp only [gbpFluxRaw_apply, map_zero, effGrad_apply, effEnergy_apply_eq_sum_fiber,
    Pi.zero_apply, neg_zero, Real.exp_zero, Finset.sum_const, Finset.card_univ, hcard,
    nsmul_eq_mul, mul_one, Nat.cast_ofNat, zero_sub, neg_neg, neg_eq_zero] at hx
  exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' hx

/-- Counterexample to diffusion-consistency of unnormalized `gbpFluxRaw`: on `simplex1` with
`E _ = Bool`, `div1 simplex1 _ (gbpFluxRaw simplex1 _ 0) ≠ 0` even though
`gibbsBelief simplex1 _ 0 ∈ Γ`. -/
theorem gbpFluxRaw_simplex1_not_isDiffusionConsistent :
    ¬ IsDiffusionConsistent simplex1 (fun _ ↦ Bool) (gbpFluxRaw simplex1 (fun _ ↦ Bool)) := by
  rw [isDiffusionConsistent_iff]
  push Not
  refine ⟨0, gibbsBelief_zero_isConsistent simplex1 (fun _ ↦ Bool), ?_⟩
  let α : simplex1 := ⟨{0, 1}, Finset.mem_univ _⟩
  let x : Microstate (fun _ : Fin 2 ↦ Bool) α.1 := fun _ ↦ false
  intro hdiv
  have h0 := congrFun (congrFun hdiv α) x
  rw [div1_apply, Pi.zero_apply, Pi.zero_apply] at h0
  have hin : (∑ γ : {γ : simplex1 // α.1 ⊂ γ.1},
      gbpFluxRaw simplex1 (fun _ ↦ Bool) 0 ⟨(γ.1, α), γ.2⟩ x) = 0 := by
    refine Finset.sum_eq_zero fun γ _ ↦ ?_
    exfalso
    have hcard := Finset.card_lt_card γ.2
    have hle : γ.1.1.card ≤ 2 := (Finset.card_le_univ γ.1.1).trans_eq (Fintype.card_fin 2)
    have ha : α.1.card = 2 := by decide
    omega
  have hterm : ∀ γ : {γ : simplex1 // γ.1 ⊂ α.1},
      extend γ.2.subset (gbpFluxRaw simplex1 (fun _ ↦ Bool) 0 ⟨(α, γ.1), γ.2⟩) x =
        ((γ.1.1.card : ℝ) - 2) * Real.log 2 := by
    intro γ
    have ha : α.1.card = 2 := by decide
    have hlt : γ.1.1.card ≤ 2 := (Finset.card_lt_card γ.2).le.trans_eq ha
    have hcard_sdiff : (α.1 \ γ.1.1).card = 2 - γ.1.1.card := by
      rw [Finset.card_sdiff_of_subset γ.2.subset, ha]
    have hcard_m : Fintype.card (Microstate (fun _ : Fin 2 ↦ Bool) (α.1 \ γ.1.1)) =
        2 ^ (2 - γ.1.1.card) := by
      rw [Fintype.card_pi]; simp [Fintype.card_bool, hcard_sdiff]
    simp only [extend_apply, gbpFluxRaw_apply, map_zero, effGrad_apply,
      effEnergy_apply_eq_sum_fiber, Pi.zero_apply, neg_zero, Real.exp_zero, Finset.sum_const,
      Finset.card_univ, hcard_m, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
      zero_sub, neg_neg, Nat.cast_sub hlt]
    ring
  have hout : (∑ γ : {γ : simplex1 // γ.1 ⊂ α.1},
      extend γ.2.subset (gbpFluxRaw simplex1 (fun _ ↦ Bool) 0 ⟨(α, γ.1), γ.2⟩) x) =
      -(4 : ℝ) * Real.log 2 := by
    simp_rw [hterm]
    have hsum_int : (∑ γ : {γ : simplex1 // γ.1 ⊂ α.1}, ((γ.1.1.card : ℤ) - 2)) = -4 := by
      decide
    have hcast : (∑ γ : {γ : simplex1 // γ.1 ⊂ α.1}, ((γ.1.1.card : ℝ) - 2)) = -4 := by
      have hz := congrArg (Int.cast (R := ℝ)) hsum_int
      push_cast at hz
      exact hz
    rw [← Finset.sum_mul, hcast]
  rw [hin, hout] at h0
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

end Simplex1UnnormalizedGBP

/-! ### 2. Triangle Graph & Complex: Vorob'ev Obstruction and `algBRaw` Drift -/

section TriangleExamples

/-- Pure $1$-dimensional triangle graph `{{0,1}, {1,2}, {0,2}, {0}, {1}, {2}}` on `Fin 3`. -/
def triangleGraph : Finset (Finset (Fin 3)) :=
  (Finset.univ : Finset (Finset (Fin 3))).filter fun α ↦ 0 < α.card ∧ α.card ≤ 2

/-- Simplicial $3$-cycle complex `triangleGraph ∪ {∅}` on `Fin 3`. -/
def triangleComplex : Finset (Finset (Fin 3)) :=
  (Finset.univ : Finset (Finset (Fin 3))).filter fun α ↦ α.card ≤ 2

/-- `triangleGraph` is a simple-graph complex. -/
lemma triangleGraph_isSimpleGraphComplex : IsSimpleGraphComplex triangleGraph := by
  rw [isSimpleGraphComplex_iff]
  exact fun _ hα ↦ (Finset.mem_filter.mp hα).2.2

/-- `triangleComplex` is a simplicial complex. -/
lemma triangleComplex_isSimplicialComplex : IsSimplicialComplex triangleComplex := by
  rw [isSimplicialComplex_iff]
  intro α β hα hβα
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.card_le_card hβα).trans (Finset.mem_filter.mp hα).2⟩

/-- `triangleComplex` is intersection-closed. -/
lemma triangleComplex_isInterClosed : IsInterClosed triangleComplex :=
  triangleComplex_isSimplicialComplex.isInterClosed

/-- `triangleComplex` is a simple-graph complex. -/
lemma triangleComplex_isSimpleGraphComplex : IsSimpleGraphComplex triangleComplex := by
  rw [isSimpleGraphComplex_iff]
  exact fun _ hα ↦ (Finset.mem_filter.mp hα).2

private def vorobevRat (α : triangleComplex) (x : Microstate (fun _ : Fin 3 ↦ Bool) α.1) : ℚ :=
  if α.1.card = 2 then
    if (∃ b : Bool, ∀ i : α.1, x i = b) then (1 : ℚ) / 10 else (2 : ℚ) / 5
  else if α.1.card = 1 then (1 : ℚ) / 2
  else 1

/-- Strictly positive consistent belief on `triangleComplex` with binary states, putting mass
`1/10` on agreeing edge pairs and `2/5` on disagreeing edge pairs. -/
noncomputable def vorobevBelief : Potential0 triangleComplex (fun _ : Fin 3 ↦ Bool) :=
  fun α x ↦ (vorobevRat α x : ℝ)

/-- Every entry of `vorobevBelief` is strictly positive (`≥ 1/10`). -/
lemma vorobevBelief_pos (α : triangleComplex) (x : Microstate (fun _ : Fin 3 ↦ Bool) α.1) :
    0 < vorobevBelief α x := by
  have hq : (0 : ℚ) < vorobevRat α x := by
    dsimp only [vorobevRat]
    split_ifs <;> norm_num
  exact Rat.cast_pos.mpr hq

private lemma vorobevBelief_sum_eq_one (α : triangleComplex) :
    (∑ x : Microstate (fun _ : Fin 3 ↦ Bool) α.1, vorobevBelief α x) = 1 := by
  have hle : α.1.card ≤ 2 := (Finset.mem_filter.mp α.2).2
  have hcases : α.1.card = 0 ∨ α.1.card = 1 ∨ α.1.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hemp : α.1 = ∅ := Finset.card_eq_zero.mp h0
    let x0 : Microstate (fun _ : Fin 3 ↦ Bool) α.1 :=
      fun i ↦ False.elim (Finset.notMem_empty i.1 (hemp ▸ i.2))
    have huniv : (Finset.univ : Finset (Microstate (fun _ : Fin 3 ↦ Bool) α.1)) = {x0} := by
      ext y; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext i; exact False.elim (Finset.notMem_empty i.1 (hemp ▸ i.2))
    rw [huniv, Finset.sum_singleton]
    simp [vorobevBelief, vorobevRat, h0]
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    let e : Microstate (fun _ : Fin 3 ↦ Bool) α.1 ≃ Bool :=
      { toFun := fun x ↦ x ⟨i, hi ▸ Finset.mem_singleton_self i⟩
        invFun := fun b _ ↦ b
        left_inv := fun x ↦ funext fun k ↦ by
          have hk : k.1 = i := Finset.mem_singleton.mp (hi ▸ k.2)
          exact congrArg x (Subtype.ext hk.symm)
        right_inv := fun _ ↦ rfl }
    have heq : (∑ x : Microstate (fun _ : Fin 3 ↦ Bool) α.1, vorobevBelief α x) =
        ∑ b : Bool, vorobevBelief α (e.symm b) :=
      (Fintype.sum_equiv e.symm (fun b ↦ vorobevBelief α (e.symm b))
        (fun x ↦ vorobevBelief α x) (fun _ ↦ rfl)).symm
    rw [heq, Fintype.sum_bool]
    simp [vorobevBelief, vorobevRat, h1]; norm_num
  · obtain ⟨i, j, hij, hij_eq⟩ := Finset.card_eq_two.mp h2
    have hi : i ∈ α.1 := hij_eq ▸ Finset.mem_insert_self i {j}
    have hj : j ∈ α.1 := hij_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    let e : Microstate (fun _ : Fin 3 ↦ Bool) α.1 ≃ Bool × Bool :=
      { toFun := fun x ↦ (x ⟨i, hi⟩, x ⟨j, hj⟩)
        invFun := fun p k ↦ if k.1 = i then p.1 else p.2
        left_inv := fun x ↦ funext fun k ↦ by
          have hk_mem : k.1 ∈ ({i, j} : Finset (Fin 3)) := by rw [← hij_eq]; exact k.2
          rcases Finset.mem_insert.mp hk_mem with hk | hk
          · have hsub : k = ⟨i, hi⟩ := Subtype.ext hk
            dsimp only
            rw [ite_eq_left hk, hsub]
          · have hkj : k.1 = j := Finset.mem_singleton.mp hk
            have hne : k.1 ≠ i := hkj ▸ hij.symm
            have hsub : k = ⟨j, hj⟩ := Subtype.ext hkj
            dsimp only
            rw [ite_eq_right hne, hsub]
        right_inv := fun p ↦ by ext <;> simp [hij.symm] }
    have heq : (∑ x : Microstate (fun _ : Fin 3 ↦ Bool) α.1, vorobevBelief α x) =
        ∑ p : Bool × Bool, vorobevBelief α (e.symm p) :=
      (Fintype.sum_equiv e.symm (fun p ↦ vorobevBelief α (e.symm p))
        (fun x ↦ vorobevBelief α x) (fun _ ↦ rfl)).symm
    rw [heq, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have hdiag : ∀ b : Bool, ∃ c : Bool, ∀ k : α.1, e.symm (b, b) k = c := fun b ↦
      ⟨b, fun k ↦ by dsimp [e]; split_ifs <;> rfl⟩
    have hoff : ∀ b : Bool, ¬ ∃ c : Bool, ∀ k : α.1, e.symm (b, !b) k = c := by
      rintro b ⟨c, hc⟩
      have h1 : b = c :=
        (show e.symm (b, !b) ⟨i, hi⟩ = b from ite_eq_left rfl).symm.trans (hc ⟨i, hi⟩)
      have h2' : (!b) = c :=
        (show e.symm (b, !b) ⟨j, hj⟩ = !b from ite_eq_right hij.symm).symm.trans (hc ⟨j, hj⟩)
      subst h1
      exact (Bool.not_eq_self b).mp h2'
    have hagree : ∀ b : Bool, vorobevBelief α (e.symm (b, b)) = (1 : ℝ) / 10 := by
      intro b
      dsimp only [vorobevBelief, vorobevRat]
      rw [ite_eq_left h2, ite_eq_left (hdiag b)]
      norm_num
    have hdisagree : ∀ b : Bool, vorobevBelief α (e.symm (b, !b)) = (2 : ℝ) / 5 := by
      intro b
      dsimp only [vorobevBelief, vorobevRat]
      rw [ite_eq_left h2, ite_eq_right (hoff b)]
      norm_num
    rw [hagree true, hagree false, show (true, false) = (true, !true) from rfl, hdisagree true,
      show (false, true) = (false, !false) from rfl, hdisagree false]
    norm_num

/-- `vorobevBelief` belongs to $\Gamma$: it is a consistent local probability family on the
simplicial $3$-cycle complex. -/
theorem vorobevBelief_isConsistent :
    IsConsistentBelief triangleComplex (fun _ : Fin 3 ↦ Bool) vorobevBelief := by
  rw [isConsistentBelief_iff, isBelief_iff]
  refine ⟨fun α ↦ ⟨fun x ↦ (vorobevBelief_pos α x).le, vorobevBelief_sum_eq_one α⟩,
    fun α β hβα ↦ ?_⟩
  by_cases hEq : β = α
  · subst hEq; rw [marginal_self]
  · have hα_le : α.1.card ≤ 2 := (Finset.mem_filter.mp α.2).2
    have hss : β.1 ⊂ α.1 := Finset.ssubset_iff_subset_ne.mpr ⟨hβα, fun h ↦ hEq (Subtype.ext h)⟩
    have hlt : β.1.card < α.1.card := Finset.card_lt_card hss
    by_cases hβ0 : β.1.card = 0
    · have hemp : β.1 = ∅ := Finset.card_eq_zero.mp hβ0
      ext y
      have huniv : (Finset.univ : Finset (Microstate (fun _ : Fin 3 ↦ Bool) β.1)) = {y} := by
        ext z; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        ext i; exact False.elim (Finset.notMem_empty i.1 (hemp ▸ i.2))
      have hsum : marginal hβα (vorobevBelief α) y = 1 := by
        rw [← Finset.sum_singleton (f := marginal hβα (vorobevBelief α)) y, ← huniv, sum_marginal,
          vorobevBelief_sum_eq_one α]
      rw [hsum]
      simp [vorobevBelief, vorobevRat, hβ0]
    · have hβ1 : β.1.card = 1 := by omega
      have hα2 : α.1.card = 2 := by omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hβ1
      have hsdiff_card : (α.1 \ β.1).card = 1 := by
        rw [Finset.card_sdiff_of_subset hβα, hα2, hβ1]
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hsdiff_card
      have hij : i ≠ j := by
        intro h; subst h
        have hj_mem : i ∈ α.1 \ β.1 := hj ▸ Finset.mem_singleton_self i
        exact (Finset.mem_sdiff.mp hj_mem).2 (hi ▸ Finset.mem_singleton_self i)
      ext y
      rw [marginal_eq_sum_fiber]
      let e : Microstate (fun _ : Fin 3 ↦ Bool) (α.1 \ β.1) ≃ Bool :=
        { toFun := fun z ↦ z ⟨j, hj ▸ Finset.mem_singleton_self j⟩
          invFun := fun b _ ↦ b
          left_inv := fun z ↦ funext fun k ↦ by
            have hk : k.1 = j := Finset.mem_singleton.mp (hj ▸ k.2)
            exact congrArg z (Subtype.ext hk.symm)
          right_inv := fun _ ↦ rfl }
      have heq : (∑ z : Microstate (fun _ : Fin 3 ↦ Bool) (α.1 \ β.1),
          vorobevBelief α (patchMicrostate hβα y z)) =
          ∑ b : Bool, vorobevBelief α (patchMicrostate hβα y (e.symm b)) :=
        (Fintype.sum_equiv e.symm (fun b ↦ vorobevBelief α (patchMicrostate hβα y (e.symm b)))
          (fun z ↦ vorobevBelief α (patchMicrostate hβα y z)) (fun _ ↦ rfl)).symm
      rw [heq, Fintype.sum_bool]
      let yi : Bool := y ⟨i, hi ▸ Finset.mem_singleton_self i⟩
      have hiα : i ∈ α.1 := hβα (hi ▸ Finset.mem_singleton_self i)
      have hjα : j ∈ α.1 := (Finset.mem_sdiff.mp (hj ▸ Finset.mem_singleton_self j)).1
      have hjβ : j ∉ β.1 := (Finset.mem_sdiff.mp (hj ▸ Finset.mem_singleton_self j)).2
      have hsame : ∃ c : Bool, ∀ k : α.1, patchMicrostate hβα y (e.symm yi) k = c := by
        refine ⟨yi, fun k ↦ ?_⟩
        by_cases hk : k.1 ∈ β.1
        · have hki : k.1 = i := Finset.mem_singleton.mp (hi ▸ hk)
          rw [patchMicrostate_of_mem _ _ _ hk]
          exact congrArg y (Subtype.ext hki)
        · rw [patchMicrostate_of_notMem _ _ _ hk]; rfl
      have hdiff : ¬ ∃ c : Bool, ∀ k : α.1, patchMicrostate hβα y (e.symm (!yi)) k = c := by
        rintro ⟨c, hc⟩
        have h1 := hc ⟨i, hiα⟩
        have h2' := hc ⟨j, hjα⟩
        rw [patchMicrostate_of_mem _ _ _ (hi ▸ Finset.mem_singleton_self i)] at h1
        rw [patchMicrostate_of_notMem _ _ _ hjβ] at h2'
        dsimp [e] at h2'
        change yi = c at h1
        rw [← h1] at h2'
        exact (Bool.not_eq_self yi).mp h2'
      have htrue_false :
          vorobevBelief α (patchMicrostate hβα y (e.symm true)) +
            vorobevBelief α (patchMicrostate hβα y (e.symm false)) =
          vorobevBelief α (patchMicrostate hβα y (e.symm yi)) +
            vorobevBelief α (patchMicrostate hβα y (e.symm (!yi))) := by
        cases yi
        · simp only [Bool.not_false, add_comm]
        · simp only [Bool.not_true]
      have hv1 : vorobevBelief α (patchMicrostate hβα y (e.symm yi)) = (1 : ℝ) / 10 := by
        dsimp only [vorobevBelief, vorobevRat]
        rw [ite_eq_left hα2, ite_eq_left hsame]
        norm_num
      have hv2 : vorobevBelief α (patchMicrostate hβα y (e.symm (!yi))) = (2 : ℝ) / 5 := by
        dsimp only [vorobevBelief, vorobevRat]
        rw [ite_eq_left hα2, ite_eq_right hdiff]
        norm_num
      have hvβ : vorobevBelief β y = (1 : ℝ) / 2 := by
        dsimp only [vorobevBelief, vorobevRat]
        rw [ite_eq_right (by omega : ¬ β.1.card = 2), ite_eq_left hβ1]
        norm_num
      rw [htrue_false, hv1, hv2, hvβ]
      norm_num

private lemma bool_fin3_pigeonhole (x : GlobalMicrostate (fun _ : Fin 3 ↦ Bool)) :
    x 0 = x 1 ∨ x 1 = x 2 ∨ x 0 = x 2 := by
  cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

private lemma vorobev_pair_sum {p : GlobalObservable (fun _ : Fin 3 ↦ Bool)}
    (_hp_nonneg : ∀ x, 0 ≤ p x)
    (hmarg : marginalFamilyGlobal triangleComplex (fun _ : Fin 3 ↦ Bool) p = vorobevBelief)
    {i j : Fin 3} (hij : i ≠ j) :
    (∑ x : GlobalMicrostate (fun _ : Fin 3 ↦ Bool), if x i = x j then p x else 0) =
      (1 : ℝ) / 5 := by
  let e : triangleComplex := ⟨{i, j}, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.card_pair hij ▸ le_rfl⟩⟩
  have heq := congrFun (congrArg (fun q : Potential0 triangleComplex (fun _ : Fin 3 ↦ Bool) ↦ q e)
    hmarg)
  have he_card : e.1.card = 2 := Finset.card_pair hij
  let sFalse : Microstate (fun _ : Fin 3 ↦ Bool) e.1 := fun _ ↦ false
  let sTrue : Microstate (fun _ : Fin 3 ↦ Bool) e.1 := fun _ ↦ true
  have hsF : vorobevBelief e sFalse = (1 : ℝ) / 10 := by
    have hex : ∃ b : Bool, ∀ k : e.1, sFalse k = b := ⟨false, fun _ ↦ rfl⟩
    dsimp only [vorobevBelief, vorobevRat]
    rw [ite_eq_left he_card, ite_eq_left hex]
    norm_num
  have hsT : vorobevBelief e sTrue = (1 : ℝ) / 10 := by
    have hex : ∃ b : Bool, ∀ k : e.1, sTrue k = b := ⟨true, fun _ ↦ rfl⟩
    dsimp only [vorobevBelief, vorobevRat]
    rw [ite_eq_left he_card, ite_eq_left hex]
    norm_num
  have hF := (heq sFalse).trans hsF
  have hT := (heq sTrue).trans hsT
  rw [marginalFamilyGlobal_apply, marginalGlobal_apply] at hF hT
  have hsplit : (∑ x : GlobalMicrostate (fun _ : Fin 3 ↦ Bool), if x i = x j then p x else 0) =
      (∑ x : GlobalMicrostate (fun _ : Fin 3 ↦ Bool),
        if restrictGlobal e.1 x = sFalse then p x else 0) +
      (∑ x : GlobalMicrostate (fun _ : Fin 3 ↦ Bool),
        if restrictGlobal e.1 x = sTrue then p x else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hi : i ∈ e.1 := by simp [e]
    have hj : j ∈ e.1 := by simp [e]
    by_cases hxi : x i
    · by_cases hxj : x j
      · have hFne : ¬ restrictGlobal e.1 x = sFalse := fun h ↦ by
          have := congrFun h ⟨i, hi⟩; simp [sFalse, hxi] at this
        have hTeq : restrictGlobal e.1 x = sTrue := funext fun k ↦ by
          rcases Finset.mem_insert.mp k.2 with hk | hk
          · change x k.1 = true; rw [hk, hxi]
          · change x k.1 = true; rw [Finset.mem_singleton.mp hk, hxj]
        rw [ite_eq_left (hxi.trans hxj.symm), ite_eq_right hFne, ite_eq_left hTeq, zero_add]
      · have hFne : ¬ restrictGlobal e.1 x = sFalse := fun h ↦ by
          have := congrFun h ⟨i, hi⟩; simp [sFalse, hxi] at this
        have hTne : ¬ restrictGlobal e.1 x = sTrue := fun h ↦ by
          have := congrFun h ⟨j, hj⟩; simp [sTrue, hxj] at this
        have hne : x i ≠ x j := by simp [hxi, hxj]
        rw [ite_eq_right hne, ite_eq_right hFne, ite_eq_right hTne, add_zero]
    · by_cases hxj : x j
      · have hFne : ¬ restrictGlobal e.1 x = sFalse := fun h ↦ by
          have := congrFun h ⟨j, hj⟩; simp [sFalse, hxj] at this
        have hTne : ¬ restrictGlobal e.1 x = sTrue := fun h ↦ by
          have := congrFun h ⟨i, hi⟩; simp [sTrue, hxi] at this
        have hne : x i ≠ x j := by simp [hxi, hxj]
        rw [ite_eq_right hne, ite_eq_right hFne, ite_eq_right hTne, add_zero]
      · have hFeq : restrictGlobal e.1 x = sFalse := funext fun k ↦ by
          rcases Finset.mem_insert.mp k.2 with hk | hk
          · change x k.1 = false; rw [hk]; exact Bool.eq_false_iff.mpr hxi
          · change x k.1 = false
            rw [Finset.mem_singleton.mp hk]; exact Bool.eq_false_iff.mpr hxj
        have hTne : ¬ restrictGlobal e.1 x = sTrue := fun h ↦ by
          have := congrFun h ⟨i, hi⟩; simp [sTrue, hxi] at this
        have heq_ij : x i = x j :=
          (Bool.eq_false_iff.mpr hxi).trans (Bool.eq_false_iff.mpr hxj).symm
        rw [ite_eq_left heq_ij, ite_eq_left hFeq, ite_eq_right hTne, add_zero]
  rw [hsplit, hF, hT]
  norm_num

/-- Vorob'ev's $3$-cycle obstruction: `vorobevBelief` is a strictly positive consistent belief in
$\Gamma$ that admits no global probability distribution preimage in $\Delta_\Omega$ (whereas
`range_marginalFamilyGlobal_eq_ker_diff0` yields a global signed measure preimage). -/
theorem vorobevBelief_not_exists_probDist :
    ¬ ∃ p : GlobalObservable (fun _ : Fin 3 ↦ Bool),
      ProbabilityTheory.IsProbDist p ∧
        marginalFamilyGlobal triangleComplex (fun _ : Fin 3 ↦ Bool) p = vorobevBelief := by
  rintro ⟨p, hp, hmarg⟩
  have hle : ∀ x : GlobalMicrostate (fun _ : Fin 3 ↦ Bool),
      p x ≤ (if x 0 = x 1 then p x else 0) + (if x 1 = x 2 then p x else 0) +
        (if x 0 = x 2 then p x else 0) := fun x ↦ by
    have hnn := hp.nonneg x
    have ha : 0 ≤ (if x 0 = x 1 then p x else 0) := by split_ifs <;> [exact hnn; exact le_rfl]
    have hb : 0 ≤ (if x 1 = x 2 then p x else 0) := by split_ifs <;> [exact hnn; exact le_rfl]
    have hc : 0 ≤ (if x 0 = x 2 then p x else 0) := by split_ifs <;> [exact hnn; exact le_rfl]
    rcases bool_fin3_pigeonhole x with h | h | h
    · rw [ite_eq_left (c := x 0 = x 1) h]; linarith
    · rw [ite_eq_left (c := x 1 = x 2) h]; linarith
    · rw [ite_eq_left (c := x 0 = x 2) h]; linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ ↦ hle x
  rw [hp.sum_eq_one, Finset.sum_add_distrib, Finset.sum_add_distrib,
    vorobev_pair_sum hp.nonneg hmarg (by decide : (0 : Fin 3) ≠ 1),
    vorobev_pair_sum hp.nonneg hmarg (by decide : (1 : Fin 3) ≠ 2),
    vorobev_pair_sum hp.nonneg hmarg (by decide : (0 : Fin 3) ≠ 2)] at hsum
  norm_num at hsum

private lemma betheNumber_triangleGraph (α : triangleGraph) :
    betheNumber triangleGraph α = if α.1.card = 2 then 1 else -1 := by
  have hcard : α.1.card = 1 ∨ α.1.card = 2 := by
    have hp := (Finset.mem_filter.mp α.2).2
    omega
  rcases hcard with h1 | h2
  · rw [ite_eq_right (by omega), betheNumber_graph_vertex triangleGraph_isSimpleGraphComplex h1]
    have hdeg : ∀ v : triangleGraph, v.1.card = 1 →
        (Finset.univ.filter fun e : triangleGraph ↦ v.1 ⊂ e.1).card = 2 := by decide
    rw [hdeg α h1]
    norm_num
  · rw [ite_eq_left h2, betheNumber_graph_edge triangleGraph_isSimpleGraphComplex h2]

private lemma triangleGraph_chain1_cards (p : Chain1 triangleGraph) :
    p.1.1.1.card = 2 ∧ p.1.2.1.card = 1 := by
  have h1 := (Finset.mem_filter.mp p.1.1.2).2
  have h2 := (Finset.mem_filter.mp p.1.2.2).2
  have hlt := Finset.card_lt_card p.2
  omega

private lemma algBIterRaw_triangleGraph_step {ε c : ℝ}
    {u : Potential0 triangleGraph (fun _ : Fin 3 ↦ Bool)}
    (hu : ∀ α x, zeta0 triangleGraph (fun _ : Fin 3 ↦ Bool) u α x = c) (α : triangleGraph)
    (x : Microstate (fun _ : Fin 3 ↦ Bool) α.1) :
    zeta0 triangleGraph (fun _ : Fin 3 ↦ Bool)
      (algBStepRaw triangleGraph (fun _ : Fin 3 ↦ Bool) ε u) α x =
        c - 2 * ε * Real.log 2 := by
  have hflux : ∀ p : Chain1 triangleGraph, ∀ y,
      algBFluxRaw triangleGraph (fun _ : Fin 3 ↦ Bool) u p y = -Real.log 2 := by
    intro p y
    have hc : p.1.1.1.card = 2 := (triangleGraph_chain1_cards p).1
    have hbethe : betheNumber triangleGraph p.1.1 = 1 := by simp [betheNumber_triangleGraph, hc]
    rw [algBFluxRaw_apply, hbethe, Int.cast_one, one_mul, gbpFluxRaw_apply, effGrad_apply,
      effEnergy_apply_eq_sum_fiber, hu p.1.2 y]
    have hs : (p.1.1.1 \ p.1.2.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset p.2.subset, (triangleGraph_chain1_cards p).1,
        (triangleGraph_chain1_cards p).2]
    have hcard : Fintype.card (Microstate (fun _ : Fin 3 ↦ Bool) (p.1.1.1 \ p.1.2.1)) = 2 := by
      rw [Fintype.card_pi]; simp [Fintype.card_bool, hs]
    have hsum : (∑ z : Microstate (fun _ : Fin 3 ↦ Bool) (p.1.1.1 \ p.1.2.1),
        Real.exp (-zeta0 triangleGraph (fun _ : Fin 3 ↦ Bool) u p.1.1
          (patchMicrostate p.2.subset y z))) = 2 * Real.exp (-c) := by
      simp_rw [hu]; simp [hcard]
    rw [hsum, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hdiv : ∀ β : triangleGraph, ∀ y,
      div1 triangleGraph (fun _ : Fin 3 ↦ Bool)
        (algBFluxRaw triangleGraph (fun _ : Fin 3 ↦ Bool) u) β y =
          if β.1.card = 2 then 2 * Real.log 2 else -2 * Real.log 2 := by
    intro β y
    rw [div1_apply]
    simp_rw [extend_apply, hflux]
    have hin : ∀ v : triangleGraph, v.1.card = 1 →
        (Finset.univ : Finset {α : triangleGraph // v.1 ⊂ α.1}).card = 2 := by decide
    have hout : ∀ e : triangleGraph, e.1.card = 2 →
        (Finset.univ : Finset {γ : triangleGraph // γ.1 ⊂ e.1}).card = 2 := by decide
    have hβ : β.1.card = 1 ∨ β.1.card = 2 := by
      have hp := (Finset.mem_filter.mp β.2).2; omega
    rcases hβ with h1 | h2
    · have hemp : IsEmpty {γ : triangleGraph // γ.1 ⊂ β.1} := ⟨fun γ ↦ by
        have hlt := Finset.card_lt_card γ.2
        have hpos := (Finset.mem_filter.mp γ.1.2).2.1
        omega⟩
      rw [ite_eq_right (by omega), Finset.sum_const, hin β h1, nsmul_eq_mul,
        Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      ring
    · have hemp : IsEmpty {α : triangleGraph // β.1 ⊂ α.1} := ⟨fun γ ↦ by
        have hlt := Finset.card_lt_card γ.2
        have hle := (Finset.mem_filter.mp γ.1.2).2.2
        omega⟩
      rw [ite_eq_left h2, Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_const,
        hout β h2, nsmul_eq_mul, zero_sub]
      ring
  rw [algBStepRaw_apply, eulerStep_def, map_add, map_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hu α x, zeta0_apply, Finset.sum_apply]
  have hsum_div : (∑ β : triangleGraph, (if h : β.1 ⊆ α.1 then
      extend h (div1 triangleGraph (fun _ : Fin 3 ↦ Bool)
        (algBFluxRaw triangleGraph (fun _ : Fin 3 ↦ Bool) u) β) else 0) x) =
      -2 * Real.log 2 := by
    have hsub : ∀ β : triangleGraph, (if h : β.1 ⊆ α.1 then
        extend h (div1 triangleGraph (fun _ : Fin 3 ↦ Bool)
          (algBFluxRaw triangleGraph (fun _ : Fin 3 ↦ Bool) u) β) else 0) x =
        ((if β.1 ⊆ α.1 then (if β.1.card = 2 then (2 : ℤ) else -2) else 0 : ℤ) : ℝ) *
          Real.log 2 := by
      intro β
      by_cases hβα : β.1 ⊆ α.1
      · rw [dite_eq_left hβα, extend_apply, hdiv, ite_eq_left hβα]
        split_ifs <;> simp
      · rw [dite_eq_right hβα, ite_eq_right hβα, Pi.zero_apply, Int.cast_zero, zero_mul]
    simp_rw [hsub]
    have hcoeff : ∀ α : triangleGraph, (∑ β : triangleGraph,
        if β.1 ⊆ α.1 then (if β.1.card = 2 then (2 : ℤ) else -2) else 0) = -2 := by decide
    have hz : (∑ β : triangleGraph, ((if β.1 ⊆ α.1 then
        (if β.1.card = 2 then (2 : ℤ) else -2) else 0 : ℤ) : ℝ)) = (-2 : ℝ) := by
      simpa only [Int.cast_sum, Int.cast_neg, Int.cast_ofNat] using
        congrArg (Int.cast (R := ℝ)) (hcoeff α)
    rw [← Finset.sum_mul, hz]
  rw [hsum_div]
  ring

/-- Exact closed-form unbounded potential drift of literal unnormalized Algorithm B (`algBIterRaw`)
on `triangleGraph` starting at `u = 0`:
$\zeta_0(u^{(n)})_\alpha(x_\alpha) = -2 n \varepsilon \ln 2$ for every $n \in \mathbb{N}$. -/
theorem algBIterRaw_triangleGraph_zeta0 (ε : ℝ) (n : ℕ) (α : triangleGraph)
    (x : Microstate (fun _ : Fin 3 ↦ Bool) α.1) :
    zeta0 triangleGraph (fun _ : Fin 3 ↦ Bool)
      (algBIterRaw triangleGraph (fun _ : Fin 3 ↦ Bool) ε 0 n) α x =
        -2 * (n : ℝ) * ε * Real.log 2 := by
  induction n generalizing α x with
  | zero => rw [algBIterRaw_zero, map_zero, Pi.zero_apply, Pi.zero_apply]; simp
  | succ n ih =>
    rw [algBIterRaw_succ, algBIterRaw_triangleGraph_step ih α x]
    push_cast
    ring

/-- Literal unnormalized Algorithm B (`algBRaw`) fails `IsBelief` for every step `n : ℕ` on
`triangleGraph` whenever `0 < ε`. -/
theorem algBRaw_triangleGraph_not_isBelief {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ¬ IsBelief triangleGraph (fun _ : Fin 3 ↦ Bool)
      (algBRaw triangleGraph (fun _ : Fin 3 ↦ Bool) ε 0 n) := by
  rw [isBelief_iff]
  intro hbel
  let v0 : triangleGraph := ⟨{0}, by decide⟩
  have hv0 : (∑ x : Microstate (fun _ : Fin 3 ↦ Bool) v0.1,
      algBRaw triangleGraph (fun _ : Fin 3 ↦ Bool) ε 0 n v0 x) = 1 := (hbel v0).sum_eq_one
  have hge : ∀ x : Microstate (fun _ : Fin 3 ↦ Bool) v0.1,
      1 ≤ algBRaw triangleGraph (fun _ : Fin 3 ↦ Bool) ε 0 n v0 x := by
    intro x
    rw [algBRaw_apply, algBIterRaw_triangleGraph_zeta0]
    refine Real.one_le_exp ?_
    have hlog : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have hnε : 0 ≤ (n : ℝ) * ε := mul_nonneg (Nat.cast_nonneg n) hε.le
    nlinarith
  have hcard : Fintype.card (Microstate (fun _ : Fin 3 ↦ Bool) v0.1) = 2 := by
    rw [Fintype.card_pi]; simp [Fintype.card_bool]
  have hsum_ge : (2 : ℝ) ≤ ∑ x : Microstate (fun _ : Fin 3 ↦ Bool) v0.1,
      algBRaw triangleGraph (fun _ : Fin 3 ↦ Bool) ε 0 n v0 x := by
    have h2 : (2 : ℝ) = ∑ _x : Microstate (fun _ : Fin 3 ↦ Bool) v0.1, (1 : ℝ) := by
      simp [hcard]
    rw [h2]
    exact Finset.sum_le_sum fun x _ ↦ hge x
  linarith [hε]

/-- Even on the intersection-closed simplicial complex `triangleComplex` (with `∅ ∈ K`), one step
of literal unnormalized Algorithm B (`algBRaw`) from `u = 0` with `0 < ε` yields empty-face mass
`exp (3 * ε * log 2) > 1` and fails `IsBelief`. -/
theorem algBRaw_triangleComplex_step_one_not_isBelief {ε : ℝ} (hε : 0 < ε) :
    ¬ IsBelief triangleComplex (fun _ : Fin 3 ↦ Bool)
      (algBRaw triangleComplex (fun _ : Fin 3 ↦ Bool) ε 0 1) := by
  rw [isBelief_iff]
  intro hbel
  let emp : triangleComplex := ⟨∅, by decide⟩
  have hemp_sum : (∑ x : Microstate (fun _ : Fin 3 ↦ Bool) emp.1,
      algBRaw triangleComplex (fun _ : Fin 3 ↦ Bool) ε 0 1 emp x) = 1 :=
    (hbel emp).sum_eq_one
  have hbethe : ∀ α : triangleComplex, betheNumber triangleComplex α =
      if α.1.card = 2 then 1 else if α.1.card = 1 then -1 else 1 := by
    intro α
    let f : triangleComplex → ℤ :=
      fun β ↦ if β.1.card = 2 then 1 else if β.1.card = 1 then -1 else 1
    have hsum : ∀ β : triangleComplex,
        (∑ γ : triangleComplex, if β.1 ⊆ γ.1 then f γ else 0) = 1 := by
      decide
    exact (betheNumber_unique triangleComplex hsum α).symm
  let x0 : Microstate (fun _ : Fin 3 ↦ Bool) emp.1 :=
    fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)
  have hterm : ∀ α : {α : triangleComplex // emp.1 ⊂ α.1},
      algBFluxRaw triangleComplex (fun _ : Fin 3 ↦ Bool) 0 ⟨(α.1, emp), α.2⟩ x0 =
        -((betheNumber triangleComplex α.1 : ℝ) * (α.1.1.card : ℝ)) * Real.log 2 := by
    intro α
    have hcard : Fintype.card (Microstate (fun _ : Fin 3 ↦ Bool) (α.1.1 \ emp.1)) =
        2 ^ α.1.1.card := by
      rw [Fintype.card_pi]; simp [Fintype.card_bool, emp]
    simp only [algBFluxRaw_apply, gbpFluxRaw_apply, map_zero, effGrad_apply,
      effEnergy_apply_eq_sum_fiber, Pi.zero_apply, neg_zero, Real.exp_zero, Finset.sum_const,
      Finset.card_univ, hcard, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
      zero_sub, neg_neg]
    ring
  have hzeta_emp : zeta0 triangleComplex (fun _ : Fin 3 ↦ Bool)
      (algBIterRaw triangleComplex (fun _ : Fin 3 ↦ Bool) ε 0 1) emp x0 =
      -3 * ε * Real.log 2 := by
    rw [algBIterRaw_succ, algBIterRaw_zero, algBStepRaw_apply, eulerStep_def, zero_add, map_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [zeta0_apply, Finset.sum_apply, Finset.sum_eq_single emp]
    · rw [dite_eq_left Finset.Subset.rfl, extend_self, div1_apply]
      have hemp_sub : IsEmpty {γ : triangleComplex // γ.1 ⊂ emp.1} := ⟨fun γ ↦ by
        have hlt := Finset.card_lt_card γ.2; simp [emp] at hlt⟩
      simp_rw [hterm]
      rw [Finset.univ_eq_empty (α := {γ : triangleComplex // γ.1 ⊂ emp.1}),
        Finset.sum_empty, sub_zero]
      have hcard_sum : (∑ α : {α : triangleComplex // emp.1 ⊂ α.1},
          (if α.1.1.card = 2 then (1 : ℤ) else if α.1.1.card = 1 then -1 else 1) *
            (α.1.1.card : ℤ)) = 3 := by decide
      have hcast : ((∑ α : {α : triangleComplex // emp.1 ⊂ α.1},
          (if α.1.1.card = 2 then (1 : ℤ) else if α.1.1.card = 1 then -1 else 1) *
            (α.1.1.card : ℤ) : ℤ) : ℝ) = (3 : ℤ) := congrArg Int.cast hcard_sum
      have hrew : (∑ α : {α : triangleComplex // emp.1 ⊂ α.1},
          -((betheNumber triangleComplex α.1 : ℝ) * (α.1.1.card : ℝ)) * Real.log 2) =
          -((∑ α : {α : triangleComplex // emp.1 ⊂ α.1},
            ((betheNumber triangleComplex α.1 * (α.1.1.card : ℤ) : ℤ) : ℝ)) * Real.log 2) := by
        rw [← Finset.sum_mul, ← neg_mul, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        push_cast; ring
      have hbethe_eq : (∑ α : {α : triangleComplex // emp.1 ⊂ α.1},
          ((betheNumber triangleComplex α.1 * (α.1.1.card : ℤ) : ℤ) : ℝ)) = 3 := by
        push_cast at hcast
        convert hcast using 2 with α
        rw [hbethe α.1]
        push_cast; rfl
      rw [hrew, hbethe_eq]; ring
    · intro β _ hne
      have hnot : ¬ β.1 ⊆ emp.1 := fun hsub ↦
        hne (Subtype.ext (Finset.subset_empty.mp hsub))
      rw [dite_eq_right hnot, Pi.zero_apply]
    · simp
  have hu : (Finset.univ : Finset (Microstate (fun _ : Fin 3 ↦ Bool) emp.1)) = {x0} := by
    ext y
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    ext i
    exact False.elim (Finset.notMem_empty i.1 i.2)
  rw [hu, Finset.sum_singleton, algBRaw_apply, hzeta_emp] at hemp_sum
  have hgt : 1 < Real.exp (-(-3 * ε * Real.log 2)) :=
    Real.one_lt_exp_iff.mpr (by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2), hε])
  linarith

end TriangleExamples

end Papers.arxiv_2107_12230
