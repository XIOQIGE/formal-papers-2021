module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Singh, Justin Khim, "Optimal
   Binary Classification Beyond Accuracy", arXiv:2107.01777, https://arxiv.org/abs/2107.01777.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01777.KNNDefs

/-!
# Counterexamples to $|\Sigma| \le S(n)$ in the $k$NN Variance Proof (`appendix.tex:722`)

Constructs two genuine metric-space counterexamples refuting the unconditioned claim
$|\Sigma| \le S(n)$ in `appendix.tex:722` of Singh and Khim, *Optimal Binary Classification Beyond
Accuracy* (`arXiv:2107.01777`):

1. **Arbitrary tie-breaking (`erratum_knn_shattering_arbitrary_tie_breaking`)**: on the compact
   unit interval $[0, 1]$ with $n = 7$ duplicate sample points and $k = 3$, there exists a valid
   $k$-NN ordering choice realizing all $\binom{7}{3} = 35$ triples, while $S(7) \le 29$.
2. **Deterministic distance-then-index tie-breaking
   (`erratum_knn_shattering_deterministic_tie_breaking`)**: on the explicit finite
   $\{0, 2, 3, 4\}$-valued metric space `KnnTieMetric 13` with $n = 26$ distinct sample points
   and $k = 2$, deterministic distance-then-index tie-breaking produces at least $13^2 = 169$
   distinct $2$-NN index sets while $S(26) \le 12 \cdot 13 + 2 = 158$.

## Main declarations

- `erratum_knn_shattering_arbitrary_tie_breaking`: arbitrary tie-breaking counterexample on
  `Set.Icc (0 : ℝ) 1`.
- `KnnTieMetric`, `knnTieDist`, `instMetricSpaceKnnTieMetric`,
  `erratum_knn_shattering_deterministic_tie_breaking`: deterministic distance-then-index
  tie-breaking counterexample on a finite `{0, 2, 3, 4}` metric space.

## Source correspondence

- `appendix.tex:722` (claim $|\Sigma| \le S(n)$ in the proof of `thm:unif_convergence`).

## Formalization Notes

Documents and disproves Erratum #4 (`appendix.tex:722`). Sharp repairs (`S(n)` under
ball-realizability and `S(n)^2` unconditionally under deterministic distance-then-index
tie-breaking) are proved in `KNNDefs.lean` and `KNNUniformUpper.lean`.
-/

public section

namespace Papers.arxiv_2107_01777

open Metric Set

/-! ### Counterexample 1: Arbitrary Tie-Breaking on `[0, 1]` -/

section ArbitraryTieBreaking

/-- **Erratum #4 counterexample (arbitrary tie-breaking)**: on the compact unit interval `[0, 1]`
with duplicate sample points (`n = 7, k = 3`), there is a valid $k$-NN ordering choice realizing
all $\binom{7}{3} = 35$ index triples, whereas `ballShatteringCoeff (Set.Icc (0 : ℝ) 1) 7 ≤ 29`. -/
theorem erratum_knn_shattering_arbitrary_tie_breaking :
    ∃ (xs : Fin 7 → Set.Icc (0 : ℝ) 1) (σ : Set.Icc (0 : ℝ) 1 → Equiv.Perm (Fin 7)),
      (∀ x, IsValidKNNOrdering xs x (σ x)) ∧
      ballShatteringCoeff (Set.Icc (0 : ℝ) 1) 7 ≤ 29 ∧
      (let _ := Classical.propDecidable
       (Finset.univ.filter fun I : Finset (Fin 7) =>
          ∃ x, permPrefixSet 3 (Nat.le_add_right 3 4) (σ x) = I).card = 35) ∧
      ballShatteringCoeff (Set.Icc (0 : ℝ) 1) 7 <
        (let _ := Classical.propDecidable
         (Finset.univ.filter fun I : Finset (Fin 7) =>
            ∃ x, permPrefixSet 3 (Nat.le_add_right 3 4) (σ x) = I).card) := by
  classical
  have hvc : ProbabilityTheory.HasVCDimLe (openBallClass (Set.Icc (0 : ℝ) 1)) 2 := by
    intro S hScard hshat
    let e : Fin 3 ≃o S := S.orderIsoOfFin hScard
    let a : Set.Icc (0 : ℝ) 1 := e 0
    let b : Set.Icc (0 : ℝ) 1 := e 1
    let c : Set.Icc (0 : ℝ) 1 := e 2
    have h01 : (0 : Fin 3) < 1 := by simp
    have h12 : (1 : Fin 3) < 2 := by simp
    have hab : (a : ℝ) < (b : ℝ) := e.strictMono h01
    have hbc : (b : ℝ) < (c : ℝ) := e.strictMono h12
    have hsub : ({a, c} : Set (Set.Icc (0 : ℝ) 1)) ⊆ (S : Set _) := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx'
      · exact (e 0).2
      · rw [Set.mem_singleton_iff.mp hx']; exact (e 2).2
    obtain ⟨B, hBmem, hB⟩ := hshat hsub
    obtain ⟨center, ρ, _, rfl⟩ := mem_openBallClass_iff.mp hBmem
    have haB : a ∈ Metric.ball center ρ := (hB.symm ▸ Set.mem_insert a {c}).2
    have hcB : c ∈ Metric.ball center ρ :=
      (hB.symm ▸ Set.mem_insert_of_mem a (Set.mem_singleton c)).2
    have hb_notB : b ∉ Metric.ball center ρ := by
      intro hbB
      have hb_in : b ∈ ({a, c} : Set (Set.Icc (0 : ℝ) 1)) := hB ▸ ⟨(e 1).2, hbB⟩
      rcases Set.mem_insert_iff.mp hb_in with hba | hbc'
      · exact hab.ne' (congrArg Subtype.val hba)
      · exact hbc.ne (congrArg Subtype.val (Set.mem_singleton_iff.mp hbc'))
    have ha' : |(a : ℝ) - (center : ℝ)| < ρ := by
      simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp haB
    have hc' : |(c : ℝ) - (center : ℝ)| < ρ := by
      simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp hcB
    have hb' : ρ ≤ |(b : ℝ) - (center : ℝ)| := by
      simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, not_lt] using hb_notB
    rw [abs_lt] at ha' hc'
    rcases le_total (center : ℝ) (b : ℝ) with hcb | hcb
    · rw [abs_of_nonneg (sub_nonneg.mpr hcb)] at hb'; linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hcb)] at hb'; linarith
  have hS_le : ballShatteringCoeff (Set.Icc (0 : ℝ) 1) 7 ≤ 29 := by
    rw [ballShatteringCoeff_def]
    have h1 := hvc.growthFunction_le_sum_choose 7
    have hsum : ∑ j ∈ Finset.range 3, Nat.choose 7 j = 29 := by decide
    exact h1.trans_eq hsum
  let xs : Fin 7 → Set.Icc (0 : ℝ) 1 := fun _ => ⟨0, by norm_num, by norm_num⟩
  let triples : Finset (Finset (Fin 7)) := Finset.powersetCard 3 Finset.univ
  have hcard_triples : triples.card = 35 := by
    rw [Finset.card_powersetCard, Finset.card_fin]; decide
  have hex_perm : ∀ I ∈ triples, ∃ τ : Equiv.Perm (Fin 7), permPrefixSet 3 (by omega) τ = I := by
    intro I hI
    have hIc : I.card = 3 := (Finset.mem_powersetCard.mp hI).2
    let Ic : Finset (Fin 7) := Iᶜ
    have hIcc : Ic.card = 4 := by rw [Finset.card_compl, Fintype.card_fin, hIc]
    let e₁ : Fin 3 ≃ I := (I.orderIsoOfFin hIc).toEquiv
    let e₂ : Fin 4 ≃ Ic := (Ic.orderIsoOfFin hIcc).toEquiv
    let f : Fin 7 → Fin 7 := fun j =>
      if h : j.val < 3 then (e₁ ⟨j.val, h⟩ : Fin 7) else (e₂ ⟨j.val - 3, by omega⟩ : Fin 7)
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ hEq
      dsimp only [f] at hEq
      split_ifs at hEq with h1 h2 h2
      · have := e₁.injective (Subtype.ext hEq)
        exact Fin.ext (by simpa using congrArg Fin.val this)
      · exact ((Finset.mem_compl.mp (e₂ ⟨j₂.val - 3, _⟩).2) (hEq ▸ (e₁ ⟨j₁.val, h1⟩).2)).elim
      · exact ((Finset.mem_compl.mp (e₂ ⟨j₁.val - 3, _⟩).2) (hEq.symm ▸ (e₁ ⟨j₂.val, h2⟩).2)).elim
      · have := e₂.injective (Subtype.ext hEq)
        have hval : j₁.val - 3 = j₂.val - 3 := congrArg Fin.val this
        exact Fin.ext (by omega)
    let τ : Equiv.Perm (Fin 7) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨τ, ?_⟩
    ext i
    rw [permPrefixSet_def]
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      change f (Fin.castLE (by omega) j) ∈ I
      simp [f, j.isLt]
    · intro hiI
      let j : Fin 3 := e₁.symm ⟨i, hiI⟩
      refine ⟨j, ?_⟩
      change f (Fin.castLE (by omega) j) = i
      simp [f, j, j.isLt]
  have hcard_triples_ft : Fintype.card triples = 35 := by simpa using hcard_triples
  let enum : Fin 35 ≃ triples := (Fintype.equivFinOfCardEq hcard_triples_ft).symm
  let pts : Fin 35 → Set.Icc (0 : ℝ) 1 := fun m =>
    ⟨(m.val : ℝ) / 35, by positivity, by
      rw [div_le_one (by norm_num)]; exact_mod_cast m.isLt.le⟩
  have hpts_inj : Function.Injective pts := fun m₁ m₂ h => by
    have hval : (m₁.val : ℝ) / 35 = (m₂.val : ℝ) / 35 := congrArg Subtype.val h
    have hval' : (m₁.val : ℝ) = (m₂.val : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast hval')
  choose τof hτof using hex_perm
  let σ : Set.Icc (0 : ℝ) 1 → Equiv.Perm (Fin 7) := fun x =>
    if h : ∃ m : Fin 35, pts m = x then τof (enum h.choose).1 (enum h.choose).2 else 1
  have hvalid : ∀ x, IsValidKNNOrdering xs x (σ x) := fun x =>
    (isValidKNNOrdering_def xs x (σ x)).mpr fun _ _ _ => by simp [xs]
  have himg_eq :
      (Finset.univ.filter fun I : Finset (Fin 7) =>
        ∃ x, permPrefixSet 3 (Nat.le_add_right 3 4) (σ x) = I) = triples := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, triples, Finset.mem_powersetCard,
      Finset.subset_univ]
    constructor
    · rintro ⟨x, rfl⟩; exact permPrefixSet_card 3 (Nat.le_add_right 3 4) (σ x)
    · intro hIc
      have hI : I ∈ triples := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIc⟩
      let m : Fin 35 := enum.symm ⟨I, hI⟩
      refine ⟨pts m, ?_⟩
      have hex : ∃ m' : Fin 35, pts m' = pts m := ⟨m, rfl⟩
      have hch : hex.choose = m := hpts_inj hex.choose_spec
      simp only [σ, hex, dite_true, hch]
      rw [hτof]
      simp [m]
  have hcard_eq : (let _ := Classical.propDecidable
      (Finset.univ.filter fun I : Finset (Fin 7) =>
        ∃ x, permPrefixSet 3 (Nat.le_add_right 3 4) (σ x) = I).card) = 35 := by
    convert hcard_triples using 1
    exact congrArg Finset.card himg_eq
  refine ⟨xs, σ, hvalid, hS_le, hcard_eq, ?_⟩
  rw [hcard_eq]; omega

end ArbitraryTieBreaking

/-! ### Counterexample 2: Deterministic Distance-then-Index Tie-Breaking -/

section DeterministicTieBreaking

/-- Explicit finite `{0, 2, 3, 4}`-valued metric space with `2 * m` sample points and `m ^ 2`
query points, realizing at least `m ^ 2` distinct `2`-NN sets under deterministic
distance-then-index tie-breaking while keeping
`ballShatteringCoeff (KnnTieMetric m) (2 * m) ≤ 12 * m + 2`. -/
inductive KnnTieMetric (m : ℕ) : Type
  | sample : Fin (2 * m) → KnnTieMetric m
  | query : Fin m × Fin m → KnnTieMetric m
  deriving DecidableEq

/-- Distance function on `KnnTieMetric m` taking values in `{0, 2, 3, 4}`. -/
def knnTieDist {m : ℕ} : KnnTieMetric m → KnnTieMetric m → ℝ
  | .sample x, .sample y => if x = y then 0 else 4
  | .query p, .query q => if p = q then 0 else 4
  | .sample x, .query (i, j) =>
      if x.val < m then (if j.val ≤ x.val then 3 else 4)
      else (if x.val = m + i.val then 2 else 3)
  | .query (i, j), .sample x =>
      if x.val < m then (if j.val ≤ x.val then 3 else 4)
      else (if x.val = m + i.val then 2 else 3)

theorem knnTieDist_self {m : ℕ} (u : KnnTieMetric m) : knnTieDist u u = 0 := by
  cases u <;> simp [knnTieDist]

theorem knnTieDist_comm {m : ℕ} (u v : KnnTieMetric m) :
    knnTieDist u v = knnTieDist v u := by
  cases u with
  | sample x => cases v with
    | sample y => simp [knnTieDist, eq_comm]
    | query p => rcases p with ⟨i, j⟩; rfl
  | query p => rcases p with ⟨i, j⟩; cases v with
    | sample x => rfl
    | query q => simp [knnTieDist, eq_comm]

theorem knnTieDist_bounds_of_ne {m : ℕ} {u v : KnnTieMetric m} (hne : u ≠ v) :
    2 ≤ knnTieDist u v ∧ knnTieDist u v ≤ 4 := by
  cases u with
  | sample x => cases v with
    | sample y =>
      have hxy : x ≠ y := fun h => hne (congrArg KnnTieMetric.sample h)
      simp only [knnTieDist, hxy, ↓reduceIte]; norm_num
    | query p =>
      rcases p with ⟨i, j⟩
      dsimp only [knnTieDist]; split_ifs <;> norm_num
  | query p =>
    rcases p with ⟨i, j⟩
    cases v with
    | sample x => dsimp only [knnTieDist]; split_ifs <;> norm_num
    | query q =>
      have hpq : (i, j) ≠ q := fun h => hne (congrArg KnnTieMetric.query h)
      simp only [knnTieDist, hpq, ↓reduceIte]; norm_num

theorem knnTieDist_vals {m : ℕ} (u v : KnnTieMetric m) :
    knnTieDist u v = 0 ∨ knnTieDist u v = 2 ∨ knnTieDist u v = 3 ∨ knnTieDist u v = 4 := by
  cases u with
  | sample x => cases v with
    | sample y => dsimp only [knnTieDist]; split_ifs <;> simp
    | query p => rcases p with ⟨i, j⟩; dsimp only [knnTieDist]; split_ifs <;> simp
  | query p =>
    rcases p with ⟨i, j⟩
    cases v with
    | sample x => dsimp only [knnTieDist]; split_ifs <;> simp
    | query q => dsimp only [knnTieDist]; split_ifs <;> simp

instance instMetricSpaceKnnTieMetric (m : ℕ) : MetricSpace (KnnTieMetric m) where
  dist := knnTieDist
  dist_self := knnTieDist_self
  dist_comm := knnTieDist_comm
  dist_triangle u v w := by
    by_cases huw : u = w
    · subst huw; rw [knnTieDist_self]
      have h1 : 0 ≤ knnTieDist u v := by
        by_cases h : u = v
        · subst h; simp [knnTieDist_self]
        · linarith [(knnTieDist_bounds_of_ne h).1]
      have h2 : 0 ≤ knnTieDist v u := by rw [knnTieDist_comm]; exact h1
      linarith
    · by_cases huv : u = v
      · subst huv; rw [knnTieDist_self, zero_add]
      · by_cases hvw : v = w
        · subst hvw; rw [knnTieDist_self, add_zero]
        · linarith [(knnTieDist_bounds_of_ne huw).2, (knnTieDist_bounds_of_ne huv).1,
            (knnTieDist_bounds_of_ne hvw).1]
  eq_of_dist_eq_zero {u v} h := by
    by_contra hne
    linarith [(knnTieDist_bounds_of_ne hne).1]

theorem dist_eq_knnTieDist {m : ℕ} (u v : KnnTieMetric m) :
    dist u v = knnTieDist u v := by rfl

private lemma ballShatteringCoeff_knnTieMetric_le (m : ℕ) :
    ballShatteringCoeff (KnnTieMetric m) (2 * m) ≤ 12 * m + 2 := by
  classical
  refine ballShatteringCoeff_le_iff.mpr fun z => ?_
  let F0 : Finset (Finset (Fin (2 * m))) := {∅, Finset.univ}
  let F1 : Finset (Finset (Fin (2 * m))) :=
    Finset.univ.image fun l : Fin (2 * m) => Finset.univ.filter fun t => z t = z l
  let F2 : Finset (Finset (Fin (2 * m))) :=
    Finset.univ.image fun x : Fin (2 * m) =>
      Finset.univ.filter fun t => dist (z t) (.sample x) ≤ 2
  let F3 : Finset (Finset (Fin (2 * m))) :=
    Finset.univ.image fun l : Fin (2 * m) => Finset.univ.filter fun t => dist (z t) (z l) ≤ 2
  let F4 : Finset (Finset (Fin (2 * m))) :=
    Finset.univ.image fun i : Fin m =>
      Finset.univ.filter fun t => z t = .sample ⟨m + i.val, by omega⟩
  let F5 : Finset (Finset (Fin (2 * m))) :=
    Finset.univ.image fun x : Fin (2 * m) =>
      Finset.univ.filter fun t => dist (z t) (.sample x) ≤ 3
  let F6 : Finset (Finset (Fin (2 * m))) :=
    Finset.univ.image fun l : Fin (2 * m) => Finset.univ.filter fun t => dist (z t) (z l) ≤ 3
  let F7 : Finset (Finset (Fin (2 * m))) :=
    Finset.univ.image fun j : Fin m =>
      Finset.univ.filter fun t => ∃ x : Fin (2 * m), z t = .sample x ∧ j.val ≤ x.val
  let U := F0 ∪ F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5 ∪ F6 ∪ F7
  have hsub : ProbabilityTheory.tupleTrace (openBallClass (KnnTieMetric m)) z ⊆ U := by
    intro s hs
    obtain ⟨B, hBmem, hiff⟩ := ProbabilityTheory.mem_tupleTrace_iff.mp hs
    obtain ⟨c, ρ, _, rfl⟩ := mem_openBallClass_iff.mp hBmem
    have hs_eq : s = Finset.univ.filter fun t : Fin (2 * m) => dist (z t) c < ρ := by
      ext t; simpa [Metric.mem_ball] using hiff t
    rw [hs_eq]
    by_cases hρ0 : ρ ≤ 0
    · have hemp : (Finset.univ.filter fun t : Fin (2 * m) => dist (z t) c < ρ) = ∅ := by
        ext t; simp [not_lt.mpr (hρ0.trans dist_nonneg)]
      rw [hemp]; simp [U, F0]
    · push Not at hρ0
      by_cases hρ2 : ρ ≤ 2
      · have hsing : (Finset.univ.filter fun t : Fin (2 * m) => dist (z t) c < ρ) =
            Finset.univ.filter fun t : Fin (2 * m) => z t = c := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hlt; by_contra hne
            have h2 := (knnTieDist_bounds_of_ne hne).1
            rw [← dist_eq_knnTieDist] at h2; linarith
          · rintro rfl; simpa using hρ0
        rw [hsing]
        by_cases hmem : ∃ l : Fin (2 * m), z l = c
        · rcases hmem with ⟨l, rfl⟩
          have : (Finset.univ.filter fun t : Fin (2 * m) => z t = z l) ∈ F1 :=
            Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
          simp [U, this]
        · have hemp : (Finset.univ.filter fun t : Fin (2 * m) => z t = c) = ∅ := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            exact fun h => hmem ⟨t, h⟩
          rw [hemp]; simp [U, F0]
      · push Not at hρ2
        by_cases hρ3 : ρ ≤ 3
        · have hle2 : (Finset.univ.filter fun t : Fin (2 * m) => dist (z t) c < ρ) =
              Finset.univ.filter fun t : Fin (2 * m) => dist (z t) c ≤ 2 := by
            ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases knnTieDist_vals (z t) c with h | h | h | h <;>
              (rw [dist_eq_knnTieDist, h]; constructor <;> intro <;> linarith)
          rw [hle2]
          cases c with
          | sample x =>
            have : (Finset.univ.filter fun t => dist (z t) (.sample x) ≤ 2) ∈ F2 :=
              Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
            simp [U, this]
          | query p =>
            by_cases hmem : ∃ l : Fin (2 * m), z l = .query p
            · rcases hmem with ⟨l, hl⟩
              rw [← hl]
              have : (Finset.univ.filter fun t => dist (z t) (z l) ≤ 2) ∈ F3 :=
                Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
              simp [U, this]
            · rcases p with ⟨i, j⟩
              have heq4 : (Finset.univ.filter fun t => dist (z t) (.query (i, j)) ≤ 2) =
                  Finset.univ.filter fun t => z t = .sample ⟨m + i.val, by omega⟩ := by
                ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                cases hzt : z t with
                | sample x =>
                  rw [dist_eq_knnTieDist]
                  simp only [knnTieDist, KnnTieMetric.sample.injEq, Fin.ext_iff]
                  split_ifs with h1 h2 h3 <;> constructor <;> intro h <;> first | linarith | omega
                | query q =>
                  have hne : q ≠ (i, j) := fun h => hmem ⟨t, h ▸ hzt⟩
                  rw [dist_eq_knnTieDist]
                  simp [knnTieDist, hne]; norm_num
              rw [heq4]
              have : (Finset.univ.filter fun t => z t = .sample ⟨m + i.val, by omega⟩) ∈ F4 :=
                Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
              simp [U, this]
        · push Not at hρ3
          by_cases hρ4 : ρ ≤ 4
          · have hle3 : (Finset.univ.filter fun t : Fin (2 * m) => dist (z t) c < ρ) =
                Finset.univ.filter fun t : Fin (2 * m) => dist (z t) c ≤ 3 := by
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases knnTieDist_vals (z t) c with h | h | h | h <;>
                (rw [dist_eq_knnTieDist, h]; constructor <;> intro <;> linarith)
            rw [hle3]
            cases c with
            | sample x =>
              have : (Finset.univ.filter fun t => dist (z t) (.sample x) ≤ 3) ∈ F5 :=
                Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
              simp [U, this]
            | query p =>
              by_cases hmem : ∃ l : Fin (2 * m), z l = .query p
              · rcases hmem with ⟨l, hl⟩
                rw [← hl]
                have : (Finset.univ.filter fun t => dist (z t) (z l) ≤ 3) ∈ F6 :=
                  Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩
                simp [U, this]
              · rcases p with ⟨i, j⟩
                have heq7 : (Finset.univ.filter fun t => dist (z t) (.query (i, j)) ≤ 3) =
                    Finset.univ.filter fun t =>
                      ∃ x : Fin (2 * m), z t = .sample x ∧ j.val ≤ x.val := by
                  ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  cases hzt : z t with
                  | sample x =>
                    rw [dist_eq_knnTieDist]
                    simp only [knnTieDist, KnnTieMetric.sample.injEq, exists_eq_left']
                    split_ifs with h1 h2 h3 <;> constructor <;> intro h <;>
                      first | linarith | omega
                  | query q =>
                    have hne : q ≠ (i, j) := fun h => hmem ⟨t, h ▸ hzt⟩
                    rw [dist_eq_knnTieDist]
                    simp [knnTieDist, hne]; norm_num
                rw [heq7]
                have : (Finset.univ.filter fun t =>
                    ∃ x : Fin (2 * m), z t = .sample x ∧ j.val ≤ x.val) ∈ F7 :=
                  Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
                simp [U, this]
          · push Not at hρ4
            have hall : (Finset.univ.filter fun t : Fin (2 * m) => dist (z t) c < ρ) =
                Finset.univ := by
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              rcases knnTieDist_vals (z t) c with h | h | h | h <;>
                (rw [dist_eq_knnTieDist, h]; linarith)
            rw [hall]; simp [U, F0]
  have hU_card : U.card ≤ 12 * m + 2 := by
    have h0 : F0.card ≤ 2 := Finset.card_le_two
    have h1 : F1.card ≤ 2 * m := Finset.card_image_le.trans_eq (by simp)
    have h2 : F2.card ≤ 2 * m := Finset.card_image_le.trans_eq (by simp)
    have h3 : F3.card ≤ 2 * m := Finset.card_image_le.trans_eq (by simp)
    have h4 : F4.card ≤ m := Finset.card_image_le.trans_eq (by simp)
    have h5 : F5.card ≤ 2 * m := Finset.card_image_le.trans_eq (by simp)
    have h6 : F6.card ≤ 2 * m := Finset.card_image_le.trans_eq (by simp)
    have h7 : F7.card ≤ m := Finset.card_image_le.trans_eq (by simp)
    have hle1 := Finset.card_union_le (F0 ∪ F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5 ∪ F6) F7
    have hle2 := Finset.card_union_le (F0 ∪ F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5) F6
    have hle3 := Finset.card_union_le (F0 ∪ F1 ∪ F2 ∪ F3 ∪ F4) F5
    have hle4 := Finset.card_union_le (F0 ∪ F1 ∪ F2 ∪ F3) F4
    have hle5 := Finset.card_union_le (F0 ∪ F1 ∪ F2) F3
    have hle6 := Finset.card_union_le (F0 ∪ F1) F2
    have hle7 := Finset.card_union_le F0 F1
    change (F0 ∪ F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5 ∪ F6 ∪ F7).card ≤ 12 * m + 2
    omega
  exact (Finset.card_le_card hsub).trans hU_card

/-- **Erratum #4 counterexample (deterministic distance-then-index tie-breaking)**: on the
explicit finite metric space `KnnTieMetric 13` with `n = 26, k = 2`, deterministic
distance-then-index tie-breaking produces at least `169` distinct `2`-NN sets while
`ballShatteringCoeff (KnnTieMetric 13) 26 ≤ 158`. -/
theorem erratum_knn_shattering_deterministic_tie_breaking :
    let xs : Fin 26 → KnnTieMetric 13 := @KnnTieMetric.sample 13
    ballShatteringCoeff (KnnTieMetric 13) 26 ≤ 158 ∧
    169 ≤ (knnImage 2 (by decide) xs).card ∧
    ballShatteringCoeff (KnnTieMetric 13) 26 < (knnImage 2 (by decide) xs).card := by
  intro xs
  have hS : ballShatteringCoeff (KnnTieMetric 13) 26 ≤ 158 := by
    simpa using ballShatteringCoeff_knnTieMetric_le 13
  let pairOf : Fin 13 × Fin 13 → Finset (Fin 26) := fun p =>
    {⟨13 + p.1.val, by omega⟩, ⟨p.2.val, by omega⟩}
  have hpair_knn : ∀ p : Fin 13 × Fin 13,
      knnSet 2 (by decide) xs (.query p) = pairOf p := by
    rintro ⟨i, j⟩
    let q : KnnTieMetric 13 := .query (i, j)
    let a : Fin 26 := ⟨13 + i.val, by omega⟩
    let b : Fin 26 := ⟨j.val, by omega⟩
    have hda : dist (xs a) q = 2 := by
      rw [dist_eq_knnTieDist]
      simp [xs, q, knnTieDist, a, show ¬ 13 + i.val < 13 by omega]
    have hdb : dist (xs b) q = 3 := by
      rw [dist_eq_knnTieDist]
      simp [xs, q, knnTieDist, b, j.isLt]
    have hgt2 : ∀ t : Fin 26, t ≠ a → 3 ≤ dist (xs t) q := by
      intro t hta
      rw [dist_eq_knnTieDist]
      dsimp only [xs, q, knnTieDist]
      split_ifs with h1 h2 h3
      · norm_num
      · norm_num
      · exfalso; exact hta (Fin.ext h3)
      · norm_num
    have hp0 : knnPerm xs q ⟨0, by decide⟩ = a := by
      by_contra hne
      have h3 := hgt2 (knnPerm xs q ⟨0, by decide⟩) hne
      have h0le : (⟨0, by decide⟩ : Fin 26) ≤ (knnPerm xs q).symm a := Fin.zero_le _
      have hmono := knnPerm_mono xs q h0le
      simp only [Equiv.apply_symm_apply, hda] at hmono
      linarith
    have hsymm_a : (knnPerm xs q).symm a = ⟨0, by decide⟩ :=
      (knnPerm xs q).symm_apply_eq.mpr hp0.symm
    have hsymm_b_pos : (⟨0, by decide⟩ : Fin 26) < (knnPerm xs q).symm b := by
      change 0 < ((knnPerm xs q).symm b).val
      by_contra h0
      have hval0 : ((knnPerm xs q).symm b).val = 0 := by omega
      have hb0 : (knnPerm xs q).symm b = ⟨0, by decide⟩ := Fin.ext hval0
      have hab : a = b := (knnPerm xs q).symm.injective (hsymm_a.trans hb0.symm)
      have hval : 13 + i.val = j.val := congrArg Fin.val hab
      omega
    have hp1 : knnPerm xs q ⟨1, by decide⟩ = b := by
      by_contra hne
      set t := knnPerm xs q ⟨1, by decide⟩ with ht_def
      have hta : t ≠ a := fun h => by
        have := (knnPerm xs q).injective (h.trans hp0.symm)
        exact absurd (congrArg Fin.val this) (by decide)
      have hdt_ge : 3 ≤ dist (xs t) q := hgt2 t hta
      have h1_lt_b : (⟨1, by decide⟩ : Fin 26) < (knnPerm xs q).symm b := by
        have hne1 : (⟨1, by decide⟩ : Fin 26) ≠ (knnPerm xs q).symm b := fun h =>
          hne (by rw [ht_def, h, Equiv.apply_symm_apply])
        have hpos : 0 < ((knnPerm xs q).symm b).val := hsymm_b_pos
        change 1 < ((knnPerm xs q).symm b).val
        have : 1 ≠ ((knnPerm xs q).symm b).val := fun h => hne1 (Fin.ext h)
        omega
      have hdt_le : dist (xs t) q ≤ 3 := by
        have hmono := knnPerm_mono xs q h1_lt_b.le
        rw [← ht_def, Equiv.apply_symm_apply, hdb] at hmono
        exact hmono
      have hdt3 : dist (xs t) q = 3 := le_antisymm hdt_le hdt_ge
      have htie_eq : dist (xs (knnPerm xs q ⟨1, by decide⟩)) q =
          dist (xs (knnPerm xs q ((knnPerm xs q).symm b))) q := by
        rw [← ht_def, Equiv.apply_symm_apply, hdt3, hdb]
      have htie := knnPerm_tie_lt xs q htie_eq h1_lt_b
      rw [← ht_def, Equiv.apply_symm_apply] at htie
      have htb : t.val < j.val := htie
      have hlt13 : t.val < 13 := htb.trans j.isLt
      have hdt4 : dist (xs t) q = 4 := by
        rw [dist_eq_knnTieDist]
        simp [xs, q, knnTieDist, hlt13, show ¬ j.val ≤ t.val by omega]
      linarith
    ext t
    rw [mem_knnSet_iff]
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hlt
      change ((knnPerm xs q).symm t).val < 2 at hlt
      have hv : ((knnPerm xs q).symm t).val = 0 ∨ ((knnPerm xs q).symm t).val = 1 := by omega
      rcases hv with h0 | h1
      · left
        exact (knnPerm xs q).symm.injective ((Fin.ext h0).trans hsymm_a.symm)
      · right
        have h1' : (knnPerm xs q).symm t = ⟨1, by decide⟩ := Fin.ext h1
        rw [← Equiv.apply_symm_apply (knnPerm xs q) t, h1', hp1]
    · rintro (rfl | rfl)
      · change ((knnPerm xs q).symm a).val < 2
        rw [hsymm_a]; decide
      · change ((knnPerm xs q).symm b).val < 2
        have : (knnPerm xs q).symm b = ⟨1, by decide⟩ :=
          (knnPerm xs q).symm_apply_eq.mpr hp1.symm
        rw [this]; decide
  have hinj : Function.Injective pairOf := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
    have h1 : (⟨13 + i₁.val, by omega⟩ : Fin 26) ∈ pairOf (i₂, j₂) := by
      rw [← hEq]; simp [pairOf]
    have h2 : (⟨j₁.val, by omega⟩ : Fin 26) ∈ pairOf (i₂, j₂) := by
      rw [← hEq]; simp [pairOf]
    simp only [pairOf, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1 h2
    have hi₁ : i₁.val < 13 := i₁.isLt
    have hj₁ : j₁.val < 13 := j₁.isLt
    have hi₂ : i₂.val < 13 := i₂.isLt
    have hj₂ : j₂.val < 13 := j₂.isLt
    change 13 + i₁.val = 13 + i₂.val ∨ 13 + i₁.val = j₂.val at h1
    change j₁.val = 13 + i₂.val ∨ j₁.val = j₂.val at h2
    have hi : i₁ = i₂ := Fin.ext (by omega)
    have hj : j₁ = j₂ := Fin.ext (by omega)
    exact Prod.ext hi hj
  have hsub : (Finset.univ.image pairOf) ⊆ knnImage 2 (by decide) xs := by
    intro I hI
    rcases Finset.mem_image.mp hI with ⟨p, _, rfl⟩
    exact (mem_knnImage_iff (by decide) xs _).mpr ⟨.query p, hpair_knn p⟩
  have h169 : 169 ≤ (knnImage 2 (by decide) xs).card := by
    have hcard_prod : (Finset.univ.image pairOf).card = 169 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
    exact hcard_prod ▸ Finset.card_le_card hsub
  exact ⟨hS, h169, by omega⟩

end DeterministicTieBreaking

end Papers.arxiv_2107_01777
