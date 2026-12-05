module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Jia, Michael Mislove, Vladimir
   Zamdzhiev, "The Central Valuations Monad", arXiv:2111.10873,
   https://arxiv.org/abs/2111.10873, DOI: https://doi.org/10.4230/LIPIcs.CALCO.2021.18. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10873.ChoquetIntegral

/-!
# Additivity of the Choquet Integral, Kleisli Extension, and the Disintegration Formula

This module establishes additivity and positive homogeneity of the Choquet integral, constructs the
Kleisli extension $f^\dagger : \mathcal{V}C \to \mathcal{V}D$ of a Scott-continuous map
$f : C \to \mathcal{V}D$, and proves the Goubault-Larrecq–Jia–Théron disintegration formula and the
Kleisli monad laws for the valuations monad $\mathcal{V}$, following Section 1 and Section 2 of
Xiaodong Jia, Michael Mislove, and Vladimir Zamdzhiev, *The Central Valuations Monad*
(`arXiv:2111.10873v1`):

- **Smiley–Horn–Tarski threshold chains and Choquet additivity**: for any finite list of open sets
  $L : \mathrm{List}(\mathcal{O}X)$, the threshold open sets $W_k(L) = \{x \in X \mid k + 1 \le
  \sum_{U \in L} \mathbf{1}_U(x)\}$ form a decreasing chain in $\mathcal{O}X$ satisfying
  $\sum_{k < |L|} \nu(W_k(L)) = \sum_{U \in L} \nu(U)$ (`sum_thresholdOpen_eq_sum_map`). Combined
  with lower Riemann sum approximations, this proves midpoint linearity
  (`choquetIntegral_midpoint`), positive homogeneity (`choquetIntegral_smul`), binary additivity
  (`choquetIntegral_add`, `dcpoIntegral_add`), and finite-sum additivity
  (`choquetIntegral_finset_sum`, `dcpoIntegral_finset_sum`).
- **Kleisli extension $f^\dagger$**: for a Scott-continuous map $f : C \to \mathcal{V}D$, the
  Kleisli extension $f^\dagger(\mu)(U) = \int_{x \in C} f(x)(U)\, d\mu$ (`kleisli`) defines a
  subprobability valuation on $D$, is Scott-continuous in $\mu$ (`scottContinuous_kleisli`), and
  recovers the functorial action via $\mathcal{V}(g) = (\eta_E \circ g)^\dagger$
  (`map_eq_kleisli_unit_comp`).
- **Disintegration formula** (`dcpoIntegral_kleisli`, Section 2, Theorem 2, lines 164–169, citing
  Lemma 3.1(iii) of Goubault-Larrecq–Jia–Théron 2021): for any Scott-continuous
  $f : C \to \mathcal{V}D$, valuation $\mu \in \mathcal{V}C$, and Scott-continuous
  $g : D \to [0, 1]$,
  $$\int_{x \in D} g(x)\, d(f^\dagger(\mu)) = \int_{t \in C} \int_{x \in D} g(x)\, df(t)\, d\mu.$$
- **Monad laws for $\mathcal{V}$**: left unit (`kleisli_unit_right`), right unit
  (`kleisli_unit_left`), and associativity (`kleisli_comp`).

## Main declarations

- `Papers.arxiv_2111_10873.thresholdOpen`,
  `Papers.arxiv_2111_10873.sum_thresholdOpen_eq_sum_map`: symmetric threshold open sets and the
  telescoping modularity sum identity.
- `Papers.arxiv_2111_10873.choquetIntegral_midpoint`,
  `Papers.arxiv_2111_10873.choquetIntegral_smul`,
  `Papers.arxiv_2111_10873.choquetIntegral_add`,
  `Papers.arxiv_2111_10873.choquetIntegral_finset_sum`: linearity and finite additivity of the
  Choquet integral.
- `Papers.arxiv_2111_10873.kleisli`, `Papers.arxiv_2111_10873.scottContinuous_kleisli`,
  `Papers.arxiv_2111_10873.map_eq_kleisli_unit_comp`: the Kleisli extension $f^\dagger$ on
  $\mathcal{V}$ and its relation to the functorial map $\mathcal{V}(g)$.
- `Papers.arxiv_2111_10873.dcpoIntegral_kleisli`: the disintegration formula
  $\int_{x \in D} g(x)\, d(f^\dagger(\mu)) = \int_{t \in C} \int_{x \in D} g(x)\, df(t)\, d\mu$.
- `Papers.arxiv_2111_10873.kleisli_unit_right`,
  `Papers.arxiv_2111_10873.kleisli_unit_left`,
  `Papers.arxiv_2111_10873.kleisli_comp`: Kleisli monad laws for $\mathcal{V}$.

## Source correspondence

- `Cental-valuations.tex`:
  - Section 1, lines 123–124: Kleisli extension $f^\dagger(\nu)(U) = \int_{x \in D} f(x)(U)\, d\nu$
    and $\mathcal{V}(g) \defeq (\eta_E \circ g)^\dagger$.
  - Section 2, Theorem 2, lines 164–170: the disintegration formula
    $\int_{x \in D} g(x)\, d(f^\dagger(\mu)) = \int_{t \in C} \int_{x \in D} g(x)\, df(t)\, d\mu$
    and the monad operations of $\mathcal{V}$.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter TopologicalSpace MeasureTheory
open scoped Topology unitInterval

namespace Papers.arxiv_2111_10873

/-! ### Smiley–Horn–Tarski Threshold Chains and Additivity of the Choquet Integral -/

section ThresholdChainsAndAdditivity

variable {X : Type*} [TopologicalSpace X]
variable {D : Type*} [Preorder D]

/-- Number of open sets in a list `L : List (Opens X)` containing a point `x : X`. -/
noncomputable def sumIndOpens (L : List (Opens X)) (x : X) : ℕ :=
  match L with
  | [] => 0
  | U :: L' => (by classical exact if x ∈ U then 1 else 0) + sumIndOpens L' x

@[simp]
theorem sumIndOpens_nil (x : X) : sumIndOpens ([] : List (Opens X)) x = 0 :=
  rfl

theorem sumIndOpens_cons (U : Opens X) (L : List (Opens X)) (x : X) :
    sumIndOpens (U :: L) x =
      (by classical exact if x ∈ U then 1 else 0) + sumIndOpens L x :=
  rfl

/-- `sumIndOpens` is additive under list concatenation `++`. -/
@[simp]
theorem sumIndOpens_append (L₁ L₂ : List (Opens X)) (x : X) :
    sumIndOpens (L₁ ++ L₂) x = sumIndOpens L₁ x + sumIndOpens L₂ x := by
  induction L₁ with
  | nil => simp
  | cons U L₁ ih =>
    simp only [List.cons_append, sumIndOpens_cons, ih]
    omega

/-- `sumIndOpens L x` is bounded by `L.length`. -/
theorem sumIndOpens_le_length (L : List (Opens X)) (x : X) :
    sumIndOpens L x ≤ L.length := by
  induction L with
  | nil => simp
  | cons U L ih =>
    rw [List.length_cons, sumIndOpens_cons]
    classical
    by_cases hx : x ∈ U <;> simp [hx] <;> omega

/-- If `x ∈ U` for every `U ∈ L`, then `sumIndOpens L x = L.length`. -/
theorem sumIndOpens_eq_length_of_forall {L : List (Opens X)} {x : X}
    (h : ∀ U ∈ L, x ∈ U) : sumIndOpens L x = L.length := by
  induction L with
  | nil => rfl
  | cons U L ih =>
    rw [List.length_cons, sumIndOpens_cons]
    have hxU : x ∈ U := h U List.mem_cons_self
    have hL : sumIndOpens L x = L.length := ih fun V hV ↦ h V (List.mem_cons_of_mem U hV)
    classical
    simp [hxU, hL, add_comm]

/-- The `k`-th symmetric threshold open set $W_k(L) = \{x \in X \mid k + 1 \le
\mathrm{sumIndOpens}(L, x)\}$ of a list `L : List (Opens X)`. -/
def thresholdOpen : List (Opens X) → ℕ → Opens X
  | [], _ => ⊥
  | U :: L, 0 => U ⊔ thresholdOpen L 0
  | U :: L, k + 1 => (U ⊓ thresholdOpen L k) ⊔ thresholdOpen L (k + 1)

@[simp]
theorem thresholdOpen_nil (k : ℕ) : thresholdOpen ([] : List (Opens X)) k = ⊥ :=
  rfl

@[simp]
theorem thresholdOpen_cons_zero (U : Opens X) (L : List (Opens X)) :
    thresholdOpen (U :: L) 0 = U ⊔ thresholdOpen L 0 :=
  rfl

@[simp]
theorem thresholdOpen_cons_succ (U : Opens X) (L : List (Opens X)) (k : ℕ) :
    thresholdOpen (U :: L) (k + 1) = (U ⊓ thresholdOpen L k) ⊔ thresholdOpen L (k + 1) :=
  rfl

/-- For `k ≥ L.length`, `thresholdOpen L k = ⊥`. -/
theorem thresholdOpen_eq_bot_of_le (L : List (Opens X)) :
    ∀ {k : ℕ}, L.length ≤ k → thresholdOpen L k = ⊥ := by
  induction L with
  | nil =>
    intro k _
    rfl
  | cons U L ih =>
    intro k hk
    cases k with
    | zero =>
      simp at hk
    | succ m =>
      have hm : L.length ≤ m := Nat.le_of_succ_le_succ hk
      rw [thresholdOpen_cons_succ, ih hm, ih (Nat.le_succ_of_le hm), inf_bot_eq, bot_sup_eq]

/-- The threshold open sets form a decreasing chain: `thresholdOpen L (k + 1) ≤ thresholdOpen L k`.
-/
theorem thresholdOpen_succ_le (L : List (Opens X)) :
    ∀ k : ℕ, thresholdOpen L (k + 1) ≤ thresholdOpen L k := by
  induction L with
  | nil =>
    intro k
    exact le_rfl
  | cons U L ih =>
    intro k
    cases k with
    | zero =>
      rw [thresholdOpen_cons_succ, thresholdOpen_cons_zero]
      exact sup_le_sup inf_le_left (ih 0)
    | succ m =>
      rw [thresholdOpen_cons_succ, thresholdOpen_cons_succ]
      exact sup_le_sup (inf_le_inf_left U (ih m)) (ih (m + 1))

/-- Pointwise membership characterization of `thresholdOpen L k`:
`x ∈ thresholdOpen L k ↔ k + 1 ≤ sumIndOpens L x`. -/
theorem mem_thresholdOpen_iff (L : List (Opens X)) :
    ∀ (k : ℕ) (x : X), x ∈ thresholdOpen L k ↔ k + 1 ≤ sumIndOpens L x := by
  induction L with
  | nil =>
    intro k x
    simp
  | cons U L ih =>
    intro k x
    classical
    cases k with
    | zero =>
      change x ∈ U ∨ x ∈ thresholdOpen L 0 ↔
        1 ≤ (if x ∈ U then 1 else 0) + sumIndOpens L x
      rw [ih 0 x]
      by_cases hx : x ∈ U <;> simp [hx]
    | succ m =>
      change (x ∈ U ∧ x ∈ thresholdOpen L m) ∨ x ∈ thresholdOpen L (m + 1) ↔
        m + 2 ≤ (if x ∈ U then 1 else 0) + sumIndOpens L x
      rw [ih m x, ih (m + 1) x]
      by_cases hx : x ∈ U <;> simp [hx] <;> omega

/-- **Smiley–Horn–Tarski Threshold Modularity Identity**: for any valuation `ν` on `X` and any
finite list `L : List (Opens X)`, the sum of `ν (thresholdOpen L k)` over `k < L.length` equals
the sum of `ν U` for `U ∈ L`. -/
theorem sum_thresholdOpen_eq_sum_map (ν : Valuation X) (L : List (Opens X)) :
    ∑ k ∈ Finset.range L.length, (ν (thresholdOpen L k) : ℝ) =
      (L.map (fun U : Opens X ↦ (ν U : ℝ))).sum := by
  induction L with
  | nil =>
    simp
  | cons U L ih =>
    rw [List.length_cons, List.map_cons, List.sum_cons, ← ih]
    have hstep :
        ∀ k : ℕ,
          (ν (thresholdOpen (U :: L) (k + 1)) : ℝ) =
            (ν (thresholdOpen L (k + 1)) : ℝ) +
              (ν (U ⊓ thresholdOpen L k) : ℝ) -
              (ν (U ⊓ thresholdOpen L (k + 1)) : ℝ) := by
      intro k
      have hmod := ν.modular (U ⊓ thresholdOpen L k) (thresholdOpen L (k + 1))
      have hinf :
          (U ⊓ thresholdOpen L k) ⊓ thresholdOpen L (k + 1) = U ⊓ thresholdOpen L (k + 1) := by
        rw [inf_assoc, inf_eq_right.mpr (thresholdOpen_succ_le L k)]
      rw [← thresholdOpen_cons_succ, hinf] at hmod
      linarith
    have hzero :
        (ν (thresholdOpen (U :: L) 0) : ℝ) =
          (ν U : ℝ) + (ν (thresholdOpen L 0) : ℝ) - (ν (U ⊓ thresholdOpen L 0) : ℝ) := by
      have hmod := ν.modular U (thresholdOpen L 0)
      rw [← thresholdOpen_cons_zero] at hmod
      linarith
    rw [Finset.sum_range_succ', hzero]
    have hsum_step :
        ∑ k ∈ Finset.range L.length, (ν (thresholdOpen (U :: L) (k + 1)) : ℝ) =
          (∑ k ∈ Finset.range L.length, (ν (thresholdOpen L (k + 1)) : ℝ)) +
            (∑ k ∈ Finset.range L.length,
              ((ν (U ⊓ thresholdOpen L k) : ℝ) - (ν (U ⊓ thresholdOpen L (k + 1)) : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hstep k]
      ring
    rw [hsum_step]
    let g : ℕ → ℝ := fun k ↦ (ν (U ⊓ thresholdOpen L k) : ℝ)
    have htel : ∑ k ∈ Finset.range L.length, (g k - g (k + 1)) = g 0 - g L.length :=
      Finset.sum_range_sub' g L.length
    have hgN : g L.length = 0 := by
      dsimp [g]
      rw [thresholdOpen_eq_bot_of_le L le_rfl, inf_bot_eq, ν.apply_bot, Set.Icc.coe_zero]
    have hshift :
        (ν (thresholdOpen L 0) : ℝ) +
          ∑ k ∈ Finset.range L.length, (ν (thresholdOpen L (k + 1)) : ℝ) =
          ∑ k ∈ Finset.range L.length, (ν (thresholdOpen L k) : ℝ) := by
      have h1 := (Finset.sum_range_succ' (fun k ↦ (ν (thresholdOpen L k) : ℝ)) L.length).symm
      have h2 := Finset.sum_range_succ (fun k ↦ (ν (thresholdOpen L k) : ℝ)) L.length
      have hbot : (ν (thresholdOpen L L.length) : ℝ) = 0 := by
        rw [thresholdOpen_eq_bot_of_le L le_rfl, ν.apply_bot, Set.Icc.coe_zero]
      linarith
    change (∑ k ∈ Finset.range L.length, (ν (thresholdOpen L (k + 1)) : ℝ)) +
        (∑ k ∈ Finset.range L.length, (g k - g (k + 1))) +
        ((ν U : ℝ) + (ν (thresholdOpen L 0) : ℝ) - g 0) =
      (ν U : ℝ) + ∑ k ∈ Finset.range L.length, (ν (thresholdOpen L k) : ℝ)
    rw [htel, hgN]
    linarith

/-- List of $N$ upper level open sets $\left\{x \in X \;\middle|\; \frac{k+1}{N} < h(x)\right\}$
for $k \in \{0, \dots, N-1\}$. -/
noncomputable def levelOpenList (h : X → I) (N : ℕ) : List (Opens X) :=
  (List.range N).map (fun k : ℕ ↦ upperLevelOpen h (((k : ℝ) + 1) / (N : ℝ)))

@[simp]
theorem length_levelOpenList (h : X → I) (N : ℕ) :
    (levelOpenList h N).length = N := by
  simp [levelOpenList]

/-- The sum of `ν U` over `U ∈ levelOpenList h N` equals
`∑ k ∈ Finset.range N, (ν (upperLevelOpen h ((k + 1) / N)) : ℝ)`. -/
theorem sum_map_levelOpenList (ν : Valuation X) (h : X → I) (N : ℕ) :
    ((levelOpenList h N).map (fun U : Opens X ↦ (ν U : ℝ))).sum =
      ∑ k ∈ Finset.range N, (ν (upperLevelOpen h (((k : ℝ) + 1) / (N : ℝ))) : ℝ) := by
  have hP :
      ∀ m : ℕ,
        (((List.range m).map
            (fun k : ℕ ↦ upperLevelOpen h (((k : ℝ) + 1) / (N : ℝ)))).map
            (fun U : Opens X ↦ (ν U : ℝ))).sum =
          ∑ k ∈ Finset.range m, (ν (upperLevelOpen h (((k : ℝ) + 1) / (N : ℝ))) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih,
        Finset.sum_range_succ]
      simp
  exact hP N

/-- Auxiliary bound on the prefix count of `levelOpenList h N`. -/
private theorem sumIndOpens_levelOpenList_bounds {h : X → I} (hh : LowerSemicontinuous h)
    {N : ℕ} (hN : 0 < N) (x : X) :
    ((sumIndOpens (levelOpenList h N) x : ℝ) / (N : ℝ) ≤ (h x : ℝ)) ∧
      (0 < sumIndOpens (levelOpenList h N) x →
        (sumIndOpens (levelOpenList h N) x : ℝ) / (N : ℝ) < (h x : ℝ)) ∧
      ((h x : ℝ) ≤ ((sumIndOpens (levelOpenList h N) x : ℝ) + 1) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let P : ℕ → List (Opens X) := fun m ↦
    (List.range m).map (fun k : ℕ ↦ upperLevelOpen h (((k : ℝ) + 1) / (N : ℝ)))
  have hP_len : ∀ m : ℕ, (P m).length = m := fun m ↦ by simp [P]
  have hP_le : ∀ m : ℕ, sumIndOpens (P m) x ≤ m := fun m ↦
    (sumIndOpens_le_length (P m) x).trans_eq (hP_len m)
  have hP_full :
      ∀ m : ℕ, (m : ℝ) / (N : ℝ) < (h x : ℝ) → sumIndOpens (P m) x = m := by
    intro m hlt
    refine (sumIndOpens_eq_length_of_forall (L := P m) (x := x) ?_).trans (hP_len m)
    intro U hU
    simp only [P, List.mem_map, List.mem_range] at hU
    rcases hU with ⟨k, hkm, rfl⟩
    rw [mem_upperLevelOpen_iff_of_lowerSemicontinuous hh]
    have hkm1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hkm)
    have hdiv : ((k : ℝ) + 1) / (N : ℝ) ≤ (m : ℝ) / (N : ℝ) :=
      (div_le_div_iff_of_pos_right hNpos).mpr hkm1
    exact hdiv.trans_lt hlt
  have hP :
      ∀ m : ℕ,
        (0 < sumIndOpens (P m) x → (sumIndOpens (P m) x : ℝ) / (N : ℝ) < (h x : ℝ)) ∧
        ((h x : ℝ) ≤ (m : ℝ) / (N : ℝ) →
          (h x : ℝ) ≤ ((sumIndOpens (P m) x : ℝ) + 1) / (N : ℝ)) := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simp [P], fun h0 ↦ ?_⟩
      have hpos : (0 : ℝ) ≤ ((sumIndOpens (P 0) x : ℝ) + 1) / (N : ℝ) := by positivity
      have h0' : (h x : ℝ) ≤ 0 := by simpa using h0
      exact h0'.trans hpos
    | succ m ihm =>
      have hPm :
          sumIndOpens (P (m + 1)) x =
            sumIndOpens (P m) x +
              (by
                classical
                exact if x ∈ upperLevelOpen h (((m : ℝ) + 1) / (N : ℝ)) then 1 else 0) := by
        dsimp [P]
        rw [List.range_succ, List.map_append, sumIndOpens_append]
        simp [sumIndOpens]
      have hmem :
          x ∈ upperLevelOpen h (((m : ℝ) + 1) / (N : ℝ)) ↔
            ((m : ℝ) + 1) / (N : ℝ) < (h x : ℝ) :=
        mem_upperLevelOpen_iff_of_lowerSemicontinuous hh
      rw [hPm]
      classical
      by_cases hxm : x ∈ upperLevelOpen h (((m : ℝ) + 1) / (N : ℝ))
      · have hite :
            (if x ∈ upperLevelOpen h (((m : ℝ) + 1) / (N : ℝ)) then 1 else 0) = 1 := by
          simp [hxm]
        rw [hite]
        have hlt : ((m : ℝ) + 1) / (N : ℝ) < (h x : ℝ) := hmem.mp hxm
        have hle_m :
            ((sumIndOpens (P m) x + 1 : ℕ) : ℝ) / (N : ℝ) ≤ ((m : ℝ) + 1) / (N : ℝ) := by
          rw [div_le_div_iff_of_pos_right hNpos]
          have : (sumIndOpens (P m) x : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (hP_le m)
          push_cast
          linarith
        refine ⟨fun _ ↦ hle_m.trans_lt hlt, fun hge ↦ ?_⟩
        have hge' : (h x : ℝ) ≤ ((m : ℝ) + 1) / (N : ℝ) := by
          simpa [Nat.cast_add, Nat.cast_one] using hge
        exact absurd (hlt.trans_le hge') (lt_irrefl _)
      · have hite :
            (if x ∈ upperLevelOpen h (((m : ℝ) + 1) / (N : ℝ)) then 1 else 0) = 0 := by
          simp [hxm]
        rw [hite, add_zero]
        have hnotlt : (h x : ℝ) ≤ ((m : ℝ) + 1) / (N : ℝ) := not_lt.mp (hmem.not.mp hxm)
        refine ⟨ihm.1, fun _ ↦ ?_⟩
        by_cases hle_m : (h x : ℝ) ≤ (m : ℝ) / (N : ℝ)
        · exact ihm.2 hle_m
        · push Not at hle_m
          rw [hP_full m hle_m]
          exact hnotlt
  have hPN : P N = levelOpenList h N := rfl
  obtain ⟨h1, h2⟩ := hP N
  rw [hPN] at h1 h2
  have h0le : (sumIndOpens (levelOpenList h N) x : ℝ) / (N : ℝ) ≤ (h x : ℝ) := by
    by_cases hpos : 0 < sumIndOpens (levelOpenList h N) x
    · exact (h1 hpos).le
    · have hz : sumIndOpens (levelOpenList h N) x = 0 := Nat.eq_zero_of_not_pos hpos
      rw [hz, Nat.cast_zero, zero_div]
      exact (h x).2.1
  have hN1 : (h x : ℝ) ≤ (N : ℝ) / (N : ℝ) := by
    rw [div_self hNpos.ne']
    exact (h x).2.2
  exact ⟨h0le, h1, h2 hN1⟩

/-- Pointwise midpoint $\frac{h_1(x) + h_2(x)}{2} \in [0, 1]$ of two functions
`h₁ h₂ : α → unitInterval`. -/
noncomputable def midpointMap {α : Type*} (h₁ h₂ : α → I) (x : α) : I :=
  ⟨((h₁ x : ℝ) + (h₂ x : ℝ)) / 2,
    by linarith [(h₁ x).2.1, (h₂ x).2.1],
    by linarith [(h₁ x).2.2, (h₂ x).2.2]⟩

@[simp]
theorem coe_midpointMap {α : Type*} (h₁ h₂ : α → I) (x : α) :
    (midpointMap h₁ h₂ x : ℝ) = ((h₁ x : ℝ) + (h₂ x : ℝ)) / 2 :=
  rfl

/-- If `h₁, h₂ : X → unitInterval` are lower semi-continuous, then so is `midpointMap h₁ h₂`. -/
theorem lowerSemicontinuous_midpointMap {h₁ h₂ : X → I} (hh₁ : LowerSemicontinuous h₁)
    (hh₂ : LowerSemicontinuous h₂) :
    LowerSemicontinuous (midpointMap h₁ h₂) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro t
  have h1 : LowerSemicontinuous (fun x : X ↦ (h₁ x : ℝ)) :=
    lowerSemicontinuous_iff_isOpen_preimage.mpr fun r ↦ isOpen_gt_real_of_lowerSemicontinuous hh₁ r
  have h2 : LowerSemicontinuous (fun x : X ↦ (h₂ x : ℝ)) :=
    lowerSemicontinuous_iff_isOpen_preimage.mpr fun r ↦ isOpen_gt_real_of_lowerSemicontinuous hh₂ r
  have hadd : LowerSemicontinuous (fun x : X ↦ (h₁ x : ℝ) + (h₂ x : ℝ)) := h1.add h2
  have heq :
      midpointMap h₁ h₂ ⁻¹' Set.Ioi t =
        (fun x : X ↦ (h₁ x : ℝ) + (h₂ x : ℝ)) ⁻¹' Set.Ioi (2 * (t : ℝ)) := by
    ext x
    simp only [mem_preimage, mem_Ioi, ← Subtype.coe_lt_coe, coe_midpointMap]
    constructor <;> intro h <;> linarith
  rw [heq]
  exact lowerSemicontinuous_iff_isOpen_preimage.mp hadd (2 * (t : ℝ))

/-- If `h₁, h₂ : D → unitInterval` are Scott-continuous, then so is `midpointMap h₁ h₂`. -/
theorem scottContinuous_midpointMap {h₁ h₂ : D → I} (hh₁ : ScottContinuous h₁)
    (hh₂ : ScottContinuous h₂) :
    ScottContinuous (midpointMap h₁ h₂) := by
  rw [scottContinuous_unitInterval_iff_lowerSemicontinuous]
  exact lowerSemicontinuous_midpointMap
    (scottContinuous_unitInterval_iff_lowerSemicontinuous.mp hh₁)
    (scottContinuous_unitInterval_iff_lowerSemicontinuous.mp hh₂)

/-- **Midpoint Linearity of the Choquet Integral**: for any valuation `ν` on `X` and any lower
semi-continuous functions `h₁, h₂ : X → unitInterval`,
$$\int_{x \in X} \frac{h_1(x) + h_2(x)}{2}\, d\nu =
  \frac{1}{2} \int_{x \in X} h_1(x)\, d\nu + \frac{1}{2} \int_{x \in X} h_2(x)\, d\nu.$$ -/
theorem choquetIntegral_midpoint (ν : Valuation X) {h₁ h₂ : X → I}
    (hh₁ : LowerSemicontinuous h₁) (hh₂ : LowerSemicontinuous h₂) :
    (choquetIntegral ν (midpointMap h₁ h₂) : ℝ) =
      ((choquetIntegral ν h₁ : ℝ) + (choquetIntegral ν h₂ : ℝ)) / 2 := by
  have hhm : LowerSemicontinuous (midpointMap h₁ h₂) :=
    lowerSemicontinuous_midpointMap hh₁ hh₂
  apply le_antisymm
  · refine le_of_forall_nat_le_add_inv fun N hN ↦ ?_
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have h2N : 0 < 2 * N := by omega
    let L := levelOpenList h₁ N ++ levelOpenList h₂ N
    have hLlen : L.length = 2 * N := by
      simp [L, two_mul]
    have hinc_lower :
        ∀ r : ℕ,
          upperLevelOpen (midpointMap h₁ h₂) (((r : ℝ) + 2) / ((2 * N : ℕ) : ℝ)) ≤
            thresholdOpen L r := by
      intro r x hx
      rw [mem_upperLevelOpen_iff_of_lowerSemicontinuous hhm, coe_midpointMap] at hx
      rw [mem_thresholdOpen_iff, sumIndOpens_append]
      have hb1 := (sumIndOpens_levelOpenList_bounds hh₁ hN x).2.2
      have hb2 := (sumIndOpens_levelOpenList_bounds hh₂ hN x).2.2
      have hcast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
      rw [hcast] at hx
      have hsum_gt : (r : ℝ) + 2 <
          (sumIndOpens (levelOpenList h₁ N) x : ℝ) +
            (sumIndOpens (levelOpenList h₂ N) x : ℝ) + 2 := by
        have h12 :
            ((h₁ x : ℝ) + (h₂ x : ℝ)) / 2 ≤
              ((sumIndOpens (levelOpenList h₁ N) x : ℝ) +
                (sumIndOpens (levelOpenList h₂ N) x : ℝ) + 2) / (2 * (N : ℝ)) := by
          have hadd := add_le_add hb1 hb2
          have hdiv :
              (((sumIndOpens (levelOpenList h₁ N) x : ℝ) + 1) / (N : ℝ) +
                ((sumIndOpens (levelOpenList h₂ N) x : ℝ) + 1) / (N : ℝ)) / 2 =
              ((sumIndOpens (levelOpenList h₁ N) x : ℝ) +
                (sumIndOpens (levelOpenList h₂ N) x : ℝ) + 2) / (2 * (N : ℝ)) := by
            field_simp [hNpos.ne']
            ring
          linarith
        have hlt := hx.trans_le h12
        rwa [div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * (N : ℝ))] at hlt
      have hcast_lt :
          (r : ℝ) <
            ((sumIndOpens (levelOpenList h₁ N) x +
              sumIndOpens (levelOpenList h₂ N) x : ℕ) : ℝ) := by
        push_cast
        linarith
      have hnat_lt :
          r < sumIndOpens (levelOpenList h₁ N) x + sumIndOpens (levelOpenList h₂ N) x :=
        Nat.cast_lt.mp hcast_lt
      omega
    have hsum_W :
        ∑ r ∈ Finset.range (2 * N), (ν (thresholdOpen L r) : ℝ) =
          (N : ℝ) * (choquetLowerSum ν h₁ N + choquetLowerSum ν h₂ N) := by
      have h1 := sum_thresholdOpen_eq_sum_map ν L
      rw [hLlen] at h1
      rw [h1, List.map_append, List.sum_append,
        sum_map_levelOpenList, sum_map_levelOpenList,
        choquetLowerSum_def, choquetLowerSum_def]
      field_simp [hNpos.ne']
    have hshift_ineq :
        (∑ r ∈ Finset.range (2 * N),
            (ν (upperLevelOpen (midpointMap h₁ h₂) (((r : ℝ) + 1) / ((2 * N : ℕ) : ℝ))) : ℝ)) - 1 ≤
          ∑ r ∈ Finset.range (2 * N),
            (ν (upperLevelOpen (midpointMap h₁ h₂) (((r : ℝ) + 2) / ((2 * N : ℕ) : ℝ))) : ℝ) := by
      let g : ℕ → ℝ := fun r ↦
        (ν (upperLevelOpen (midpointMap h₁ h₂) (((r : ℝ) + 1) / ((2 * N : ℕ) : ℝ))) : ℝ)
      have htel : ∑ r ∈ Finset.range (2 * N), (g r - g (r + 1)) = g 0 - g (2 * N) :=
        Finset.sum_range_sub' g (2 * N)
      have hg0 : g 0 ≤ 1 := ν.apply_le_one _
      have hg2N : 0 ≤ g (2 * N) := ν.apply_nonneg _
      have hrew :
          ∑ r ∈ Finset.range (2 * N), g (r + 1) =
            ∑ r ∈ Finset.range (2 * N),
              (ν (upperLevelOpen (midpointMap h₁ h₂) (((r : ℝ) + 2) / ((2 * N : ℕ) : ℝ))) : ℝ) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp [g]
        push_cast
        ring_nf
      rw [← hrew]
      rw [Finset.sum_sub_distrib] at htel
      linarith
    have hsum_le :
        ∑ r ∈ Finset.range (2 * N),
            (ν (upperLevelOpen (midpointMap h₁ h₂) (((r : ℝ) + 2) / ((2 * N : ℕ) : ℝ))) : ℝ) ≤
          ∑ r ∈ Finset.range (2 * N), (ν (thresholdOpen L r) : ℝ) :=
      Finset.sum_le_sum fun r _ ↦ ν.apply_mono (hinc_lower r)
    have hlow_m :
        choquetLowerSum ν (midpointMap h₁ h₂) (2 * N) - 1 / (2 * (N : ℝ)) ≤
          (choquetLowerSum ν h₁ N + choquetLowerSum ν h₂ N) / 2 := by
      have hcomb :
          (∑ r ∈ Finset.range (2 * N),
            (ν (upperLevelOpen (midpointMap h₁ h₂) (((r : ℝ) + 1) / ((2 * N : ℕ) : ℝ))) : ℝ)) - 1 ≤
            (N : ℝ) * (choquetLowerSum ν h₁ N + choquetLowerSum ν h₂ N) := by
        linarith
      have hdiv :=
        mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 1 / ((2 * N : ℕ) : ℝ))
      have hcast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
      have hLHS :
          (1 / ((2 * N : ℕ) : ℝ)) *
            ((∑ r ∈ Finset.range (2 * N),
              (ν (upperLevelOpen (midpointMap h₁ h₂)
                (((r : ℝ) + 1) / ((2 * N : ℕ) : ℝ))) : ℝ)) - 1) =
          choquetLowerSum ν (midpointMap h₁ h₂) (2 * N) - 1 / (2 * (N : ℝ)) := by
        rw [choquetLowerSum_def, hcast]
        ring
      have hRHS :
          (1 / ((2 * N : ℕ) : ℝ)) * ((N : ℝ) * (choquetLowerSum ν h₁ N + choquetLowerSum ν h₂ N)) =
            (choquetLowerSum ν h₁ N + choquetLowerSum ν h₂ N) / 2 := by
        rw [hcast]
        field_simp [hNpos.ne']
      linarith
    have hm_int := choquetIntegralReal_le_choquetLowerSum_add ν (midpointMap h₁ h₂) h2N
    have hcast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
    rw [hcast] at hm_int
    have hh1_le := choquetLowerSum_le_choquetIntegralReal ν h₁ hN
    have hh2_le := choquetLowerSum_le_choquetIntegralReal ν h₂ hN
    change choquetIntegralReal ν (midpointMap h₁ h₂) ≤
      (choquetIntegralReal ν h₁ + choquetIntegralReal ν h₂) / 2 + 1 / (N : ℝ)
    have hhalf : 1 / (2 * (N : ℝ)) + 1 / (2 * (N : ℝ)) = 1 / (N : ℝ) := by
      field_simp [hNpos.ne']
      ring
    linarith
  · refine le_of_forall_nat_le_add_inv fun N hN ↦ ?_
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have h2N : 0 < 2 * N := by omega
    let L := levelOpenList h₁ N ++ levelOpenList h₂ N
    have hLlen : L.length = 2 * N := by
      simp [L, two_mul]
    have hinc_upper :
        ∀ r : ℕ,
          thresholdOpen L r ≤
            upperLevelOpen (midpointMap h₁ h₂) (((r : ℝ) + 1) / ((2 * N : ℕ) : ℝ)) := by
      intro r x hx
      rw [mem_thresholdOpen_iff, sumIndOpens_append] at hx
      rw [mem_upperLevelOpen_iff_of_lowerSemicontinuous hhm, coe_midpointMap]
      have hb1 := sumIndOpens_levelOpenList_bounds hh₁ hN x
      have hb2 := sumIndOpens_levelOpenList_bounds hh₂ hN x
      have hcast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
      rw [hcast]
      have hpos : 0 < sumIndOpens (levelOpenList h₁ N) x ∨
          0 < sumIndOpens (levelOpenList h₂ N) x := by
        omega
      have hstrict :
          ((sumIndOpens (levelOpenList h₁ N) x : ℝ) +
            (sumIndOpens (levelOpenList h₂ N) x : ℝ)) / (2 * (N : ℝ)) <
          ((h₁ x : ℝ) + (h₂ x : ℝ)) / 2 := by
        have hsum_lt :
            (sumIndOpens (levelOpenList h₁ N) x : ℝ) / (N : ℝ) +
              (sumIndOpens (levelOpenList h₂ N) x : ℝ) / (N : ℝ) <
            (h₁ x : ℝ) + (h₂ x : ℝ) := by
          rcases hpos with hp1 | hp2
          · exact add_lt_add_of_lt_of_le (hb1.2.1 hp1) hb2.1
          · exact add_lt_add_of_le_of_lt hb1.1 (hb2.2.1 hp2)
        have hEq :
            ((sumIndOpens (levelOpenList h₁ N) x : ℝ) / (N : ℝ) +
              (sumIndOpens (levelOpenList h₂ N) x : ℝ) / (N : ℝ)) / 2 =
            ((sumIndOpens (levelOpenList h₁ N) x : ℝ) +
              (sumIndOpens (levelOpenList h₂ N) x : ℝ)) / (2 * (N : ℝ)) := by
          field_simp [hNpos.ne']
        linarith
      have hr_le :
          ((r : ℝ) + 1) / (2 * (N : ℝ)) ≤
            ((sumIndOpens (levelOpenList h₁ N) x : ℝ) +
              (sumIndOpens (levelOpenList h₂ N) x : ℝ)) / (2 * (N : ℝ)) := by
        rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
        have : (r : ℝ) + 1 ≤
            ((sumIndOpens (levelOpenList h₁ N) x +
              sumIndOpens (levelOpenList h₂ N) x : ℕ) : ℝ) := by
          exact_mod_cast hx
        push_cast at this
        exact this
      exact hr_le.trans_lt hstrict
    have hsum_W :
        ∑ r ∈ Finset.range (2 * N), (ν (thresholdOpen L r) : ℝ) =
          (N : ℝ) * (choquetLowerSum ν h₁ N + choquetLowerSum ν h₂ N) := by
      have h1 := sum_thresholdOpen_eq_sum_map ν L
      rw [hLlen] at h1
      rw [h1, List.map_append, List.sum_append,
        sum_map_levelOpenList, sum_map_levelOpenList,
        choquetLowerSum_def, choquetLowerSum_def]
      field_simp [hNpos.ne']
    have hsum_le :
        ∑ r ∈ Finset.range (2 * N), (ν (thresholdOpen L r) : ℝ) ≤
          ∑ r ∈ Finset.range (2 * N),
            (ν (upperLevelOpen (midpointMap h₁ h₂) (((r : ℝ) + 1) / ((2 * N : ℕ) : ℝ))) : ℝ) :=
      Finset.sum_le_sum fun r _ ↦ ν.apply_mono (hinc_upper r)
    have hlow_le :
        (choquetLowerSum ν h₁ N + choquetLowerSum ν h₂ N) / 2 ≤
          choquetLowerSum ν (midpointMap h₁ h₂) (2 * N) := by
      rw [hsum_W] at hsum_le
      have hdiv :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / ((2 * N : ℕ) : ℝ))
      have hcast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
      have hLHS :
          (1 / ((2 * N : ℕ) : ℝ)) * ((N : ℝ) * (choquetLowerSum ν h₁ N + choquetLowerSum ν h₂ N)) =
            (choquetLowerSum ν h₁ N + choquetLowerSum ν h₂ N) / 2 := by
        rw [hcast]
        field_simp [hNpos.ne']
      have hRHS :
          (1 / ((2 * N : ℕ) : ℝ)) *
            ∑ r ∈ Finset.range (2 * N),
              (ν (upperLevelOpen (midpointMap h₁ h₂) (((r : ℝ) + 1) / ((2 * N : ℕ) : ℝ))) : ℝ) =
            choquetLowerSum ν (midpointMap h₁ h₂) (2 * N) := rfl
      linarith
    have hm_le := choquetLowerSum_le_choquetIntegralReal ν (midpointMap h₁ h₂) h2N
    have hh1_int := choquetIntegralReal_le_choquetLowerSum_add ν h₁ hN
    have hh2_int := choquetIntegralReal_le_choquetLowerSum_add ν h₂ hN
    change (choquetIntegralReal ν h₁ + choquetIntegralReal ν h₂) / 2 ≤
      choquetIntegralReal ν (midpointMap h₁ h₂) + 1 / (N : ℝ)
    linarith

/-- Positive homogeneity of the Choquet integral on `[0, 1]`: for `c : unitInterval` and any lower
semi-continuous function `h : X → unitInterval`,
$$\int_{x \in X} (c \cdot h(x))\, d\nu = c \cdot \int_{x \in X} h(x)\, d\nu.$$ -/
theorem choquetIntegral_smul (ν : Valuation X) (c : I) {h : X → I} (hh : LowerSemicontinuous h) :
    (choquetIntegral ν (fun x ↦ c * h x) : ℝ) = (c : ℝ) * (choquetIntegral ν h : ℝ) := by
  by_cases hc0 : (c : ℝ) = 0
  · have hc : c = 0 := Subtype.ext hc0
    subst hc
    simp
  · have hcpos : (0 : ℝ) < (c : ℝ) := lt_of_le_of_ne c.2.1 (Ne.symm hc0)
    have hch_lsc : LowerSemicontinuous (fun x : X ↦ c * h x) := by
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro t
      have heq : (fun x : X ↦ c * h x) ⁻¹' Set.Ioi t =
          {x : X | (t : ℝ) / (c : ℝ) < (h x : ℝ)} := by
        ext x
        simp only [mem_preimage, mem_Ioi, ← Subtype.coe_lt_coe, Set.Icc.coe_mul, mem_ofPred_eq]
        exact (div_lt_iff₀' hcpos).symm
      rw [heq]
      exact isOpen_gt_real_of_lowerSemicontinuous hh ((t : ℝ) / (c : ℝ))
    rw [coe_choquetIntegral, coe_choquetIntegral]
    have hsplit :=
      (intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_survival ν (fun x ↦ c * h x) 0 (c : ℝ))
        (intervalIntegrable_survival ν (fun x ↦ c * h x) (c : ℝ) 1)).symm
    rw [hsplit]
    have h2 :
        (∫ t in (c : ℝ)..1, (ν (upperLevelOpen (fun x ↦ c * h x) t) : ℝ)) = 0 := by
      have hcongr :
          Set.EqOn (fun t : ℝ ↦ (ν (upperLevelOpen (fun x ↦ c * h x) t) : ℝ))
            (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ioo (c : ℝ) 1) := by
        intro t ht
        have hbot : upperLevelOpen (fun x ↦ c * h x) t = ⊥ := by
          ext x
          change x ∈ upperLevelOpen (fun x ↦ c * h x) t ↔ False
          rw [mem_upperLevelOpen_iff_of_lowerSemicontinuous hch_lsc]
          simp only [Set.Icc.coe_mul, iff_false, not_lt]
          have hle : (c : ℝ) * (h x : ℝ) ≤ (c : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (h x).2.2 c.2.1
          have hct : (c : ℝ) < t := ht.1
          linarith
        dsimp
        rw [hbot, ν.apply_bot, Set.Icc.coe_zero]
      rw [intervalIntegral.integral_of_le c.2.2,
        integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo hcongr]
      simp
    rw [h2, add_zero]
    have hlevel :
        ∀ u : ℝ,
          upperLevelOpen (fun x ↦ c * h x) ((c : ℝ) * u) = upperLevelOpen h u := by
      intro u
      ext x
      change x ∈ upperLevelOpen (fun x ↦ c * h x) ((c : ℝ) * u) ↔ x ∈ upperLevelOpen h u
      rw [mem_upperLevelOpen_iff_of_lowerSemicontinuous hch_lsc,
        mem_upperLevelOpen_iff_of_lowerSemicontinuous hh]
      simp only [Set.Icc.coe_mul]
      exact ⟨fun hlt ↦ lt_of_mul_lt_mul_left hlt c.2.1,
        fun hlt ↦ mul_lt_mul_of_pos_left hlt hcpos⟩
    have hcomp :=
      intervalIntegral.smul_integral_comp_mul_left
        (f := fun t : ℝ ↦ (ν (upperLevelOpen (fun x ↦ c * h x) t) : ℝ))
        (a := (0 : ℝ)) (b := (1 : ℝ)) (c : ℝ)
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    rw [← hcomp]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    exact congrArg (fun W : Opens X ↦ (ν W : ℝ)) (hlevel u)

/-- **Additivity of the Choquet Integral**: if `h₁, h₂, h : X → unitInterval` are lower
semi-continuous and satisfy `(h x : ℝ) = (h₁ x : ℝ) + (h₂ x : ℝ)` for all `x : X`, then
$$\int_{x \in X} h(x)\, d\nu = \int_{x \in X} h_1(x)\, d\nu + \int_{x \in X} h_2(x)\, d\nu.$$ -/
theorem choquetIntegral_add (ν : Valuation X) {h₁ h₂ h : X → I}
    (hh₁ : LowerSemicontinuous h₁) (hh₂ : LowerSemicontinuous h₂)
    (hh : LowerSemicontinuous h)
    (hadd : ∀ x : X, (h x : ℝ) = (h₁ x : ℝ) + (h₂ x : ℝ)) :
    (choquetIntegral ν h : ℝ) = (choquetIntegral ν h₁ : ℝ) + (choquetIntegral ν h₂ : ℝ) := by
  let half : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
  have hhalf_eq : (fun x : X ↦ half * h x) = midpointMap h₁ h₂ := by
    ext x
    simp only [Set.Icc.coe_mul, half, coe_midpointMap, hadd x]
    ring
  have h1 := choquetIntegral_smul ν half hh
  rw [hhalf_eq, choquetIntegral_midpoint ν hh₁ hh₂] at h1
  have hhalf_coe : (half : ℝ) = 1 / 2 := rfl
  rw [hhalf_coe] at h1
  linarith

/-- If `h₁, h₂ : X → unitInterval` are lower semi-continuous and `ε ≥ 0` satisfies
`(h₁ x : ℝ) ≤ (h₂ x : ℝ) + ε` for all `x : X`, then
`(choquetIntegral ν h₁ : ℝ) ≤ (choquetIntegral ν h₂ : ℝ) + ε`. -/
theorem choquetIntegral_le_add_of_le_add (ν : Valuation X) {h₁ h₂ : X → I}
    (hh₁ : LowerSemicontinuous h₁) (hh₂ : LowerSemicontinuous h₂) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hle : ∀ x : X, (h₁ x : ℝ) ≤ (h₂ x : ℝ) + ε) :
    (choquetIntegral ν h₁ : ℝ) ≤ (choquetIntegral ν h₂ : ℝ) + ε := by
  by_cases hε1 : 1 ≤ ε
  · have h1 : (choquetIntegral ν h₁ : ℝ) ≤ 1 := (choquetIntegral ν h₁).2.2
    have h2 : 0 ≤ (choquetIntegral ν h₂ : ℝ) := (choquetIntegral ν h₂).2.1
    linarith
  · push Not at hε1
    let εI : I := ⟨ε, hε0, hε1.le⟩
    have hmid_le : midpointMap h₁ (fun _ ↦ 0) ≤ midpointMap h₂ (fun _ ↦ εI) := by
      intro x
      rw [← Subtype.coe_le_coe, coe_midpointMap, coe_midpointMap]
      have hx := hle x
      simp only [Set.Icc.coe_zero, add_zero, εI]
      linarith
    have hint_le :=
      Subtype.coe_le_coe.mpr (choquetIntegral_mono (ν₁ := ν) (ν₂ := ν) le_rfl hmid_le)
    rw [choquetIntegral_midpoint ν hh₁ lowerSemicontinuous_const,
      choquetIntegral_midpoint ν hh₂ lowerSemicontinuous_const,
      choquetIntegral_zero, Set.Icc.coe_zero, add_zero] at hint_le
    have hconst_le : (choquetIntegral ν (fun _ : X ↦ εI) : ℝ) ≤ ε := by
      have heq : (fun _ : X ↦ εI) = openIndicator εI ⊤ := by
        ext x
        simp
      rw [heq, choquetIntegral_openIndicator]
      have hνtop : (ν ⊤ : ℝ) ≤ 1 := ν.apply_le_one ⊤
      exact mul_le_of_le_one_right hε0 hνtop
    linarith

/-- **DCPO Additivity of the Choquet Integral**: if `h₁, h₂, h : D → unitInterval` are
Scott-continuous and satisfy `(h x : ℝ) = (h₁ x : ℝ) + (h₂ x : ℝ)` for all `x : D`, then
$$\int_{x \in D} h(x)\, d\nu = \int_{x \in D} h_1(x)\, d\nu + \int_{x \in D} h_2(x)\, d\nu.$$ -/
theorem dcpoIntegral_add (ν : DcpoValuation D) {h₁ h₂ h : D → I}
    (hh₁ : ScottContinuous h₁) (hh₂ : ScottContinuous h₂) (hh : ScottContinuous h)
    (hadd : ∀ x : D, (h x : ℝ) = (h₁ x : ℝ) + (h₂ x : ℝ)) :
    (dcpoIntegral ν h : ℝ) = (dcpoIntegral ν h₁ : ℝ) + (dcpoIntegral ν h₂ : ℝ) :=
  choquetIntegral_add ν
    (scottContinuous_unitInterval_iff_lowerSemicontinuous.mp hh₁)
    (scottContinuous_unitInterval_iff_lowerSemicontinuous.mp hh₂)
    (scottContinuous_unitInterval_iff_lowerSemicontinuous.mp hh)
    fun x ↦ hadd (Topology.WithScott.ofScott x)

/-- Midpoint linearity of `dcpoIntegral` on a preorder / dcpo `D`. -/
theorem dcpoIntegral_midpoint (ν : DcpoValuation D) {h₁ h₂ : D → I}
    (hh₁ : ScottContinuous h₁) (hh₂ : ScottContinuous h₂) :
    (dcpoIntegral ν (midpointMap h₁ h₂) : ℝ) =
      ((dcpoIntegral ν h₁ : ℝ) + (dcpoIntegral ν h₂ : ℝ)) / 2 :=
  choquetIntegral_midpoint ν
    (scottContinuous_unitInterval_iff_lowerSemicontinuous.mp hh₁)
    (scottContinuous_unitInterval_iff_lowerSemicontinuous.mp hh₂)

/-- Positive homogeneity of `dcpoIntegral` on `[0, 1]`. -/
theorem dcpoIntegral_smul (ν : DcpoValuation D) (c : I) {h : D → I} (hh : ScottContinuous h) :
    (dcpoIntegral ν (fun x ↦ c * h x) : ℝ) = (c : ℝ) * (dcpoIntegral ν h : ℝ) :=
  choquetIntegral_smul ν c (scottContinuous_unitInterval_iff_lowerSemicontinuous.mp hh)

/-- Finite sum of real-valued lower semi-continuous functions is lower semi-continuous. -/
private theorem lowerSemicontinuous_finset_sum_real {ι : Type*} (F : Finset ι) (h : ι → X → I)
    (hh : ∀ i ∈ F, LowerSemicontinuous (h i)) :
    LowerSemicontinuous (fun x : X ↦ ∑ i ∈ F, (h i x : ℝ)) := by
  classical
  induction F using Finset.induction with
  | empty =>
    simpa using lowerSemicontinuous_const
  | insert a F ha ih =>
    have ha_lsc : LowerSemicontinuous (fun x : X ↦ (h a x : ℝ)) :=
      lowerSemicontinuous_iff_isOpen_preimage.mpr fun r ↦
        isOpen_gt_real_of_lowerSemicontinuous (hh a (Finset.mem_insert_self a F)) r
    have hF_lsc : LowerSemicontinuous (fun x : X ↦ ∑ i ∈ F, (h i x : ℝ)) :=
      ih fun i hi ↦ hh i (Finset.mem_insert_of_mem hi)
    have hadd := ha_lsc.add hF_lsc
    simpa [Finset.sum_insert ha] using hadd

/-- Finite sum additivity of the Choquet integral: for a finite index set `F : Finset ι`, lower
semi-continuous functions `h i : X → unitInterval` (`i ∈ F`), and a function
`s : X → unitInterval` with `(s x : ℝ) = ∑ i ∈ F, (h i x : ℝ)` for all `x : X`,
$$\int_{x \in X} s(x)\, d\nu = \sum_{i \in F} \int_{x \in X} h_i(x)\, d\nu.$$ -/
theorem choquetIntegral_finset_sum {ι : Type*} (ν : Valuation X) (F : Finset ι)
    (h : ι → X → I) (hh : ∀ i ∈ F, LowerSemicontinuous (h i))
    {s : X → I} (hs_eq : ∀ x : X, (s x : ℝ) = ∑ i ∈ F, (h i x : ℝ)) :
    (choquetIntegral ν s : ℝ) = ∑ i ∈ F, (choquetIntegral ν (h i) : ℝ) := by
  classical
  induction F using Finset.induction generalizing s with
  | empty =>
    have hs0 : s = fun _ ↦ 0 := by
      ext x
      simpa using hs_eq x
    rw [hs0, choquetIntegral_zero]
    simp
  | insert a F ha ih =>
    have hsum_F_bounds : ∀ x : X, 0 ≤ ∑ i ∈ F, (h i x : ℝ) ∧ ∑ i ∈ F, (h i x : ℝ) ≤ 1 := by
      intro x
      refine ⟨Finset.sum_nonneg fun i _ ↦ (h i x).2.1, ?_⟩
      have h1 : (h a x : ℝ) + ∑ i ∈ F, (h i x : ℝ) = (s x : ℝ) := by
        rw [hs_eq x, Finset.sum_insert ha]
      linarith [(h a x).2.1, (s x).2.2]
    let sF : X → I := fun x ↦
      ⟨∑ i ∈ F, (h i x : ℝ), (hsum_F_bounds x).1, (hsum_F_bounds x).2⟩
    have hsF_lsc : LowerSemicontinuous sF := by
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro t
      have hreal :=
        lowerSemicontinuous_finset_sum_real F h fun i hi ↦ hh i (Finset.mem_insert_of_mem hi)
      exact lowerSemicontinuous_iff_isOpen_preimage.mp hreal (t : ℝ)
    have hs_lsc : LowerSemicontinuous s := by
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro t
      have hreal := lowerSemicontinuous_finset_sum_real (insert a F) h hh
      have heq : s ⁻¹' Set.Ioi t =
          (fun x : X ↦ ∑ i ∈ insert a F, (h i x : ℝ)) ⁻¹' Set.Ioi (t : ℝ) := by
        ext x
        simp only [mem_preimage, mem_Ioi, ← Subtype.coe_lt_coe, hs_eq x]
      rw [heq]
      exact lowerSemicontinuous_iff_isOpen_preimage.mp hreal (t : ℝ)
    rw [Finset.sum_insert ha,
      choquetIntegral_add ν (hh a (Finset.mem_insert_self a F)) hsF_lsc hs_lsc
        (fun x ↦ by simp [hs_eq x, Finset.sum_insert ha, sF]),
      ih (fun i hi ↦ hh i (Finset.mem_insert_of_mem hi)) (s := sF) (fun _ ↦ rfl)]

/-- Finite sum additivity of `dcpoIntegral`. -/
theorem dcpoIntegral_finset_sum {ι : Type*} (ν : DcpoValuation D) (F : Finset ι)
    (h : ι → D → I) (hh : ∀ i ∈ F, ScottContinuous (h i))
    {s : D → I} (hs_eq : ∀ x : D, (s x : ℝ) = ∑ i ∈ F, (h i x : ℝ)) :
    (dcpoIntegral ν s : ℝ) = ∑ i ∈ F, (dcpoIntegral ν (h i) : ℝ) :=
  choquetIntegral_finset_sum ν F (fun i ↦ h i ∘ Topology.WithScott.ofScott)
    (fun i hi ↦ scottContinuous_unitInterval_iff_lowerSemicontinuous.mp (hh i hi))
    fun x ↦ hs_eq (Topology.WithScott.ofScott x)

end ThresholdChainsAndAdditivity

/-! ### The Kleisli Extension $f^\dagger$ and the Disintegration Formula -/

section KleisliAndDisintegration

variable {B C D E : Type*} [Preorder B] [Preorder C] [Preorder D] [Preorder E]

/-- The *Kleisli extension* $f^\dagger : \mathcal{V}C \to \mathcal{V}D$ of a Scott-continuous map
`f : C → DcpoValuation D`, defined by
$$f^\dagger(\mu)(U) = \int_{t \in C} f(t)(U)\, d\mu$$
for $\mu \in \mathcal{V}C$ and $U \in \sigma D$ (Section 1, line 123). -/
noncomputable def kleisli (f : C → DcpoValuation D) (hf : ScottContinuous f)
    (μ : DcpoValuation C) : DcpoValuation D where
  toFun U := dcpoIntegral μ (fun t : C ↦ f t U)
  strict' := by
    have hzero : (fun t : C ↦ f t ⊥) = fun _ ↦ 0 := by
      ext t
      simp
    rw [hzero]
    exact choquetIntegral_zero μ
  modular' U V := by
    have hfU : ScottContinuous (fun t : C ↦ f t U) :=
      Valuation.scottContinuous_iff_forall_apply.mp hf U
    have hfV : ScottContinuous (fun t : C ↦ f t V) :=
      Valuation.scottContinuous_iff_forall_apply.mp hf V
    have hfUV : ScottContinuous (fun t : C ↦ f t (U ⊔ V)) :=
      Valuation.scottContinuous_iff_forall_apply.mp hf (U ⊔ V)
    have hfUiV : ScottContinuous (fun t : C ↦ f t (U ⊓ V)) :=
      Valuation.scottContinuous_iff_forall_apply.mp hf (U ⊓ V)
    have hmid :
        midpointMap (fun t : C ↦ f t U) (fun t : C ↦ f t V) =
          midpointMap (fun t : C ↦ f t (U ⊔ V)) (fun t : C ↦ f t (U ⊓ V)) := by
      ext t
      simp only [coe_midpointMap, (f t).modular U V]
    have h1 := dcpoIntegral_midpoint μ hfU hfV
    have h2 := dcpoIntegral_midpoint μ hfUV hfUiV
    rw [hmid] at h1
    linarith
  scottContinuous' := by
    refine scottContinuous_choquetIntegral_param μ
      (fun U : Opens (Topology.WithScott D) ↦ (fun t : C ↦ f t U) ∘ Topology.WithScott.ofScott)
      (fun x ↦ ( f (Topology.WithScott.ofScott x) ).scottContinuous)
      fun U ↦ ?_
    exact scottContinuous_unitInterval_iff_lowerSemicontinuous.mp
      (Valuation.scottContinuous_iff_forall_apply.mp hf U)

/-- Evaluation of `kleisli f hf μ` on a Scott-open subset `U : Opens (WithScott D)`. -/
@[simp]
theorem kleisli_apply (f : C → DcpoValuation D) (hf : ScottContinuous f)
    (μ : DcpoValuation C) (U : Opens (Topology.WithScott D)) :
    kleisli f hf μ U = dcpoIntegral μ (fun t : C ↦ f t U) :=
  rfl

/-- The Kleisli extension `kleisli f hf : DcpoValuation C → DcpoValuation D` is
Scott-continuous. -/
theorem scottContinuous_kleisli (f : C → DcpoValuation D) (hf : ScottContinuous f) :
    ScottContinuous (kleisli f hf) := by
  rw [Valuation.scottContinuous_iff_forall_apply]
  intro U
  exact scottContinuous_dcpoIntegral_left (fun t : C ↦ f t U)

/-- The functorial action $\mathcal{V}(g)$ coincides with $(\eta_D \circ g)^\dagger$
(Section 1, line 124: $\mathcal{V}(g) \defeq (\eta_E \circ g)^\dagger$). -/
theorem map_eq_kleisli_unit_comp (g : C → D) (hg : ScottContinuous g) (μ : DcpoValuation C) :
    map g hg μ = kleisli (unit D ∘ g) (hg.comp (scottContinuous_unit D)) μ := by
  ext U
  rw [map_apply, kleisli_apply]
  have hind :
      ((fun t : C ↦ (unit D ∘ g) t U) ∘ Topology.WithScott.ofScott) =
        openIndicator 1
          (preimageScottOpen (g ∘ Topology.WithScott.ofScott)
            (scottContinuous_iff_isLowerSemicontinuousToDcpo.mp hg) U) := by
    ext x
    rw [Function.comp_apply, Function.comp_apply, unit_apply, openIndicator_apply]
    rfl
  change (μ (preimageScottOpen (g ∘ Topology.WithScott.ofScott)
      (scottContinuous_iff_isLowerSemicontinuousToDcpo.mp hg) U) : ℝ) =
    (choquetIntegral μ ((fun t : C ↦ (unit D ∘ g) t U) ∘ Topology.WithScott.ofScott) : ℝ)
  rw [hind, choquetIntegral_openIndicator, Set.Icc.coe_one, one_mul]

/-- **The Disintegration Formula** (Section 2, Theorem 2, lines 164–169, citing Lemma 3.1(iii) of
Goubault-Larrecq–Jia–Théron 2021): for any Scott-continuous map `f : C → DcpoValuation D`,
valuation `μ : DcpoValuation C`, and Scott-continuous map `g : D → unitInterval`,
$$\int_{x \in D} g(x)\, d(f^\dagger(\mu)) = \int_{t \in C} \int_{x \in D} g(x)\, df(t)\, d\mu.$$ -/
theorem dcpoIntegral_kleisli (f : C → DcpoValuation D) (hf : ScottContinuous f)
    (μ : DcpoValuation C) {g : D → I} (hg : ScottContinuous g) :
    dcpoIntegral (kleisli f hf μ) g =
      dcpoIntegral μ (fun t : C ↦ dcpoIntegral (f t) g) := by
  ext
  have hG_sc : ScottContinuous (fun t : C ↦ dcpoIntegral (f t) g) :=
    hf.comp (scottContinuous_dcpoIntegral_left g)
  have hG_lsc :
      LowerSemicontinuous ((fun t : C ↦ dcpoIntegral (f t) g) ∘ Topology.WithScott.ofScott) :=
    scottContinuous_unitInterval_iff_lowerSemicontinuous.mp hG_sc
  have hstep_sum :
      ∀ (N : ℕ), 0 < N →
        ∃ sN : C → I,
          ScottContinuous sN ∧
          (∀ t : C, (sN t : ℝ) = choquetLowerSum (f t) (g ∘ Topology.WithScott.ofScott) N) ∧
          (dcpoIntegral μ sN : ℝ) =
            choquetLowerSum (kleisli f hf μ) (g ∘ Topology.WithScott.ofScott) N := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let cN : I := ⟨1 / (N : ℝ), by positivity, by
      rw [div_le_one hNpos]
      exact_mod_cast hN⟩
    have hg_lsc : LowerSemicontinuous (g ∘ Topology.WithScott.ofScott) :=
      scottContinuous_unitInterval_iff_lowerSemicontinuous.mp hg
    let U : ℕ → Opens (Topology.WithScott D) := fun k ↦
      ⟨{x : Topology.WithScott D |
          ((k : ℝ) + 1) / (N : ℝ) < (g (Topology.WithScott.ofScott x) : ℝ)},
        isOpen_gt_real_of_lowerSemicontinuous hg_lsc (((k : ℝ) + 1) / (N : ℝ))⟩
    have hU_eq :
        ∀ k : ℕ,
          U k = upperLevelOpen (g ∘ Topology.WithScott.ofScott) (((k : ℝ) + 1) / (N : ℝ)) := by
      intro k
      apply SetLike.ext'
      exact (coe_upperLevelOpen_of_lowerSemicontinuous hg_lsc (((k : ℝ) + 1) / (N : ℝ))).symm
    let term : ℕ → C → I := fun k t ↦ cN * f t (U k)
    have hterm_sc : ∀ k : ℕ, ScottContinuous (term k) := by
      intro k
      rw [scottContinuous_unitInterval_iff_lowerSemicontinuous]
      have hfk :
          LowerSemicontinuous ((fun t : C ↦ f t (U k)) ∘ Topology.WithScott.ofScott) :=
        scottContinuous_unitInterval_iff_lowerSemicontinuous.mp
          (Valuation.scottContinuous_iff_forall_apply.mp hf (U k))
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro r
      have heq :
          (term k ∘ Topology.WithScott.ofScott) ⁻¹' Set.Ioi r =
            {x : Topology.WithScott C |
              (r : ℝ) / (cN : ℝ) < (f (Topology.WithScott.ofScott x) (U k) : ℝ)} := by
        ext x
        simp only [mem_preimage, Function.comp_apply, mem_Ioi, ← Subtype.coe_lt_coe, term,
          Set.Icc.coe_mul, mem_ofPred_eq]
        exact (div_lt_iff₀' (by positivity : (0 : ℝ) < (cN : ℝ))).symm
      rw [heq]
      exact isOpen_gt_real_of_lowerSemicontinuous hfk ((r : ℝ) / (cN : ℝ))
    have hsN_bounds :
        ∀ t : C,
          0 ≤ choquetLowerSum (f t) (g ∘ Topology.WithScott.ofScott) N ∧
            choquetLowerSum (f t) (g ∘ Topology.WithScott.ofScott) N ≤ 1 := by
      intro t
      refine ⟨choquetLowerSum_nonneg (f t) (g ∘ Topology.WithScott.ofScott) N, ?_⟩
      exact (choquetLowerSum_le_choquetIntegralReal (f t)
        (g ∘ Topology.WithScott.ofScott) hN).trans
        (choquetIntegralReal_le_one (f t) (g ∘ Topology.WithScott.ofScott))
    let sN : C → I := fun t ↦
      ⟨choquetLowerSum (f t) (g ∘ Topology.WithScott.ofScott) N,
        (hsN_bounds t).1, (hsN_bounds t).2⟩
    have hsN_eq : ∀ t : C, (sN t : ℝ) = ∑ k ∈ Finset.range N, (term k t : ℝ) := by
      intro t
      dsimp [sN, term, cN]
      rw [choquetLowerSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hU_eq k]
    have hsN_sc : ScottContinuous sN := by
      rw [scottContinuous_unitInterval_iff_lowerSemicontinuous,
        lowerSemicontinuous_iff_isOpen_preimage]
      intro r
      have hreal :=
        lowerSemicontinuous_finset_sum_real (Finset.range N)
          (fun k ↦ term k ∘ Topology.WithScott.ofScott)
          (fun k _ ↦ scottContinuous_unitInterval_iff_lowerSemicontinuous.mp (hterm_sc k))
      have heq :
          (sN ∘ Topology.WithScott.ofScott) ⁻¹' Set.Ioi r =
            (fun x : Topology.WithScott C ↦
              ∑ k ∈ Finset.range N, (term k (Topology.WithScott.ofScott x) : ℝ)) ⁻¹'
              Set.Ioi (r : ℝ) := by
        ext x
        simp only [mem_preimage, Function.comp_apply, mem_Ioi, ← Subtype.coe_lt_coe, hsN_eq]
      rw [heq]
      exact lowerSemicontinuous_iff_isOpen_preimage.mp hreal (r : ℝ)
    have hint_sN :
        (dcpoIntegral μ sN : ℝ) =
          choquetLowerSum (kleisli f hf μ) (g ∘ Topology.WithScott.ofScott) N := by
      rw [dcpoIntegral_finset_sum μ (Finset.range N) term (fun k _ ↦ hterm_sc k) hsN_eq,
        choquetLowerSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change (dcpoIntegral μ (fun t ↦ cN * (f t) (U k)) : ℝ) =
        1 / (N : ℝ) *
          (kleisli f hf μ
            (upperLevelOpen (g ∘ Topology.WithScott.ofScott) (((k : ℝ) + 1) / (N : ℝ))) : ℝ)
      rw [dcpoIntegral_smul μ cN (Valuation.scottContinuous_iff_forall_apply.mp hf (U k)),
        ← hU_eq k, kleisli_apply]
    exact ⟨sN, hsN_sc, fun _ ↦ rfl, hint_sN⟩
  apply le_antisymm
  · refine le_of_forall_nat_le_add_inv fun N hN ↦ ?_
    obtain ⟨sN, _, hsN_val, hint_sN⟩ := hstep_sum N hN
    have hsN_le : sN ≤ fun t : C ↦ dcpoIntegral (f t) g := by
      intro t
      rw [← Subtype.coe_le_coe, hsN_val t]
      exact choquetLowerSum_le_choquetIntegralReal (f t) (g ∘ Topology.WithScott.ofScott) hN
    have hint_le :
        choquetLowerSum (kleisli f hf μ) (g ∘ Topology.WithScott.ofScott) N ≤
          (dcpoIntegral μ (fun t : C ↦ dcpoIntegral (f t) g) : ℝ) := by
      rw [← hint_sN]
      exact Subtype.coe_le_coe.mpr (dcpoIntegral_mono le_rfl hsN_le)
    have hupper :=
      choquetIntegralReal_le_choquetLowerSum_add (kleisli f hf μ)
        (g ∘ Topology.WithScott.ofScott) hN
    change choquetIntegralReal (kleisli f hf μ) (g ∘ Topology.WithScott.ofScott) ≤
      (dcpoIntegral μ (fun t : C ↦ dcpoIntegral (f t) g) : ℝ) + 1 / (N : ℝ)
    linarith
  · refine le_of_forall_nat_le_add_inv fun N hN ↦ ?_
    obtain ⟨sN, hsN_sc, hsN_val, hint_sN⟩ := hstep_sum N hN
    have hN0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    have hG_le_sN :
        ∀ x : Topology.WithScott C,
          (dcpoIntegral (f (Topology.WithScott.ofScott x)) g : ℝ) ≤
            (sN (Topology.WithScott.ofScott x) : ℝ) + 1 / (N : ℝ) := by
      intro x
      rw [hsN_val]
      exact choquetIntegralReal_le_choquetLowerSum_add (f (Topology.WithScott.ofScott x))
        (g ∘ Topology.WithScott.ofScott) hN
    have hint_le :
        (dcpoIntegral μ (fun t : C ↦ dcpoIntegral (f t) g) : ℝ) ≤
          (dcpoIntegral μ sN : ℝ) + 1 / (N : ℝ) :=
      choquetIntegral_le_add_of_le_add μ hG_lsc
        (scottContinuous_unitInterval_iff_lowerSemicontinuous.mp hsN_sc) hN0 hG_le_sN
    change (dcpoIntegral μ (fun t : C ↦ dcpoIntegral (f t) g) : ℝ) ≤
      (dcpoIntegral (kleisli f hf μ) g : ℝ) + 1 / (N : ℝ)
    have hlow :
        choquetLowerSum (kleisli f hf μ) (g ∘ Topology.WithScott.ofScott) N ≤
          (dcpoIntegral (kleisli f hf μ) g : ℝ) :=
      choquetLowerSum_le_choquetIntegralReal (kleisli f hf μ)
        (g ∘ Topology.WithScott.ofScott) hN
    linarith

/-- **Kleisli Left Unit Law**: $f^\dagger(\eta_C(x)) = f(x)$. -/
@[simp]
theorem kleisli_unit_right (f : C → DcpoValuation D) (hf : ScottContinuous f) (x : C) :
    kleisli f hf (unit C x) = f x := by
  ext U
  rw [kleisli_apply,
    dcpoIntegral_unit (Valuation.scottContinuous_iff_forall_apply.mp hf U) x]

/-- **Kleisli Right Unit Law**: $\eta_C^\dagger(\mu) = \mu$. -/
@[simp]
theorem kleisli_unit_left (μ : DcpoValuation C) :
    kleisli (unit C) (scottContinuous_unit C) μ = μ := by
  have h := map_eq_kleisli_unit_comp (id : C → C) ScottContinuous.id μ
  rw [map_id] at h
  exact h.symm

/-- **Kleisli Associativity Law**:
$(g^\dagger \circ f)^\dagger(\mu) = g^\dagger(f^\dagger(\mu))$. -/
theorem kleisli_comp {f : B → DcpoValuation C} (hf : ScottContinuous f)
    {g : C → DcpoValuation D} (hg : ScottContinuous g) (μ : DcpoValuation B) :
    kleisli (kleisli g hg ∘ f) (hf.comp (scottContinuous_kleisli g hg)) μ =
      kleisli g hg (kleisli f hf μ) := by
  ext U
  rw [kleisli_apply, kleisli_apply,
    dcpoIntegral_kleisli f hf μ (Valuation.scottContinuous_iff_forall_apply.mp hg U)]
  rfl

end KleisliAndDisintegration

end Papers.arxiv_2111_10873
