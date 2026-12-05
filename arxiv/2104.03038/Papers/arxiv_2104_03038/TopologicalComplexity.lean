module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar Paul, Debasis Sen, "Simplicial
   and combinatorial versions of higher symmetric topological complexity", arXiv:2104.03038,
   https://arxiv.org/abs/2104.03038. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03038.SymmetricTC

/-!
# Properties of Higher Topological Complexity

This module formalizes the remaining Section 2 claims on non-symmetric higher topological
complexity from Amit Kumar Paul and Debasis Sen, *Simplicial and combinatorial versions of
higher symmetric topological complexity* (`arXiv:2104.03038`, v1), together with the
contractibility criterion for both $\mathsf{TC}_n$ and $\mathsf{TC}^\Sigma_n$.

## Main declarations

- `Papers.arxiv_2104_03038.altEvalPt` and `Papers.arxiv_2104_03038.pathEvalAltMap`: the
  subdivision evaluation points $j/(n-1) \in [0, 1]$ and alternative path evaluation map
  $e'_n : C([0, 1], X) \to X^n$.
- `Papers.arxiv_2104_03038.sectionalCategory_pathEvalAltMap_eq_topologicalComplexity`:
  equivalence $\mathrm{secat}(e'_n) = \mathsf{TC}_n(X)$ for $n \ge 2$.
- `Papers.arxiv_2104_03038.topologicalComplexity_two_eq_sectionalCategory_freePathEndpoints`
  and `Papers.arxiv_2104_03038.topologicalComplexity_two_eq_tauCeti`: identification
  $\mathsf{TC}_2(X) = \mathsf{TC}(X)$.
- `Papers.arxiv_2104_03038.topologicalComplexity_le_succ` and
  `Papers.arxiv_2104_03038.topologicalComplexity_mono`: monotonicity of $\mathsf{TC}_n(X)$ in
  $n \ge 1$.
- `Papers.arxiv_2104_03038.topologicalComplexity_le_of_homotopyDominated` and
  `Papers.arxiv_2104_03038.topologicalComplexity_congr_of_homotopyEquiv`: homotopy invariance of
  $\mathsf{TC}_n(X)$.
- `Papers.arxiv_2104_03038.topologicalComplexity_eq_one_iff_contractibleSpace` and
  `Papers.arxiv_2104_03038.symmetricTC_eq_one_iff_contractibleSpace`: contractibility
  characterization $\mathsf{TC}_n(X) = 1 \iff X \text{ contractible} \iff \mathsf{TC}^\Sigma_n(X)
  = 1$ for $n \ge 2$.

## Source correspondence

- `main.tex` (`arXiv:2104.03038v1`, Section 2):
  - Equation (3): `altEvalPt`, `pathEvalAltMap`, `pathEvalAltContinuousMap`,
    `sectionalCategory_pathEvalAltMap_eq_topologicalComplexity`.
  - $\mathsf{TC}_2(X) = \mathsf{TC}(X)$:
    `topologicalComplexity_two_eq_sectionalCategory_freePathEndpoints`,
    `topologicalComplexity_two_eq_tauCeti`.
  - Monotonicity, homotopy invariance, and contractibility: `topologicalComplexity_le_succ`,
    `topologicalComplexity_mono`, `topologicalComplexity_le_of_homotopyDominated`,
    `topologicalComplexity_congr_of_homotopyEquiv`,
    `topologicalComplexity_eq_one_iff_contractibleSpace`,
    `symmetricTC_eq_one_iff_contractibleSpace`.
-/

public section

open Set Topology unitInterval

namespace Papers.arxiv_2104_03038

/-! ### 1. Alternative Endpoint Evaluation `e'_n` -/

section AltEval

/-- Evaluation point $\frac{j}{n - 1} \in [0, 1]$ for $n \ge 2$ and $j \in \mathrm{Fin}\, n$. -/
noncomputable def altEvalPt (n : ℕ) (hn : 2 ≤ n) (j : Fin n) : unitInterval :=
  ⟨(j : ℝ) / ((n : ℝ) - 1),
    div_nonneg (Nat.cast_nonneg _) (by
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith),
    (div_le_one (by
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)).mpr (by
      have hj : (j : ℕ) + 1 ≤ n := j.isLt
      have hjr : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      linarith)⟩

theorem altEvalPt_val (n : ℕ) (hn : 2 ≤ n) (j : Fin n) :
    (altEvalPt n hn j : ℝ) = (j : ℝ) / ((n : ℝ) - 1) := by
  rfl

theorem altEvalPt_eq_zero {n : ℕ} (hn : 2 ≤ n) {j : Fin n} (hj : j.1 = 0) :
    altEvalPt n hn j = 0 := by
  ext
  simp [altEvalPt_val, hj]

@[simp]
theorem altEvalPt_zero (n : ℕ) (hn : 2 ≤ n) [NeZero n] :
    altEvalPt n hn 0 = 0 :=
  altEvalPt_eq_zero hn rfl

theorem altEvalPt_eq_one {n : ℕ} (hn : 2 ≤ n) {j : Fin n} (hj : j.1 = n - 1) :
    altEvalPt n hn j = 1 := by
  ext
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hjr : (j : ℝ) = (n : ℝ) - 1 := by
    rw [hj, Nat.cast_sub (by omega), Nat.cast_one]
  rw [altEvalPt_val, hjr, div_self (by linarith)]
  rfl

theorem altEvalPt_last (n : ℕ) (hn : 2 ≤ n) :
    altEvalPt n hn ⟨n - 1, Nat.sub_lt (by omega) one_pos⟩ = 1 :=
  altEvalPt_eq_one hn rfl

/-- Alternative endpoint evaluation map $e'_n : C([0, 1], X) \to X^n$ sending
$\alpha \mapsto (\alpha(0), \alpha(\frac{1}{n-1}), \dots, \alpha(1))$. -/
noncomputable def pathEvalAltMap (X : Type*) [TopologicalSpace X] (n : ℕ) (hn : 2 ≤ n) :
    C(unitInterval, X) → (Fin n → X) :=
  fun α j ↦ α (altEvalPt n hn j)

theorem pathEvalAltMap_def (X : Type*) [TopologicalSpace X] (n : ℕ) (hn : 2 ≤ n) :
    pathEvalAltMap X n hn = fun α j ↦ α (altEvalPt n hn j) := by
  rfl

@[simp]
theorem pathEvalAltMap_apply (X : Type*) [TopologicalSpace X] (n : ℕ) (hn : 2 ≤ n)
    (α : C(unitInterval, X)) (j : Fin n) :
    pathEvalAltMap X n hn α j = α (altEvalPt n hn j) := by
  rfl

/-- Continuity of `pathEvalAltMap X n hn`. -/
theorem continuous_pathEvalAltMap (X : Type*) [TopologicalSpace X] (n : ℕ) (hn : 2 ≤ n) :
    Continuous (pathEvalAltMap X n hn) :=
  continuous_pi fun _ ↦
    Continuous.comp continuous_eval (continuous_id.prodMk continuous_const)

/-- Bundled continuous alternative endpoint evaluation map $e'_n \in C(C([0, 1], X), X^n)$. -/
noncomputable def pathEvalAltContinuousMap (X : Type*) [TopologicalSpace X]
    (n : ℕ) (hn : 2 ≤ n) : C(C(unitInterval, X), Fin n → X) :=
  ⟨pathEvalAltMap X n hn, continuous_pathEvalAltMap X n hn⟩

@[simp]
theorem pathEvalAltContinuousMap_apply (X : Type*) [TopologicalSpace X]
    (n : ℕ) (hn : 2 ≤ n) (α : C(unitInterval, X)) :
    pathEvalAltContinuousMap X n hn α = pathEvalAltMap X n hn α := by
  rfl

private def clampUnitInterval (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

private theorem continuous_clampUnitInterval : Continuous clampUnitInterval :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private noncomputable def wedgeToInterval (n : ℕ) (hn : 2 ≤ n) :
    C(WedgeIntervals n, unitInterval) :=
  let branch : Fin n → C(unitInterval, unitInterval) := fun j ↦
    ⟨fun t ↦ ⟨(t : ℝ) * (altEvalPt n hn j : ℝ),
        mul_nonneg t.2.1 (altEvalPt n hn j).2.1,
        (mul_le_of_le_one_right t.2.1 (altEvalPt n hn j).2.2).trans t.2.2⟩,
      ((continuous_subtype_val.comp continuous_id).mul continuous_const).subtype_mk _⟩
  wedgeLift branch fun j₁ j₂ ↦ Subtype.ext (by simp [branch])

private theorem wedgeToInterval_wedgeMk_one (n : ℕ) (hn : 2 ≤ n) (j : Fin n) :
    wedgeToInterval n hn (wedgeMk n 1 j) = altEvalPt n hn j := by
  ext
  simp [wedgeToInterval]

private noncomputable def wedgeWalkPiece (n : ℕ) (hn : 2 ≤ n) (m : Fin (2 * (n - 1)))
    (t : unitInterval) : WedgeIntervals n :=
  if m.1 % 2 = 0 then
    wedgeMk n (clampUnitInterval ((m : ℝ) + 1 - 2 * ((n : ℝ) - 1) * t)) ⟨m.1 / 2, by omega⟩
  else
    wedgeMk n (clampUnitInterval (2 * ((n : ℝ) - 1) * t - (m : ℝ))) ⟨m.1 / 2 + 1, by omega⟩

private theorem continuous_wedgeWalkPiece (n : ℕ) (hn : 2 ≤ n) (m : Fin (2 * (n - 1))) :
    Continuous (wedgeWalkPiece n hn m) := by
  change Continuous (fun t ↦ wedgeWalkPiece n hn m t)
  by_cases hm : m.1 % 2 = 0
  · simp only [wedgeWalkPiece, hm, ↓reduceIte]
    exact (continuous_wedgeMk n _).comp (continuous_clampUnitInterval.comp
      (continuous_const.sub (continuous_const.mul continuous_subtype_val)))
  · simp only [wedgeWalkPiece, hm, ↓reduceIte]
    exact (continuous_wedgeMk n _).comp (continuous_clampUnitInterval.comp
      ((continuous_const.mul continuous_subtype_val).sub continuous_const))

private noncomputable def wedgeWalkIdx (n : ℕ) (hn : 2 ≤ n) (t : unitInterval) :
    Fin (2 * (n - 1)) :=
  ⟨min (Nat.floor (2 * ((n : ℝ) - 1) * t)) (2 * (n - 1) - 1), by omega⟩

private noncomputable def wedgeWalkFun (n : ℕ) (hn : 2 ≤ n) (t : unitInterval) :
    WedgeIntervals n :=
  wedgeWalkPiece n hn (wedgeWalkIdx n hn t) t

private def wedgeWalkSeg (n : ℕ) (m : Fin (2 * (n - 1))) : Set unitInterval :=
  {t : unitInterval | (m : ℝ) ≤ 2 * ((n : ℝ) - 1) * t ∧
    2 * ((n : ℝ) - 1) * t ≤ (m : ℝ) + 1}

private theorem isClosed_wedgeWalkSeg (n : ℕ) (m : Fin (2 * (n - 1))) :
    IsClosed (wedgeWalkSeg n m) :=
  (isClosed_le continuous_const (continuous_const.mul continuous_subtype_val)).inter
    (isClosed_le (continuous_const.mul continuous_subtype_val) continuous_const)

private theorem mem_wedgeWalkSeg_idx (n : ℕ) (hn : 2 ≤ n) (t : unitInterval) :
    t ∈ wedgeWalkSeg n (wedgeWalkIdx n hn t) := by
  let x : ℝ := 2 * ((n : ℝ) - 1) * t
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : 0 ≤ x := mul_nonneg (mul_nonneg zero_le_two (by linarith)) t.2.1
  have hcast : 2 * ((n : ℝ) - 1) = ((2 * (n - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one]
  have hxub : x ≤ ((2 * (n - 1) : ℕ) : ℝ) := by
    rw [← hcast]
    exact mul_le_of_le_one_right (mul_nonneg zero_le_two (by linarith)) t.2.2
  dsimp [wedgeWalkSeg, wedgeWalkIdx]
  rcases lt_or_eq_of_le hxub with hxlt | hxeq
  · have hfl_lt : Nat.floor x < 2 * (n - 1) := Nat.floor_lt hx0 |>.mpr hxlt
    have hmin : min (Nat.floor x) (2 * (n - 1) - 1) = Nat.floor x := min_eq_left (by omega)
    rw [hmin]
    exact ⟨Nat.floor_le hx0, (Nat.lt_floor_add_one x).le⟩
  · have hfl_eq : Nat.floor x = 2 * (n - 1) := by
      rw [hxeq, Nat.floor_natCast]
    have hmin : min (Nat.floor x) (2 * (n - 1) - 1) = 2 * (n - 1) - 1 := by omega
    rw [hmin, Nat.cast_sub (by omega), Nat.cast_one]
    have hcast' : ((2 * (n - 1) : ℕ) : ℝ) = x := hxeq.symm
    change ((2 * (n - 1) : ℕ) : ℝ) - 1 ≤ x ∧ x ≤ ((2 * (n - 1) : ℕ) : ℝ) - 1 + 1
    exact ⟨by linarith, by linarith⟩

private theorem wedgeWalkPiece_eq_of_mem (n : ℕ) (hn : 2 ≤ n)
    {m₁ m₂ : Fin (2 * (n - 1))} {t : unitInterval}
    (h₁ : t ∈ wedgeWalkSeg n m₁) (h₂ : t ∈ wedgeWalkSeg n m₂) :
    wedgeWalkPiece n hn m₁ t = wedgeWalkPiece n hn m₂ t := by
  wlog hm : m₁.1 ≤ m₂.1 generalizing m₁ m₂
  · exact (this h₂ h₁ (le_of_not_ge hm)).symm
  have hle : (m₂ : ℝ) ≤ (m₁ : ℝ) + 1 := h₂.1.trans h₁.2
  have hnat : m₂.1 ≤ m₁.1 + 1 := by exact_mod_cast hle
  rcases eq_or_lt_of_le hm with heq | hlt
  · exact congrArg (fun m ↦ wedgeWalkPiece n hn m t) (Fin.ext heq)
  · have hsucc : m₂.1 = m₁.1 + 1 := by omega
    have hm₂r : (m₂ : ℝ) = (m₁ : ℝ) + 1 := by exact_mod_cast hsucc
    have hx : 2 * ((n : ℝ) - 1) * t = (m₁ : ℝ) + 1 := by linarith [h₁.2, h₂.1]
    dsimp [wedgeWalkPiece]
    by_cases hpar : m₁.1 % 2 = 0
    · have hpar₂ : m₂.1 % 2 ≠ 0 := by omega
      simp only [hpar, ↓reduceIte, hpar₂]
      have h0a : clampUnitInterval ((m₁ : ℝ) + 1 - 2 * ((n : ℝ) - 1) * t) = 0 :=
        Subtype.ext (by simp [clampUnitInterval, hx])
      have h0b : clampUnitInterval (2 * ((n : ℝ) - 1) * t - (m₂ : ℝ)) = 0 :=
        Subtype.ext (by simp [clampUnitInterval, hx, hm₂r])
      rw [h0a, h0b, wedgeMk_zero]
    · have hpar₂ : m₂.1 % 2 = 0 := by omega
      simp only [hpar, ↓reduceIte, hpar₂]
      have h1a : clampUnitInterval (2 * ((n : ℝ) - 1) * t - (m₁ : ℝ)) = 1 :=
        Subtype.ext (by simp [clampUnitInterval, hx])
      have h1b : clampUnitInterval ((m₂ : ℝ) + 1 - 2 * ((n : ℝ) - 1) * t) = 1 :=
        Subtype.ext (by simp [clampUnitInterval, hx, hm₂r])
      have hidx : (⟨m₁.1 / 2 + 1, by omega⟩ : Fin n) = ⟨m₂.1 / 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1a, h1b, hidx]

private theorem wedgeWalkFun_eq_piece (n : ℕ) (hn : 2 ≤ n) (m : Fin (2 * (n - 1)))
    {t : unitInterval} (ht : t ∈ wedgeWalkSeg n m) :
    wedgeWalkFun n hn t = wedgeWalkPiece n hn m t :=
  wedgeWalkPiece_eq_of_mem n hn (mem_wedgeWalkSeg_idx n hn t) ht

private noncomputable def wedgeWalk (n : ℕ) (hn : 2 ≤ n) :
    C(unitInterval, WedgeIntervals n) where
  toFun := wedgeWalkFun n hn
  continuous_toFun := by
    rw [← continuousOn_univ]
    have huniv : (univ : Set unitInterval) = ⋃ m : Fin (2 * (n - 1)), wedgeWalkSeg n m :=
      (eq_univ_iff_forall.mpr fun t ↦ mem_iUnion.mpr ⟨_, mem_wedgeWalkSeg_idx n hn t⟩).symm
    rw [huniv]
    refine (locallyFinite_of_finite _).continuousOn_iUnion (isClosed_wedgeWalkSeg n) fun m ↦ ?_
    exact (continuous_wedgeWalkPiece n hn m).continuousOn.congr
      fun _ ht ↦ wedgeWalkFun_eq_piece n hn m ht

private theorem wedgeWalk_altEvalPt (n : ℕ) (hn : 2 ≤ n) (j : Fin n) :
    wedgeWalk n hn (altEvalPt n hn j) = wedgeMk n 1 j := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  have hx : 2 * ((n : ℝ) - 1) * (altEvalPt n hn j : ℝ) = 2 * (j : ℝ) := by
    rw [altEvalPt_val]
    field_simp [hne]
  by_cases hj : j.1 < n - 1
  · let m : Fin (2 * (n - 1)) := ⟨2 * j.1, by omega⟩
    have hm : altEvalPt n hn j ∈ wedgeWalkSeg n m := by
      dsimp [wedgeWalkSeg]
      have hmr : (m : ℝ) = 2 * (j : ℝ) := by simp [m]
      rw [hx, hmr]
      exact ⟨le_rfl, by linarith⟩
    change wedgeWalkFun n hn (altEvalPt n hn j) = wedgeMk n 1 j
    rw [wedgeWalkFun_eq_piece n hn m hm]
    dsimp [wedgeWalkPiece]
    have hpar : m.1 % 2 = 0 := by simp [m]
    have h1 : clampUnitInterval ((m : ℝ) + 1 - 2 * ((n : ℝ) - 1) * (altEvalPt n hn j : ℝ)) = 1 :=
      Subtype.ext (by
        have hmr : (m : ℝ) = 2 * (j : ℝ) := by simp [m]
        dsimp [clampUnitInterval]; rw [hx, hmr]; norm_num)
    have hidx : (⟨m.1 / 2, by omega⟩ : Fin n) = j := Fin.ext (by simp [m])
    simp only [hpar, ↓reduceIte, h1, hidx]
  · let m : Fin (2 * (n - 1)) := ⟨2 * (n - 1) - 1, by omega⟩
    have hj_eq : j.1 = n - 1 := by have := j.isLt; omega
    have hjr : (j : ℝ) = (n : ℝ) - 1 := by
      rw [hj_eq, Nat.cast_sub (by omega), Nat.cast_one]
    have hmr : (m : ℝ) = 2 * (j : ℝ) - 1 := by
      simp only [m]
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_sub (by omega), Nat.cast_one, hjr]
    have hm : altEvalPt n hn j ∈ wedgeWalkSeg n m := by
      dsimp [wedgeWalkSeg]
      rw [hx, hmr]
      exact ⟨by linarith, by linarith⟩
    change wedgeWalkFun n hn (altEvalPt n hn j) = wedgeMk n 1 j
    rw [wedgeWalkFun_eq_piece n hn m hm]
    dsimp [wedgeWalkPiece]
    have hpar : m.1 % 2 ≠ 0 := by simp [m]; omega
    have h1 : clampUnitInterval (2 * ((n : ℝ) - 1) * (altEvalPt n hn j : ℝ) - (m : ℝ)) = 1 :=
      Subtype.ext (by dsimp [clampUnitInterval]; rw [hx, hmr]; norm_num)
    have hidx : (⟨m.1 / 2 + 1, by omega⟩ : Fin n) = j := Fin.ext (by simp [m]; omega)
    simp only [hpar, ↓reduceIte, h1, hidx]

/-- For $n \ge 2$, the sectional category of $e'_n : C([0, 1], X) \to X^n$ equals
$\mathsf{TC}_n(X) = \mathrm{secat}(e_n)$. -/
theorem sectionalCategory_pathEvalAltMap_eq_topologicalComplexity
    (X : Type*) [TopologicalSpace X] (n : ℕ) (hn : 2 ≤ n) :
    sectionalCategory (pathEvalAltMap X n hn) = topologicalComplexity X n := by
  rw [topologicalComplexity_def, sectionalCategory_def, sectionalCategory_def]
  apply le_antisymm
  · refine sInf_le_sInf ?_
    rintro k ⟨m, U, s', hk, hopen, hcov, hsec⟩
    let s : ∀ i : Fin m, C(U i, C(unitInterval, X)) := fun i ↦
      ⟨fun u ↦ (s' i u).comp (wedgeWalk n hn),
        (ContinuousMap.continuous_precomp (wedgeWalk n hn)).comp (s' i).continuous⟩
    refine ⟨m, U, s, hk, hopen, hcov, fun i u ↦ ?_⟩
    ext j
    have hj := congrFun (hsec i u) j
    simp only [pathEvalMap_apply] at hj
    simp only [pathEvalAltMap_apply]
    change s' i u (wedgeWalk n hn (altEvalPt n hn j)) = u.1 j
    rw [wedgeWalk_altEvalPt]
    exact hj
  · refine sInf_le_sInf ?_
    rintro k ⟨m, U, s, hk, hopen, hcov, hsec⟩
    let s' : ∀ i : Fin m, C(U i, C(WedgeIntervals n, X)) := fun i ↦
      ⟨fun u ↦ (s i u).comp (wedgeToInterval n hn),
        (ContinuousMap.continuous_precomp (wedgeToInterval n hn)).comp (s i).continuous⟩
    refine ⟨m, U, s', hk, hopen, hcov, fun i u ↦ ?_⟩
    ext j
    have hj := congrFun (hsec i u) j
    simp only [pathEvalAltMap_apply] at hj
    simp only [pathEvalMap_apply]
    change s i u (wedgeToInterval n hn (wedgeMk n 1 j)) = u.1 j
    rw [wedgeToInterval_wedgeMk_one]
    exact hj

end AltEval

/-! ### 2. Identification with Farber Topological Complexity for `n = 2` -/

section FarberTC

private theorem sectionalCategory_le_of_homeomorph
    {E₁ E₂ B₁ B₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    [TopologicalSpace B₁] [TopologicalSpace B₂]
    {q₁ : E₁ → B₁} {q₂ : E₂ → B₂} (eE : E₁ ≃ₜ E₂) (eB : B₁ ≃ₜ B₂)
    (hcomm : ∀ x, eB (q₁ x) = q₂ (eE x)) :
    sectionalCategory q₁ ≤ sectionalCategory q₂ := by
  rw [sectionalCategory_def, sectionalCategory_def]
  refine sInf_le_sInf ?_
  rintro k ⟨m, V, s₂, hk, hVopen, hVcov, hsec⟩
  let U : Fin m → Set B₁ := fun i ↦ eB ⁻¹' V i
  let s₁ : ∀ i : Fin m, C(U i, E₁) := fun i ↦
    ⟨fun u ↦ eE.symm (s₂ i ⟨eB u.1, u.2⟩),
      eE.symm.continuous.comp ((s₂ i).continuous.comp
        ((eB.continuous.comp continuous_subtype_val).subtype_mk _))⟩
  refine ⟨m, U, s₁, hk, fun i ↦ (hVopen i).preimage eB.continuous, ?_, fun i u ↦ ?_⟩
  · refine eq_univ_iff_forall.mpr fun b ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hVcov ▸ trivial : eB b ∈ ⋃ i, V i)
    exact mem_iUnion.mpr ⟨i, hi⟩
  · apply eB.injective
    calc eB (q₁ (s₁ i u))
      _ = q₂ (eE (eE.symm (s₂ i ⟨eB u.1, u.2⟩))) := hcomm _
      _ = q₂ (s₂ i ⟨eB u.1, u.2⟩) := by rw [eE.apply_symm_apply]
      _ = eB u.1 := hsec i ⟨eB u.1, u.2⟩

private theorem sectionalCategory_congr_of_homeomorph
    {E₁ E₂ B₁ B₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    [TopologicalSpace B₁] [TopologicalSpace B₂]
    {q₁ : E₁ → B₁} {q₂ : E₂ → B₂} (eE : E₁ ≃ₜ E₂) (eB : B₁ ≃ₜ B₂)
    (hcomm : ∀ x, eB (q₁ x) = q₂ (eE x)) :
    sectionalCategory q₁ = sectionalCategory q₂ := by
  refine le_antisymm (sectionalCategory_le_of_homeomorph eE eB hcomm)
    (sectionalCategory_le_of_homeomorph eE.symm eB.symm fun y ↦ ?_)
  apply eB.injective
  rw [eB.apply_symm_apply, hcomm (eE.symm y), eE.apply_symm_apply]

private def fin2ProdHomeomorph (X : Type*) [TopologicalSpace X] :
    (Fin 2 → X) ≃ₜ X × X where
  toFun x := (x 0, x 1)
  invFun p j := if j = 0 then p.1 else p.2
  left_inv x := by
    ext j
    fin_cases j <;> rfl
  right_inv p := by
    ext <;> simp
  continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
  continuous_invFun := continuous_pi fun j ↦ by
    by_cases hj : j = 0
    · simpa [hj] using continuous_fst
    · simpa [hj] using continuous_snd

/-- Identification of $\mathsf{TC}_2(X)$ with the sectional category of the free-path endpoint
evaluation map $C([0, 1], X) \to X \times X$. -/
theorem topologicalComplexity_two_eq_sectionalCategory_freePathEndpoints
    (X : Type*) [TopologicalSpace X] :
    topologicalComplexity X 2 = sectionalCategory (TauCeti.freePathEndpoints X) := by
  rw [← sectionalCategory_pathEvalAltMap_eq_topologicalComplexity X 2 le_rfl]
  refine sectionalCategory_congr_of_homeomorph (Homeomorph.refl C(unitInterval, X))
    (fin2ProdHomeomorph X) fun α ↦ ?_
  have h1 : altEvalPt 2 le_rfl 1 = 1 := altEvalPt_last 2 le_rfl
  ext
  · simp [fin2ProdHomeomorph, pathEvalAltMap]
  · simp [fin2ProdHomeomorph, pathEvalAltMap, h1]

/-- Identification $\mathsf{TC}_2(X) = \mathsf{TC}(X)$ with Farber's unnormalized topological
complexity count `TauCeti.topologicalComplexityCount X`. -/
theorem topologicalComplexity_two_eq_tauCeti (X : Type*) [TopologicalSpace X] :
    topologicalComplexity X 2 = TauCeti.topologicalComplexityCount X := by
  rw [topologicalComplexity_two_eq_sectionalCategory_freePathEndpoints,
    sectionalCategory_eq_strictSectionalCategoryCount,
    TauCeti.topologicalComplexityCount_def]
  exact (TauCeti.isHurewiczFibration_freePathEndpoints X).strictSectionalCategoryCount_eq univ

end FarberTC

/-! ### 3. Monotonicity, Homotopy Invariance, and Contractibility Criterion -/

section Properties

/-- For $n \ge 1$, higher topological complexity satisfies $\mathsf{TC}_n(X) \le
\mathsf{TC}_{n+1}(X)$. -/
theorem topologicalComplexity_le_succ (X : Type*) [TopologicalSpace X] {n : ℕ} (hn : 1 ≤ n) :
    topologicalComplexity X n ≤ topologicalComplexity X (n + 1) := by
  let extend : (Fin n → X) → (Fin (n + 1) → X) := fun x j ↦
    if hj : j.1 < n then x ⟨j.1, hj⟩ else x ⟨0, hn⟩
  have hext : Continuous extend := continuous_pi fun j ↦ by
    by_cases hj : j.1 < n
    · simpa [extend, hj] using continuous_apply (⟨j.1, hj⟩ : Fin n)
    · simpa [extend, hj] using continuous_apply (⟨0, hn⟩ : Fin n)
  let incl : C(WedgeIntervals n, WedgeIntervals (n + 1)) :=
    wedgeLift (fun j ↦ ⟨fun t ↦ wedgeMk (n + 1) t j.castSucc,
        continuous_wedgeMk (n + 1) j.castSucc⟩)
      fun j₁ j₂ ↦ wedgeMk_zero (n + 1) _ _
  rw [topologicalComplexity_def, topologicalComplexity_def, sectionalCategory_def,
    sectionalCategory_def]
  refine sInf_le_sInf ?_
  rintro k ⟨m, V, s', hk, hVopen, hVcov, hsec⟩
  let U : Fin m → Set (Fin n → X) := fun i ↦ extend ⁻¹' V i
  let s : ∀ i : Fin m, C(U i, C(WedgeIntervals n, X)) := fun i ↦
    ⟨fun u ↦ (s' i ⟨extend u.1, u.2⟩).comp incl,
      (ContinuousMap.continuous_precomp incl).comp
        ((s' i).continuous.comp ((hext.comp continuous_subtype_val).subtype_mk _))⟩
  refine ⟨m, U, s, hk, fun i ↦ (hVopen i).preimage hext, ?_, fun i u ↦ ?_⟩
  · refine eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hVcov ▸ trivial : extend x ∈ ⋃ i, V i)
    exact mem_iUnion.mpr ⟨i, hi⟩
  · ext j
    have hj := congrFun (hsec i ⟨extend u.1, u.2⟩) j.castSucc
    simp only [pathEvalMap_apply] at hj ⊢
    change s' i ⟨extend u.1, u.2⟩ (incl (wedgeMk n 1 j)) = u.1 j
    have hincl : incl (wedgeMk n 1 j) = wedgeMk (n + 1) 1 j.castSucc :=
      wedgeLift_apply _ _ 1 j
    rw [hincl, hj]
    simp [extend, j.isLt]

/-- Monotonicity of higher topological complexity: for $1 \le m \le n$,
$\mathsf{TC}_m(X) \le \mathsf{TC}_n(X)$. -/
theorem topologicalComplexity_mono (X : Type*) [TopologicalSpace X] {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    topologicalComplexity X m ≤ topologicalComplexity X n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hmk ih => exact ih.trans (topologicalComplexity_le_succ X (hm.trans hmk))

/-- If $X$ is homotopy dominated by $Y$ ($g \circ f \simeq \mathrm{id}_X$), then
$\mathsf{TC}_n(X) \le \mathsf{TC}_n(Y)$. -/
theorem topologicalComplexity_le_of_homotopyDominated
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (f : C(X, Y)) (g : C(Y, X)) (h : (g.comp f).Homotopic (ContinuousMap.id X)) :
    topologicalComplexity X n ≤ topologicalComplexity Y n := by
  rw [topologicalComplexity_eq_sInf_homotopic, topologicalComplexity_eq_sInf_homotopic]
  refine sInf_le_sInf ?_
  rintro k ⟨m, V, hk, hVopen, hVcov, hVhom⟩
  let fn : C(Fin n → X, Fin n → Y) :=
    ⟨fun x j ↦ f (x j), continuous_pi fun j ↦ f.continuous.comp (continuous_apply j)⟩
  let U : Fin m → Set (Fin n → X) := fun i ↦ fn ⁻¹' V i
  refine ⟨m, U, hk, fun i ↦ (hVopen i).preimage fn.continuous, ?_, fun i ↦ ?_⟩
  · refine eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hVcov ▸ trivial : fn x ∈ ⋃ i, V i)
    exact mem_iUnion.mpr ⟨i, hi⟩
  · rw [homotopicFamily_iff]
    have hVi := (homotopicFamily_iff _).mp (hVhom i)
    intro j k
    let fnU : C(U i, V i) :=
      ⟨fun u ↦ ⟨fn u.1, u.2⟩, (fn.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have h1 : (subsetProj (U i) j).Homotopic (g.comp ((subsetProj (V i) j).comp fnU)) := by
      have hleft : subsetProj (U i) j = (ContinuousMap.id X).comp (subsetProj (U i) j) := rfl
      have hright : g.comp ((subsetProj (V i) j).comp fnU) =
          (g.comp f).comp (subsetProj (U i) j) := by
        ext u; simp [fnU, fn]
      rw [hleft, hright]
      exact h.symm.comp (ContinuousMap.Homotopic.refl _)
    have h2 : (g.comp ((subsetProj (V i) j).comp fnU)).Homotopic
        (g.comp ((subsetProj (V i) k).comp fnU)) :=
      (ContinuousMap.Homotopic.refl g).comp
        ((hVi j k).comp (ContinuousMap.Homotopic.refl fnU))
    have h3 : (g.comp ((subsetProj (V i) k).comp fnU)).Homotopic (subsetProj (U i) k) := by
      have hleft : g.comp ((subsetProj (V i) k).comp fnU) =
          (g.comp f).comp (subsetProj (U i) k) := by
        ext u; simp [fnU, fn]
      have hright : subsetProj (U i) k = (ContinuousMap.id X).comp (subsetProj (U i) k) := rfl
      rw [hleft, hright]
      exact h.comp (ContinuousMap.Homotopic.refl _)
    exact (h1.trans h2).trans h3

/-- Homotopy invariance of higher topological complexity: homotopy equivalent spaces have equal
$\mathsf{TC}_n$. -/
theorem topologicalComplexity_congr_of_homotopyEquiv
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    topologicalComplexity X n = topologicalComplexity Y n :=
  le_antisymm
    (topologicalComplexity_le_of_homotopyDominated e.toFun e.invFun e.left_inv)
    (topologicalComplexity_le_of_homotopyDominated e.invFun e.toFun e.right_inv)

private theorem one_le_topologicalComplexity (X : Type*) [TopologicalSpace X]
    [Nonempty X] (n : ℕ) : 1 ≤ topologicalComplexity X n := by
  rw [topologicalComplexity_def, sectionalCategory_def]
  refine le_sInf ?_
  rintro k ⟨m, U, _, rfl, _, hcov, _⟩
  by_cases hm : m = 0
  · subst hm
    have h0 : (fun _ : Fin n ↦ Classical.arbitrary X) ∈ (⋃ i : Fin 0, U i) := hcov ▸ trivial
    simp at h0
  · exact_mod_cast Nat.pos_of_ne_zero hm

private theorem symmetricTC_unit (n : ℕ) : symmetricTC Unit n = 1 := by
  refine le_antisymm ?_ ?_
  · rw [symmetricTC_def, equivariantSectionalCategory_def]
    refine sInf_le ?_
    let s : Fin 1 → C((univ : Set (Fin n → Unit)), C(WedgeIntervals n, Unit)) :=
      fun _ ↦ ContinuousMap.const _ (ContinuousMap.const _ ())
    refine ⟨1, fun _ ↦ univ, s, fun _ _ _ _ ↦ trivial, rfl, fun _ ↦ isOpen_univ,
      iUnion_const _, fun _ _ ↦ by ext, fun _ _ _ _ ↦ by ext⟩
  · exact (one_le_topologicalComplexity Unit n).trans
      (topologicalComplexity_le_symmetricTC Unit n)

/-- On any contractible space $X$, $\mathsf{TC}_n(X) = 1$ for all $n \ge 0$. -/
theorem topologicalComplexity_of_contractibleSpace (X : Type*) [TopologicalSpace X]
    [ContractibleSpace X] (n : ℕ) : topologicalComplexity X n = 1 := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  rw [topologicalComplexity_congr_of_homotopyEquiv e n]
  exact le_antisymm
    ((topologicalComplexity_le_symmetricTC Unit n).trans (symmetricTC_unit n).le)
    (one_le_topologicalComplexity Unit n)

/-- On any contractible space $X$, $\mathsf{TC}^\Sigma_n(X) = 1$ for all $n \ge 0$. -/
theorem symmetricTC_of_contractibleSpace (X : Type*) [TopologicalSpace X]
    [ContractibleSpace X] (n : ℕ) : symmetricTC X n = 1 := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  rw [symmetricTC_congr_of_homotopyEquiv e n]
  exact symmetricTC_unit n

private theorem nonempty_of_topologicalComplexity_eq_one {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 1 ≤ n) (h : topologicalComplexity X n = 1) : Nonempty X := by
  by_contra hne
  have hemp : IsEmpty X := not_nonempty_iff.mp hne
  have hemp_pow : IsEmpty (Fin n → X) := ⟨fun x ↦ hemp.elim (x ⟨0, hn⟩)⟩
  have h0 : topologicalComplexity X n = 0 := by
    rw [topologicalComplexity_def, sectionalCategory_def]
    refine le_antisymm (sInf_le ?_) bot_le
    refine ⟨0, Fin.elim0, fun i ↦ i.elim0, rfl, fun i ↦ i.elim0,
      Set.eq_univ_of_forall fun x ↦ hemp_pow.elim x, fun i ↦ i.elim0⟩
  rw [h0] at h
  exact zero_ne_one h

/-- Contractibility criterion: for any $n \ge 2$, $\mathsf{TC}_n(X) = 1$ if and only if $X$ is
contractible. -/
theorem topologicalComplexity_eq_one_iff_contractibleSpace (X : Type*) [TopologicalSpace X]
    {n : ℕ} (hn : 2 ≤ n) : topologicalComplexity X n = 1 ↔ ContractibleSpace X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ topologicalComplexity_of_contractibleSpace X n⟩
  have : Nonempty X := nonempty_of_topologicalComplexity_eq_one (by omega) h
  have hle : TauCeti.topologicalComplexityCount X ≤ 1 := by
    rw [← topologicalComplexity_two_eq_tauCeti]
    exact (topologicalComplexity_mono X (by omega) hn).trans h.le
  rw [TauCeti.topologicalComplexityCount_eq_topologicalComplexity_add_one] at hle
  have h0 : TauCeti.topologicalComplexity X = 0 := by
    have htsub : TauCeti.topologicalComplexity X + 1 - 1 ≤ 1 - 1 := tsub_le_tsub_right hle 1
    simpa using htsub
  exact TauCeti.topologicalComplexity_eq_zero_iff.mp h0

/-- Contractibility criterion for symmetric topological complexity: for any $n \ge 2$,
$\mathsf{TC}^\Sigma_n(X) = 1$ if and only if $X$ is contractible. -/
theorem symmetricTC_eq_one_iff_contractibleSpace (X : Type*) [TopologicalSpace X]
    {n : ℕ} (hn : 2 ≤ n) : symmetricTC X n = 1 ↔ ContractibleSpace X := by
  refine ⟨fun h ↦ ?_, fun _ ↦ symmetricTC_of_contractibleSpace X n⟩
  have hne : Nonempty X := by
    by_contra hne'
    have hemp : IsEmpty X := not_nonempty_iff.mp hne'
    have hemp_pow : IsEmpty (Fin n → X) := ⟨fun x ↦ hemp.elim (x ⟨0, by omega⟩)⟩
    have h0 : symmetricTC X n = 0 := by
      rw [symmetricTC_def, equivariantSectionalCategory_def]
      refine le_antisymm (sInf_le ?_) bot_le
      refine ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, rfl, fun i ↦ i.elim0,
        Set.eq_univ_of_forall fun x ↦ hemp_pow.elim x, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    rw [h0] at h
    exact zero_ne_one h
  have htc : topologicalComplexity X n = 1 :=
    le_antisymm ((topologicalComplexity_le_symmetricTC X n).trans h.le)
      (one_le_topologicalComplexity X n)
  exact (topologicalComplexity_eq_one_iff_contractibleSpace X hn).mp htc

end Properties

end Papers.arxiv_2104_03038
