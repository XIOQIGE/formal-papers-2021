module

public import PaperLib.GroupTheory.GeometricGroupTheory.Distortion
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2104_11973.Defs

import Mathlib.Data.Nat.Log

/-!
# Logarithmic Word-Length Bounds for Conjugates by Circle Rotations

This module formalizes Lemma 1 (``) of Banecki and Szarek,
*Distortion in the group of circle homeomorphisms* (`arXiv:2104.11973v1`), together with compiling
counterexamples and direct negations documenting the literal $n = 1$ boundary condition in the
source statement and the repaired logarithmic bounds for both integer (`n : ℤ`) and natural
(`n : ℕ`) exponents across any interpolating circle subgroup
(`Papers.arxiv_2104_11973.IsInterpolatingCircleSubgroup`), specialized to
$\mathrm{PAff}_+(\mathbf{S}^1)$, $\mathrm{Diff}_+^\infty(\mathbb{R}/\mathbb{Z})$, and
$\mathrm{Diff}^\infty(\mathbb{R}/\mathbb{Z})$.

The development proceeds in three stages:

1. **Boundary refutations ($n = 1$)**:
   `Papers.arxiv_2104_11973.not_wordDist_conj_le_mul_log_at_one` refutes the literal $n = 1$
   inequality $d_S(t g t^{-1}, 1) \le C \log 1$ in any group whenever $g \neq 1$ and
   $t g t^{-1} \in \langle S \rangle$, specialized to concrete non-identity locally trivial and
   rotational witnesses in `Dynamics.paffPosCircleSubgroup` and
   `TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞`, together with direct negations of the literal universal
   statements (`Papers.arxiv_2104_11973.not_lemma1_literal_paffPos` and
   `Papers.arxiv_2104_11973.not_lemma1_literal_diff`).
2. **Conjugation identity and halving recursion**:
   `Papers.arxiv_2104_11973.conj_eq_conj_of_eqOn_compl` shows that conjugates of a homeomorphism
   trivial on $I$ depend only on the conjugator outside $I$. Shifting $I$ to contain $(a, 1) \bmod
   1$,
   choosing $m \ge 1$ with $a + 2 / m < 1$, and realizing a half-slope circle homeomorphism
   $h \in G$ on $[0, a + 2/m]$ via 2-node interpolation yields a 3-generator halving recursion
   approximating $T_\theta^n$ off $(a, 1) \bmod 1$ with word length at most
   $(3m + 3)(\lfloor \log_2 n \rfloor + 1)$ simultaneously for $\theta = \pm \alpha$.
3. **Repaired logarithmic bounds**: both $d_S(T_\alpha^n g T_\alpha^{-n}, 1) \le C \log |n|$
   (for $|n| \ge 2$) and $d_S(T_\alpha^n g T_\alpha^{-n}, 1) \le C (\log |n| + 1)$
   (for $|n| \ge 1$) hold for arbitrary (not necessarily irrational) rotation angles $\alpha$ and
   any $g \in G_{\mathrm{triv}} \cup \mathrm{T}$, both in the ambient group and inside an
   explicit finitely generated subgroup $H = \langle S \rangle$.

## Main declarations

- `Papers.arxiv_2104_11973.not_wordDist_conj_le_mul_log_at_one`,
  `Papers.arxiv_2104_11973.lemma1_counterexample_paffPos`,
  `Papers.arxiv_2104_11973.lemma1_counterexample_rot_paffPos`,
  `Papers.arxiv_2104_11973.lemma1_counterexample_diff`,
  `Papers.arxiv_2104_11973.lemma1_counterexample_rot_diff`,
  `Papers.arxiv_2104_11973.not_lemma1_literal_paffPos`,
  `Papers.arxiv_2104_11973.not_lemma1_literal_diff`.
- `Papers.arxiv_2104_11973.conj_eq_conj_of_eqOn_compl`.
- `Papers.arxiv_2104_11973.lemma1_zpow_of_isInterpolatingCircleSubgroup`,
  `Papers.arxiv_2104_11973.lemma1_of_isInterpolatingCircleSubgroup`,
  `Papers.arxiv_2104_11973.lemma1_zpow_paffPos`, `Papers.arxiv_2104_11973.lemma1_paffPos`,
  `Papers.arxiv_2104_11973.lemma1_fg_paffPos`,
  `Papers.arxiv_2104_11973.lemma1_zpow_orientationPreservingDiffSubgroup`,
  `Papers.arxiv_2104_11973.lemma1_orientationPreservingDiffSubgroup`,
  `Papers.arxiv_2104_11973.lemma1_zpow_diff`, `Papers.arxiv_2104_11973.lemma1_diff`,
  `Papers.arxiv_2104_11973.lemma1_fg_diff`.

## Source correspondence

- Specification file: `main.tex` (`arXiv:2104.11973v1`)
- Lines 203–208 (``): repaired statements
  `Papers.arxiv_2104_11973.lemma1_zpow_of_isInterpolatingCircleSubgroup`,
  `Papers.arxiv_2104_11973.lemma1_of_isInterpolatingCircleSubgroup`,
  `Papers.arxiv_2104_11973.lemma1_zpow_paffPos`, `Papers.arxiv_2104_11973.lemma1_paffPos`,
  `Papers.arxiv_2104_11973.lemma1_fg_paffPos`,
  `Papers.arxiv_2104_11973.lemma1_zpow_orientationPreservingDiffSubgroup`,
  `Papers.arxiv_2104_11973.lemma1_orientationPreservingDiffSubgroup`,
  `Papers.arxiv_2104_11973.lemma1_zpow_diff`, `Papers.arxiv_2104_11973.lemma1_diff`,
  `Papers.arxiv_2104_11973.lemma1_fg_diff`; literal $n = 1$ counterexamples and negations
  `Papers.arxiv_2104_11973.not_wordDist_conj_le_mul_log_at_one`,
  `Papers.arxiv_2104_11973.lemma1_counterexample_paffPos`,
  `Papers.arxiv_2104_11973.lemma1_counterexample_rot_paffPos`,
  `Papers.arxiv_2104_11973.lemma1_counterexample_diff`,
  `Papers.arxiv_2104_11973.lemma1_counterexample_rot_diff`,
  `Papers.arxiv_2104_11973.not_lemma1_literal_paffPos`,
  `Papers.arxiv_2104_11973.not_lemma1_literal_diff`.
- Lines 246–268 (proof of ``): `Papers.arxiv_2104_11973.conj_eq_conj_of_eqOn_compl`
  and the interpolated halving recursion in Section `HalvingConstruction`.

## Formalization notes

1. `main.tex` (`arXiv:2104.11973v1`), lines 203–208 (``):
   the literal statement claims $d_{\mathcal{G}}(T_\alpha^n g T_\alpha^{-n}, \mathrm{id}) \le C \log
   n$
   for all $n \ge 1$. At $n = 1$, $\log 1 = 0$ so $C \log 1 = 0$, whereas for every
   $g \neq \mathrm{id}$ with $T_\alpha g T_\alpha^{-1} \in \langle \mathcal{G} \rangle$ we have
   $T_\alpha g T_\alpha^{-1} \neq \mathrm{id}$ and therefore
   $d_{\mathcal{G}}(T_\alpha g T_\alpha^{-1}, \mathrm{id}) \ge 1 > 0$. This is refuted in
   `Papers.arxiv_2104_11973.not_wordDist_conj_le_mul_log_at_one`,
   `Papers.arxiv_2104_11973.lemma1_counterexample_paffPos`,
   `Papers.arxiv_2104_11973.lemma1_counterexample_rot_paffPos`,
   `Papers.arxiv_2104_11973.lemma1_counterexample_diff`,
   `Papers.arxiv_2104_11973.lemma1_counterexample_rot_diff`,
   `Papers.arxiv_2104_11973.not_lemma1_literal_paffPos`, and
   `Papers.arxiv_2104_11973.not_lemma1_literal_diff`, and repaired by restricting $C \log |n|$ to
   $|n| \ge 2$ while establishing $C (\log |n| + 1)$ for all $|n| \ge 1$.
2. `main.tex` (`arXiv:2104.11973v1`), line 250
   (proof of ``): the induction writes "$h_0 = h$", where $h_0 = \mathrm{id}$ is intended
   (otherwise $h_1 = T_\alpha h$ fails to agree with $T_\alpha$ on $[0, a]$). The recursion here
   initializes $h_0 = 1$.
-/

public section

namespace Papers.arxiv_2104_11973

open Function Set Dynamics
open scoped ContDiff Manifold Pointwise

section BoundaryCounterexamples

private lemma wordDist_one_eq_wordLength {H : Type*} [Group H] (S : Set H) (x : H) :
    Group.wordDist S x 1 = (Group.wordLength S x : ℝ) := by
  rw [Group.wordDist_def, mul_one, Group.wordLength_inv]

/-- In any group `H`, if `g ≠ 1` and `t * g * t⁻¹ ∈ Subgroup.closure S`, then the word distance
`Group.wordDist S (t ^ 1 * g * (t ^ 1)⁻¹) 1` is at least `1` and hence cannot satisfy
`≤ C * Real.log 1` for any real constant `C`. -/
theorem not_wordDist_conj_le_mul_log_at_one {H : Type*} [Group H] {S : Set H} {t g : H}
    (hg : g ≠ 1) (hmem : t * g * t⁻¹ ∈ Subgroup.closure S) (C : ℝ) :
    ¬ (Group.wordDist S (t ^ (1 : ℕ) * g * (t ^ (1 : ℕ))⁻¹) 1 ≤ C * Real.log (1 : ℕ)) := by
  intro hle
  rw [pow_one, wordDist_one_eq_wordLength, Nat.cast_one, Real.log_one, mul_zero] at hle
  have hconj_ne : t * g * t⁻¹ ≠ 1 := by
    intro h1
    apply hg
    have h2 : t * g = t := by
      calc t * g = (t * g * t⁻¹) * t := by simp [mul_assoc]
        _ = 1 * t := by rw [h1]
        _ = t := one_mul t
    exact mul_left_cancel (h2.trans (mul_one t).symm)
  have hpos : 0 < Group.wordLength S (t * g * t⁻¹) :=
    Nat.pos_of_ne_zero (mt (Group.wordLength_eq_zero_iff hmem).mp hconj_ne)
  have hge : (1 : ℝ) ≤ (Group.wordLength S (t * g * t⁻¹) : ℝ) := by exact_mod_cast hpos
  linarith

/-- Concrete counterexample in `Dynamics.paffPosCircleSubgroup`: there exists an element
`g ∈ Papers.arxiv_2104_11973.circleHomeoTrivSet Dynamics.paffPosCircleSubgroup` such that for
every irrational `α`, every subset `S` whose generated subgroup contains `T_α g T_α⁻¹`, and every
`C > 0`, the literal `n ≥ 1` bound `Group.wordDist S (T_α^n g T_α^{-n}) 1 ≤ C * Real.log n` fails
at `n = 1`. -/
theorem lemma1_counterexample_paffPos :
    ∃ g ∈ circleHomeoTrivSet paffPosCircleSubgroup,
      ∀ (α : ℝ), Irrational α → ∀ (S : Set paffPosCircleSubgroup),
        paffPosRotHomeo (α : UnitAddCircle) * g *
            (paffPosRotHomeo (α : UnitAddCircle))⁻¹ ∈ Subgroup.closure S →
        ∀ C : ℝ, 0 < C →
          ¬ (∀ n : ℕ, 1 ≤ n →
            Group.wordDist S
              (paffPosRotHomeo (α : UnitAddCircle) ^ n * g *
                (paffPosRotHomeo (α : UnitAddCircle) ^ n)⁻¹) 1 ≤ C * Real.log (n : ℝ)) := by
  obtain ⟨g, hne, htriv⟩ := exists_ne_one_mem_circleHomeoTrivSet paffPosCircleSubgroup
  exact ⟨g, htriv, fun α _ S hmem C _ hle ↦
    not_wordDist_conj_le_mul_log_at_one hne hmem C (hle 1 le_rfl)⟩

/-- Concrete rotational counterexample in `Dynamics.paffPosCircleSubgroup`: the half-turn rotation
`Papers.arxiv_2104_11973.paffPosRotHomeo (1 / 2)` refutes the literal `n ≥ 1` inequality
`Group.wordDist S (T_α^n T_{1/2} T_α^{-n}) 1 ≤ C * Real.log n` at `n = 1` for every irrational
`α`, every subset `S` with `T_α T_{1/2} T_α^{-1} ∈ Subgroup.closure S`, and every `C > 0`. -/
theorem lemma1_counterexample_rot_paffPos :
    paffPosRotHomeo ((1 / 2 : ℝ) : UnitAddCircle) ∈ circleHomeoRotSet paffPosCircleSubgroup ∧
    ∀ (α : ℝ), Irrational α → ∀ (S : Set paffPosCircleSubgroup),
      paffPosRotHomeo (α : UnitAddCircle) * paffPosRotHomeo ((1 / 2 : ℝ) : UnitAddCircle) *
          (paffPosRotHomeo (α : UnitAddCircle))⁻¹ ∈ Subgroup.closure S →
      ∀ C : ℝ, 0 < C →
        ¬ (∀ n : ℕ, 1 ≤ n →
          Group.wordDist S
            (paffPosRotHomeo (α : UnitAddCircle) ^ n *
              paffPosRotHomeo ((1 / 2 : ℝ) : UnitAddCircle) *
              (paffPosRotHomeo (α : UnitAddCircle) ^ n)⁻¹) 1 ≤ C * Real.log (n : ℝ)) := by
  have hne : paffPosRotHomeo ((1 / 2 : ℝ) : UnitAddCircle) ≠ 1 := fun h1 ↦ by
    have hval : circleRotHomeo ((1 / 2 : ℝ) : UnitAddCircle) = 1 := by
      simpa [val_paffPosRotHomeo] using congrArg Subtype.val h1
    exact not_isTrivialOnOpenHomeo_half_rot (hval ▸ isTrivialOnOpenHomeo_one)
  exact ⟨paffPosRotHomeo_mem_circleHomeoRotSet _, fun α _ S hmem C _ hle ↦
    not_wordDist_conj_le_mul_log_at_one hne hmem C (hle 1 le_rfl)⟩

/-- Concrete counterexample in `TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞`: there exists a smooth
locally trivial diffeomorphism `g ∈ Papers.arxiv_2104_11973.smoothCircleTrivSet` such that for
every irrational `α`, every subset `S` whose generated subgroup contains `T_α g T_α⁻¹`, and every
`C > 0`, the literal `n ≥ 1` bound `Group.wordDist S (T_α^n g T_α^{-n}) 1 ≤ C * Real.log n` fails
at `n = 1`. -/
theorem lemma1_counterexample_diff :
    ∃ g ∈ smoothCircleTrivSet,
      ∀ (α : ℝ), Irrational α → ∀ (S : Set (TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞)),
        circleRotDiffeo (α : UnitAddCircle) * g *
            (circleRotDiffeo (α : UnitAddCircle))⁻¹ ∈ Subgroup.closure S →
        ∀ C : ℝ, 0 < C →
          ¬ (∀ n : ℕ, 1 ≤ n →
            Group.wordDist S
              (circleRotDiffeo (α : UnitAddCircle) ^ n * g *
                (circleRotDiffeo (α : UnitAddCircle) ^ n)⁻¹) 1 ≤ C * Real.log (n : ℝ)) := by
  obtain ⟨g, hne, htriv⟩ := exists_ne_one_mem_smoothCircleTrivSet
  exact ⟨g, htriv, fun α _ S hmem C _ hle ↦
    not_wordDist_conj_le_mul_log_at_one hne hmem C (hle 1 le_rfl)⟩

/-- Concrete rotational counterexample in `TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞`: the half-turn
rotation `Dynamics.circleRotDiffeo (1 / 2) ∈ Papers.arxiv_2104_11973.smoothCircleRotSet` refutes
the literal `n ≥ 1` inequality `Group.wordDist S (T_α^n T_{1/2} T_α^{-n}) 1 ≤ C * Real.log n` at
`n = 1` for every irrational `α`, every subset `S` with
`T_α T_{1/2} T_α^{-1} ∈ Subgroup.closure S`, and every `C > 0`. -/
theorem lemma1_counterexample_rot_diff :
    circleRotDiffeo ((1 / 2 : ℝ) : UnitAddCircle) ∈ smoothCircleRotSet ∧
    ∀ (α : ℝ), Irrational α → ∀ (S : Set (TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞)),
      circleRotDiffeo (α : UnitAddCircle) * circleRotDiffeo ((1 / 2 : ℝ) : UnitAddCircle) *
          (circleRotDiffeo (α : UnitAddCircle))⁻¹ ∈ Subgroup.closure S →
      ∀ C : ℝ, 0 < C →
        ¬ (∀ n : ℕ, 1 ≤ n →
          Group.wordDist S
            (circleRotDiffeo (α : UnitAddCircle) ^ n *
              circleRotDiffeo ((1 / 2 : ℝ) : UnitAddCircle) *
              (circleRotDiffeo (α : UnitAddCircle) ^ n)⁻¹) 1 ≤ C * Real.log (n : ℝ)) := by
  have hne : circleRotDiffeo ((1 / 2 : ℝ) : UnitAddCircle) ≠ 1 := fun h1 ↦ by
    have hval : circleRotHomeo ((1 / 2 : ℝ) : UnitAddCircle) = 1 := by
      rw [← toHomeomorph_circleRotDiffeo, h1]
      rfl
    exact not_isTrivialOnOpenHomeo_half_rot (hval ▸ isTrivialOnOpenHomeo_one)
  exact ⟨circleRotDiffeo_mem_smoothCircleRotSet _, fun α _ S hmem C _ hle ↦
    not_wordDist_conj_le_mul_log_at_one hne hmem C (hle 1 le_rfl)⟩

/-- Direct negation of the literal `n ≥ 1` universal statement of Lemma 1 in
`Dynamics.paffPosCircleSubgroup`, instantiated at `α = Real.sqrt 2`. -/
theorem not_lemma1_literal_paffPos :
    ¬ (∀ (α : ℝ), Irrational α →
      ∀ g ∈ circleHomeoTrivSet paffPosCircleSubgroup ∪
        circleHomeoRotSet paffPosCircleSubgroup,
      ∃ (S : Set paffPosCircleSubgroup) (C : ℝ), S.Finite ∧ 0 < C ∧
        paffPosRotHomeo (α : UnitAddCircle) ∈ Subgroup.closure S ∧ g ∈ Subgroup.closure S ∧
        ∀ n : ℕ, 1 ≤ n →
          Group.wordDist S
            (paffPosRotHomeo (α : UnitAddCircle) ^ n * g *
              (paffPosRotHomeo (α : UnitAddCircle) ^ n)⁻¹) 1 ≤ C * Real.log (n : ℝ)) := by
  intro hall
  obtain ⟨g, htriv, hcontra⟩ := lemma1_counterexample_paffPos
  obtain ⟨S, C, _, hC, ht, hg, hbound⟩ := hall (Real.sqrt 2) irrational_sqrt_two g (Or.inl htriv)
  have hmem :
      paffPosRotHomeo ((Real.sqrt 2 : ℝ) : UnitAddCircle) * g *
        (paffPosRotHomeo ((Real.sqrt 2 : ℝ) : UnitAddCircle))⁻¹ ∈ Subgroup.closure S :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ ht hg) (Subgroup.inv_mem _ ht)
  exact hcontra (Real.sqrt 2) irrational_sqrt_two S hmem C hC hbound

/-- Direct negation of the literal `n ≥ 1` universal statement of Lemma 1 in
`TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞`, instantiated at `α = Real.sqrt 2`. -/
theorem not_lemma1_literal_diff :
    ¬ (∀ (α : ℝ), Irrational α →
      ∀ g ∈ smoothCircleTrivSet ∪ smoothCircleRotSet,
      ∃ (S : Set (TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞)) (C : ℝ), S.Finite ∧ 0 < C ∧
        circleRotDiffeo (α : UnitAddCircle) ∈ Subgroup.closure S ∧ g ∈ Subgroup.closure S ∧
        ∀ n : ℕ, 1 ≤ n →
          Group.wordDist S
            (circleRotDiffeo (α : UnitAddCircle) ^ n * g *
              (circleRotDiffeo (α : UnitAddCircle) ^ n)⁻¹) 1 ≤ C * Real.log (n : ℝ)) := by
  intro hall
  obtain ⟨g, htriv, hcontra⟩ := lemma1_counterexample_diff
  obtain ⟨S, C, _, hC, ht, hg, hbound⟩ := hall (Real.sqrt 2) irrational_sqrt_two g (Or.inl htriv)
  have hmem :
      circleRotDiffeo ((Real.sqrt 2 : ℝ) : UnitAddCircle) * g *
        (circleRotDiffeo ((Real.sqrt 2 : ℝ) : UnitAddCircle))⁻¹ ∈ Subgroup.closure S :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ ht hg) (Subgroup.inv_mem _ ht)
  exact hcontra (Real.sqrt 2) irrational_sqrt_two S hmem C hC hbound

end BoundaryCounterexamples

section ConjugationIdentity

/-- If a circle homeomorphism `g` fixes a set `I` pointwise and two circle homeomorphisms `h`, `t`
agree outside `I`, then conjugating `g` by `t` agrees with conjugating `g` by `h`. -/
theorem conj_eq_conj_of_eqOn_compl {g h t : UnitAddCircle ≃ₜ UnitAddCircle}
    {I : Set UnitAddCircle} (hg : ∀ x ∈ I, g x = x) (hht : ∀ x ∉ I, h x = t x) :
    t * g * t⁻¹ = h * g * h⁻¹ := by
  ext y
  change t (g (t.symm y)) = h (g (h.symm y))
  set x : UnitAddCircle := t.symm y
  have htx : t x = y := t.apply_symm_apply y
  by_cases hx : x ∈ I
  · have hhx : h.symm y ∈ I := by
      by_contra hnot
      have hty : t (h.symm y) = y := by
        rw [← hht _ hnot, h.apply_symm_apply]
      exact hnot ((t.injective (hty.trans htx.symm)) ▸ hx)
    rw [hg x hx, htx, hg _ hhx, h.apply_symm_apply]
  · have hhs : h.symm y = x := h.injective (by rw [h.apply_symm_apply, hht x hx, htx])
    have hgx : g x ∉ I := by
      intro hmem
      have hfix : g (g x) = g x := hg (g x) hmem
      exact hx (g.injective hfix ▸ hmem)
    rw [hhs, hht (g x) hgx]

end ConjugationIdentity

section HalvingConstruction

private lemma symmUnit_pow_subset_of_subset {H : Type*} [Group H] {S₁ S₂ : Set H}
    (hsub : S₁ ⊆ S₂) : ∀ k : ℕ, Group.symmUnit S₁ ^ k ⊆ Group.symmUnit S₂ ^ k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_succ]
    refine Set.mul_subset_mul (symmUnit_pow_subset_of_subset hsub k) fun a ha ↦ ?_
    rcases Group.mem_symmUnit_iff.mp ha with h1 | h2 | rfl
    · exact Group.subset_symmUnit S₂ (hsub h1)
    · exact Group.mem_symmUnit_iff.mpr (Or.inr (Or.inl (hsub h2)))
    · exact Group.one_mem_symmUnit S₂

private lemma wordLength_le_of_subset {H : Type*} [Group H] {S₁ S₂ : Set H}
    (hsub : S₁ ⊆ S₂) {x : H} (hx : x ∈ Subgroup.closure S₁) :
    Group.wordLength S₂ x ≤ Group.wordLength S₁ x :=
  Group.wordLength_le_of_mem_symmUnit_pow
    (symmUnit_pow_subset_of_subset hsub (Group.wordLength S₁ x)
      (Group.mem_symmUnit_pow_wordLength_of_mem_closure hx))

private lemma wordLength_le_one_of_mem_symmUnit {H : Type*} [Group H] {S : Set H} {a : H}
    (ha : a ∈ Group.symmUnit S) : Group.wordLength S a ≤ 1 :=
  Group.wordLength_le_of_mem_symmUnit_pow (by rwa [pow_one])

private lemma mem_closure_of_mem_symmUnit {H : Type*} [Group H] {S : Set H} {a : H}
    (ha : a ∈ Group.symmUnit S) : a ∈ Subgroup.closure S := by
  rw [← Group.closure_symmUnit_eq_closure]
  exact Subgroup.subset_closure ha

private lemma wordLength_pow_le_of_mem {H : Type*} [Group H] {S : Set H} {a : H}
    (ha : a ∈ S) : ∀ k : ℕ, Group.wordLength S (a ^ k) ≤ k
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ]
    have h1 := Group.wordLength_mul_le_of_mem_closure
      (Subgroup.pow_mem _ (Subgroup.subset_closure ha) k) (Subgroup.subset_closure ha)
    have h2 := wordLength_pow_le_of_mem ha k
    have h3 := Group.wordLength_le_one_of_mem ha
    omega

private lemma wordLength_zpow_natCast_le_of_mem {H : Type*} [Group H] {S : Set H} {a : H}
    (ha : a ∈ S) (k : ℕ) : Group.wordLength S (a ^ (k : ℤ)) ≤ k := by
  rw [zpow_natCast]
  exact wordLength_pow_le_of_mem ha k

private lemma wordLength_zpow_neg_natCast_le_of_mem {H : Type*} [Group H] {S : Set H} {a : H}
    (ha : a ∈ S) (k : ℕ) : Group.wordLength S (a ^ (-(k : ℤ))) ≤ k := by
  rw [zpow_neg, Group.wordLength_inv, zpow_natCast]
  exact wordLength_pow_le_of_mem ha k

private lemma exists_shifted_Ioo_subset_of_isOpen {I : Set UnitAddCircle}
    (hIo : IsOpen I) (hIn : I.Nonempty) :
    ∃ (γ a : ℝ), a ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ u ∈ Set.Ioo a 1, ((u + γ : ℝ) : UnitAddCircle) ∈ I := by
  obtain ⟨x₀, hx₀⟩ := hIn
  obtain ⟨u₀, rfl⟩ := QuotientAddGroup.mk_surjective x₀
  have hpre_open : IsOpen (((↑) : ℝ → UnitAddCircle) ⁻¹' I) :=
    hIo.preimage continuous_quotient_mk'
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hpre_open u₀ hx₀
  let δ' : ℝ := min δ (1 / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le_half : δ' ≤ 1 / 2 := min_le_right _ _
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  refine ⟨u₀ - 1 + δ' / 2, 1 - δ', ⟨by linarith, by linarith⟩, fun u hu ↦ hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hu.1, hu.2]

private lemma exists_halving_homeo (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle))
    [IsInterpolatingCircleSubgroup G] {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {m : ℕ} (hm : 1 ≤ m) (ham : a + 2 / (m : ℝ) < 1) :
    ∃ h : G,
      (∀ u ∈ Set.Icc (0 : ℝ) (a + 2 / (m : ℝ)),
        h.1 (u : UnitAddCircle) = ((u / 2 : ℝ) : UnitAddCircle)) ∧
      (∀ v ∈ Set.Icc (0 : ℝ) (a / 2 + 1 / (m : ℝ)),
        (h⁻¹).1 (v : UnitAddCircle) = ((2 * v : ℝ) : UnitAddCircle)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hm)
  let b : ℝ := a + 2 / (m : ℝ)
  have hb_pos : 0 < b := by
    dsimp [b]
    linarith [ha.1, div_pos (show (0 : ℝ) < 2 by norm_num) hm_pos]
  have hb_lt_one : b < 1 := ham
  let η : ℝ := (1 - b) / 4
  have hη_pos : 0 < η := by dsimp [η]; linarith
  let x : Fin 2 → ℝ := ![-η, b + η]
  let y : Fin 2 → ℝ := ![-η / 2, (b + η) / 2]
  have hx : StrictMono x := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
    fin_cases k
    change -η < b + η
    linarith
  have hx_span : x ⟨2 - 1, by decide⟩ < x ⟨0, by decide⟩ + 1 := by
    change b + η < -η + 1
    dsimp [η]
    linarith
  have hy : StrictMono y := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
    fin_cases k
    change -η / 2 < (b + η) / 2
    linarith
  have hy_span : y ⟨2 - 1, by decide⟩ < y ⟨0, by decide⟩ + 1 := by
    change (b + η) / 2 < -η / 2 + 1
    dsimp [η]
    linarith
  have hε : 0 < η / 2 := half_pos hη_pos
  obtain ⟨φ, hφG, H, hL, _, _, hHeq⟩ :=
    IsInterpolatingCircleSubgroup.exists_mem_eq_plCircleLift (G := G) x y hx hx_span hy hy_span hε
  have hx0 : extCircleNodes x (0 : Fin 2).castSucc = -η := by
    rw [extCircleNodes_castSucc]; rfl
  have hx1 : extCircleNodes x (0 : Fin 2).succ = b + η := by
    rw [show (0 : Fin 2).succ = (1 : Fin 2).castSucc from rfl, extCircleNodes_castSucc]; rfl
  have hy0 : extCircleNodes y (0 : Fin 2).castSucc = -η / 2 := by
    rw [extCircleNodes_castSucc]; rfl
  have hy1 : extCircleNodes y (0 : Fin 2).succ = (b + η) / 2 := by
    rw [show (0 : Fin 2).succ = (1 : Fin 2).castSucc from rfl, extCircleNodes_castSucc]; rfl
  have hH_half : ∀ u ∈ Set.Icc (0 : ℝ) b, H u = u / 2 := fun u hu ↦ by
    have hmem_eps : u ∈ Set.Icc (extCircleNodes x (0 : Fin 2).castSucc + η / 2)
        (extCircleNodes x (0 : Fin 2).succ - η / 2) := by
      rw [hx0, hx1]; constructor <;> linarith [hu.1, hu.2]
    have hmem_sub : u ∈ Set.Icc (extCircleNodes x (0 : Fin 2).castSucc)
        (extCircleNodes x (0 : Fin 2).succ) := by
      rw [hx0, hx1]; constructor <;> linarith [hu.1, hu.2]
    have hsmX := strictMono_extCircleNodes hx hx_span
    have hmem_Icc : u ∈ Set.Icc (x ⟨0, by decide⟩) (x ⟨0, by decide⟩ + 1) :=
      ⟨by rw [← extCircleNodes_zero x]; exact (hsmX.monotone (Fin.zero_le _)).trans hmem_sub.1,
        by rw [← extCircleNodes_last x]; exact hmem_sub.2.trans (hsmX.monotone (Fin.le_last _))⟩
    rw [hHeq 0 hmem_eps, plCircleLift_eq_plCircleBase_of_mem_Icc y hx hx_span hmem_Icc,
      plCircleBase_eq_affine_of_mem_Icc y hx hx_span 0 hmem_sub, hx0, hx1, hy0, hy1]
    have hden : b + η - -η ≠ 0 := by linarith
    field_simp [hden]
    ring
  let h : G := ⟨φ, hφG⟩
  refine ⟨h, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · rw [← hL.semiconj u, hH_half u hu]
  · have h2v : 2 * v ∈ Set.Icc (0 : ℝ) b := by
      dsimp [b]
      have h2eq : 2 * (a / 2 + 1 / (m : ℝ)) = a + 2 / (m : ℝ) := by ring
      exact ⟨by linarith [hv.1], by linarith [hv.2, h2eq]⟩
    have hH2v : H (2 * v) = v := by rw [hH_half (2 * v) h2v]; ring
    apply h.1.injective
    change h.1 (h.1.symm (v : UnitAddCircle)) = h.1 ((2 * v : ℝ) : UnitAddCircle)
    rw [h.1.apply_symm_apply, ← hL.semiconj (2 * v), hH2v]

private noncomputable def hSeq (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle))
    [IsInterpolatingCircleSubgroup G] (m : ℕ) (h : G) (θ₀ : ℝ) : ℕ → G
  | 0 => 1
  | n + 1 =>
    if (n + 1) % 2 = 1 then
      circleSubgroupRot G (θ₀ : UnitAddCircle) * hSeq G m h θ₀ n
    else
      let r : G := circleSubgroupRot G ((1 / (m : ℝ) : ℝ) : UnitAddCircle)
      let q : ℕ := ⌊(m : ℝ) * Int.fract ((((n + 1) / 2 : ℕ) : ℝ) * θ₀)⌋₊
      let k : ℕ := m - q
      r ^ (-(2 * (k : ℤ))) * h⁻¹ * r ^ (k : ℤ) * hSeq G m h θ₀ ((n + 1) / 2) * h

private lemma hSeq_zero (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle))
    [IsInterpolatingCircleSubgroup G] (m : ℕ) (h : G) (θ₀ : ℝ) :
    hSeq G m h θ₀ 0 = 1 := by
  rw [hSeq]

private lemma hSeq_odd (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle))
    [IsInterpolatingCircleSubgroup G] (m : ℕ) (h : G) (θ₀ : ℝ) {n : ℕ} (hodd : n % 2 = 1) :
    hSeq G m h θ₀ n = circleSubgroupRot G (θ₀ : UnitAddCircle) * hSeq G m h θ₀ (n - 1) := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [hSeq, hodd, ↓reduceIte, Nat.add_sub_cancel]

private lemma hSeq_even (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle))
    [IsInterpolatingCircleSubgroup G] (m : ℕ) (h : G) (θ₀ : ℝ) {n : ℕ}
    (hn : 2 ≤ n) (heven : n % 2 = 0) :
    hSeq G m h θ₀ n =
      let r : G := circleSubgroupRot G ((1 / (m : ℝ) : ℝ) : UnitAddCircle)
      let q : ℕ := ⌊(m : ℝ) * Int.fract (((n / 2 : ℕ) : ℝ) * θ₀)⌋₊
      let k : ℕ := m - q
      r ^ (-(2 * (k : ℤ))) * h⁻¹ * r ^ (k : ℤ) * hSeq G m h θ₀ (n / 2) * h := by
  cases n with
  | zero => omega
  | succ n =>
    have hne : ¬ (n + 1) % 2 = 1 := by omega
    simp only [hSeq, hne, ↓reduceIte]

private lemma hSeq_mem_closure {G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)}
    [IsInterpolatingCircleSubgroup G] {S₀ : Set G} {m : ℕ} {h : G} {θ₀ : ℝ}
    (ht : circleSubgroupRot G (θ₀ : UnitAddCircle) ∈ Group.symmUnit S₀)
    (hh : h ∈ S₀)
    (hr : circleSubgroupRot G ((1 / (m : ℝ) : ℝ) : UnitAddCircle) ∈ S₀) :
    ∀ n : ℕ, hSeq G m h θ₀ n ∈ Subgroup.closure S₀ := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hSeq_zero]; exact Subgroup.one_mem _
    · rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
      · rw [hSeq_even G m h θ₀ (by omega) heven]
        dsimp only
        have hr_cl : circleSubgroupRot G ((1 / (m : ℝ) : ℝ) : UnitAddCircle) ∈
            Subgroup.closure S₀ := Subgroup.subset_closure hr
        have hh_cl : h ∈ Subgroup.closure S₀ := Subgroup.subset_closure hh
        have ih_half := ih (n / 2) (by omega)
        exact Subgroup.mul_mem _
          (Subgroup.mul_mem _
            (Subgroup.mul_mem _
              (Subgroup.mul_mem _ (Subgroup.zpow_mem _ hr_cl _) (Subgroup.inv_mem _ hh_cl))
              (Subgroup.zpow_mem _ hr_cl _))
            ih_half)
          hh_cl
      · rw [hSeq_odd G m h θ₀ hodd]
        exact Subgroup.mul_mem _ (mem_closure_of_mem_symmUnit ht) (ih (n - 1) (by omega))

private lemma wordLength_hSeq_even {G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)}
    [IsInterpolatingCircleSubgroup G] {S₀ : Set G} {m : ℕ} {h : G} {θ₀ : ℝ}
    (ht : circleSubgroupRot G (θ₀ : UnitAddCircle) ∈ Group.symmUnit S₀)
    (hh : h ∈ S₀)
    (hr : circleSubgroupRot G ((1 / (m : ℝ) : ℝ) : UnitAddCircle) ∈ S₀)
    {n : ℕ} (hn : 2 ≤ n) (heven : n % 2 = 0) :
    Group.wordLength S₀ (hSeq G m h θ₀ n) ≤
      3 * m + 2 + Group.wordLength S₀ (hSeq G m h θ₀ (n / 2)) := by
  rw [hSeq_even G m h θ₀ hn heven]
  dsimp only
  set r : G := circleSubgroupRot G ((1 / (m : ℝ) : ℝ) : UnitAddCircle)
  set q : ℕ := ⌊(m : ℝ) * Int.fract (((n / 2 : ℕ) : ℝ) * θ₀)⌋₊
  set k : ℕ := m - q
  have hk_le : k ≤ m := Nat.sub_le m q
  have hr_cl : r ∈ Subgroup.closure S₀ := Subgroup.subset_closure hr
  have hh_cl : h ∈ Subgroup.closure S₀ := Subgroup.subset_closure hh
  have hhalf_cl : hSeq G m h θ₀ (n / 2) ∈ Subgroup.closure S₀ :=
    hSeq_mem_closure ht hh hr (n / 2)
  have h1 := Group.wordLength_mul_le_of_mem_closure
    (Subgroup.mul_mem _
      (Subgroup.mul_mem _
        (Subgroup.mul_mem _ (Subgroup.zpow_mem _ hr_cl (-(2 * (k : ℤ))))
          (Subgroup.inv_mem _ hh_cl))
        (Subgroup.zpow_mem _ hr_cl (k : ℤ)))
      hhalf_cl) hh_cl
  have h2 := Group.wordLength_mul_le_of_mem_closure
    (Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.zpow_mem _ hr_cl (-(2 * (k : ℤ))))
        (Subgroup.inv_mem _ hh_cl))
      (Subgroup.zpow_mem _ hr_cl (k : ℤ))) hhalf_cl
  have h3 := Group.wordLength_mul_le_of_mem_closure
    (Subgroup.mul_mem _ (Subgroup.zpow_mem _ hr_cl (-(2 * (k : ℤ))))
      (Subgroup.inv_mem _ hh_cl))
    (Subgroup.zpow_mem _ hr_cl (k : ℤ))
  have h4 := Group.wordLength_mul_le_of_mem_closure
    (Subgroup.zpow_mem _ hr_cl (-(2 * (k : ℤ)))) (Subgroup.inv_mem _ hh_cl)
  have h_r2k : Group.wordLength S₀ (r ^ (-(2 * (k : ℤ)))) ≤ 2 * k := by
    have heq : -(2 * (k : ℤ)) = -((2 * k : ℕ) : ℤ) := by push_cast; ring
    rw [heq]
    exact wordLength_zpow_neg_natCast_le_of_mem hr (2 * k)
  have h_rk : Group.wordLength S₀ (r ^ (k : ℤ)) ≤ k := wordLength_zpow_natCast_le_of_mem hr k
  have h_h : Group.wordLength S₀ h ≤ 1 := Group.wordLength_le_one_of_mem hh
  have h_hinv : Group.wordLength S₀ h⁻¹ ≤ 1 := by
    rw [Group.wordLength_inv]; exact h_h
  omega

private lemma wordLength_hSeq_le {G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)}
    [IsInterpolatingCircleSubgroup G] {S₀ : Set G} {m : ℕ} {h : G} {θ₀ : ℝ}
    (ht : circleSubgroupRot G (θ₀ : UnitAddCircle) ∈ Group.symmUnit S₀)
    (hh : h ∈ S₀)
    (hr : circleSubgroupRot G ((1 / (m : ℝ) : ℝ) : UnitAddCircle) ∈ S₀) :
    ∀ n : ℕ, 1 ≤ n → Group.wordLength S₀ (hSeq G m h θ₀ n) ≤ (3 * m + 3) * (Nat.log 2 n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [hSeq_odd G m h θ₀ (by decide), Nat.sub_self, hSeq_zero, mul_one]
      have h1 := wordLength_le_one_of_mem_symmUnit ht
      have hlog : Nat.log 2 1 = 0 := by decide
      rw [hlog]
      omega
    · have hlog_step : Nat.log 2 n = Nat.log 2 (n / 2) + 1 :=
        Nat.log_of_one_lt_of_le one_lt_two (by omega)
      have ih_half := ih (n / 2) (by omega) (by omega)
      rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
      · have hstep := wordLength_hSeq_even ht hh hr (by omega) heven
        rw [hlog_step]
        nlinarith
      · rw [hSeq_odd G m h θ₀ hodd]
        have hmul := Group.wordLength_mul_le_of_mem_closure (mem_closure_of_mem_symmUnit ht)
          (hSeq_mem_closure ht hh hr (n - 1))
        have ht1 := wordLength_le_one_of_mem_symmUnit ht
        have heven_pred : (n - 1) % 2 = 0 := by omega
        have hstep := wordLength_hSeq_even ht hh hr (by omega) heven_pred
        have hdiv_eq : (n - 1) / 2 = n / 2 := by omega
        rw [hdiv_eq] at hstep
        rw [hlog_step]
        nlinarith

private lemma coe_nsmul_real (k : ℕ) (x : ℝ) :
    (((k : ℕ) * x : ℝ) : UnitAddCircle) = k • (x : UnitAddCircle) := by
  rw [← nsmul_eq_mul]
  exact map_nsmul (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) k x

private lemma coe_fract_eq (x : ℝ) :
    ((Int.fract x : ℝ) : UnitAddCircle) = (x : UnitAddCircle) :=
  (UnitAddCircle.coe_eq_coe_iff_exists_int_sub (Int.fract x) x).mpr
    ⟨-⌊x⌋, by rw [Int.fract]; push_cast; ring⟩

private lemma hSeq_apply_coe_of_mem_Icc {G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)}
    [IsInterpolatingCircleSubgroup G] {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {m : ℕ} (hm : 1 ≤ m) {h : G}
    (hh_fwd : ∀ u ∈ Set.Icc (0 : ℝ) (a + 2 / (m : ℝ)),
      h.1 (u : UnitAddCircle) = ((u / 2 : ℝ) : UnitAddCircle))
    (hh_inv : ∀ v ∈ Set.Icc (0 : ℝ) (a / 2 + 1 / (m : ℝ)),
      (h⁻¹).1 (v : UnitAddCircle) = ((2 * v : ℝ) : UnitAddCircle))
    (θ₀ : ℝ) :
    ∀ (n : ℕ) {u : ℝ}, u ∈ Set.Icc (0 : ℝ) a →
      (hSeq G m h θ₀ n).1 (u : UnitAddCircle) =
        (circleSubgroupRot G (θ₀ : UnitAddCircle) ^ n).1 (u : UnitAddCircle) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hm)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hSeq_zero]
    · rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
      · rw [hSeq_even G m h θ₀ (by omega) heven]
        dsimp only
        set r : G := circleSubgroupRot G ((1 / (m : ℝ) : ℝ) : UnitAddCircle)
        set s : ℝ := Int.fract (((n / 2 : ℕ) : ℝ) * θ₀)
        set q : ℕ := ⌊(m : ℝ) * s⌋₊
        set k : ℕ := m - q
        set v : ℝ := s + (k : ℝ) / (m : ℝ) - 1
        have hs0 : 0 ≤ s := Int.fract_nonneg _
        have hs1 : s < 1 := Int.fract_lt_one _
        have hq_lt : q < m := (Nat.floor_lt (mul_nonneg hm_pos.le hs0)).mpr (by nlinarith)
        have hq_le : (q : ℝ) ≤ (m : ℝ) * s := Nat.floor_le (mul_nonneg hm_pos.le hs0)
        have hq_gt : (m : ℝ) * s < (q : ℝ) + 1 := Nat.lt_floor_add_one ((m : ℝ) * s)
        have hk_cast : (k : ℝ) = (m : ℝ) - (q : ℝ) := Nat.cast_sub hq_lt.le
        have hv_eq : v = s - (q : ℝ) / (m : ℝ) := by
          dsimp [v]
          rw [hk_cast]
          field_simp [hm_pos.ne']
          ring
        have hv_nonneg : 0 ≤ v := by
          rw [hv_eq, sub_nonneg, div_le_iff₀ hm_pos]
          linarith
        have hv_lt : v < 1 / (m : ℝ) := by
          rw [hv_eq, sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hm_pos]
          linarith
        have hu_h : u ∈ Set.Icc (0 : ℝ) (a + 2 / (m : ℝ)) :=
          ⟨hu.1, by linarith [hu.2, div_pos (show (0 : ℝ) < 2 by norm_num) hm_pos]⟩
        have hu_half : u / 2 ∈ Set.Icc (0 : ℝ) a := ⟨by linarith [hu.1], by linarith [hu.2, ha.1]⟩
        have hv_dom : u / 2 + v ∈ Set.Icc (0 : ℝ) (a / 2 + 1 / (m : ℝ)) :=
          ⟨by linarith [hu.1, hv_nonneg], by linarith [hu.2, hv_lt]⟩
        have hr_zpow : ∀ (j : ℤ) (x : ℝ),
            (r ^ j).1 (x : UnitAddCircle) = ((x + (j : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) := by
          intro j x
          rw [← circleSubgroupRot_zsmul, val_circleSubgroupRot, circleRotHomeo_apply,
            ← AddCircle.coe_zsmul, zsmul_eq_mul, ← AddCircle.coe_add]
          congr 1
          ring
        have hcoe_s : (s : UnitAddCircle) = (n / 2) • (θ₀ : UnitAddCircle) := by
          rw [show s = Int.fract (((n / 2 : ℕ) : ℝ) * θ₀) from rfl, coe_fract_eq, coe_nsmul_real]
        have hstep1 : (hSeq G m h θ₀ (n / 2)).1 (h.1 (u : UnitAddCircle)) =
            ((u / 2 + s : ℝ) : UnitAddCircle) := by
          rw [hh_fwd u hu_h, ih (n / 2) (by omega) hu_half, ← circleSubgroupRot_nsmul,
            val_circleSubgroupRot, circleRotHomeo_apply, ← hcoe_s, AddCircle.coe_add]
        have hstep2 : (r ^ (k : ℤ)).1 ((u / 2 + s : ℝ) : UnitAddCircle) =
            ((u / 2 + v : ℝ) : UnitAddCircle) := by
          rw [hr_zpow (k : ℤ) (u / 2 + s)]
          refine (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mpr ⟨1, ?_⟩
          dsimp [v]
          push_cast
          ring
        have hstep3 : (h⁻¹).1 ((u / 2 + v : ℝ) : UnitAddCircle) =
            ((u + 2 * v : ℝ) : UnitAddCircle) := by
          rw [hh_inv (u / 2 + v) hv_dom]
          congr 1
          ring
        have hstep4 : (r ^ (-(2 * (k : ℤ)))).1 ((u + 2 * v : ℝ) : UnitAddCircle) =
            ((u + 2 * s : ℝ) : UnitAddCircle) := by
          rw [hr_zpow (-(2 * (k : ℤ))) (u + 2 * v)]
          refine (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mpr ⟨-2, ?_⟩
          dsimp [v]
          push_cast
          ring
        have h2s : ((2 * s : ℝ) : UnitAddCircle) = n • (θ₀ : UnitAddCircle) := by
          have h2n : 2 * (n / 2) = n := by omega
          rw [show (2 * s : ℝ) = ((2 : ℕ) : ℝ) * s by norm_num, coe_nsmul_real, hcoe_s,
            ← mul_nsmul', h2n]
        change (r ^ (-(2 * (k : ℤ)))).1
          ((h⁻¹).1 ((r ^ (k : ℤ)).1 ((hSeq G m h θ₀ (n / 2)).1 (h.1 (u : UnitAddCircle))))) =
          (circleSubgroupRot G (θ₀ : UnitAddCircle) ^ n).1 (u : UnitAddCircle)
        rw [hstep1, hstep2, hstep3, hstep4, AddCircle.coe_add, h2s, ← circleSubgroupRot_nsmul,
          val_circleSubgroupRot, circleRotHomeo_apply]
      · rw [hSeq_odd G m h θ₀ hodd]
        change (circleSubgroupRot G (θ₀ : UnitAddCircle)).1
          ((hSeq G m h θ₀ (n - 1)).1 (u : UnitAddCircle)) =
          (circleSubgroupRot G (θ₀ : UnitAddCircle) ^ n).1 (u : UnitAddCircle)
        rw [ih (n - 1) (by omega) hu]
        have hpow : circleSubgroupRot G (θ₀ : UnitAddCircle) *
            circleSubgroupRot G (θ₀ : UnitAddCircle) ^ (n - 1) =
            circleSubgroupRot G (θ₀ : UnitAddCircle) ^ n := by
          rw [← pow_succ', Nat.sub_add_cancel hn]
        exact congrArg (fun f : G ↦ f.1 (u : UnitAddCircle)) hpow

private lemma hSeq_eqOn_compl_Ioo {G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)}
    [IsInterpolatingCircleSubgroup G] {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    {m : ℕ} (hm : 1 ≤ m) {h : G}
    (hh_fwd : ∀ u ∈ Set.Icc (0 : ℝ) (a + 2 / (m : ℝ)),
      h.1 (u : UnitAddCircle) = ((u / 2 : ℝ) : UnitAddCircle))
    (hh_inv : ∀ v ∈ Set.Icc (0 : ℝ) (a / 2 + 1 / (m : ℝ)),
      (h⁻¹).1 (v : UnitAddCircle) = ((2 * v : ℝ) : UnitAddCircle))
    (θ₀ : ℝ) (n : ℕ) {x : UnitAddCircle}
    (hx : x ∉ ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a 1) :
    (hSeq G m h θ₀ n).1 x = (circleSubgroupRot G (θ₀ : UnitAddCircle) ^ n).1 x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  let u : ℝ := Int.fract y
  have hu_coe : (u : UnitAddCircle) = (y : UnitAddCircle) := coe_fract_eq y
  have hu_le : u ≤ a := by
    by_contra hlt
    exact hx ⟨u, ⟨lt_of_not_ge hlt, Int.fract_lt_one y⟩, hu_coe⟩
  have hu_mem : u ∈ Set.Icc (0 : ℝ) a := ⟨Int.fract_nonneg y, hu_le⟩
  rw [← hu_coe]
  exact hSeq_apply_coe_of_mem_Icc ha hm hh_fwd hh_inv θ₀ n hu_mem

private lemma natLog_two_le_div_log_two {N : ℕ} (hN : 1 ≤ N) :
    (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow : (2 : ℕ) ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by exact_mod_cast hpow
  have hlog_le : Real.log ((2 : ℝ) ^ Nat.log 2 N) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog_le
  exact (le_div_iff₀ hlog2).mpr hlog_le

private lemma exists_log_const_of_natLog_bound {H : Type*} [Group H] {S : Set H}
    {f : ℤ → H} (m : ℕ)
    (hlen : ∀ n : ℤ, 1 ≤ |n| →
      Group.wordLength S (f n) ≤ 2 * ((3 * m + 3) * (Nat.log 2 n.natAbs + 1)) + 5) :
    ∃ C : ℝ, 0 < C ∧
      (∀ n : ℤ, 2 ≤ |n| → Group.wordDist S (f n) 1 ≤ C * Real.log (|n| : ℝ)) ∧
      (∀ n : ℤ, 1 ≤ |n| → Group.wordDist S (f n) 1 ≤ C * (Real.log (|n| : ℝ) + 1)) := by
  let K : ℝ := 2 * (3 * (m : ℝ) + 3) + 5
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := 2 * K / Real.log 2 + K
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hcore : ∀ n : ℤ, 1 ≤ |n| →
      Group.wordDist S (f n) 1 ≤ K * (Real.log |(n : ℝ)| / Real.log 2 + 1) := by
    intro n hn
    have hN1 : 1 ≤ n.natAbs := by rw [← Int.natCast_natAbs] at hn; omega
    have hcast : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have hlogN : (Nat.log 2 n.natAbs : ℝ) ≤ Real.log |(n : ℝ)| / Real.log 2 := by
      rw [← hcast]; exact natLog_two_le_div_log_two hN1
    rw [wordDist_one_eq_wordLength]
    have hlenR : (Group.wordLength S (f n) : ℝ) ≤
        2 * ((3 * (m : ℝ) + 3) * ((Nat.log 2 n.natAbs : ℝ) + 1)) + 5 := by
      exact_mod_cast hlen n hn
    have hcoef_le : 2 * (3 * (m : ℝ) + 3) ≤ K := by dsimp [K]; linarith
    have hnatLog_nonneg : (0 : ℝ) ≤ (Nat.log 2 n.natAbs : ℝ) := Nat.cast_nonneg _
    calc (Group.wordLength S (f n) : ℝ)
        ≤ 2 * (3 * (m : ℝ) + 3) * (Nat.log 2 n.natAbs : ℝ) + (2 * (3 * (m : ℝ) + 3) + 5) := by
          linarith
      _ ≤ K * (Nat.log 2 n.natAbs : ℝ) + K := by
          have := mul_le_mul_of_nonneg_right hcoef_le hnatLog_nonneg
          dsimp [K] at this ⊢; linarith
      _ = K * ((Nat.log 2 n.natAbs : ℝ) + 1) := by ring
      _ ≤ K * (Real.log |(n : ℝ)| / Real.log 2 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hK_pos.le
  refine ⟨C, hC_pos, fun n hn2 ↦ ?_, fun n hn1 ↦ ?_⟩
  · have hcore_n := hcore n (by linarith)
    have hge2 : (2 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hn2
    have hlog_ge : Real.log 2 ≤ Real.log |(n : ℝ)| := Real.log_le_log (by norm_num) hge2
    have hdiv_ge : 1 ≤ Real.log |(n : ℝ)| / Real.log 2 := (one_le_div hlog2).mpr hlog_ge
    have hlog_nonneg : 0 ≤ Real.log |(n : ℝ)| := le_trans hlog2.le hlog_ge
    calc Group.wordDist S (f n) 1
        ≤ K * (Real.log |(n : ℝ)| / Real.log 2 + 1) := hcore_n
      _ ≤ K * (Real.log |(n : ℝ)| / Real.log 2 + Real.log |(n : ℝ)| / Real.log 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hK_pos.le
      _ = (2 * K / Real.log 2) * Real.log |(n : ℝ)| := by ring
      _ ≤ C * Real.log |(n : ℝ)| := by dsimp [C]; nlinarith
  · have hcore_n := hcore n hn1
    have hge1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hn1
    have hlog_nonneg : 0 ≤ Real.log |(n : ℝ)| := Real.log_nonneg hge1
    have hK_div_pos : 0 < K / Real.log 2 := div_pos hK_pos hlog2
    have h2K : 2 * K / Real.log 2 = 2 * (K / Real.log 2) := by ring
    have h1 : K / Real.log 2 ≤ C := by dsimp [C]; linarith
    have h2 : K ≤ C := by dsimp [C]; linarith
    calc Group.wordDist S (f n) 1
        ≤ (K / Real.log 2) * Real.log |(n : ℝ)| + K := by
          linarith [show K * (Real.log |(n : ℝ)| / Real.log 2 + 1) =
            (K / Real.log 2) * Real.log |(n : ℝ)| + K by ring]
      _ ≤ C * Real.log |(n : ℝ)| + C := by nlinarith
      _ = C * (Real.log |(n : ℝ)| + 1) := by ring

private lemma exists_finite_bound_of_mem_triv
    (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)) [IsInterpolatingCircleSubgroup G]
    (α : UnitAddCircle) {g : G} (hg : g ∈ circleHomeoTrivSet G) :
    ∃ (S : Set G) (C : ℝ), S.Finite ∧ 0 < C ∧
      circleSubgroupRot G α ∈ Subgroup.closure S ∧ g ∈ Subgroup.closure S ∧
      (∀ n : ℤ, 2 ≤ |n| →
        Group.wordDist S (circleSubgroupRot G α ^ n * g * circleSubgroupRot G α ^ (-n)) 1 ≤
          C * Real.log (|n| : ℝ)) ∧
      (∀ n : ℤ, 1 ≤ |n| →
        Group.wordDist S (circleSubgroupRot G α ^ n * g * circleSubgroupRot G α ^ (-n)) 1 ≤
          C * (Real.log (|n| : ℝ) + 1)) := by
  obtain ⟨I, hIo, hIn, hfix⟩ := mem_circleHomeoTrivSet_iff.mp hg
  obtain ⟨γ, a, ha, hshift⟩ := exists_shifted_Ioo_subset_of_isOpen hIo hIn
  have h1a : 0 < 1 - a := by linarith [ha.2]
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (max (2 / (1 - a)) 1)
  have hm_ge : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm_gt
    exact_mod_cast this.le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hm_ge)
  have ham : a + 2 / (m : ℝ) < 1 := by
    have h2 : 2 / (1 - a) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm_gt
    have hmul : 2 < (m : ℝ) * (1 - a) := by linarith [(div_lt_iff₀ h1a).mp h2]
    have hdiv : 2 / (m : ℝ) < 1 - a := (div_lt_iff₀ hm_pos).mpr (by linarith)
    linarith
  obtain ⟨h, hh_fwd, hh_inv⟩ := exists_halving_homeo G ha hm_ge ham
  obtain ⟨α₀, hα₀⟩ := QuotientAddGroup.mk_surjective α
  let t : G := circleSubgroupRot G α
  let r : G := circleSubgroupRot G ((1 / (m : ℝ) : ℝ) : UnitAddCircle)
  let rγ : G := circleSubgroupRot G (γ : UnitAddCircle)
  let g' : G := rγ⁻¹ * g * rγ
  let S₀ : Set G := {t, h, r}
  let S : Set G := {t, h, r, g, rγ}
  have hS₀_sub : S₀ ⊆ S := fun x hx ↦ by
    simp only [S₀, S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto
  have hS_fin : S.Finite :=
    ((((Set.finite_singleton rγ).insert g).insert r).insert h).insert t
  have ht_S₀ : t ∈ S₀ := by simp [S₀]
  have hh_S₀ : h ∈ S₀ := by simp [S₀]
  have hr_S₀ : r ∈ S₀ := by simp [S₀]
  have ht_cl : t ∈ Subgroup.closure S := Subgroup.subset_closure (by simp [S])
  have hg_cl : g ∈ Subgroup.closure S := Subgroup.subset_closure (by simp [S])
  have hrγ_S : rγ ∈ S := by simp [S]
  have hg_S : g ∈ S := by simp [S]
  have hrγ_cl : rγ ∈ Subgroup.closure S := Subgroup.subset_closure hrγ_S
  have hg'_fix : ∀ x ∈ ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a 1, g'.1 x = x := by
    rintro _ ⟨u, hu, rfl⟩
    change rγ.1.symm (g.1 (rγ.1 (u : UnitAddCircle))) = (u : UnitAddCircle)
    have hru : rγ.1 (u : UnitAddCircle) = ((u + γ : ℝ) : UnitAddCircle) := rfl
    rw [hfix _ (hru ▸ hshift u hu), rγ.1.symm_apply_apply]
  have ht_pos_symm : circleSubgroupRot G (α₀ : UnitAddCircle) ∈ Group.symmUnit S₀ := by
    rw [hα₀]; exact Group.subset_symmUnit S₀ ht_S₀
  have ht_neg_symm : circleSubgroupRot G ((-α₀ : ℝ) : UnitAddCircle) ∈ Group.symmUnit S₀ := by
    rw [AddCircle.coe_neg, hα₀, circleSubgroupRot_neg]
    exact Group.inv_mem_symmUnit_of_mem (Group.subset_symmUnit S₀ ht_S₀)
  have hlen_bound : ∀ n : ℤ, 1 ≤ |n| →
      Group.wordLength S (t ^ n * g * t ^ (-n)) ≤
        2 * ((3 * m + 3) * (Nat.log 2 n.natAbs + 1)) + 5 := by
    intro n hn
    set N : ℕ := n.natAbs
    have hN1 : 1 ≤ N := by rw [← Int.natCast_natAbs] at hn; omega
    obtain ⟨u, hu_cl₀, hu_eq, hu_len⟩ : ∃ u : G, u ∈ Subgroup.closure S₀ ∧
        (∀ x ∉ ((↑) : ℝ → UnitAddCircle) '' Set.Ioo a 1, u.1 x = (t ^ n).1 x) ∧
        Group.wordLength S₀ u ≤ (3 * m + 3) * (Nat.log 2 N + 1) := by
      rcases le_or_gt 0 n with hnonneg | hneg
      · have hn_eq : n = (N : ℤ) := by omega
        refine ⟨hSeq G m h α₀ N, hSeq_mem_closure ht_pos_symm hh_S₀ hr_S₀ N, fun x hx ↦ ?_,
          wordLength_hSeq_le ht_pos_symm hh_S₀ hr_S₀ N hN1⟩
        rw [hSeq_eqOn_compl_Ioo ha hm_ge hh_fwd hh_inv α₀ N hx, hα₀, hn_eq, zpow_natCast]
      · have hn_eq : n = -(N : ℤ) := by omega
        refine ⟨hSeq G m h (-α₀) N, hSeq_mem_closure ht_neg_symm hh_S₀ hr_S₀ N, fun x hx ↦ ?_,
          wordLength_hSeq_le ht_neg_symm hh_S₀ hr_S₀ N hN1⟩
        rw [hSeq_eqOn_compl_Ioo ha hm_ge hh_fwd hh_inv (-α₀) N hx, AddCircle.coe_neg, hα₀,
          circleSubgroupRot_neg, hn_eq, zpow_neg, zpow_natCast, inv_pow]
    have hconj_g' : t ^ n * g' * t ^ (-n) = u * g' * u⁻¹ := by
      apply Subtype.ext
      have hinv : (t ^ (-n)).1 = ((t ^ n).1)⁻¹ := by rw [zpow_neg, Subgroup.coe_inv]
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, hinv] using
        conj_eq_conj_of_eqOn_compl hg'_fix hu_eq
    have hcomm : t ^ n * rγ = rγ * t ^ n := by
      dsimp [t, rγ]; rw [← circleSubgroupRot_zsmul]
      exact (circleSubgroupRot_comm G (n • α) (γ : UnitAddCircle)).eq
    have hcomm_neg : t ^ (-n) * rγ = rγ * t ^ (-n) := by
      dsimp [t, rγ]; rw [← circleSubgroupRot_zsmul]
      exact (circleSubgroupRot_comm G ((-n) • α) (γ : UnitAddCircle)).eq
    have hconj_g : t ^ n * g * t ^ (-n) = rγ * (u * (rγ⁻¹ * g * rγ) * u⁻¹) * rγ⁻¹ := by
      rw [← hconj_g']; dsimp [g']
      calc t ^ n * g * t ^ (-n)
          = t ^ n * (rγ * rγ⁻¹ * g * (rγ * rγ⁻¹)) * t ^ (-n) := by simp
        _ = (t ^ n * rγ) * (rγ⁻¹ * g * rγ) * (rγ⁻¹ * t ^ (-n)) := by group
        _ = (rγ * t ^ n) * (rγ⁻¹ * g * rγ) * (t ^ (-n) * rγ⁻¹) := by
              rw [hcomm]
              have hinv_comm : rγ⁻¹ * t ^ (-n) = t ^ (-n) * rγ⁻¹ := by
                simpa [mul_assoc] using congrArg (fun z ↦ rγ⁻¹ * z * rγ⁻¹) hcomm_neg
              rw [hinv_comm]
        _ = rγ * (t ^ n * (rγ⁻¹ * g * rγ) * t ^ (-n)) * rγ⁻¹ := by group
    have hu_cl : u ∈ Subgroup.closure S := Subgroup.closure_mono hS₀_sub hu_cl₀
    have hg'_cl : rγ⁻¹ * g * rγ ∈ Subgroup.closure S :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hrγ_cl) hg_cl) hrγ_cl
    have h1 := Group.wordLength_mul_le_of_mem_closure
      (Subgroup.mul_mem _ hrγ_cl
        (Subgroup.mul_mem _ (Subgroup.mul_mem _ hu_cl hg'_cl) (Subgroup.inv_mem _ hu_cl)))
      (Subgroup.inv_mem _ hrγ_cl)
    have h2 := Group.wordLength_mul_le_of_mem_closure hrγ_cl
      (Subgroup.mul_mem _ (Subgroup.mul_mem _ hu_cl hg'_cl) (Subgroup.inv_mem _ hu_cl))
    have h3 := Group.wordLength_mul_le_of_mem_closure (Subgroup.mul_mem _ hu_cl hg'_cl)
      (Subgroup.inv_mem _ hu_cl)
    have h4 := Group.wordLength_mul_le_of_mem_closure hu_cl hg'_cl
    have h5 := Group.wordLength_mul_le_of_mem_closure
      (Subgroup.mul_mem _ (Subgroup.inv_mem _ hrγ_cl) hg_cl) hrγ_cl
    have h6 := Group.wordLength_mul_le_of_mem_closure (Subgroup.inv_mem _ hrγ_cl) hg_cl
    have hrγ_len : Group.wordLength S rγ ≤ 1 := Group.wordLength_le_one_of_mem hrγ_S
    have hrγ_inv_len : Group.wordLength S rγ⁻¹ ≤ 1 := by rw [Group.wordLength_inv]; exact hrγ_len
    have hg_len : Group.wordLength S g ≤ 1 := Group.wordLength_le_one_of_mem hg_S
    have hu_S_le : Group.wordLength S u ≤ Group.wordLength S₀ u :=
      wordLength_le_of_subset hS₀_sub hu_cl₀
    have hu_inv_len : Group.wordLength S u⁻¹ = Group.wordLength S u := Group.wordLength_inv S u
    rw [hconj_g]
    omega
  obtain ⟨C, hC_pos, hbound2, hbound1⟩ := exists_log_const_of_natLog_bound m hlen_bound
  exact ⟨S, C, hS_fin, hC_pos, ht_cl, hg_cl, hbound2, hbound1⟩

private lemma exists_finite_bound_of_mem_rot
    (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)) [IsInterpolatingCircleSubgroup G]
    (α : UnitAddCircle) {g : G} (hg : g ∈ circleHomeoRotSet G) :
    ∃ (S : Set G) (C : ℝ), S.Finite ∧ 0 < C ∧
      circleSubgroupRot G α ∈ Subgroup.closure S ∧ g ∈ Subgroup.closure S ∧
      (∀ n : ℤ, 2 ≤ |n| →
        Group.wordDist S (circleSubgroupRot G α ^ n * g * circleSubgroupRot G α ^ (-n)) 1 ≤
          C * Real.log (|n| : ℝ)) ∧
      (∀ n : ℤ, 1 ≤ |n| →
        Group.wordDist S (circleSubgroupRot G α ^ n * g * circleSubgroupRot G α ^ (-n)) 1 ≤
          C * (Real.log (|n| : ℝ) + 1)) := by
  obtain ⟨β, hβ⟩ := mem_circleHomeoRotSet_iff.mp hg
  have hg_eq : g = circleSubgroupRot G β := Subtype.ext hβ
  let t : G := circleSubgroupRot G α
  let S : Set G := {t, g}
  let C : ℝ := max (1 / Real.log 2) 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hconj : ∀ n : ℤ, t ^ n * g * t ^ (-n) = g := fun n ↦ by
    have hcomm : t ^ n * g = g * t ^ n := by
      rw [hg_eq]
      dsimp [t]
      rw [← circleSubgroupRot_zsmul]
      exact (circleSubgroupRot_comm G (n • α) β).eq
    rw [hcomm, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  have hdist_le : Group.wordDist S g 1 ≤ 1 := by
    rw [wordDist_one_eq_wordLength]
    exact_mod_cast Group.wordLength_le_one_of_mem (by simp [S] : g ∈ S)
  refine ⟨S, C, (Set.finite_singleton g).insert t, hC_pos,
    Subgroup.subset_closure (by simp [S, t]), Subgroup.subset_closure (by simp [S]),
    fun n hn2 ↦ ?_, fun n hn1 ↦ ?_⟩
  · rw [hconj n]
    have hge2 : (2 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hn2
    have hlog_ge : Real.log 2 ≤ Real.log |(n : ℝ)| := Real.log_le_log (by norm_num) hge2
    have h1 : 1 ≤ C * Real.log 2 := by
      have hle : 1 / Real.log 2 ≤ C := le_max_left _ _
      calc (1 : ℝ) = (1 / Real.log 2) * Real.log 2 := by field_simp [hlog2.ne']
        _ ≤ C * Real.log 2 := mul_le_mul_of_nonneg_right hle hlog2.le
    exact hdist_le.trans (h1.trans (mul_le_mul_of_nonneg_left hlog_ge hC_pos.le))
  · rw [hconj n]
    have hge1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hn1
    have hlog_nonneg : 0 ≤ Real.log |(n : ℝ)| := Real.log_nonneg hge1
    have hC1 : 1 ≤ C := le_max_right _ _
    exact hdist_le.trans (by nlinarith)

private lemma wordDist_conj_map_bounds {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    (φ : H₁ →* H₂) {t g : H₁}
    (h : ∃ (S : Set H₁) (C : ℝ), S.Finite ∧ 0 < C ∧
      t ∈ Subgroup.closure S ∧ g ∈ Subgroup.closure S ∧
      (∀ n : ℤ, 2 ≤ |n| →
        Group.wordDist S (t ^ n * g * t ^ (-n)) 1 ≤ C * Real.log (|n| : ℝ)) ∧
      (∀ n : ℤ, 1 ≤ |n| →
        Group.wordDist S (t ^ n * g * t ^ (-n)) 1 ≤ C * (Real.log (|n| : ℝ) + 1))) :
    ∃ (S : Set H₂) (C : ℝ), S.Finite ∧ 0 < C ∧
      φ t ∈ Subgroup.closure S ∧ φ g ∈ Subgroup.closure S ∧
      (∀ n : ℤ, 2 ≤ |n| →
        Group.wordDist S (φ t ^ n * φ g * φ t ^ (-n)) 1 ≤ C * Real.log (|n| : ℝ)) ∧
      (∀ n : ℤ, 1 ≤ |n| →
        Group.wordDist S (φ t ^ n * φ g * φ t ^ (-n)) 1 ≤ C * (Real.log (|n| : ℝ) + 1)) := by
  obtain ⟨S, C, hS_fin, hC_pos, ht, hg, hbound2, hbound1⟩ := h
  have hmem_map : ∀ x ∈ Subgroup.closure S, φ x ∈ Subgroup.closure (φ '' S) := fun x hx ↦ by
    rw [← MonoidHom.map_closure]
    exact Subgroup.mem_map_of_mem φ hx
  have hdist_map : ∀ n : ℤ,
      Group.wordDist (φ '' S) (φ t ^ n * φ g * φ t ^ (-n)) 1 ≤
        Group.wordDist S (t ^ n * g * t ^ (-n)) 1 := fun n ↦ by
    have hconj_cl : t ^ n * g * t ^ (-n) ∈ Subgroup.closure S :=
      Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.zpow_mem _ ht n) hg)
        (Subgroup.zpow_mem _ ht (-n))
    rw [wordDist_one_eq_wordLength, wordDist_one_eq_wordLength,
      ← map_zpow φ t n, ← map_zpow φ t (-n), ← map_mul φ, ← map_mul φ]
    exact Nat.cast_le.mpr (Group.wordLength_map_le φ hconj_cl)
  exact ⟨φ '' S, C, hS_fin.image φ, hC_pos, hmem_map t ht, hmem_map g hg,
    fun n hn2 ↦ (hdist_map n).trans (hbound2 n hn2),
    fun n hn1 ↦ (hdist_map n).trans (hbound1 n hn1)⟩

private lemma wordDist_conj_pow_of_zpow {H : Type*} [Group H] {t g : H}
    (h : ∃ (S : Set H) (C : ℝ), S.Finite ∧ 0 < C ∧
      t ∈ Subgroup.closure S ∧ g ∈ Subgroup.closure S ∧
      (∀ n : ℤ, 2 ≤ |n| →
        Group.wordDist S (t ^ n * g * t ^ (-n)) 1 ≤ C * Real.log (|n| : ℝ)) ∧
      (∀ n : ℤ, 1 ≤ |n| →
        Group.wordDist S (t ^ n * g * t ^ (-n)) 1 ≤ C * (Real.log (|n| : ℝ) + 1))) :
    ∃ (S : Set H) (C : ℝ), S.Finite ∧ 0 < C ∧
      t ∈ Subgroup.closure S ∧ g ∈ Subgroup.closure S ∧
      (∀ n : ℕ, 2 ≤ n →
        Group.wordDist S (t ^ n * g * (t ^ n)⁻¹) 1 ≤ C * Real.log (n : ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n →
        Group.wordDist S (t ^ n * g * (t ^ n)⁻¹) 1 ≤ C * (Real.log (n : ℝ) + 1)) := by
  obtain ⟨S, C, hS_fin, hC_pos, ht, hg, hbound2, hbound1⟩ := h
  refine ⟨S, C, hS_fin, hC_pos, ht, hg, fun n hn2 ↦ ?_, fun n hn1 ↦ ?_⟩
  · have h2 : (2 : ℤ) ≤ |(n : ℤ)| := by rw [abs_of_nonneg (Nat.cast_nonneg n)]; exact_mod_cast hn2
    simpa [zpow_natCast, zpow_neg] using hbound2 (n : ℤ) h2
  · have h1 : (1 : ℤ) ≤ |(n : ℤ)| := by rw [abs_of_nonneg (Nat.cast_nonneg n)]; exact_mod_cast hn1
    simpa [zpow_natCast, zpow_neg] using hbound1 (n : ℤ) h1

end HalvingConstruction

section RepairedLogarithmicBounds

private lemma wordDist_conj_fg_of_closure {H₀ : Type*} [Group H₀] {t g : H₀}
    (h : ∃ (S₀ : Set H₀) (C : ℝ), S₀.Finite ∧ 0 < C ∧
      t ∈ Subgroup.closure S₀ ∧ g ∈ Subgroup.closure S₀ ∧
      (∀ n : ℕ, 2 ≤ n →
        Group.wordDist S₀ (t ^ n * g * (t ^ n)⁻¹) 1 ≤ C * Real.log (n : ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n →
        Group.wordDist S₀ (t ^ n * g * (t ^ n)⁻¹) 1 ≤ C * (Real.log (n : ℝ) + 1))) :
    ∃ (H : Subgroup H₀) (S : Set H),
      S.Finite ∧ Subgroup.closure S = ⊤ ∧
      ∃ (ht : t ∈ H) (hg : g ∈ H) (C : ℝ), 0 < C ∧
        (∀ n : ℕ, 2 ≤ n →
          Group.wordDist S ((⟨t, ht⟩ : H) ^ n * ⟨g, hg⟩ * ((⟨t, ht⟩ : H) ^ n)⁻¹) 1 ≤
            C * Real.log (n : ℝ)) ∧
        (∀ n : ℕ, 1 ≤ n →
          Group.wordDist S ((⟨t, ht⟩ : H) ^ n * ⟨g, hg⟩ * ((⟨t, ht⟩ : H) ^ n)⁻¹) 1 ≤
            C * (Real.log (n : ℝ) + 1)) := by
  obtain ⟨S₀, C, hS₀_fin, hC, ht, hg, hbound2, hbound1⟩ := h
  let H : Subgroup H₀ := Subgroup.closure S₀
  let S : Set H := (Subtype.val : H → H₀) ⁻¹' S₀
  have himg : (Subtype.val : H → H₀) '' S = S₀ :=
    Set.image_preimage_eq_of_subset fun x hx ↦ ⟨⟨x, Subgroup.subset_closure hx⟩, rfl⟩
  have hcl_top : Subgroup.closure S = ⊤ :=
    Subgroup.map_injective (f := H.subtype) Subtype.val_injective <| by
      rw [MonoidHom.map_closure]
      change Subgroup.closure ((Subtype.val : H → H₀) '' S) = Subgroup.map H.subtype ⊤
      rw [himg]
      ext y
      simp [H]
  have hdist_eq : ∀ n : ℕ,
      Group.wordDist S ((⟨t, ht⟩ : H) ^ n * ⟨g, hg⟩ * ((⟨t, ht⟩ : H) ^ n)⁻¹) 1 =
        Group.wordDist S₀ (t ^ n * g * (t ^ n)⁻¹) 1 := fun n ↦ by
    rw [wordDist_one_eq_wordLength, wordDist_one_eq_wordLength,
      ← Group.wordLength_image_subtypeVal H S, himg]
    rfl
  exact ⟨H, S, hS₀_fin.preimage Subtype.val_injective.injOn, hcl_top, ht, hg, C, hC,
    fun n hn2 ↦ (hdist_eq n).le.trans (hbound2 n hn2),
    fun n hn1 ↦ (hdist_eq n).le.trans (hbound1 n hn1)⟩

/-- Repaired integer-exponent logarithmic conjugation bound in any interpolating circle subgroup
`G`: for any rotation angle `α : UnitAddCircle` and any element `g` in
`Papers.arxiv_2104_11973.circleHomeoTrivSet G ∪ Papers.arxiv_2104_11973.circleHomeoRotSet G`,
there exist a finite subset `S ⊆ G` generating `T_α` and `g` and a constant `C > 0` such that
`Group.wordDist S (T_α^n g T_α^{-n}) 1 ≤ C * Real.log |n|` for all `|n| ≥ 2` and
`Group.wordDist S (T_α^n g T_α^{-n}) 1 ≤ C * (Real.log |n| + 1)` for all `|n| ≥ 1`. -/
theorem lemma1_zpow_of_isInterpolatingCircleSubgroup
    (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)) [IsInterpolatingCircleSubgroup G]
    (α : UnitAddCircle) {g : G} (hg : g ∈ circleHomeoTrivSet G ∪ circleHomeoRotSet G) :
    ∃ (S : Set G) (C : ℝ), S.Finite ∧ 0 < C ∧
      circleSubgroupRot G α ∈ Subgroup.closure S ∧ g ∈ Subgroup.closure S ∧
      (∀ n : ℤ, 2 ≤ |n| →
        Group.wordDist S (circleSubgroupRot G α ^ n * g * circleSubgroupRot G α ^ (-n)) 1 ≤
          C * Real.log (|n| : ℝ)) ∧
      (∀ n : ℤ, 1 ≤ |n| →
        Group.wordDist S (circleSubgroupRot G α ^ n * g * circleSubgroupRot G α ^ (-n)) 1 ≤
          C * (Real.log (|n| : ℝ) + 1)) := by
  rcases hg with htriv | hrot
  · exact exists_finite_bound_of_mem_triv G α htriv
  · exact exists_finite_bound_of_mem_rot G α hrot

/-- Repaired natural-exponent logarithmic conjugation bound in any interpolating circle subgroup
`G`: for any rotation angle `α : UnitAddCircle` and any element `g` in
`Papers.arxiv_2104_11973.circleHomeoTrivSet G ∪ Papers.arxiv_2104_11973.circleHomeoRotSet G`,
there exist a finite subset `S ⊆ G` generating `T_α` and `g` and a constant `C > 0` such that
`Group.wordDist S (T_α^n g T_α^{-n}) 1 ≤ C * Real.log n` for all `n ≥ 2` and
`Group.wordDist S (T_α^n g T_α^{-n}) 1 ≤ C * (Real.log n + 1)` for all `n ≥ 1`. -/
theorem lemma1_of_isInterpolatingCircleSubgroup
    (G : Subgroup (UnitAddCircle ≃ₜ UnitAddCircle)) [IsInterpolatingCircleSubgroup G]
    (α : UnitAddCircle) {g : G} (hg : g ∈ circleHomeoTrivSet G ∪ circleHomeoRotSet G) :
    ∃ (S : Set G) (C : ℝ), S.Finite ∧ 0 < C ∧
      circleSubgroupRot G α ∈ Subgroup.closure S ∧ g ∈ Subgroup.closure S ∧
      (∀ n : ℕ, 2 ≤ n →
        Group.wordDist S (circleSubgroupRot G α ^ n * g * (circleSubgroupRot G α ^ n)⁻¹) 1 ≤
          C * Real.log (n : ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n →
        Group.wordDist S (circleSubgroupRot G α ^ n * g * (circleSubgroupRot G α ^ n)⁻¹) 1 ≤
          C * (Real.log (n : ℝ) + 1)) :=
  wordDist_conj_pow_of_zpow (lemma1_zpow_of_isInterpolatingCircleSubgroup G α hg)

/-- Repaired integer-exponent logarithmic conjugation bound in `Dynamics.paffPosCircleSubgroup`. -/
theorem lemma1_zpow_paffPos (α : UnitAddCircle) {g : paffPosCircleSubgroup}
    (hg : g ∈ circleHomeoTrivSet paffPosCircleSubgroup ∪
      circleHomeoRotSet paffPosCircleSubgroup) :
    ∃ (S : Set paffPosCircleSubgroup) (C : ℝ), S.Finite ∧ 0 < C ∧
      paffPosRotHomeo α ∈ Subgroup.closure S ∧ g ∈ Subgroup.closure S ∧
      (∀ n : ℤ, 2 ≤ |n| →
        Group.wordDist S (paffPosRotHomeo α ^ n * g * paffPosRotHomeo α ^ (-n)) 1 ≤
          C * Real.log (|n| : ℝ)) ∧
      (∀ n : ℤ, 1 ≤ |n| →
        Group.wordDist S (paffPosRotHomeo α ^ n * g * paffPosRotHomeo α ^ (-n)) 1 ≤
          C * (Real.log (|n| : ℝ) + 1)) := by
  simpa only [circleSubgroupRot_paffPos_eq] using
    lemma1_zpow_of_isInterpolatingCircleSubgroup paffPosCircleSubgroup α hg

/-- Repaired natural-exponent logarithmic conjugation bound in `Dynamics.paffPosCircleSubgroup`. -/
theorem lemma1_paffPos (α : UnitAddCircle) {g : paffPosCircleSubgroup}
    (hg : g ∈ circleHomeoTrivSet paffPosCircleSubgroup ∪
      circleHomeoRotSet paffPosCircleSubgroup) :
    ∃ (S : Set paffPosCircleSubgroup) (C : ℝ), S.Finite ∧ 0 < C ∧
      paffPosRotHomeo α ∈ Subgroup.closure S ∧ g ∈ Subgroup.closure S ∧
      (∀ n : ℕ, 2 ≤ n →
        Group.wordDist S (paffPosRotHomeo α ^ n * g * (paffPosRotHomeo α ^ n)⁻¹) 1 ≤
          C * Real.log (n : ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n →
        Group.wordDist S (paffPosRotHomeo α ^ n * g * (paffPosRotHomeo α ^ n)⁻¹) 1 ≤
          C * (Real.log (n : ℝ) + 1)) :=
  wordDist_conj_pow_of_zpow (lemma1_zpow_paffPos α hg)

/-- Explicit finitely generated subgroup formulation of
`Papers.arxiv_2104_11973.lemma1_paffPos` inside `Dynamics.paffPosCircleSubgroup`. -/
theorem lemma1_fg_paffPos (α : UnitAddCircle) {g : paffPosCircleSubgroup}
    (hg : g ∈ circleHomeoTrivSet paffPosCircleSubgroup ∪
      circleHomeoRotSet paffPosCircleSubgroup) :
    ∃ (H : Subgroup paffPosCircleSubgroup) (S : Set H),
      S.Finite ∧ Subgroup.closure S = ⊤ ∧
      ∃ (ht : paffPosRotHomeo α ∈ H) (hgH : g ∈ H) (C : ℝ), 0 < C ∧
        (∀ n : ℕ, 2 ≤ n →
          Group.wordDist S
            ((⟨paffPosRotHomeo α, ht⟩ : H) ^ n * ⟨g, hgH⟩ *
              ((⟨paffPosRotHomeo α, ht⟩ : H) ^ n)⁻¹) 1 ≤ C * Real.log (n : ℝ)) ∧
        (∀ n : ℕ, 1 ≤ n →
          Group.wordDist S
            ((⟨paffPosRotHomeo α, ht⟩ : H) ^ n * ⟨g, hgH⟩ *
              ((⟨paffPosRotHomeo α, ht⟩ : H) ^ n)⁻¹) 1 ≤ C * (Real.log (n : ℝ) + 1)) :=
  wordDist_conj_fg_of_closure (lemma1_paffPos α hg)

private lemma mem_smoothPosHomeo_triv_or_rot {g : orientationPreservingDiffSubgroup}
    (hg : g.1 ∈ smoothCircleTrivSet ∪ smoothCircleRotSet) :
    orientationPreservingDiffMulEquiv g ∈
      circleHomeoTrivSet smoothPosHomeoSubgroup ∪ circleHomeoRotSet smoothPosHomeoSubgroup := by
  rcases hg with htriv | hrot
  · left
    rw [mem_circleHomeoTrivSet_iff, val_orientationPreservingDiffMulEquiv]
    exact (isTrivialOnOpenDiffeo_iff_toHomeomorph).mp htriv
  · right
    obtain ⟨β, hβ⟩ := mem_smoothCircleRotSet_iff.mp hrot
    refine ⟨β, ?_⟩
    rw [val_orientationPreservingDiffMulEquiv, ← hβ, toHomeomorph_circleRotDiffeo]

/-- Repaired integer-exponent logarithmic conjugation bound in the orientation-preserving smooth
diffeomorphism subgroup `Dynamics.orientationPreservingDiffSubgroup`. -/
theorem lemma1_zpow_orientationPreservingDiffSubgroup (α : UnitAddCircle)
    {g : orientationPreservingDiffSubgroup}
    (hg : g.1 ∈ smoothCircleTrivSet ∪ smoothCircleRotSet) :
    ∃ (S : Set orientationPreservingDiffSubgroup) (C : ℝ), S.Finite ∧ 0 < C ∧
      (⟨circleRotDiffeo α, circleRotDiffeo_mem_orientationPreservingDiffSubgroup α⟩ :
        orientationPreservingDiffSubgroup) ∈ Subgroup.closure S ∧
      g ∈ Subgroup.closure S ∧
      (∀ n : ℤ, 2 ≤ |n| →
        Group.wordDist S
          ((⟨circleRotDiffeo α, circleRotDiffeo_mem_orientationPreservingDiffSubgroup α⟩ :
              orientationPreservingDiffSubgroup) ^ n * g *
            (⟨circleRotDiffeo α, circleRotDiffeo_mem_orientationPreservingDiffSubgroup α⟩ :
              orientationPreservingDiffSubgroup) ^ (-n)) 1 ≤ C * Real.log (|n| : ℝ)) ∧
      (∀ n : ℤ, 1 ≤ |n| →
        Group.wordDist S
          ((⟨circleRotDiffeo α, circleRotDiffeo_mem_orientationPreservingDiffSubgroup α⟩ :
              orientationPreservingDiffSubgroup) ^ n * g *
            (⟨circleRotDiffeo α, circleRotDiffeo_mem_orientationPreservingDiffSubgroup α⟩ :
              orientationPreservingDiffSubgroup) ^ (-n)) 1 ≤ C * (Real.log (|n| : ℝ) + 1)) := by
  have hmap := wordDist_conj_map_bounds orientationPreservingDiffMulEquiv.symm.toMonoidHom
    (lemma1_zpow_of_isInterpolatingCircleSubgroup smoothPosHomeoSubgroup α
      (mem_smoothPosHomeo_triv_or_rot hg))
  have hrot_symm :
      orientationPreservingDiffMulEquiv.symm.toMonoidHom
        (circleSubgroupRot smoothPosHomeoSubgroup α) =
      ⟨circleRotDiffeo α, circleRotDiffeo_mem_orientationPreservingDiffSubgroup α⟩ := by
    change orientationPreservingDiffMulEquiv.symm (circleSubgroupRot smoothPosHomeoSubgroup α) = _
    rw [← orientationPreservingDiffMulEquiv_rot α, MulEquiv.symm_apply_apply]
  have hg_symm :
      orientationPreservingDiffMulEquiv.symm.toMonoidHom
        (orientationPreservingDiffMulEquiv g) = g :=
    orientationPreservingDiffMulEquiv.symm_apply_apply g
  simpa only [hrot_symm, hg_symm] using hmap

/-- Repaired natural-exponent logarithmic conjugation bound in the orientation-preserving smooth
diffeomorphism subgroup `Dynamics.orientationPreservingDiffSubgroup`. -/
theorem lemma1_orientationPreservingDiffSubgroup (α : UnitAddCircle)
    {g : orientationPreservingDiffSubgroup}
    (hg : g.1 ∈ smoothCircleTrivSet ∪ smoothCircleRotSet) :
    ∃ (S : Set orientationPreservingDiffSubgroup) (C : ℝ), S.Finite ∧ 0 < C ∧
      (⟨circleRotDiffeo α, circleRotDiffeo_mem_orientationPreservingDiffSubgroup α⟩ :
        orientationPreservingDiffSubgroup) ∈ Subgroup.closure S ∧
      g ∈ Subgroup.closure S ∧
      (∀ n : ℕ, 2 ≤ n →
        Group.wordDist S
          ((⟨circleRotDiffeo α, circleRotDiffeo_mem_orientationPreservingDiffSubgroup α⟩ :
              orientationPreservingDiffSubgroup) ^ n * g *
            ((⟨circleRotDiffeo α, circleRotDiffeo_mem_orientationPreservingDiffSubgroup α⟩ :
              orientationPreservingDiffSubgroup) ^ n)⁻¹) 1 ≤ C * Real.log (n : ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n →
        Group.wordDist S
          ((⟨circleRotDiffeo α, circleRotDiffeo_mem_orientationPreservingDiffSubgroup α⟩ :
              orientationPreservingDiffSubgroup) ^ n * g *
            ((⟨circleRotDiffeo α, circleRotDiffeo_mem_orientationPreservingDiffSubgroup α⟩ :
              orientationPreservingDiffSubgroup) ^ n)⁻¹) 1 ≤ C * (Real.log (n : ℝ) + 1)) :=
  wordDist_conj_pow_of_zpow (lemma1_zpow_orientationPreservingDiffSubgroup α hg)

/-- Repaired integer-exponent logarithmic conjugation bound in
`TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞`. -/
theorem lemma1_zpow_diff (α : UnitAddCircle) {g : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞}
    (hg : g ∈ smoothCircleTrivSet ∪ smoothCircleRotSet) :
    ∃ (S : Set (TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞)) (C : ℝ), S.Finite ∧ 0 < C ∧
      circleRotDiffeo α ∈ Subgroup.closure S ∧ g ∈ Subgroup.closure S ∧
      (∀ n : ℤ, 2 ≤ |n| →
        Group.wordDist S (circleRotDiffeo α ^ n * g * circleRotDiffeo α ^ (-n)) 1 ≤
          C * Real.log (|n| : ℝ)) ∧
      (∀ n : ℤ, 1 ≤ |n| →
        Group.wordDist S (circleRotDiffeo α ^ n * g * circleRotDiffeo α ^ (-n)) 1 ≤
          C * (Real.log (|n| : ℝ) + 1)) := by
  have hg_mem : g ∈ orientationPreservingDiffSubgroup := by
    rcases hg with htriv | hrot
    · exact smoothCircleTrivSet_subset_orientationPreservingDiffSubgroup htriv
    · exact smoothCircleRotSet_subset_orientationPreservingDiffSubgroup hrot
  exact wordDist_conj_map_bounds orientationPreservingDiffSubgroup.subtype
    (lemma1_zpow_orientationPreservingDiffSubgroup α (g := ⟨g, hg_mem⟩) hg)

/-- Repaired natural-exponent logarithmic conjugation bound in
`TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞`. -/
theorem lemma1_diff (α : UnitAddCircle) {g : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞}
    (hg : g ∈ smoothCircleTrivSet ∪ smoothCircleRotSet) :
    ∃ (S : Set (TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞)) (C : ℝ), S.Finite ∧ 0 < C ∧
      circleRotDiffeo α ∈ Subgroup.closure S ∧ g ∈ Subgroup.closure S ∧
      (∀ n : ℕ, 2 ≤ n →
        Group.wordDist S (circleRotDiffeo α ^ n * g * (circleRotDiffeo α ^ n)⁻¹) 1 ≤
          C * Real.log (n : ℝ)) ∧
      (∀ n : ℕ, 1 ≤ n →
        Group.wordDist S (circleRotDiffeo α ^ n * g * (circleRotDiffeo α ^ n)⁻¹) 1 ≤
          C * (Real.log (n : ℝ) + 1)) :=
  wordDist_conj_pow_of_zpow (lemma1_zpow_diff α hg)

/-- Explicit finitely generated subgroup formulation of `Papers.arxiv_2104_11973.lemma1_diff`
inside `TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞`. -/
theorem lemma1_fg_diff (α : UnitAddCircle) {g : TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞}
    (hg : g ∈ smoothCircleTrivSet ∪ smoothCircleRotSet) :
    ∃ (H : Subgroup (TauCeti.Diff 𝓘(ℝ) UnitAddCircle ∞)) (S : Set H),
      S.Finite ∧ Subgroup.closure S = ⊤ ∧
      ∃ (ht : circleRotDiffeo α ∈ H) (hgH : g ∈ H) (C : ℝ), 0 < C ∧
        (∀ n : ℕ, 2 ≤ n →
          Group.wordDist S
            ((⟨circleRotDiffeo α, ht⟩ : H) ^ n * ⟨g, hgH⟩ *
              ((⟨circleRotDiffeo α, ht⟩ : H) ^ n)⁻¹) 1 ≤ C * Real.log (n : ℝ)) ∧
        (∀ n : ℕ, 1 ≤ n →
          Group.wordDist S
            ((⟨circleRotDiffeo α, ht⟩ : H) ^ n * ⟨g, hgH⟩ *
              ((⟨circleRotDiffeo α, ht⟩ : H) ^ n)⁻¹) 1 ≤ C * (Real.log (n : ℝ) + 1)) :=
  wordDist_conj_fg_of_closure (lemma1_diff α hg)

end RepairedLogarithmicBounds

end Papers.arxiv_2104_11973
