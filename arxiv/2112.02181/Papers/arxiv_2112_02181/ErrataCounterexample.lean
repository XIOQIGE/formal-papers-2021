module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Manish Krishan Lal,
   Xianfu Wang, "Projections onto hyperbolas or bilinear constraint sets in Hilbert spaces",
   arXiv:2112.02181, https://arxiv.org/abs/2112.02181. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_02181.GeneralProperties
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Errata Counterexample and Intended-Domain Non-Vacuity

Formal counterexample and non-vacuity checks for Proposition 2.1 of
Bauschke, Krishan Lal, and Wang, *Projections onto hyperbolas or bilinear constraint sets in
Hilbert spaces* (`arXiv:2112.02181`), proved under standard Lean axioms:

- **Finite-dimensional counterexample (`X = ℝ`, `γ = 1`)**: Without assuming that the real
  Hilbert space $X$ is infinite-dimensional, the weak topology on $\mathbb{R} \times \mathbb{R}$
  coincides with the norm topology, so $C_1 = \{(x, y) \in \mathbb{R} \times \mathbb{R} \mid
  xy = 1\}$ is closed in `WeakSpace ℝ (ℝ × ℝ)` (`isClosed_weakSpace_bilinearSet_real_one`),
  $0 \notin \overline{C_1}^w$ (`zero_notMem_closure_weakSpace_bilinearSet_real_one`), and
  $\overline{C_1}^w \neq \mathbb{R} \times \mathbb{R}$
  (`closure_weakSpace_bilinearSet_real_one_ne_univ`).
- **Intended-domain non-vacuity**: Concrete witnesses on `EuclideanSpace ℝ (Fin 2)`
  (`intendedDomain_nonempty_bilinearSet_euclidean`) and on the separable infinite-dimensional
  Hilbert space $\ell^2(\mathbb{N})$ (`intendedDomain_infiniteDim_weakClosure_lp2`).
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2112_02181

/-! ### Counterexample to Unguarded Proposition 2.1 on `X = ℝ` -/

/-- On the 1-dimensional real Hilbert space `X = ℝ`, the image of `bilinearSet 1` in
`WeakSpace ℝ (ℝ × ℝ)` is closed in the weak topology. -/
theorem isClosed_weakSpace_bilinearSet_real_one :
    IsClosed (toWeakSpace ℝ (ℝ × ℝ) '' bilinearSet (X := ℝ) 1) := by
  let e := toWeakSpace ℝ (ℝ × ℝ)
  have heq : e '' bilinearSet (X := ℝ) 1 =
      {w : WeakSpace ℝ (ℝ × ℝ) |
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (e.symm w) *
          (ContinuousLinearMap.snd ℝ ℝ ℝ) (e.symm w) = 1} := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, mem_bilinearSet_iff, RCLike.inner_apply,
      conj_trivial]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hsymm : e.symm (e p) = p := e.symm_apply_apply p
      rw [hsymm, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', mul_comm]
      exact hp
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      rw [mul_comm]
      exact hw
  rw [heq]
  have hfst : Continuous (fun w : WeakSpace ℝ (ℝ × ℝ) ↦
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (e.symm w)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ (ℝ × ℝ)).flip (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hsnd : Continuous (fun w : WeakSpace ℝ (ℝ × ℝ) ↦
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (e.symm w)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ (ℝ × ℝ)).flip (ContinuousLinearMap.snd ℝ ℝ ℝ)
  exact isClosed_eq (hfst.mul hsnd) continuous_const

/-- On `X = ℝ`, the origin does not belong to the weak closure of `bilinearSet 1`. -/
theorem zero_notMem_closure_weakSpace_bilinearSet_real_one :
    (0 : WeakSpace ℝ (ℝ × ℝ)) ∉ closure (toWeakSpace ℝ (ℝ × ℝ) '' bilinearSet (X := ℝ) 1) := by
  rw [isClosed_weakSpace_bilinearSet_real_one.closure_eq]
  rintro ⟨p, hp, hp0⟩
  have hp_eq : p = 0 := (toWeakSpace ℝ (ℝ × ℝ)).injective (hp0.trans (map_zero _).symm)
  subst hp_eq
  rw [mem_bilinearSet_iff, Prod.fst_zero, inner_zero_left] at hp
  norm_num at hp

/-- On `X = ℝ`, the weak closure of `bilinearSet 1` is not all of `WeakSpace ℝ (ℝ × ℝ)`,
providing a counterexample to Proposition 2.1 without the hypothesis
`¬ FiniteDimensional ℝ X`. -/
theorem closure_weakSpace_bilinearSet_real_one_ne_univ :
    closure (toWeakSpace ℝ (ℝ × ℝ) '' bilinearSet (X := ℝ) 1) ≠ Set.univ := by
  intro huniv
  have hmem : (0 : WeakSpace ℝ (ℝ × ℝ)) ∈
      closure (toWeakSpace ℝ (ℝ × ℝ) '' bilinearSet (X := ℝ) 1) := by
    rw [huniv]
    trivial
  exact zero_notMem_closure_weakSpace_bilinearSet_real_one hmem

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- Non-vacuity on a finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin 2)` with `γ ≠ 0`. -/
theorem intendedDomain_nonempty_bilinearSet_euclidean :
    ∃ (γ : ℝ) (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      γ ≠ 0 ∧ p ∈ bilinearSet γ := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  refine ⟨2, (x, x), two_ne_zero, ?_⟩
  rw [mem_bilinearSet_iff, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [x, RCLike.inner_apply, conj_trivial]
  norm_num

private lemma not_finiteDimensional_lp2_nat :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  let v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have hv_lin : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hsum : ∀ t : Finset ℕ, (∑ j ∈ t, g j • v j) i = ∑ j ∈ t, g j * (v j i) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, lp.coeFn_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
    have heval := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f i) hg
    rw [hsum s, lp.coeFn_zero, Pi.zero_apply] at heval
    have hsingle : ∀ j ∈ s, g j * (v j i) = if i = j then g i else 0 := by
      intro j _
      simp only [v, lp.single_apply, Pi.single_apply]
      split_ifs with hij
      · subst hij
        ring
      · ring
    rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq s i] at heval
    simpa [hi] using heval
  exact not_lt_of_ge (Cardinal.mk_nat ▸ hv_lin.cardinal_le_rank) (Module.rank_lt_aleph0 ℝ _)

/-- Non-vacuity of Proposition 2.1(ii) (`closure_weakSpace_bilinearSet_eq_univ`) on the canonical
separable infinite-dimensional real Hilbert space $\ell^2(\mathbb{N}) = \mathrm{lp}\;(\mathbb{N}
\to \mathbb{R})\;2$. -/
theorem intendedDomain_infiniteDim_weakClosure_lp2 :
    closure (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2) '' bilinearSet 1) =
      Set.univ :=
  closure_weakSpace_bilinearSet_eq_univ not_finiteDimensional_lp2_nat 1

end Papers.arxiv_2112_02181
