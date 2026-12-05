module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apurba Das, Shuangjian Guo, "Twisted
   relative Rota-Baxter operators on Leibniz algebras and NS-Leibniz algebras",
   arXiv:2102.09752v1, https://arxiv.org/abs/2102.09752. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09752.PowerSeriesExtensions
public import Papers.arxiv_2102_09752.CohomologyLinearDeformation

/-!
# Formal Deformations of Twisted Relative Rota–Baxter Operators

This module formalizes Subsection 4.2 (Definitions 4.6, 4.9, 4.10, Remark 4.7, Proposition 4.8,
and Theorem 4.11) of Apurba Das and Shuangjian Guo,
*Twisted relative Rota-Baxter operators on Leibniz algebras and NS-Leibniz algebras*
(`arXiv:2102.09752v1`), developing formal power series deformations `K_t = ∑_{i=0}^∞ K_i t^i` of an
`H`-twisted relative Rota–Baxter operator `K : V →ₗ[R] L`, their equivalence with twisted relative
Rota–Baxter operators on `V[[t]] →ₗ[R[[t]]] L[[t]]`, the induced formal deformation of the
subadjacent Leibniz bracket `[·, ·]_K`, the infinitesimal `1`-cocycle `K_1`, and invariance of the
cohomology class `[K_1] ∈ H¹_K(V, L)` under equivalence of formal deformations.

## Main declarations

- `powerSeriesLeibnizEquiv`, `powerSeriesLeibnizEndo`, `powerSeriesLeibnizMap`:
  `PowerSeries R`-linear identifications and lifts of sequences of `R`-linear endomorphisms
  `L →ₗ[R] L` and maps `V →ₗ[R] L` to `PowerSeriesLeibniz L`.
- `IsFormalDeformation`, `isFormalDeformation_iff_isTwistedRotaBaxterOp_powerSeries`: formal
  deformations `K_t = ∑_{i=0}^∞ K_i t^i` with `K_0 = K` (Definition 4.6) and their equivalence
  with `H`-twisted relative Rota–Baxter operators on `V[[t]] → L[[t]]`.
- `formalDeformationBracketCoeff`, `formalDeformationBracketCoeff_leibniz`: induced formal
  deformation `[·, ·]_{K_t}` of `(V, [·, ·]_K)` (Remark 4.7).
- `operatorD1_eq_zero_of_isFormalDeformation`: the linear term `K_1` is a `1`-cocycle in
  `OperatorCohomology` (Proposition 4.8 and Definition 4.9).
- `FormalDeformationsEquivalent`, `sub_eq_operatorD0_of_formalDeformationsEquivalent`,
  `mkOperatorHL1_eq_of_formalDeformationsEquivalent`: equivalence of formal deformations
  (Definition 4.10) and invariance of `[K_1] ∈ H¹_K(V, L)` (Theorem 4.11).

## Source correspondence

- `main.tex`, Subsection 4.2, Definition 4.6 (Eq. (4.9)):
  `IsFormalDeformation`, `isFormalDeformation_iff_isTwistedRotaBaxterOp_powerSeries`.
- `main.tex`, Subsection 4.2, Remark 4.7:
  `formalDeformationBracketCoeff`, `formalDeformationBracketCoeff_zero`,
  `formalDeformationBracketCoeff_leibniz`.
- `main.tex`, Subsection 4.2, Proposition 4.8 and Definition 4.9:
  `isFormalDeformation_one_iff`, `operatorD1_eq_zero_of_isFormalDeformation`.
- `main.tex`, Subsection 4.2, Definition 4.10 and Theorem 4.11
  (Eq. (4.10)): `formalPhiSeq`, `formalPsiSeq`, `FormalDeformationsEquivalent`,
  `sub_eq_operatorD0_of_formalDeformationsEquivalent`,
  `mkOperatorHL1_eq_of_formalDeformationsEquivalent`.
-/

@[expose] public section

namespace Papers.arxiv_2102_09752

universe u v w

/-! ### Antidiagonal reindexing helpers -/

section AntidiagonalReindex

private theorem sum_antidiagonal_zero_left {N : Type*} [AddCommMonoid N] (n : ℕ)
    (F : ℕ → ℕ → N) (hF : ∀ a b : ℕ, a ≠ 0 → F a b = 0) :
    ∑ p ∈ Finset.antidiagonal n, F p.1 p.2 = F 0 n := by
  rw [Finset.sum_eq_single (0, n)]
  · intro p hp hne
    simp only [Finset.mem_antidiagonal] at hp
    exact hF p.1 p.2 (fun h0 ↦ hne (Prod.ext h0 (by omega)))
  · intro hnot
    exfalso
    simp only [Finset.mem_antidiagonal, zero_add, not_true_eq_false] at hnot

private theorem sum_antidiagonal_zero_right {N : Type*} [AddCommMonoid N] (n : ℕ)
    (F : ℕ → ℕ → N) (hF : ∀ a b : ℕ, b ≠ 0 → F a b = 0) :
    ∑ p ∈ Finset.antidiagonal n, F p.1 p.2 = F n 0 := by
  rw [Finset.sum_eq_single (n, 0)]
  · intro p hp hne
    simp only [Finset.mem_antidiagonal] at hp
    exact hF p.1 p.2 (fun h0 ↦ hne (Prod.ext (by omega) h0))
  · intro hnot
    exfalso
    simp only [Finset.mem_antidiagonal, add_zero, not_true_eq_false] at hnot

private theorem sum_antidiagonal_ite_left {N : Type*} [AddCommMonoid N] (n : ℕ) (f : ℕ → N) :
    ∑ p ∈ Finset.antidiagonal n, (if p.1 = 0 then f p.2 else 0) = f n := by
  rw [sum_antidiagonal_zero_left n (fun a b ↦ if a = 0 then f b else 0)
    (fun a b ha ↦ by simp [ha])]
  simp

private theorem sum_antidiagonal_ite_right {N : Type*} [AddCommMonoid N] (n : ℕ) (f : ℕ → N) :
    ∑ p ∈ Finset.antidiagonal n, (if p.2 = 0 then f p.1 else 0) = f n := by
  rw [sum_antidiagonal_zero_right n (fun a b ↦ if b = 0 then f a else 0)
    (fun a b hb ↦ by simp [hb])]
  simp

private theorem sum_antidiagonal_quad_bij {N : Type*} [AddCommMonoid N] (n : ℕ)
    (I₁ I₂ : (ℕ × ℕ) → Finset (ℕ × ℕ)) (J₁ J₂ : (ℕ × ℕ) → (ℕ × ℕ) → Finset (ℕ × ℕ))
    (lhsF rhsF : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → N)
    (fwd inv : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))
    (hmem : ∀ z, z.1.1 ∈ Finset.antidiagonal n → z.1.2 ∈ I₁ z.1.1 → z.2 ∈ J₁ z.1.1 z.1.2 →
      (fwd z).1.1 ∈ Finset.antidiagonal n ∧ (fwd z).1.2 ∈ I₂ (fwd z).1.1 ∧
        (fwd z).2 ∈ J₂ (fwd z).1.1 (fwd z).1.2)
    (hleft : ∀ z, z.1.1 ∈ Finset.antidiagonal n → z.1.2 ∈ I₁ z.1.1 → z.2 ∈ J₁ z.1.1 z.1.2 →
      inv (fwd z) = z)
    (hright : ∀ w, w.1.1 ∈ Finset.antidiagonal n → w.1.2 ∈ I₂ w.1.1 → w.2 ∈ J₂ w.1.1 w.1.2 →
      fwd (inv w) = w)
    (hmem_inv : ∀ w, w.1.1 ∈ Finset.antidiagonal n → w.1.2 ∈ I₂ w.1.1 → w.2 ∈ J₂ w.1.1 w.1.2 →
      (inv w).1.1 ∈ Finset.antidiagonal n ∧ (inv w).1.2 ∈ I₁ (inv w).1.1 ∧
        (inv w).2 ∈ J₁ (inv w).1.1 (inv w).1.2)
    (hval : ∀ z, z.1.1 ∈ Finset.antidiagonal n → z.1.2 ∈ I₁ z.1.1 → z.2 ∈ J₁ z.1.1 z.1.2 →
      lhsF z = rhsF (fwd z)) :
    ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ I₁ p, ∑ r ∈ J₁ p q, lhsF ((p, q), r) =
      ∑ u ∈ Finset.antidiagonal n, ∑ s ∈ I₂ u, ∑ t ∈ J₂ u s, rhsF ((u, s), t) := by
  conv_lhs => rw [Finset.sum_sigma', Finset.sum_sigma']
  conv_rhs => rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun (z : Σ x : Σ p : ℕ × ℕ, ℕ × ℕ, ℕ × ℕ) _ ↦
    (⟨⟨(fwd ((z.1.1, z.1.2), z.2)).1.1, (fwd ((z.1.1, z.1.2), z.2)).1.2⟩,
      (fwd ((z.1.1, z.1.2), z.2)).2⟩ : Σ y : Σ u : ℕ × ℕ, ℕ × ℕ, ℕ × ℕ)) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_sigma] at hz ⊢
    rcases hmem ((z.1.1, z.1.2), z.2) hz.1.1 hz.1.2 hz.2 with ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩
  · intro z₁ hz₁ z₂ hz₂ h
    simp only [Finset.mem_sigma] at hz₁ hz₂
    simp only [Sigma.mk.inj_iff] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩
    have h2' := eq_of_heq h2
    have h3' := eq_of_heq h3
    have hfwd : fwd ((z₁.1.1, z₁.1.2), z₁.2) = fwd ((z₂.1.1, z₂.1.2), z₂.2) :=
      Prod.ext (Prod.ext h1 h2') h3'
    have hinj := congrArg inv hfwd
    rw [hleft _ hz₁.1.1 hz₁.1.2 hz₁.2, hleft _ hz₂.1.1 hz₂.1.2 hz₂.2] at hinj
    rcases z₁ with ⟨⟨p1, q1⟩, r1⟩
    rcases z₂ with ⟨⟨p2, q2⟩, r2⟩
    injection hinj with hpq hr
    injection hpq with hp hq
    subst hp; subst hq; subst hr; rfl
  · intro w hw
    simp only [Finset.mem_sigma] at hw ⊢
    rcases hmem_inv ((w.1.1, w.1.2), w.2) hw.1.1 hw.1.2 hw.2 with ⟨h1, h2, h3⟩
    refine ⟨⟨⟨(inv ((w.1.1, w.1.2), w.2)).1.1, (inv ((w.1.1, w.1.2), w.2)).1.2⟩,
      (inv ((w.1.1, w.1.2), w.2)).2⟩, ⟨⟨h1, h2⟩, h3⟩, ?_⟩
    have hr := hright ((w.1.1, w.1.2), w.2) hw.1.1 hw.1.2 hw.2
    simp only [hr]
  · intro z hz
    simp only [Finset.mem_sigma] at hz
    exact hval ((z.1.1, z.1.2), z.2) hz.1.1 hz.1.2 hz.2

private lemma antidiag_triple_mem {n m k a b c d e f : ℕ}
    (h1 : a + b = n) (h2 : c + d = m) (h3 : e + f = k) :
    (a, b) ∈ Finset.antidiagonal n ∧ (c, d) ∈ Finset.antidiagonal m ∧
      (e, f) ∈ Finset.antidiagonal k := by
  simp [h1, h2, h3]

private lemma quad_tuple_eq {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ f₁ f₂ : ℕ}
    (h1 : a₁ = a₂) (h2 : b₁ = b₂) (h3 : c₁ = c₂) (h4 : d₁ = d₂) (h5 : e₁ = e₂) (h6 : f₁ = f₂) :
    (((a₁, b₁), (c₁, d₁)), (e₁, f₁)) = (((a₂, b₂), (c₂, d₂)), (e₂, f₂)) := by
  subst h1 h2 h3 h4 h5 h6; rfl

private lemma quad_lhs_elim {n : ℕ}
    (B₁ : ℕ × ℕ → Finset (ℕ × ℕ)) (C₁ : ℕ × ℕ → ℕ × ℕ → Finset (ℕ × ℕ))
    {P : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Prop}
    (h : ∀ p1 p2 q1 q2 r1 r2, p1 + p2 = n → (q1, q2) ∈ B₁ (p1, p2) →
      (r1, r2) ∈ C₁ (p1, p2) (q1, q2) → P (((p1, p2), (q1, q2)), (r1, r2)))
    (z : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))
    (h1 : z.1.1 ∈ Finset.antidiagonal n)
    (h2 : z.1.2 ∈ B₁ z.1.1)
    (h3 : z.2 ∈ C₁ z.1.1 z.1.2) : P z := by
  rcases z with ⟨⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩, ⟨r1, r2⟩⟩
  simp only [Finset.mem_antidiagonal] at h1
  exact h p1 p2 q1 q2 r1 r2 h1 h2 h3

private lemma quad_rhs_elim {n : ℕ} {P : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) → Prop}
    (h : ∀ u1 u2 s1 s2 t1 t2, u1 + u2 = n → s1 + s2 = u2 → t1 + t2 = u1 →
      P (((u1, u2), (s1, s2)), (t1, t2)))
    (w : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ))
    (h1 : w.1.1 ∈ Finset.antidiagonal n)
    (h2 : w.1.2 ∈ Finset.antidiagonal w.1.1.2)
    (h3 : w.2 ∈ Finset.antidiagonal w.1.1.1) : P w := by
  rcases w with ⟨⟨⟨u1, u2⟩, ⟨s1, s2⟩⟩, ⟨t1, t2⟩⟩
  simp only [Finset.mem_antidiagonal] at h1 h2 h3
  exact h u1 u2 s1 s2 t1 t2 h1 h2 h3

private lemma quad_left_h1 (n : ℕ) :
    ∀ z : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ),
      z.1.1 ∈ Finset.antidiagonal n → z.1.2 ∈ Finset.antidiagonal z.1.1.1 →
      z.2 ∈ Finset.antidiagonal z.1.1.2 →
      (((z.1.2.1 + z.2.1, z.1.2.2 + z.2.2), (z.1.2.2, z.2.2)), (z.1.2.1, z.2.1)).1.1 ∈
        Finset.antidiagonal n ∧
      (((z.1.2.1 + z.2.1, z.1.2.2 + z.2.2), (z.1.2.2, z.2.2)), (z.1.2.1, z.2.1)).1.2 ∈
        Finset.antidiagonal (z.1.2.2 + z.2.2) ∧
      (((z.1.2.1 + z.2.1, z.1.2.2 + z.2.2), (z.1.2.2, z.2.2)), (z.1.2.1, z.2.1)).2 ∈
        Finset.antidiagonal (z.1.2.1 + z.2.1) :=
  quad_lhs_elim (fun p ↦ Finset.antidiagonal p.1) (fun p _ ↦ Finset.antidiagonal p.2)
    fun _ _ _ _ _ _ h1 h2 h3 ↦ by
      simp at h2 h3; dsimp only; exact antidiag_triple_mem (by omega) (by omega) (by omega)

private lemma quad_left_h2 (n : ℕ) :
    ∀ z : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ),
      z.1.1 ∈ Finset.antidiagonal n → z.1.2 ∈ Finset.antidiagonal z.1.1.1 →
      z.2 ∈ Finset.antidiagonal z.1.1.2 →
      (((z.1.2.1 + z.1.2.2, z.2.1 + z.2.2),
        (z.1.2.1, z.1.2.2)), (z.2.1, z.2.2)) = z :=
  quad_lhs_elim (fun p ↦ Finset.antidiagonal p.1) (fun p _ ↦ Finset.antidiagonal p.2)
    fun _ _ _ _ _ _ h1 h2 h3 ↦ by
      simp at h2 h3; dsimp only
      exact quad_tuple_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma quad_left_h3 (n : ℕ) :
    ∀ w : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ),
      w.1.1 ∈ Finset.antidiagonal n → w.1.2 ∈ Finset.antidiagonal w.1.1.2 →
      w.2 ∈ Finset.antidiagonal w.1.1.1 →
      (((w.2.1 + w.2.2, w.1.2.1 + w.1.2.2), (w.1.2.1, w.1.2.2)),
        (w.2.1, w.2.2)) = w :=
  quad_rhs_elim fun _ _ _ _ _ _ h1 h2 h3 ↦ by
    dsimp only
    exact quad_tuple_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma quad_left_h4 (n : ℕ) :
    ∀ w : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ),
      w.1.1 ∈ Finset.antidiagonal n → w.1.2 ∈ Finset.antidiagonal w.1.1.2 →
      w.2 ∈ Finset.antidiagonal w.1.1.1 →
      (((w.2.1 + w.1.2.1, w.2.2 + w.1.2.2), (w.2.1, w.1.2.1)), (w.2.2, w.1.2.2)).1.1 ∈
        Finset.antidiagonal n ∧
      (((w.2.1 + w.1.2.1, w.2.2 + w.1.2.2), (w.2.1, w.1.2.1)), (w.2.2, w.1.2.2)).1.2 ∈
        Finset.antidiagonal (w.2.1 + w.1.2.1) ∧
      (((w.2.1 + w.1.2.1, w.2.2 + w.1.2.2), (w.2.1, w.1.2.1)), (w.2.2, w.1.2.2)).2 ∈
        Finset.antidiagonal (w.2.2 + w.1.2.2) :=
  quad_rhs_elim fun _ _ _ _ _ _ h1 h2 h3 ↦ by
    dsimp only; exact antidiag_triple_mem (by omega) (by omega) (by omega)

private theorem sum_antidiagonal_quad_group_left {N : Type*} [AddCommMonoid N] (n : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → N) :
    ∑ p ∈ Finset.antidiagonal n,
      (∑ q ∈ Finset.antidiagonal p.1,
        ∑ r ∈ Finset.antidiagonal p.2, F q.1 q.2 r.1 r.2) =
      ∑ u ∈ Finset.antidiagonal n,
        (∑ s ∈ Finset.antidiagonal u.2,
          ∑ t ∈ Finset.antidiagonal u.1, F t.1 s.1 t.2 s.2) :=
  sum_antidiagonal_quad_bij n
    (fun p ↦ Finset.antidiagonal p.1) (fun u ↦ Finset.antidiagonal u.2)
    (fun p _ ↦ Finset.antidiagonal p.2) (fun u _ ↦ Finset.antidiagonal u.1)
    (fun z ↦ F z.1.2.1 z.1.2.2 z.2.1 z.2.2) (fun w ↦ F w.2.1 w.1.2.1 w.2.2 w.1.2.2)
    (fun z ↦ (((z.1.2.1 + z.2.1, z.1.2.2 + z.2.2), (z.1.2.2, z.2.2)), (z.1.2.1, z.2.1)))
    (fun w ↦ (((w.2.1 + w.1.2.1, w.2.2 + w.1.2.2), (w.2.1, w.1.2.1)), (w.2.2, w.1.2.2)))
    (quad_left_h1 n) (quad_left_h2 n) (quad_left_h3 n) (quad_left_h4 n)
    (fun _ _ _ _ ↦ rfl)

private lemma quad_mid_h1 (n : ℕ) :
    ∀ z : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ),
      z.1.1 ∈ Finset.antidiagonal n → z.1.2 ∈ Finset.antidiagonal z.1.1.2 →
      z.2 ∈ Finset.antidiagonal z.1.2.1 →
      (((z.1.1.1 + z.2.1, z.2.2 + z.1.2.2), (z.2.2, z.1.2.2)), (z.1.1.1, z.2.1)).1.1 ∈
        Finset.antidiagonal n ∧
      (((z.1.1.1 + z.2.1, z.2.2 + z.1.2.2), (z.2.2, z.1.2.2)), (z.1.1.1, z.2.1)).1.2 ∈
        Finset.antidiagonal (z.2.2 + z.1.2.2) ∧
      (((z.1.1.1 + z.2.1, z.2.2 + z.1.2.2), (z.2.2, z.1.2.2)), (z.1.1.1, z.2.1)).2 ∈
        Finset.antidiagonal (z.1.1.1 + z.2.1) :=
  quad_lhs_elim (fun p ↦ Finset.antidiagonal p.2) (fun _ q ↦ Finset.antidiagonal q.1)
    fun _ _ _ _ _ _ h1 h2 h3 ↦ by
      simp at h2 h3; dsimp only; exact antidiag_triple_mem (by omega) (by omega) (by omega)

private lemma quad_mid_h2 (n : ℕ) :
    ∀ z : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ),
      z.1.1 ∈ Finset.antidiagonal n → z.1.2 ∈ Finset.antidiagonal z.1.1.2 →
      z.2 ∈ Finset.antidiagonal z.1.2.1 →
      (((z.1.1.1, z.2.1 + z.2.2 + z.1.2.2), (z.2.1 + z.2.2, z.1.2.2)), (z.2.1, z.2.2)) = z :=
  quad_lhs_elim (fun p ↦ Finset.antidiagonal p.2) (fun _ q ↦ Finset.antidiagonal q.1)
    fun _ _ _ _ _ _ h1 h2 h3 ↦ by
      simp at h2 h3; dsimp only
      exact quad_tuple_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem sum_antidiagonal_quad_group_mid {N : Type*} [AddCommMonoid N] (n : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → N) :
    ∑ p ∈ Finset.antidiagonal n,
      (∑ q ∈ Finset.antidiagonal p.2,
        ∑ r ∈ Finset.antidiagonal q.1, F p.1 r.1 r.2 q.2) =
      ∑ u ∈ Finset.antidiagonal n,
        (∑ s ∈ Finset.antidiagonal u.2,
          ∑ t ∈ Finset.antidiagonal u.1, F t.1 t.2 s.1 s.2) :=
  sum_antidiagonal_quad_bij n
    (fun p ↦ Finset.antidiagonal p.2) (fun u ↦ Finset.antidiagonal u.2)
    (fun _ q ↦ Finset.antidiagonal q.1) (fun u _ ↦ Finset.antidiagonal u.1)
    (fun z ↦ F z.1.1.1 z.2.1 z.2.2 z.1.2.2) (fun w ↦ F w.2.1 w.2.2 w.1.2.1 w.1.2.2)
    (fun z ↦ (((z.1.1.1 + z.2.1, z.2.2 + z.1.2.2), (z.2.2, z.1.2.2)), (z.1.1.1, z.2.1)))
    (fun w ↦ (((w.2.1, w.2.2 + w.1.2.1 + w.1.2.2), (w.2.2 + w.1.2.1, w.1.2.2)), (w.2.2, w.1.2.1)))
    (quad_mid_h1 n) (quad_mid_h2 n)
    (quad_rhs_elim fun _ _ _ _ _ _ h1 h2 h3 ↦ by
      dsimp only
      exact quad_tuple_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (quad_rhs_elim fun _ _ _ _ _ _ h1 h2 h3 ↦ by
      dsimp only; exact antidiag_triple_mem (by omega) (by omega) (by omega))
    (fun _ _ _ _ ↦ rfl)

private theorem sum_antidiagonal_quad_group_right {N : Type*} [AddCommMonoid N] (n : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → N) :
    ∑ p ∈ Finset.antidiagonal n,
      (∑ q ∈ Finset.antidiagonal p.2,
        ∑ r ∈ Finset.antidiagonal q.2, F p.1 q.1 r.1 r.2) =
      ∑ u ∈ Finset.antidiagonal n,
        (∑ s ∈ Finset.antidiagonal u.2,
          ∑ t ∈ Finset.antidiagonal u.1, F t.1 s.1 t.2 s.2) :=
  sum_antidiagonal_quad_bij n
    (fun p ↦ Finset.antidiagonal p.2) (fun u ↦ Finset.antidiagonal u.2)
    (fun _ q ↦ Finset.antidiagonal q.2) (fun u _ ↦ Finset.antidiagonal u.1)
    (fun z ↦ F z.1.1.1 z.1.2.1 z.2.1 z.2.2) (fun w ↦ F w.2.1 w.1.2.1 w.2.2 w.1.2.2)
    (fun z ↦ (((z.1.1.1 + z.2.1, z.1.2.1 + z.2.2), (z.1.2.1, z.2.2)), (z.1.1.1, z.2.1)))
    (fun w ↦ (((w.2.1, w.1.2.1 + w.2.2 + w.1.2.2), (w.1.2.1, w.2.2 + w.1.2.2)), (w.2.2, w.1.2.2)))
    (quad_lhs_elim (fun p ↦ Finset.antidiagonal p.2) (fun _ q ↦ Finset.antidiagonal q.2)
      fun _ _ _ _ _ _ h1 h2 h3 ↦ by
        simp at h2 h3; dsimp only; exact antidiag_triple_mem (by omega) (by omega) (by omega))
    (quad_lhs_elim (fun p ↦ Finset.antidiagonal p.2) (fun _ q ↦ Finset.antidiagonal q.2)
      fun _ _ _ _ _ _ h1 h2 h3 ↦ by
        simp at h2 h3; dsimp only
        exact quad_tuple_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (quad_rhs_elim fun _ _ _ _ _ _ h1 h2 h3 ↦ by
      dsimp only
      exact quad_tuple_eq (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (quad_rhs_elim fun _ _ _ _ _ _ h1 h2 h3 ↦ by
      dsimp only; exact antidiag_triple_mem (by omega) (by omega) (by omega))
    (fun _ _ _ _ ↦ rfl)

private theorem sum_antidiagonal_four_cocycle {N : Type*} [AddCommMonoid N] (n : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → N) :
    ∑ p ∈ Finset.antidiagonal n,
      (∑ q ∈ Finset.antidiagonal p.2,
        ∑ r ∈ Finset.antidiagonal q.1,
          ∑ s ∈ Finset.antidiagonal q.2, F p.1 r.1 r.2 s.1 s.2) =
      ∑ u ∈ Finset.antidiagonal n,
        (∑ ab ∈ Finset.antidiagonal u.2,
          ∑ ij ∈ Finset.antidiagonal u.1,
            ∑ kl ∈ Finset.antidiagonal ij.2, F ij.1 kl.1 ab.1 kl.2 ab.2) := by
  conv_lhs => rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  conv_rhs => rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun (Z : Σ y : Σ x : Σ p : ℕ × ℕ, ℕ × ℕ, ℕ × ℕ, ℕ × ℕ) _ ↦
      (⟨⟨⟨(Z.1.1.1.1 + Z.1.2.1 + Z.2.1, Z.1.2.2 + Z.2.2), (Z.1.2.2, Z.2.2)⟩,
        (Z.1.1.1.1, Z.1.2.1 + Z.2.1)⟩, (Z.1.2.1, Z.2.1)⟩ :
        Σ z : Σ y : Σ u : ℕ × ℕ, ℕ × ℕ, ℕ × ℕ, ℕ × ℕ)) ?_ ?_ ?_ ?_
  · intro Z hZ
    rcases Z with ⟨⟨⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩, ⟨r1, r2⟩⟩, ⟨s1, s2⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at hZ ⊢
    rcases hZ with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    omega
  · intro Z₁ hZ₁ Z₂ hZ₂ h
    rcases Z₁ with ⟨⟨⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩, ⟨r1, r2⟩⟩, ⟨s1, s2⟩⟩
    rcases Z₂ with ⟨⟨⟨⟨p1', p2'⟩, ⟨q1', q2'⟩⟩, ⟨r1', r2'⟩⟩, ⟨s1', s2'⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hZ₁ hZ₂
    rcases hZ₁ with ⟨⟨⟨h1a, h2a⟩, h3a⟩, h4a⟩
    rcases hZ₂ with ⟨⟨⟨h1b, h2b⟩, h3b⟩, h4b⟩
    simp only [Sigma.mk.inj_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨⟨_, hmid⟩, h1⟩, h2⟩
    have hmid' := eq_of_heq hmid
    have h1' := eq_of_heq h1
    have h2' := eq_of_heq h2
    simp only [Prod.mk.injEq] at hmid' h1' h2'
    rcases hmid' with ⟨rfl, rfl⟩
    rcases h1' with ⟨rfl, _⟩
    rcases h2' with ⟨rfl, rfl⟩
    have hq1 : q1 = q1' := by omega
    subst hq1
    have hq2 : q2 = q2' := by omega
    subst hq2
    have hp2 : p2 = p2' := by omega
    subst hp2; rfl
  · intro W hW
    rcases W with ⟨⟨⟨⟨u1, u2⟩, ⟨ab1, ab2⟩⟩, ⟨ij1, ij2⟩⟩, ⟨kl1, kl2⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hW
    rcases hW with ⟨⟨⟨hw1, hw2⟩, hw3⟩, hw4⟩
    refine ⟨⟨⟨⟨(ij1, kl1 + ab1 + kl2 + ab2), (kl1 + ab1, kl2 + ab2)⟩,
      (kl1, ab1)⟩, (kl2, ab2)⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true]
      omega
    · simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq, and_true, true_and]
      exact ⟨by omega, by omega⟩
  · intro _ _; rfl

private theorem sum_antidiagonal_swap_outer_inner1 {N : Type*} [AddCommMonoid N] (n : ℕ)
    (F : ℕ → ℕ → ℕ → N) :
    ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2, F p.1 q.1 q.2 =
      ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.2, F q.1 p.1 q.2 := by
  conv_lhs => rw [Finset.sum_sigma']
  conv_rhs => rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun (x : Σ p : ℕ × ℕ, ℕ × ℕ) _ ↦
      (⟨(x.2.1, x.1.1 + x.2.2), (x.1.1, x.2.2)⟩ : Σ p : ℕ × ℕ, ℕ × ℕ)) ?_ ?_ ?_ ?_
  · intro x hx
    rcases x with ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true] at hx ⊢
    rcases hx with ⟨hx1, hx2⟩
    omega
  · intro x₁ hx₁ x₂ hx₂ h
    rcases x₁ with ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩
    rcases x₂ with ⟨⟨p1', p2'⟩, ⟨q1', q2'⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx₁ hx₂
    rcases hx₁ with ⟨hx1a, hx1b⟩
    rcases hx₂ with ⟨hx2a, hx2b⟩
    simp only [Sigma.mk.inj_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, _⟩, h2⟩
    have h2' := eq_of_heq h2
    simp only [Prod.mk.injEq] at h2'
    rcases h2' with ⟨rfl, rfl⟩
    have hp2 : p2 = p2' := by omega
    subst hp2; rfl
  · intro y hy
    rcases y with ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
    rcases hy with ⟨hy1, hy2⟩
    refine ⟨⟨(q1, p1 + q2), (p1, q2)⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, and_true]
      omega
    · simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq, and_true, true_and]; omega
  · intro _ _; rfl

end AntidiagonalReindex

/-! ### Power-series lifts of endomorphism sequences and `(V → L)` sequences -/

section PowerSeriesMaps

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- `PowerSeries R`-linear equivalence identifying `FormalPowerSeries L` with
`PowerSeriesLeibniz L`. -/
noncomputable def powerSeriesLeibnizEquiv :
    FormalPowerSeries L ≃ₗ[PowerSeries R] PowerSeriesLeibniz L where
  toFun := PowerSeriesLeibniz.ofSeries
  invFun := PowerSeriesLeibniz.ofSeries.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `PowerSeries R`-linear endomorphism of `PowerSeriesLeibniz L` induced by
`f : ℕ → (L →ₗ[R] L)`. -/
noncomputable def powerSeriesLeibnizEndo (f : ℕ → (L →ₗ[R] L)) :
    PowerSeriesLeibniz L →ₗ[PowerSeries R] PowerSeriesLeibniz L :=
  powerSeriesLeibnizEquiv.toLinearMap.comp
    ((powerSeriesLinearMap f).comp powerSeriesLeibnizEquiv.symm.toLinearMap)

/-- `n`-th coefficient of `powerSeriesLeibnizEndo f y`. -/
@[simp] theorem powerSeriesLeibnizEndo_coeff (f : ℕ → (L →ₗ[R] L))
    (y : PowerSeriesLeibniz L) (n : ℕ) :
    PowerSeriesLeibniz.coeff n (powerSeriesLeibnizEndo f y) =
      ∑ p ∈ Finset.antidiagonal n, f p.1 (PowerSeriesLeibniz.coeff p.2 y) := rfl

/-- Constant-`Id` sequence induces `LinearMap.id` on `PowerSeriesLeibniz L`. -/
theorem powerSeriesLeibnizEndo_id :
    powerSeriesLeibnizEndo (fun n ↦ if n = 0 then (LinearMap.id : L →ₗ[R] L) else 0) =
      (LinearMap.id : PowerSeriesLeibniz L →ₗ[PowerSeries R] PowerSeriesLeibniz L) := by
  ext y n
  simp only [powerSeriesLeibnizEndo_coeff, LinearMap.id_coe, id_eq]
  rw [sum_antidiagonal_zero_left n (fun a b ↦
      (if a = 0 then (LinearMap.id : L →ₗ[R] L) else 0) (PowerSeriesLeibniz.coeff b y))
    (fun a b ha ↦ by simp [ha])]
  simp

/-- Composition of `powerSeriesLeibnizEndo`s is given by the Cauchy product of sequences. -/
theorem powerSeriesLeibnizEndo_comp (g f : ℕ → (L →ₗ[R] L)) :
    (powerSeriesLeibnizEndo g).comp (powerSeriesLeibnizEndo f) =
      powerSeriesLeibnizEndo (fun n ↦ ∑ p ∈ Finset.antidiagonal n, (g p.1).comp (f p.2)) := by
  ext y n
  exact congrArg (FormalPowerSeries.coeff n)
    (LinearMap.congr_fun (powerSeriesLinearMap_comp g f) (PowerSeriesLeibniz.ofSeries.symm y))

/-- `PowerSeries R`-linear map `FormalPowerSeries V →ₗ[PowerSeries R] PowerSeriesLeibniz L`
extending a sequence `K : ℕ → (V →ₗ[R] L)`. -/
noncomputable def powerSeriesLeibnizMap (K : ℕ → (V →ₗ[R] L)) :
    FormalPowerSeries V →ₗ[PowerSeries R] PowerSeriesLeibniz L :=
  powerSeriesLeibnizEquiv.toLinearMap.comp (powerSeriesLinearMap K)

/-- `n`-th coefficient of `powerSeriesLeibnizMap K u`. -/
@[simp] theorem powerSeriesLeibnizMap_coeff (K : ℕ → (V →ₗ[R] L))
    (u : FormalPowerSeries V) (n : ℕ) :
    PowerSeriesLeibniz.coeff n (powerSeriesLeibnizMap K u) =
      ∑ p ∈ Finset.antidiagonal n, K p.1 (FormalPowerSeries.coeff p.2 u) := rfl

end PowerSeriesMaps

/-! ### Definition 4.6, Remark 4.7, Proposition 4.8, and Definition 4.9 -/

section FormalDeformationBasics

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- A formal deformation `K_t = ∑_{i=0}^∞ K_i t^i` of an `H`-twisted relative Rota–Baxter
operator `K₀ : V →ₗ[R] L`. -/
def IsFormalDeformation (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K₀ : V →ₗ[R] L) (K : ℕ → (V →ₗ[R] L)) : Prop :=
  K 0 = K₀ ∧
    ∀ (n : ℕ) (u v : V),
      ∑ p ∈ Finset.antidiagonal n, ⁅K p.1 u, K p.2 v⁆ =
        ∑ p ∈ Finset.antidiagonal n, K p.1 (B.lact (K p.2 u) v + B.ract u (K p.2 v)) +
          ∑ p ∈ Finset.antidiagonal n,
            ∑ q ∈ Finset.antidiagonal p.2, K p.1 (H (K q.1 u) (K q.2 v))

/-- Definitional equality unfolding `IsFormalDeformation`. -/
theorem isFormalDeformation_def (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K₀ : V →ₗ[R] L) (K : ℕ → (V →ₗ[R] L)) :
    IsFormalDeformation B H K₀ K = (K 0 = K₀ ∧
      ∀ (n : ℕ) (u v : V),
        ∑ p ∈ Finset.antidiagonal n, ⁅K p.1 u, K p.2 v⁆ =
          ∑ p ∈ Finset.antidiagonal n, K p.1 (B.lact (K p.2 u) v + B.ract u (K p.2 v)) +
            ∑ p ∈ Finset.antidiagonal n,
              ∑ q ∈ Finset.antidiagonal p.2, K p.1 (H (K q.1 u) (K q.2 v))) := rfl

private theorem bracket_eq_bracketBil (x y : L) :
    ⁅x, y⁆ = LeftLeibnizAlgebra.bracketBil R L x y := rfl

private theorem sum_antidiagonal_assoc' {N : Type*} [AddCommMonoid N] (n : ℕ)
    (F : ℕ → ℕ → ℕ → N) :
    ∑ p ∈ Finset.antidiagonal n, ∑ q ∈ Finset.antidiagonal p.1, F q.1 q.2 p.2 =
      ∑ p ∈ Finset.antidiagonal n, ∑ r ∈ Finset.antidiagonal p.2, F p.1 r.1 r.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun (x : Σ p : ℕ × ℕ, ℕ × ℕ) _ ↦ (⟨(x.2.1, x.2.2 + x.1.2), (x.2.2, x.1.2)⟩ :
      Σ p : ℕ × ℕ, ℕ × ℕ)) ?_ ?_ ?_ ?_
  · intro x hx
    rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx ⊢
    rcases hx with ⟨hx1, hx2⟩
    exact ⟨by omega, trivial⟩
  · intro x₁ hx₁ x₂ hx₂ h
    rcases x₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
    rcases x₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx₁ hx₂
    rcases hx₁ with ⟨hx1a, hx1b⟩
    rcases hx₂ with ⟨hx2a, hx2b⟩
    simp only [Sigma.mk.inj_iff, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, _⟩, h2⟩
    have h2' := eq_of_heq h2
    simp only [Prod.mk.injEq] at h2'
    rcases h2' with ⟨rfl, rfl⟩
    have ha : a₁ = a₂ := by omega
    subst ha; rfl
  · intro y hy
    rcases y with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
    rcases hy with ⟨hy1, hy2⟩
    refine ⟨⟨(a + c, d), (a, c)⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_antidiagonal]
      exact ⟨by omega, trivial⟩
    · simp only [Sigma.mk.inj_iff, Prod.mk.injEq, heq_eq_eq, and_true, true_and]; omega
  · intro _ _; rfl

/-- `K_t = ∑_{i=0}^∞ K_i t^i` is a formal deformation of `K₀` iff `K 0 = K₀` and the
`PowerSeries R`-linear extension `powerSeriesLeibnizMap K : V[[t]] →ₗ[R[[t]]] L[[t]]` is an
`H`-twisted relative Rota–Baxter operator. -/
theorem isFormalDeformation_iff_isTwistedRotaBaxterOp_powerSeries
    (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K₀ : V →ₗ[R] L) (K : ℕ → (V →ₗ[R] L)) :
    IsFormalDeformation B H K₀ K ↔
      K 0 = K₀ ∧
        IsTwistedRotaBaxterOp (powerSeriesBimodule B) (powerSeriesCocycle H)
          (powerSeriesLeibnizMap K) := by
  rw [isTwistedRotaBaxterOp_iff]
  refine ⟨fun ⟨h0, hdef⟩ ↦ ⟨h0, fun u v ↦ ?_⟩, fun ⟨h0, htrb⟩ ↦ ⟨h0, fun n u v ↦ ?_⟩⟩
  · ext n
    simp only [PowerSeriesLeibniz.coeff_lie, powerSeriesLeibnizMap_coeff,
      FormalPowerSeries.coeff_add, powerSeriesBimodule_lact_coeff,
      powerSeriesBimodule_ract_coeff, powerSeriesCocycle_coeff,
      bracket_eq_bracketBil (R := R), map_sum, LinearMap.sum_apply]
    simp only [map_add, map_sum, Finset.sum_add_distrib]
    conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
    conv_rhs => arg 2; arg 2; ext p; arg 2; ext x; rw [Finset.sum_comm]
    rw [sum_antidiagonal_quad_group_left n (fun i a j b ↦
          LeftLeibnizAlgebra.bracketBil R L
            (K i (FormalPowerSeries.coeff a u)) (K j (FormalPowerSeries.coeff b v))),
        sum_antidiagonal_quad_group_mid n (fun i j a b ↦
          K i (B.lact (K j (FormalPowerSeries.coeff a u)) (FormalPowerSeries.coeff b v))),
        sum_antidiagonal_quad_group_right n (fun i a j b ↦
          K i (B.ract (FormalPowerSeries.coeff a u) (K j (FormalPowerSeries.coeff b v)))),
        sum_antidiagonal_four_cocycle (N := L) n (fun i j a k b ↦
          K i (H (K j (FormalPowerSeries.coeff a u)) (K k (FormalPowerSeries.coeff b v))))]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun ab _ ↦ ?_
    simp only [← map_add (K _), ← bracket_eq_bracketBil (R := R)]
    simpa only [← Finset.sum_add_distrib] using
      hdef s.1 (FormalPowerSeries.coeff ab.1 u) (FormalPowerSeries.coeff ab.2 v)
  · have hn := congrArg (PowerSeriesLeibniz.coeff n)
      (htrb (FormalPowerSeries.const u) (FormalPowerSeries.const v))
    simp only [PowerSeriesLeibniz.coeff_lie, powerSeriesLeibnizMap_coeff,
      FormalPowerSeries.coeff_add, powerSeriesBimodule_lact_coeff,
      powerSeriesBimodule_ract_coeff, powerSeriesCocycle_coeff] at hn
    have hconst : ∀ (w : V) (m : ℕ),
        FormalPowerSeries.coeff m (FormalPowerSeries.const w) = if m = 0 then w else 0 := by
      intro w m; cases m <;> rfl
    have hract_ite : ∀ (m : ℕ),
        ∑ q ∈ Finset.antidiagonal m, (if q.1 = 0 then B.ract u else 0) (K q.2 v) =
          B.ract u (K m v) := by
      intro m
      rw [sum_antidiagonal_zero_left m
        (fun a b ↦ (if a = 0 then B.ract u else 0) (K b v))
        (fun a b ha ↦ by simp [ha])]
      simp
    simp only [hconst, apply_ite, map_zero,
      sum_antidiagonal_ite_right _ (fun a ↦ K a u),
      sum_antidiagonal_ite_right _ (fun a ↦ K a v),
      sum_antidiagonal_ite_right _ (fun a ↦ B.lact (K a u) v),
      hract_ite, map_add, Finset.sum_add_distrib] at hn
    simpa only [← Finset.sum_add_distrib, ← map_add, map_sum] using hn

/-- `n`-th order bracket coefficient `[u, v]_{K_t, n}` of the formal deformation of `(V, [·, ·]_K)`
associated with a formal deformation `K_t`. -/
def formalDeformationBracketCoeff (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K : ℕ → (V →ₗ[R] L)) (n : ℕ) : V →ₗ[R] V →ₗ[R] V :=
  LinearMap.mk₂ R
    (fun u v ↦
      (B.lact (K n u) v + B.ract u (K n v)) +
        ∑ p ∈ Finset.antidiagonal n, H (K p.1 u) (K p.2 v))
    (fun _ _ _ ↦ by simp [Finset.sum_add_distrib]; abel)
    (fun _ _ _ ↦ by simp [Finset.smul_sum, smul_add])
    (fun _ _ _ ↦ by simp [Finset.sum_add_distrib]; abel)
    (fun _ _ _ ↦ by simp [Finset.smul_sum, smul_add])

/-- Pointwise evaluation of `formalDeformationBracketCoeff B H K n u v`. -/
@[simp] theorem formalDeformationBracketCoeff_apply (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) (K : ℕ → (V →ₗ[R] L)) (n : ℕ) (u v : V) :
    formalDeformationBracketCoeff B H K n u v =
      (B.lact (K n u) v + B.ract u (K n v)) +
        ∑ p ∈ Finset.antidiagonal n, H (K p.1 u) (K p.2 v) := rfl

/-- At `n = 0`, `formalDeformationBracketCoeff B H K 0` recovers the subadjacent Leibniz bracket
`[u, v]_{K₀}` of `K₀`. -/
theorem formalDeformationBracketCoeff_zero (B : LeibnizBimodule R L V)
    (H : L →ₗ[R] L →ₗ[R] V) {K₀ : V →ₗ[R] L} {K : ℕ → (V →ₗ[R] L)} (h0 : K 0 = K₀)
    (u v : V) :
    formalDeformationBracketCoeff B H K 0 u v =
      B.lact (K₀ u) v + B.ract u (K₀ v) + H (K₀ u) (K₀ v) := by
  have had0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
  simp [h0, had0]

/-- Coefficient expansion of the induced bracket on
`InducedLeibniz (powerSeriesBimodule B) (powerSeriesCocycle H) (powerSeriesLeibnizMap K)`. -/
theorem induced_powerSeries_bracket_coeff
    (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0)
    {K₀ : V →ₗ[R] L} {K : ℕ → (V →ₗ[R] L)} (hdef : IsFormalDeformation B H K₀ K)
    (x y : FormalPowerSeries V) (m : ℕ) :
    FormalPowerSeries.coeff m
        ((InducedLeibniz.ofInduced (powerSeriesBimodule B) (powerSeriesCocycle H)
            (powerSeriesLeibnizMap K) (d2_powerSeriesCocycle B hH)
            ((isFormalDeformation_iff_isTwistedRotaBaxterOp_powerSeries B H K₀ K).mp hdef).2).symm
          ⁅InducedLeibniz.ofInduced (powerSeriesBimodule B) (powerSeriesCocycle H)
              (powerSeriesLeibnizMap K) (d2_powerSeriesCocycle B hH)
              ((isFormalDeformation_iff_isTwistedRotaBaxterOp_powerSeries B H K₀ K).mp hdef).2 x,
            InducedLeibniz.ofInduced (powerSeriesBimodule B) (powerSeriesCocycle H)
              (powerSeriesLeibnizMap K) (d2_powerSeriesCocycle B hH)
              ((isFormalDeformation_iff_isTwistedRotaBaxterOp_powerSeries B H K₀ K).mp hdef).2 y⁆) =
      ∑ p ∈ Finset.antidiagonal m,
        ∑ q ∈ Finset.antidiagonal p.2,
          formalDeformationBracketCoeff B H K p.1
            (FormalPowerSeries.coeff q.1 x) (FormalPowerSeries.coeff q.2 y) := by
  have hsymm : ∀ z : FormalPowerSeries V,
      (InducedLeibniz.ofInduced (powerSeriesBimodule B) (powerSeriesCocycle H)
          (powerSeriesLeibnizMap K) (d2_powerSeriesCocycle B hH)
          ((isFormalDeformation_iff_isTwistedRotaBaxterOp_powerSeries B H K₀ K).mp hdef).2).symm
        ((InducedLeibniz.ofInduced (powerSeriesBimodule B) (powerSeriesCocycle H)
            (powerSeriesLeibnizMap K) (d2_powerSeriesCocycle B hH)
            ((isFormalDeformation_iff_isTwistedRotaBaxterOp_powerSeries B H K₀ K).mp hdef).2) z) =
        z := fun _ ↦ rfl
  simp only [InducedLeibniz.symm_lie, hsymm, FormalPowerSeries.coeff_add,
    powerSeriesBimodule_lact_coeff, powerSeriesBimodule_ract_coeff, powerSeriesCocycle_coeff,
    powerSeriesLeibnizMap_coeff, map_sum, LinearMap.sum_apply]
  conv_lhs => arg 2; arg 2; ext p; rw [Finset.sum_comm]
  rw [sum_antidiagonal_assoc' m (fun i a b ↦
        B.lact (K i (FormalPowerSeries.coeff a x)) (FormalPowerSeries.coeff b y)),
      sum_antidiagonal_swap_outer_inner1 m (fun a i b ↦
        B.ract (FormalPowerSeries.coeff a x) (K i (FormalPowerSeries.coeff b y))),
      sum_antidiagonal_quad_group_left m (fun i a j b ↦
        H (K i (FormalPowerSeries.coeff a x)) (K j (FormalPowerSeries.coeff b y)))]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [formalDeformationBracketCoeff_apply]

/-- Relation between `formalDeformationBracketCoeff` and the induced bracket on
`InducedLeibniz (powerSeriesBimodule B) (powerSeriesCocycle H) (powerSeriesLeibnizMap K)` at
constant series `FormalPowerSeries.const u` and `FormalPowerSeries.const v`. -/
theorem formalDeformationBracketCoeff_eq_induced_coeff
    (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0)
    {K₀ : V →ₗ[R] L} {K : ℕ → (V →ₗ[R] L)} (hdef : IsFormalDeformation B H K₀ K)
    (u v : V) (n : ℕ) :
    formalDeformationBracketCoeff B H K n u v =
      FormalPowerSeries.coeff n
        ((InducedLeibniz.ofInduced (powerSeriesBimodule B) (powerSeriesCocycle H)
            (powerSeriesLeibnizMap K) (d2_powerSeriesCocycle B hH)
            ((isFormalDeformation_iff_isTwistedRotaBaxterOp_powerSeries B H K₀ K).mp hdef).2).symm
          ⁅InducedLeibniz.ofInduced (powerSeriesBimodule B) (powerSeriesCocycle H)
              (powerSeriesLeibnizMap K) (d2_powerSeriesCocycle B hH)
              ((isFormalDeformation_iff_isTwistedRotaBaxterOp_powerSeries B H K₀ K).mp hdef).2
              (FormalPowerSeries.const u),
            InducedLeibniz.ofInduced (powerSeriesBimodule B) (powerSeriesCocycle H)
              (powerSeriesLeibnizMap K) (d2_powerSeriesCocycle B hH)
              ((isFormalDeformation_iff_isTwistedRotaBaxterOp_powerSeries B H K₀ K).mp hdef).2
              (FormalPowerSeries.const v)⁆) := by
  rw [induced_powerSeries_bracket_coeff B H hH hdef]
  have hconst : ∀ (w : V) (m : ℕ),
      FormalPowerSeries.coeff m (FormalPowerSeries.const w) = if m = 0 then w else 0 := by
    intro w m; cases m <;> rfl
  simp only [hconst]
  have h1 : ∀ p : ℕ × ℕ,
      ∑ q ∈ Finset.antidiagonal p.2,
        formalDeformationBracketCoeff B H K p.1
          (if q.1 = 0 then u else 0) (if q.2 = 0 then v else 0) =
      if p.2 = 0 then formalDeformationBracketCoeff B H K p.1 u v else 0 := by
    intro p
    rw [sum_antidiagonal_zero_left p.2
      (fun a b ↦ formalDeformationBracketCoeff B H K p.1
        (if a = 0 then u else 0) (if b = 0 then v else 0))
      (fun a b ha ↦ by simp [ha])]
    by_cases hp2 : p.2 = 0 <;> simp [hp2]
  simp only [h1]
  rw [sum_antidiagonal_zero_right n
    (fun a b ↦ if b = 0 then formalDeformationBracketCoeff B H K a u v else 0)
    (fun a b hb ↦ by simp [hb])]
  simp

/-- For every `n : ℕ`, `formalDeformationBracketCoeff B H K` satisfies the `n`-th order formal
Leibniz deformation identity. -/
theorem formalDeformationBracketCoeff_leibniz
    (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (hH : B.d2 H = 0)
    {K₀ : V →ₗ[R] L} {K : ℕ → (V →ₗ[R] L)} (hdef : IsFormalDeformation B H K₀ K)
    (u v w : V) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n,
      formalDeformationBracketCoeff B H K p.1 u
        (formalDeformationBracketCoeff B H K p.2 v w) =
      ∑ p ∈ Finset.antidiagonal n,
        formalDeformationBracketCoeff B H K p.1
          (formalDeformationBracketCoeff B H K p.2 u v) w +
      ∑ p ∈ Finset.antidiagonal n,
        formalDeformationBracketCoeff B H K p.1 v
          (formalDeformationBracketCoeff B H K p.2 u w) := by
  let hKt := ((isFormalDeformation_iff_isTwistedRotaBaxterOp_powerSeries B H K₀ K).mp hdef).2
  let e := InducedLeibniz.ofInduced (powerSeriesBimodule B) (powerSeriesCocycle H)
    (powerSeriesLeibnizMap K) (d2_powerSeriesCocycle B hH) hKt
  have hleib := congrArg (fun x ↦ FormalPowerSeries.coeff n (e.symm x))
    (leibniz_lie (e (FormalPowerSeries.const u)) (e (FormalPowerSeries.const v))
      (e (FormalPowerSeries.const w)))
  have hconst : ∀ (z : V) (m : ℕ),
      FormalPowerSeries.coeff m (FormalPowerSeries.const z) = if m = 0 then z else 0 := by
    intro z m; cases m <;> rfl
  have h_e_symm : ∀ z : InducedLeibniz (powerSeriesBimodule B) (powerSeriesCocycle H)
      (powerSeriesLeibnizMap K) (d2_powerSeriesCocycle B hH) hKt,
      e (e.symm z) = z := fun _ ↦ rfl
  have hL_term : FormalPowerSeries.coeff n
      (e.symm ⁅e (FormalPowerSeries.const u),
        ⁅e (FormalPowerSeries.const v), e (FormalPowerSeries.const w)⁆⁆) =
      ∑ p ∈ Finset.antidiagonal n,
        formalDeformationBracketCoeff B H K p.1 u
          (formalDeformationBracketCoeff B H K p.2 v w) := by
    rw [← h_e_symm ⁅e (FormalPowerSeries.const v), e (FormalPowerSeries.const w)⁆,
      induced_powerSeries_bracket_coeff B H hH hdef]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sum_antidiagonal_zero_left p.2
      (fun a b ↦ formalDeformationBracketCoeff B H K p.1
        (FormalPowerSeries.coeff a (FormalPowerSeries.const u))
        (FormalPowerSeries.coeff b (e.symm ⁅e (FormalPowerSeries.const v),
          e (FormalPowerSeries.const w)⁆)))
      (fun a b ha ↦ by simp [hconst, ha])]
    change formalDeformationBracketCoeff B H K p.1 u
      (FormalPowerSeries.coeff p.2 (e.symm ⁅e (FormalPowerSeries.const v),
        e (FormalPowerSeries.const w)⁆)) = _
    dsimp only [e]
    simp only [← formalDeformationBracketCoeff_eq_induced_coeff B H hH hdef]
  have hR1_term : FormalPowerSeries.coeff n
      (e.symm ⁅⁅e (FormalPowerSeries.const u), e (FormalPowerSeries.const v)⁆,
        e (FormalPowerSeries.const w)⁆) =
      ∑ p ∈ Finset.antidiagonal n,
        formalDeformationBracketCoeff B H K p.1
          (formalDeformationBracketCoeff B H K p.2 u v) w := by
    rw [← h_e_symm ⁅e (FormalPowerSeries.const u), e (FormalPowerSeries.const v)⁆,
      induced_powerSeries_bracket_coeff B H hH hdef]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sum_antidiagonal_zero_right p.2
      (fun a b ↦ formalDeformationBracketCoeff B H K p.1
        (FormalPowerSeries.coeff a (e.symm ⁅e (FormalPowerSeries.const u),
          e (FormalPowerSeries.const v)⁆))
        (FormalPowerSeries.coeff b (FormalPowerSeries.const w)))
      (fun a b hb ↦ by simp [hconst, hb])]
    change formalDeformationBracketCoeff B H K p.1
      (FormalPowerSeries.coeff p.2 (e.symm ⁅e (FormalPowerSeries.const u),
        e (FormalPowerSeries.const v)⁆)) w = _
    dsimp only [e]
    simp only [← formalDeformationBracketCoeff_eq_induced_coeff B H hH hdef]
  have hR2_term : FormalPowerSeries.coeff n
      (e.symm ⁅e (FormalPowerSeries.const v),
        ⁅e (FormalPowerSeries.const u), e (FormalPowerSeries.const w)⁆⁆) =
      ∑ p ∈ Finset.antidiagonal n,
        formalDeformationBracketCoeff B H K p.1 v
          (formalDeformationBracketCoeff B H K p.2 u w) := by
    rw [← h_e_symm ⁅e (FormalPowerSeries.const u), e (FormalPowerSeries.const w)⁆,
      induced_powerSeries_bracket_coeff B H hH hdef]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sum_antidiagonal_zero_left p.2
      (fun a b ↦ formalDeformationBracketCoeff B H K p.1
        (FormalPowerSeries.coeff a (FormalPowerSeries.const v))
        (FormalPowerSeries.coeff b (e.symm ⁅e (FormalPowerSeries.const u),
          e (FormalPowerSeries.const w)⁆)))
      (fun a b ha ↦ by simp [hconst, ha])]
    change formalDeformationBracketCoeff B H K p.1 v
      (FormalPowerSeries.coeff p.2 (e.symm ⁅e (FormalPowerSeries.const u),
        e (FormalPowerSeries.const w)⁆)) = _
    dsimp only [e]
    simp only [← formalDeformationBracketCoeff_eq_induced_coeff B H hH hdef]
  have h_add_symm : ∀ a b : InducedLeibniz (powerSeriesBimodule B) (powerSeriesCocycle H)
      (powerSeriesLeibnizMap K) (d2_powerSeriesCocycle B hH) hKt,
      e.symm (a + b) = e.symm a + e.symm b := fun _ _ ↦ rfl
  rw [hL_term, h_add_symm, FormalPowerSeries.coeff_add, hR1_term, hR2_term] at hleib
  exact hleib

/-- The degree-`1` condition of `IsFormalDeformation B H K₀ K` is equivalent to the `1`-cocycle
equation `operatorD1 B H K₀ (K 1) = 0`. -/
theorem isFormalDeformation_one_iff (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    {K₀ : V →ₗ[R] L} {K : ℕ → (V →ₗ[R] L)} (h0 : K 0 = K₀) :
    (∀ u v : V,
      ∑ p ∈ Finset.antidiagonal 1, ⁅K p.1 u, K p.2 v⁆ =
        ∑ p ∈ Finset.antidiagonal 1, K p.1 (B.lact (K p.2 u) v + B.ract u (K p.2 v)) +
          ∑ p ∈ Finset.antidiagonal 1,
            ∑ q ∈ Finset.antidiagonal p.2, K p.1 (H (K q.1 u) (K q.2 v))) ↔
      operatorD1 B H K₀ (K 1) = 0 := by
  have had1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  have had0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
  simp only [had1, Finset.sum_pair (by decide : (0, 1) ≠ (1, 0)), had0,
    Finset.sum_singleton, h0, map_add]
  rw [operatorD1_eq_zero_iff]
  constructor
  · intro h1 u v
    have huv := h1 u v
    rw [huv]; simp only [map_add]; abel
  · intro hd u v
    have huv := hd u v
    rw [huv]; simp only [map_add]; abel

/-- The infinitesimal `K 1` of any formal deformation `K` of `K₀` is a `1`-cocycle in
`OperatorCohomology` (`operatorD1 B H K₀ (K 1) = 0`). -/
theorem operatorD1_eq_zero_of_isFormalDeformation {B : LeibnizBimodule R L V}
    {H : L →ₗ[R] L →ₗ[R] V} {K₀ : V →ₗ[R] L} {K : ℕ → (V →ₗ[R] L)}
    (hdef : IsFormalDeformation B H K₀ K) :
    operatorD1 B H K₀ (K 1) = 0 :=
  (isFormalDeformation_one_iff B H hdef.1).mp (hdef.2 1)

end FormalDeformationBasics

/-! ### Definition 4.10 and Theorem 4.11: Equivalence of formal deformations -/

section FormalEquivalence

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L] [AddCommGroup V] [Module R V]

/-- Coefficient sequence `Id_L + t L_x + ∑_{i=2}^∞ φ_i t^i` on `L`. -/
def formalPhiSeq (x : L) (φ_hi : ℕ → (L →ₗ[R] L)) : ℕ → (L →ₗ[R] L)
  | 0 => LinearMap.id
  | 1 => leftMulMap x
  | n + 2 => φ_hi (n + 2)

/-- Coefficient sequence `Id_V + t (ρ^L(x) + H(x, K₀ -)) + ∑_{i=2}^∞ ψ_i t^i` on `V`. -/
def formalPsiSeq (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V) (K₀ : V →ₗ[R] L)
    (x : L) (ψ_hi : ℕ → (V →ₗ[R] V)) : ℕ → (V →ₗ[R] V)
  | 0 => LinearMap.id
  | 1 => B.lact x + (H x).comp K₀
  | n + 2 => ψ_hi (n + 2)

/-- Degree-`0` evaluation of `formalPhiSeq`. -/
@[simp] theorem formalPhiSeq_zero (x : L) (φ_hi : ℕ → (L →ₗ[R] L)) :
    formalPhiSeq x φ_hi 0 = LinearMap.id := rfl

/-- Degree-`1` evaluation of `formalPhiSeq`. -/
@[simp] theorem formalPhiSeq_one (x : L) (φ_hi : ℕ → (L →ₗ[R] L)) :
    formalPhiSeq x φ_hi 1 = leftMulMap x := rfl

/-- Degree-`0` evaluation of `formalPsiSeq`. -/
@[simp] theorem formalPsiSeq_zero (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K₀ : V →ₗ[R] L) (x : L) (ψ_hi : ℕ → (V →ₗ[R] V)) :
    formalPsiSeq B H K₀ x ψ_hi 0 = LinearMap.id := rfl

/-- Degree-`1` evaluation of `formalPsiSeq`. -/
@[simp] theorem formalPsiSeq_one (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K₀ : V →ₗ[R] L) (x : L) (ψ_hi : ℕ → (V →ₗ[R] V)) :
    formalPsiSeq B H K₀ x ψ_hi 1 = B.lact x + (H x).comp K₀ := rfl

/-- Two formal deformations `K_t` and `K'_t` of `K₀` are equivalent if there exist `x : L` and
higher-degree sequences `φ_hi`, `ψ_hi` such that `(Φ_t, Ψ_t)` defines a morphism of `H`-twisted
relative Rota–Baxter operators from `K_t` to `K'_t` on `V[[t]] → L[[t]]`. -/
def FormalDeformationsEquivalent (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K₀ : V →ₗ[R] L) (K K' : ℕ → (V →ₗ[R] L)) : Prop :=
  ∃ (x : L) (φ_hi : ℕ → (L →ₗ[R] L)) (ψ_hi : ℕ → (V →ₗ[R] V))
    (hφ_lie : ∀ y z : PowerSeriesLeibniz L,
      powerSeriesLeibnizEndo (formalPhiSeq x φ_hi) ⁅y, z⁆ =
        ⁅powerSeriesLeibnizEndo (formalPhiSeq x φ_hi) y,
          powerSeriesLeibnizEndo (formalPhiSeq x φ_hi) z⁆),
    IsTwistedRotaBaxterHom (powerSeriesBimodule B) (powerSeriesCocycle H)
      (powerSeriesLeibnizMap K) (powerSeriesBimodule B) (powerSeriesCocycle H)
      (powerSeriesLeibnizMap K')
      ⟨powerSeriesLeibnizEndo (formalPhiSeq x φ_hi), hφ_lie⟩
      (powerSeriesLinearMap (formalPsiSeq B H K₀ x ψ_hi))

/-- Equating coefficients of `t` in `Φ_t ∘ K_t = K'_t ∘ Ψ_t` yields `K 1 - K' 1 = d_K(x)`. -/
theorem sub_eq_operatorD0_of_formalDeformationsEquivalent {B : LeibnizBimodule R L V}
    {H : L →ₗ[R] L →ₗ[R] V} {K₀ : V →ₗ[R] L} {K K' : ℕ → (V →ₗ[R] L)}
    (h0 : K 0 = K₀) (h'0 : K' 0 = K₀)
    (heq : FormalDeformationsEquivalent B H K₀ K K') :
    ∃ x : L, K 1 - K' 1 = operatorD0 B H K₀ x := by
  rcases heq with ⟨x, φ_hi, ψ_hi, hφ_lie, hhom⟩
  refine ⟨x, ?_⟩
  ext u
  have hop1 := congrArg (PowerSeriesLeibniz.coeff 1)
    (LinearMap.congr_fun hhom.1 (FormalPowerSeries.const u))
  have had1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  have had0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
  have hconst : ∀ (w : V) (m : ℕ),
      FormalPowerSeries.coeff m (FormalPowerSeries.const w) = if m = 0 then w else 0 := by
    intro w m; cases m <;> rfl
  simp only [LinearMap.comp_apply, powerSeriesLeibnizEndo_coeff, powerSeriesLeibnizMap_coeff,
    powerSeriesLinearMap_coeff, had1, Finset.sum_pair (by decide : (0, 1) ≠ (1, 0)), had0,
    Finset.sum_singleton, hconst, ↓reduceIte, (by decide : ¬ (1 = 0)), map_zero, zero_add,
    formalPhiSeq_zero, formalPhiSeq_one, formalPsiSeq_zero, formalPsiSeq_one,
    LinearMap.id_coe, id_eq, leftMulMap_apply, LinearMap.add_apply, LinearMap.comp_apply,
    h0, h'0] at hop1
  simp only [LinearMap.sub_apply, operatorD0_apply, inducedRact_apply]
  apply sub_eq_zero.mp
  calc
    K 1 u - K' 1 u - -(⁅x, K₀ u⁆ - K₀ (B.lact x u) - K₀ (H x (K₀ u))) =
        (K 1 u + ⁅x, K₀ u⁆) - (K₀ (B.lact x u + H x (K₀ u)) + K' 1 u) := by
      simp only [map_add]; abel
    _ = 0 := sub_eq_zero.mpr hop1

/-- Equivalent formal deformations `K_t` and `K'_t` of `K₀` define the same
cohomology class `[K 1] = [K' 1]` in `OperatorHL1`. -/
theorem mkOperatorHL1_eq_of_formalDeformationsEquivalent {B : LeibnizBimodule R L V}
    {H : L →ₗ[R] L →ₗ[R] V} (hH : B.d2 H = 0) {K₀ : V →ₗ[R] L} {K K' : ℕ → (V →ₗ[R] L)}
    (hK₀ : IsTwistedRotaBaxterOp B H K₀)
    (hdef : IsFormalDeformation B H K₀ K) (hdef' : IsFormalDeformation B H K₀ K')
    (heq : FormalDeformationsEquivalent B H K₀ K K') :
    mkOperatorHL1 B H hH K₀ hK₀ (K 1) (operatorD1_eq_zero_of_isFormalDeformation hdef) =
      mkOperatorHL1 B H hH K₀ hK₀ (K' 1) (operatorD1_eq_zero_of_isFormalDeformation hdef') := by
  rw [mkOperatorHL1_eq_iff]
  exact sub_eq_operatorD0_of_formalDeformationsEquivalent hdef.1 hdef'.1 heq

/-- Every formal deformation is equivalent to itself (`x = 0`, `φ_hi = 0`, `ψ_hi = 0`). -/
theorem formalDeformationsEquivalent_refl (B : LeibnizBimodule R L V) (H : L →ₗ[R] L →ₗ[R] V)
    (K₀ : V →ₗ[R] L) (K : ℕ → (V →ₗ[R] L)) :
    FormalDeformationsEquivalent B H K₀ K K := by
  have hφ_seq : formalPhiSeq (R := R) (0 : L) (fun _ ↦ 0) =
      fun n ↦ if n = 0 then (LinearMap.id : L →ₗ[R] L) else 0 := by
    ext n y
    rcases n with _ | _ | n <;> simp [formalPhiSeq]
  have hψ_seq : formalPsiSeq B H K₀ (0 : L) (fun _ ↦ 0) =
      fun n ↦ if n = 0 then (LinearMap.id : V →ₗ[R] V) else 0 := by
    ext n u
    rcases n with _ | _ | n <;> simp [formalPsiSeq]
  have hφ_id : powerSeriesLeibnizEndo (formalPhiSeq (R := R) (0 : L) (fun _ ↦ 0)) =
      LinearMap.id := by
    rw [hφ_seq]; exact powerSeriesLeibnizEndo_id
  have hψ_id : powerSeriesLinearMap (formalPsiSeq B H K₀ (0 : L) (fun _ ↦ 0)) = LinearMap.id := by
    rw [hψ_seq]; exact powerSeriesLinearMap_id
  refine ⟨0, fun _ ↦ 0, fun _ ↦ 0, fun y z ↦ by simp [hφ_id], ?_⟩
  simp only [isTwistedRotaBaxterHom_iff, hφ_id, hψ_id, LinearMap.id_coe, id_eq]
  exact ⟨rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end FormalEquivalence

end Papers.arxiv_2102_09752
