module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianqi Feng, Jun Zhao, Liangyun Chen,
   "Conformal $(\si,\t)$-Derivations on Lie conformal superalgebras", arXiv:2105.09292,
   https://arxiv.org/abs/2105.09292. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09292.FundamentalProperties
public import Mathlib.LinearAlgebra.Dimension.Basic

/-!
# Section 4.1: Relation with Centroids

Formalizes Section 4.1 of `arXiv:2105.09292`, establishing the relationship between conformal
$\sigma$-derivations $\mathrm{CDer}_\sigma(\mathcal{R})$ and conformal centroids
$\mathrm{C}(\mathcal{R})$ on a Lie conformal superalgebra $\mathcal{R}$:

- Proposition 4.1 (`prop_4_1_ad_evalLambda_eq_zero`, `prop_4_1_inter_eq_bot_of_center_eq_bot`):
  for $d \in \mathrm{C}(\mathcal{R}) \cap \mathrm{CDer}_\sigma(\mathcal{R})$ and
  $a \in \mathcal{R}$, $d_{(m)}(a) \in \mathrm{Z}(\mathcal{R})$ (equivalently
  $\mathrm{ad}(d_{(m)}(a)) = 0$); in particular, if $\mathrm{Z}(\mathcal{R}) = \{0\}$ then
  $\mathrm{C}(\mathcal{R}) \cap \mathrm{CDer}_\sigma(\mathcal{R}) = \{0\}$.
- Lemma 4.2 (`lemma_4_2_gcBracketMode_ad`): for $d \in \mathrm{CDer}_\sigma(\mathcal{R})$,
  $[d_{(m)} \mathrm{ad}(a)] = \sigma \circ \mathrm{ad}(\sigma^{-1}(d_{(m)}(a)))$.
- Lemma 4.3 (`phiMap`, `lemma_4_3_phiMap_linear`): for $a \in \mathcal{R}$ and
  $\sigma \in \mathrm{Aut}(\mathcal{R})$, the map
  $\phi_a^\sigma : \mathrm{CDer}_\sigma(\mathcal{R}) \to \mathrm{ad}(\mathcal{R})[\lambda]$ sending
  $d \mapsto \sum_{m \ge 0} \mathrm{ad}(\sigma^{-1}(d_{(m)}(a))) \lambda^m$ is a
  $K[\partial]$-module homomorphism.
- Proposition 4.4 (`prop_4_4_ker_phiMap`, `prop_4_4_ker_closed`,
  `prop_4_4_ker_closed_of_mem_grading`, `prop_4_4_ker_subalgebra_of_one`):
  $\ker(\phi_a^\sigma) = \{d \in \mathrm{CDer}_\sigma(\mathcal{R}) \mid
  \forall m,\; d_{(m)}(a) \in \mathrm{Z}(\mathcal{R})\}$, bracket-mode evaluation on $a$ lands
  in $\mathrm{Z}(\mathcal{R})$, and $\ker(\phi_a^1)$ is a Lie conformal subalgebra for
  homogeneous $a$.
- Corollary 4.5 (`cor_4_5_phiMap_injective`, `cor_4_5_rank_le_adConfPoly`,
  `cor_4_5_rank_le_of_linearMap`): when $\mathrm{Z}(\mathcal{R}) = \{0\}$ and
  $d_\lambda(a_0) \neq 0$ for every nonzero $d \in \mathrm{CDer}_\sigma(\mathcal{R})$,
  $\phi_{a_0}^\sigma$ is injective, yielding
  $\mathrm{rank}_{K[\partial]}(\mathrm{CDer}_\sigma(\mathcal{R})) \le
  \mathrm{rank}_{K[\partial]}(\mathrm{ad}(\mathcal{R})[\lambda])$ (and $\le \mathrm{rank}(R)$
  whenever a $K[\partial]$-linear embedding into $\mathrm{ad}(\mathcal{R})$ exists).
-/

namespace Papers.arxiv_2105_09292

open scoped Polynomial
open Superalgebra LieConformalSuperalgebra
open LieSuperalgebra (LieConformalSuperalgebra)
open LieSuperalgebra.LieConformalSuperalgebra

public section

/-! ### Private auxiliary lemmas on homogeneous decomposition and the center -/

section Helpers

variable {K R : Type*} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
  [Module K[X] R] [IsScalarTower K K[X] R]
  (ℛ : ZMod 2 → Submodule K R) [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ]

private theorem ad_mem_chomGrading {i : ZMod 2} {a : R} (ha : a ∈ ℛ i) :
    ad ℛ a ∈ ConformalLinearMap.chomGrading ℛ ℛ i := by
  rw [ConformalLinearMap.mem_chomGrading_iff]
  intro n j x hx
  rw [ad_nMap, add_comm j i]
  exact nProd_mem_grading (K := K) (ℛ := ℛ) n ha hx

private theorem ad_add (x y : R) : ad ℛ (x + y) = ad ℛ x + ad ℛ y :=
  ConformalLinearMap.ext fun n b ↦ by simp

omit [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ] in
private theorem sum_nMap {ι : Type*} (s : Finset ι) (f : ι → ConformalLinearMap K ℛ ℛ)
    (n : ℕ) (a : R) :
    (∑ i ∈ s, f i).nMap n a = ∑ i ∈ s, (f i).nMap n a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx, ih]

private theorem gcBracketMode_eq_sum (f g : ConformalLinearMap K ℛ ℛ) (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ f g m =
      ∑ i : ZMod 2, ∑ j : ZMod 2,
        (ConformalLinearMap.leftCompMode ℛ
            (proj (ConformalLinearMap.chomGrading ℛ ℛ) i f)
            (proj (ConformalLinearMap.chomGrading ℛ ℛ) j g) m -
          koszulSign i j •
            ConformalLinearMap.rightCompMode ℛ
              (proj (ConformalLinearMap.chomGrading ℛ ℛ) i f)
              (proj (ConformalLinearMap.chomGrading ℛ ℛ) j g) m) :=
  rfl

private theorem gcBracketMode_add_left (f₁ f₂ g : ConformalLinearMap K ℛ ℛ) (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ (f₁ + f₂) g m =
      ConformalLinearMap.gcBracketMode ℛ f₁ g m + ConformalLinearMap.gcBracketMode ℛ f₂ g m := by
  ext n b
  simp only [gcBracketMode_eq_sum, ConformalLinearMap.add_nMap, sum_nMap, map_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (ConformalLinearMap.leftCompMode ℛ
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) i f₁ +
          proj (ConformalLinearMap.chomGrading ℛ ℛ) i f₂)
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) j g) m).nMap n b -
      koszulSign i j • (ConformalLinearMap.rightCompMode ℛ
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) i f₁ +
          proj (ConformalLinearMap.chomGrading ℛ ℛ) i f₂)
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) j g) m).nMap n b =
    ((ConformalLinearMap.leftCompMode ℛ
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) i f₁)
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) j g) m).nMap n b -
      koszulSign i j • (ConformalLinearMap.rightCompMode ℛ
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) i f₁)
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) j g) m).nMap n b) +
    ((ConformalLinearMap.leftCompMode ℛ
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) i f₂)
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) j g) m).nMap n b -
      koszulSign i j • (ConformalLinearMap.rightCompMode ℛ
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) i f₂)
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) j g) m).nMap n b)
  simp only [ConformalLinearMap.leftCompMode_nMap, ConformalLinearMap.rightCompMode_nMap,
    ConformalLinearMap.add_nMap, map_add, smul_add, Finset.sum_add_distrib]
  abel

private theorem gcBracketMode_add_right (f g₁ g₂ : ConformalLinearMap K ℛ ℛ) (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ f (g₁ + g₂) m =
      ConformalLinearMap.gcBracketMode ℛ f g₁ m + ConformalLinearMap.gcBracketMode ℛ f g₂ m := by
  ext n b
  simp only [gcBracketMode_eq_sum, ConformalLinearMap.add_nMap, sum_nMap, map_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (ConformalLinearMap.leftCompMode ℛ
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) i f)
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) j g₁ +
          proj (ConformalLinearMap.chomGrading ℛ ℛ) j g₂) m).nMap n b -
      koszulSign i j • (ConformalLinearMap.rightCompMode ℛ
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) i f)
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) j g₁ +
          proj (ConformalLinearMap.chomGrading ℛ ℛ) j g₂) m).nMap n b =
    ((ConformalLinearMap.leftCompMode ℛ
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) i f)
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) j g₁) m).nMap n b -
      koszulSign i j • (ConformalLinearMap.rightCompMode ℛ
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) i f)
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) j g₁) m).nMap n b) +
    ((ConformalLinearMap.leftCompMode ℛ
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) i f)
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) j g₂) m).nMap n b -
      koszulSign i j • (ConformalLinearMap.rightCompMode ℛ
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) i f)
        (proj (ConformalLinearMap.chomGrading ℛ ℛ) j g₂) m).nMap n b)
  simp only [ConformalLinearMap.leftCompMode_nMap, ConformalLinearMap.rightCompMode_nMap,
    ConformalLinearMap.add_nMap, map_add, smul_add, Finset.sum_add_distrib]
  abel

private theorem mem_cderSigmaAtSubmodule_of_mem_chomGrading {σ : ConformalAut K ℛ}
    {θ : ZMod 2} {d : ConformalLinearMap K ℛ ℛ}
    (hd : d ∈ cderSigmaSubmodule ℛ σ) (hθ : d ∈ ConformalLinearMap.chomGrading ℛ ℛ θ) :
    d ∈ cderSigmaAtSubmodule ℛ σ θ := by
  have hd_sup : d ∈ cderSigmaAtSubmodule ℛ σ 0 ⊔ cderSigmaAtSubmodule ℛ σ 1 := hd
  rw [Submodule.mem_sup] at hd_sup
  obtain ⟨d0, hd0, d1, hd1, heq⟩ := hd_sup
  have hg0 : d0 ∈ ConformalLinearMap.chomGrading ℛ ℛ 0 := hd0.1
  have hg1 : d1 ∈ ConformalLinearMap.chomGrading ℛ ℛ 1 := hd1.1
  have hsum_mem : d0 + d1 ∈ ConformalLinearMap.chomGrading ℛ ℛ θ := heq ▸ hθ
  rcases eq_zero_or_eq_one θ with rfl | rfl
  · have hp := proj_of_mem_ne (ConformalLinearMap.chomGrading ℛ ℛ) hsum_mem
      (by decide : (0 : ZMod 2) ≠ 1)
    rw [map_add, proj_of_mem_ne _ hg0 (by decide), zero_add,
      proj_of_mem_same _ hg1] at hp
    rw [← heq, hp, add_zero]
    exact hd0
  · have hp := proj_of_mem_ne (ConformalLinearMap.chomGrading ℛ ℛ) hsum_mem
      (by decide : (1 : ZMod 2) ≠ 0)
    rw [map_add, proj_of_mem_same _ hg0,
      proj_of_mem_ne _ hg1 (by decide), add_zero] at hp
    rw [← heq, hp, zero_add]
    exact hd1

private theorem aut_mem_center_iff (σ : ConformalAut K ℛ) (x : R) :
    σ x ∈ center ℛ ↔ x ∈ center ℛ := by
  simp only [mem_center_iff]
  refine ⟨fun h n b ↦ ?_, fun h n b ↦ ?_⟩
  · apply σ.toLinearEquiv.injective
    rw [map_zero, σ.map_nProd]
    exact h n (σ b)
  · have hb : σ (σ⁻¹ b) = b := σ.toLinearEquiv.apply_symm_apply b
    rw [← hb, ← σ.map_nProd, h n (σ⁻¹ b), map_zero]

private theorem aut_inv_mem_center_iff (σ : ConformalAut K ℛ) (x : R) :
    σ⁻¹ x ∈ center ℛ ↔ x ∈ center ℛ := by
  have h := aut_mem_center_iff ℛ σ (σ⁻¹ x)
  rw [show σ (σ⁻¹ x) = x from σ.toLinearEquiv.apply_symm_apply x] at h
  exact h.symm

private theorem proj_mem_center {x : R} (hx : x ∈ center ℛ) (i : ZMod 2) :
    proj ℛ i x ∈ center ℛ := by
  rw [mem_center_iff] at hx ⊢
  intro n b
  have hdecomp_x : proj ℛ 0 x + proj ℛ 1 x = x := proj_zero_add_proj_one ℛ x
  have hdecomp_b : proj ℛ 0 b + proj ℛ 1 b = b := proj_zero_add_proj_one ℛ b
  suffices hhom : ∀ (j : ZMod 2) (y : R), y ∈ ℛ j →
      nProd (K := K) (ℛ := ℛ) n (proj ℛ i x) y = 0 by
    rw [← hdecomp_b, map_add, hhom 0 _ (proj_mem ℛ 0 b), hhom 1 _ (proj_mem ℛ 1 b), add_zero]
  intro j y hy
  have hsum : nProd (K := K) (ℛ := ℛ) n (proj ℛ 0 x) y +
      nProd (K := K) (ℛ := ℛ) n (proj ℛ 1 x) y = 0 := by
    rw [← LinearMap.add_apply, ← map_add, hdecomp_x, hx n y]
  have hm0 : nProd (K := K) (ℛ := ℛ) n (proj ℛ 0 x) y ∈ ℛ (0 + j) :=
    nProd_mem_grading (K := K) (ℛ := ℛ) n (proj_mem ℛ 0 x) hy
  have hm1 : nProd (K := K) (ℛ := ℛ) n (proj ℛ 1 x) y ∈ ℛ (1 + j) :=
    nProd_mem_grading (K := K) (ℛ := ℛ) n (proj_mem ℛ 1 x) hy
  rcases eq_zero_or_eq_one i with rfl | rfl
  · have hp := congrArg (proj ℛ (0 + j)) hsum
    rw [map_add, proj_of_mem_same ℛ hm0,
      proj_of_mem_ne ℛ hm1 (by
        rcases eq_zero_or_eq_one j with rfl | rfl <;> decide),
      add_zero, map_zero] at hp
    exact hp
  · have hp := congrArg (proj ℛ (1 + j)) hsum
    rw [map_add,
      proj_of_mem_ne ℛ hm0 (by
        rcases eq_zero_or_eq_one j with rfl | rfl <;> decide),
      proj_of_mem_same ℛ hm1, zero_add, map_zero] at hp
    exact hp

private theorem center_of_bracketRightPoly_aut_eq_zero_of_element (σ : ConformalAut K ℛ)
    (f : ConformalLinearMap K ℛ ℛ) (x : R)
    (hf : ∀ b : R, bracketRightPoly ℛ (f.evalLambda x) (σ b) = 0)
    (m : ℕ) :
    f.nMap m x ∈ center ℛ := by
  rw [mem_center_iff]
  suffices hσ : ∀ (k : ℕ) (n : ℕ) (b : R),
      nProd (K := K) (ℛ := ℛ) n (f.nMap k x) (σ b) = 0 by
    intro n b
    have hb : σ (σ⁻¹ b) = b := σ.toLinearEquiv.apply_symm_apply b
    rw [← hb]
    exact hσ m n (σ⁻¹ b)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro n b
    have h0 := DFunLike.congr_fun (hf b) (k, n)
    simp only [bracketRightPoly_apply, Finsupp.coe_zero, Pi.zero_apply] at h0
    rw [Finset.sum_range_succ'] at h0
    have hrest :
        (∑ r ∈ Finset.range k,
          (((r + 1).factorial : K)⁻¹ * (n.factorial : K)⁻¹) •
            nProd (K := K) (ℛ := ℛ) (r + 1 + n) (f.evalLambda x (k - (r + 1))) (σ b)) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      have hr_lt : r < k := Finset.mem_range.mp hr
      have hsub_lt : k - (r + 1) < k := by omega
      simp only [ConformalLinearMap.evalLambda_apply, map_smul, LinearMap.smul_apply,
        ih (k - (r + 1)) hsub_lt (r + 1 + n) b, smul_zero]
    rw [hrest, zero_add, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      ConformalLinearMap.evalLambda_apply, zero_add, map_smul, LinearMap.smul_apply, smul_smul,
      smul_eq_zero] at h0
    refine h0.resolve_left (mul_ne_zero ?_ ?_)
    · exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    · exact inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

private theorem center_of_bracketRightPoly_aut_eq_zero (σ : ConformalAut K ℛ)
    (f : ConformalLinearMap K ℛ ℛ)
    (hf : ∀ ⦃i : ZMod 2⦄ ⦃a : R⦄ (b : R), a ∈ ℛ i →
      bracketRightPoly ℛ (f.evalLambda a) (σ b) = 0)
    (m : ℕ) (a : R) :
    f.nMap m a ∈ center ℛ := by
  have hdecomp : proj ℛ 0 a + proj ℛ 1 a = a := proj_zero_add_proj_one ℛ a
  rw [← hdecomp, map_add]
  exact (center ℛ).add_mem
    (center_of_bracketRightPoly_aut_eq_zero_of_element ℛ σ f (proj ℛ 0 a)
      (fun b ↦ hf b (proj_mem ℛ 0 a)) m)
    (center_of_bracketRightPoly_aut_eq_zero_of_element ℛ σ f (proj ℛ 1 a)
      (fun b ↦ hf b (proj_mem ℛ 1 a)) m)

end Helpers

/-! ### Proposition 4.1 -/

section Prop41

variable {K R : Type*} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
  [Module K[X] R] [IsScalarTower K K[X] R]
  (ℛ : ZMod 2 → Submodule K R) [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ]

/-- **Proposition 4.1 (center membership)**:
If `d ∈ C(R) ∩ CDer_σ(R)`, then `d_{(m)}(a) ∈ Z(R)` for every `a ∈ R` and `m : ℕ`. -/
theorem prop_4_1_mem_center (σ : ConformalAut K ℛ) {d : ConformalLinearMap K ℛ ℛ}
    (hd : d ∈ centroidSet ℛ ∩ (cderSigmaSubmodule ℛ σ : Set (ConformalLinearMap K ℛ ℛ)))
    (a : R) (m : ℕ) :
    d.nMap m a ∈ center ℛ := by
  obtain ⟨⟨f0, hf0, f1, hf1, rfl⟩, hd_cder⟩ := hd
  have hfg_sup : f0 + f1 ∈ cderSigmaAtSubmodule ℛ σ 0 ⊔ cderSigmaAtSubmodule ℛ σ 1 := hd_cder
  rw [Submodule.mem_sup] at hfg_sup
  obtain ⟨g0, hg0, g1, hg1, heq⟩ := hfg_sup
  have h0_eq : f0 = g0 := by
    have hp := congrArg (proj (ConformalLinearMap.chomGrading ℛ ℛ) 0) heq
    rw [map_add, map_add, proj_of_mem_same _ hf0.1, proj_of_mem_ne _ hf1.1 (by decide),
      add_zero, proj_of_mem_same _ hg0.1, proj_of_mem_ne _ hg1.1 (by decide), add_zero] at hp
    exact hp.symm
  have h1_eq : f1 = g1 := by
    have hp := congrArg (proj (ConformalLinearMap.chomGrading ℛ ℛ) 1) heq
    rw [map_add, map_add, proj_of_mem_ne _ hf0.1 (by decide), proj_of_mem_same _ hf1.1,
      zero_add, proj_of_mem_ne _ hg0.1 (by decide), proj_of_mem_same _ hg1.1, zero_add] at hp
    exact hp.symm
  have hcen_at : ∀ {θ : ZMod 2} {h : ConformalLinearMap K ℛ ℛ},
      h ∈ centroidAt ℛ θ → h ∈ cderSigmaAtSubmodule ℛ σ θ → h.nMap m a ∈ center ℛ := by
    intro θ h hh_cen hh_der
    refine center_of_bracketRightPoly_aut_eq_zero ℛ σ h (fun i x b hx ↦ ?_) m a
    have h1 := hh_der.2 b hx
    have h2 := (hh_cen.2 b hx).2
    rw [← h2] at h1
    simpa using h1.symm
  rw [ConformalLinearMap.add_nMap]
  exact (center ℛ).add_mem
    (hcen_at hf0 (h0_eq ▸ hg0))
    (hcen_at hf1 (h1_eq ▸ hg1))

/-- **Proposition 4.1 (adjoint vanishing)**:
If `d ∈ C(R) ∩ CDer_σ(R)`, then `ad(d_{(m)}(a)) = 0` (and hence `ad(d_λ(a))_μ = 0`)
for every `a ∈ R` and `m : ℕ`. -/
theorem prop_4_1_ad_evalLambda_eq_zero (σ : ConformalAut K ℛ) {d : ConformalLinearMap K ℛ ℛ}
    (hd : d ∈ centroidSet ℛ ∩ (cderSigmaSubmodule ℛ σ : Set (ConformalLinearMap K ℛ ℛ)))
    (a : R) (m : ℕ) :
    ad ℛ (d.nMap m a) = 0 := by
  have hmem : d.nMap m a ∈ LinearMap.ker (adHom ℛ) := by
    rw [ker_adHom]
    exact prop_4_1_mem_center ℛ σ hd a m
  exact hmem

/-- **Proposition 4.1 (centerless triviality)**:
If `Z(R) = ⊥`, then `C(R) ∩ CDer_σ(R) = {0}`. -/
theorem prop_4_1_inter_eq_bot_of_center_eq_bot (σ : ConformalAut K ℛ)
    (hz : center ℛ = ⊥) :
    centroidSet ℛ ∩ (cderSigmaSubmodule ℛ σ : Set (ConformalLinearMap K ℛ ℛ)) = {0} := by
  ext d
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hd ↦ ConformalLinearMap.ext fun m a ↦ ?_, ?_⟩
  · have hm := prop_4_1_mem_center ℛ σ hd a m
    rwa [hz, Submodule.mem_bot] at hm
  · rintro rfl
    refine ⟨⟨0, ⟨(ConformalLinearMap.chomGrading ℛ ℛ 0).zero_mem,
        fun _ _ _ _ ↦ ⟨by ext ⟨m, n⟩; simp, by ext ⟨m, n⟩; simp⟩⟩,
      0, ⟨(ConformalLinearMap.chomGrading ℛ ℛ 1).zero_mem,
        fun _ _ _ _ ↦ ⟨by ext ⟨m, n⟩; simp, by ext ⟨m, n⟩; simp⟩⟩,
      (add_zero 0).symm⟩, (cderSigmaSubmodule ℛ σ).zero_mem⟩

end Prop41

/-! ### Lemma 4.2 -/

section Lemma42

variable {K R : Type*} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
  [Module K[X] R] [IsScalarTower K K[X] R]
  (ℛ : ZMod 2 → Submodule K R) [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ]

private theorem alternating_choose_mul_choose_sum (m u : ℕ) (hu : u ≤ m) :
    (∑ k ∈ Finset.range (m - u + 1),
      (-1 : K) ^ (m - (u + k)) * (m.choose (u + k) : K) * ((u + k).choose k : K)) =
    if u = m then 1 else 0 := by
  have hterm : ∀ k ∈ Finset.range (m - u + 1),
      (-1 : K) ^ (m - (u + k)) * (m.choose (u + k) : K) * ((u + k).choose k : K) =
      (m.choose u : K) * ((1 : K) ^ k * (-1 : K) ^ ((m - u) - k) * ((m - u).choose k : K)) := by
    intro k hk
    have hk_le : k ≤ m - u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hnat : m.choose (u + k) * (u + k).choose k = m.choose u * (m - u).choose k := by
      have h1 := Nat.choose_mul (n := m) (k := u + k) (s := u) (by omega)
      have hsymm : (u + k).choose k = (u + k).choose u := by
        have hs := Nat.choose_symm (Nat.le_add_right u k)
        rwa [Nat.add_sub_cancel_left] at hs
      rw [Nat.add_sub_cancel_left] at h1
      rw [hsymm]
      exact h1
    have hK : (m.choose (u + k) : K) * ((u + k).choose k : K) =
        (m.choose u : K) * ((m - u).choose k : K) := by
      exact_mod_cast hnat
    have hpow_idx : m - (u + k) = (m - u) - k := by omega
    rw [hpow_idx, one_pow, one_mul]
    calc
      (-1 : K) ^ (m - u - k) * (m.choose (u + k) : K) * ((u + k).choose k : K)
        = (-1 : K) ^ (m - u - k) *
            ((m.choose (u + k) : K) * ((u + k).choose k : K)) := by ring
      _ = (-1 : K) ^ (m - u - k) * ((m.choose u : K) * ((m - u).choose k : K)) := by rw [hK]
      _ = (m.choose u : K) * ((-1 : K) ^ (m - u - k) * ((m - u).choose k : K)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hbinom := (Commute.all (1 : K) (-1 : K)).add_pow (m - u)
  rw [← hbinom, add_neg_cancel]
  split_ifs with hum
  · subst hum
    simp
  · have hpos : m - u ≠ 0 := by omega
    rw [zero_pow hpos, mul_zero]

/-- **Lemma 4.2 (homogeneous form)**:
For `σ : ConformalAut K ℛ`, `d ∈ CDer_σ(R)_θ`, `a ∈ R_i`, and `m : ℕ`,
`[d_{(m)} ad(a)] = σ ∘ ad(σ⁻¹(d_{(m)}(a)))`. -/
theorem lemma_4_2_gcBracketMode_ad (σ : ConformalAut K ℛ) {θ i : ZMod 2}
    {d : ConformalLinearMap K ℛ ℛ} (hd : d ∈ cderSigmaAtSubmodule ℛ σ θ)
    {a : R} (ha : a ∈ ℛ i) (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ d (ad ℛ a) m =
      ConformalLinearMap.compAutLeft ℛ σ (ad ℛ (σ⁻¹ (d.nMap m a))) := by
  ext n b
  rw [ConformalLinearMap.gcBracketMode_of_mem ℛ hd.1 (ad_mem_chomGrading ℛ ha) m]
  change (ConformalLinearMap.leftCompMode ℛ d (ad ℛ a) m).nMap n b -
    koszulSign θ i • (ConformalLinearMap.rightCompMode ℛ d (ad ℛ a) m).nMap n b =
    (ConformalLinearMap.compAutLeft ℛ σ (ad ℛ (σ⁻¹ (d.nMap m a)))).nMap n b
  simp only [ConformalLinearMap.leftCompMode_nMap, ConformalLinearMap.rightCompMode_nMap,
    ad_nMap, ConformalLinearMap.compAutLeft_nMap]
  have hder_step : ∀ (r s : ℕ),
      d.nMap r (nProd (K := K) (ℛ := ℛ) s a b) -
        Superalgebra.koszulSign θ i • nProd (K := K) (ℛ := ℛ) s a (d.nMap r b) =
      ∑ k ∈ Finset.range (r + 1),
        (r.choose k : K) • nProd (K := K) (ℛ := ℛ) (k + s) (d.nMap (r - k) a) (σ b) := by
    intro r s
    have hev := DFunLike.congr_fun (hd.2 b ha) (r, s)
    simp only [ConformalLinearMap.evalOnConfPolyRight_apply, lambdaBracket_apply,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      bracketRightPoly_apply, ConformalLinearMap.evalLambda_apply,
      bracketRightVarPoly_apply] at hev
    rw [map_smul, smul_smul, map_smul, smul_smul,
      smul_comm (Superalgebra.koszulSign θ i) ((s.factorial : K)⁻¹ * (r.factorial : K)⁻¹)] at hev
    have hev' := congrArg (fun x : R ↦ ((r.factorial : K) * (s.factorial : K)) • x) hev
    have hne_r : (r.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hne_s : (s.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    rw [smul_smul, mul_mul_mul_comm, mul_inv_cancel₀ hne_r, mul_inv_cancel₀ hne_s, mul_one,
      one_smul, smul_add, Finset.smul_sum, smul_smul,
      mul_comm (s.factorial : K)⁻¹ (r.factorial : K)⁻¹, mul_mul_mul_comm,
      mul_inv_cancel₀ hne_r, mul_inv_cancel₀ hne_s, mul_one, one_smul] at hev'
    rw [sub_eq_iff_eq_add, hev']
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [map_smul, LinearMap.smul_apply, smul_smul]
    refine congrArg (fun c : K ↦
      c • nProd (K := K) (ℛ := ℛ) (k + s) (d.nMap (r - k) a) (σ b)) ?_
    have hnat : (r - k).factorial * k.factorial * r.choose k = r.factorial := by
      have h1 := Nat.add_choose_mul_factorial_mul_factorial (r - k) k
      rw [Nat.sub_add_cancel hk_le] at h1
      linarith [mul_comm (r.choose k) ((r - k).factorial * k.factorial)]
    have hr_fac : (r.factorial : K) =
        ((r - k).factorial : K) * (k.factorial : K) * (r.choose k : K) := by
      exact_mod_cast hnat.symm
    have hne1 : ((r - k).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hr_fac]
    field_simp [hne1, hne2, hne_s]
  have hrewrite :
      (∑ r ∈ Finset.range (m + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K)) •
          d.nMap r (nProd (K := K) (ℛ := ℛ) (m - r + n) a b)) -
      Superalgebra.koszulSign θ i •
        (∑ r ∈ Finset.range (m + 1),
          ((-1 : K) ^ (m - r) * (m.choose r : K)) •
            nProd (K := K) (ℛ := ℛ) (m - r + n) a (d.nMap r b)) =
      ∑ r ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (r + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K) * (r.choose k : K)) •
          nProd (K := K) (ℛ := ℛ) (k + (m - r + n)) (d.nMap (r - k) a) (σ b) := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_comm (Superalgebra.koszulSign θ i), ← smul_sub, hder_step r (m - r + n),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]
  rw [hrewrite]
  have hreindex :
      (∑ r ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (r + 1),
        ((-1 : K) ^ (m - r) * (m.choose r : K) * (r.choose k : K)) •
          nProd (K := K) (ℛ := ℛ) (k + (m - r + n)) (d.nMap (r - k) a) (σ b)) =
      ∑ u ∈ Finset.range (m + 1),
        (∑ k ∈ Finset.range (m - u + 1),
          (-1 : K) ^ (m - (u + k)) * (m.choose (u + k) : K) * ((u + k).choose k : K)) •
          nProd (K := K) (ℛ := ℛ) (m - u + n) (d.nMap u a) (σ b) := by
    conv_lhs => rw [Finset.sum_sigma']
    conv_rhs =>
      arg 2
      ext u
      rw [Finset.sum_smul]
    conv_rhs => rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p ↦ ⟨p.1 - p.2, p.2⟩) (fun q ↦ ⟨q.1 + q.2, q.2⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      omega
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
      omega
    · intro p hp
      rcases p with ⟨r, k⟩
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      ext
      · dsimp; omega
      · exact heq_of_eq rfl
    · intro q _
      rcases q with ⟨u, k⟩
      ext
      · dsimp; exact Nat.add_sub_cancel_right u k
      · exact heq_of_eq rfl
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have hidx1 : p.1 - p.2 + p.2 = p.1 := by omega
      have hidx2 : p.2 + (m - p.1 + n) = m - (p.1 - p.2) + n := by omega
      rw [hidx1, hidx2]
  rw [hreindex, Finset.sum_eq_single m]
  · rw [alternating_choose_mul_choose_sum (K := K) m m (le_refl m)]
    simp only [↓reduceIte, one_smul, Nat.sub_self, zero_add]
    have hσ_inv : σ (σ⁻¹ (d.nMap m a)) = d.nMap m a := σ.toLinearEquiv.apply_symm_apply _
    conv_lhs => rw [← hσ_inv, ← σ.map_nProd]
  · intro u hu hum
    have hu_le : u ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [alternating_choose_mul_choose_sum (K := K) m u hu_le,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hum h)), zero_smul]
  · intro hm
    exact False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_self m)))

/-- **Lemma 4.2 (general form)**:
For any `σ : ConformalAut K ℛ`, `d ∈ CDer_σ(R)`, `a : R`, and `m : ℕ`,
`[d_{(m)} ad(a)] = σ ∘ ad(σ⁻¹(d_{(m)}(a)))`. -/
theorem lemma_4_2_gcBracketMode_ad_any (σ : ConformalAut K ℛ)
    {d : ConformalLinearMap K ℛ ℛ} (hd : d ∈ cderSigmaSubmodule ℛ σ) (a : R) (m : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ d (ad ℛ a) m =
      ConformalLinearMap.compAutLeft ℛ σ (ad ℛ (σ⁻¹ (d.nMap m a))) := by
  have hd_sup : d ∈ cderSigmaAtSubmodule ℛ σ 0 ⊔ cderSigmaAtSubmodule ℛ σ 1 := hd
  rw [Submodule.mem_sup] at hd_sup
  obtain ⟨d0, hd0, d1, hd1, rfl⟩ := hd_sup
  have hdecomp : proj ℛ 0 a + proj ℛ 1 a = a := proj_zero_add_proj_one ℛ a
  rw [← hdecomp, ad_add, gcBracketMode_add_left, gcBracketMode_add_right,
    gcBracketMode_add_right,
    lemma_4_2_gcBracketMode_ad ℛ σ hd0 (proj_mem ℛ 0 a) m,
    lemma_4_2_gcBracketMode_ad ℛ σ hd0 (proj_mem ℛ 1 a) m,
    lemma_4_2_gcBracketMode_ad ℛ σ hd1 (proj_mem ℛ 0 a) m,
    lemma_4_2_gcBracketMode_ad ℛ σ hd1 (proj_mem ℛ 1 a) m]
  ext n b
  simp only [ConformalLinearMap.add_nMap, ConformalLinearMap.compAutLeft_nMap, ad_nMap,
    map_add, LinearMap.add_apply]
  abel

/-- **Lemma 4.2 (`λ`-evaluation form)**:
For `d ∈ CDer_σ(R)`, `a, b : R`, and `m : ℕ`,
`[d_{(m)} ad(a)]_μ(b) = σ(ad(σ⁻¹(d_{(m)}(a)))_μ(b))`. -/
theorem lemma_4_2_gcBracketMode_ad_evalLambda (σ : ConformalAut K ℛ)
    {d : ConformalLinearMap K ℛ ℛ} (hd : d ∈ cderSigmaSubmodule ℛ σ) (a b : R) (m : ℕ) :
    (ConformalLinearMap.gcBracketMode ℛ d (ad ℛ a) m).evalLambda b =
      ((ad ℛ (σ⁻¹ (d.nMap m a))).evalLambda b).mapCoeff
        (σ.toLinearEquiv.toLinearMap.restrictScalars K) := by
  rw [lemma_4_2_gcBracketMode_ad_any ℛ σ hd a m, ConformalLinearMap.compAutLeft_evalLambda]

end Lemma42

/-! ### Lemma 4.3 -/

noncomputable section Lemma43

variable {K R : Type*} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
  [Module K[X] R] [IsScalarTower K K[X] R]
  (ℛ : ZMod 2 → Submodule K R) [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ]

/-- Formal conformal polynomials `ad(R)[λ] = ∑_{m ≥ 0} ad(y_m) λ^m` with coefficients in
`LinearMap.range (adHom ℛ)`, equipped with the `K[X]`-module structure
`(∂ p)_m = -m • p_{m-1}` (modeling `∂ = -λ` on generating series as in Lemma 4.3). -/
structure AdConfPoly where
  /-- Coefficient sequence `m ↦ ad(y_m) ∈ ad(R)` with finite support. -/
  toFinsupp : ℕ →₀ LinearMap.range (adHom ℛ)

@[ext]
theorem AdConfPoly.ext {p q : AdConfPoly ℛ} (h : ∀ m : ℕ, p.toFinsupp m = q.toFinsupp m) :
    p = q := by
  cases p
  cases q
  congr 1
  exact Finsupp.ext h

instance : Zero (AdConfPoly ℛ) where
  zero := ⟨0⟩

instance : Add (AdConfPoly ℛ) where
  add p q := ⟨p.toFinsupp + q.toFinsupp⟩

instance : Neg (AdConfPoly ℛ) where
  neg p := ⟨-p.toFinsupp⟩

instance : Sub (AdConfPoly ℛ) where
  sub p q := ⟨p.toFinsupp - q.toFinsupp⟩

instance : SMul ℕ (AdConfPoly ℛ) where
  smul n p := ⟨n • p.toFinsupp⟩

instance : SMul ℤ (AdConfPoly ℛ) where
  smul n p := ⟨n • p.toFinsupp⟩

instance : SMul K (AdConfPoly ℛ) where
  smul c p := ⟨c • p.toFinsupp⟩

@[simp, grind =]
theorem AdConfPoly.zero_toFinsupp (m : ℕ) : (0 : AdConfPoly ℛ).toFinsupp m = 0 := rfl

@[simp, grind =]
theorem AdConfPoly.add_toFinsupp (p q : AdConfPoly ℛ) (m : ℕ) :
    (p + q).toFinsupp m = p.toFinsupp m + q.toFinsupp m := rfl

@[simp, grind =]
theorem AdConfPoly.neg_toFinsupp (p : AdConfPoly ℛ) (m : ℕ) :
    (-p).toFinsupp m = -p.toFinsupp m := rfl

@[simp, grind =]
theorem AdConfPoly.sub_toFinsupp (p q : AdConfPoly ℛ) (m : ℕ) :
    (p - q).toFinsupp m = p.toFinsupp m - q.toFinsupp m := rfl

@[simp, grind =]
theorem AdConfPoly.smul_toFinsupp (c : K) (p : AdConfPoly ℛ) (m : ℕ) :
    (c • p).toFinsupp m = c • p.toFinsupp m := rfl

instance : AddCommGroup (AdConfPoly ℛ) :=
  Function.Injective.addCommGroup AdConfPoly.toFinsupp
    (fun _ _ h ↦ AdConfPoly.ext ℛ fun m ↦ DFunLike.congr_fun h m)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module K (AdConfPoly ℛ) :=
  Function.Injective.module K
    { toFun := AdConfPoly.toFinsupp
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ AdConfPoly.ext ℛ fun m ↦ DFunLike.congr_fun h m)
    (fun _ _ ↦ rfl)

/-- The `K`-linear shift operator `∂ : AdConfPoly ℛ →ₗ[K] AdConfPoly ℛ` given by
`(∂ p)_m = -m • p_{m-1}`. -/
def AdConfPoly.partialEndo : AdConfPoly ℛ →ₗ[K] AdConfPoly ℛ where
  toFun p :=
    ⟨Finsupp.onFinset (p.toFinsupp.support.image (· + 1))
      (fun m ↦ if m = 0 then 0 else -((m : K) • p.toFinsupp (m - 1)))
      (fun m hm ↦ by
        simp only [Finset.mem_image, Finsupp.mem_support_iff]
        cases m with
        | zero => simp at hm
        | succ k =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel] at hm
          refine ⟨k, fun hk0 ↦ hm ?_, rfl⟩
          simp [hk0])⟩
  map_add' p q := AdConfPoly.ext ℛ fun m ↦ by
    simp only [add_toFinsupp, Finsupp.onFinset_apply]
    split_ifs
    · simp
    · simp only [smul_add, neg_add]
  map_smul' c p := AdConfPoly.ext ℛ fun m ↦ by
    simp only [smul_toFinsupp, Finsupp.onFinset_apply, RingHom.id_apply]
    split_ifs
    · simp
    · simp [smul_neg, smul_comm c]

instance : Module K[X] (AdConfPoly ℛ) :=
  Module.compHom (AdConfPoly ℛ)
    (Polynomial.aeval (R := K) (AdConfPoly.partialEndo ℛ)).toRingHom

instance : IsScalarTower K K[X] (AdConfPoly ℛ) where
  smul_assoc c p x := by
    have h1 : (c • p) • x = (Polynomial.aeval (R := K) (AdConfPoly.partialEndo ℛ)) (c • p) x := rfl
    have h2 : p • x = (Polynomial.aeval (R := K) (AdConfPoly.partialEndo ℛ)) p x := rfl
    rw [h1, h2, map_smul, LinearMap.smul_apply]

/-- Action of `X ∈ K[X]` on `p : AdConfPoly ℛ`: `((X : K[X]) • p)_m = -m • p_{m-1}`. -/
@[simp, grind =]
theorem AdConfPoly.partial_toFinsupp (p : AdConfPoly ℛ) (m : ℕ) :
    ((Polynomial.X : K[X]) • p).toFinsupp m =
      if m = 0 then 0 else -((m : K) • p.toFinsupp (m - 1)) := by
  have h : (Polynomial.X : K[X]) • p = AdConfPoly.partialEndo ℛ p := by
    have h1 : (Polynomial.X : K[X]) • p =
        (Polynomial.aeval (R := K) (AdConfPoly.partialEndo ℛ)) Polynomial.X p := rfl
    rw [h1, Polynomial.aeval_X]
  rw [h]
  simp [AdConfPoly.partialEndo]

private theorem adHom_smul_K (c : K) (y : R) :
    adHom ℛ (c • y) = c • adHom ℛ y := by
  have h1 : c • y = (Polynomial.C c : K[X]) • y := (algebraMap_smul K[X] c y).symm
  have h2 : c • adHom ℛ y = (Polynomial.C c : K[X]) • adHom ℛ y :=
    (algebraMap_smul K[X] c (adHom ℛ y)).symm
  rw [h1, h2, map_smul]

private def phiMapAux (a : R) (σ : ConformalAut K ℛ) (d : ConformalLinearMap K ℛ ℛ) :
    AdConfPoly ℛ :=
  ⟨Finsupp.onFinset
    (Finset.range (Classical.choose (d.nMap_eventually_zero a)))
    (fun m ↦ ⟨adHom ℛ (σ⁻¹ (d.nMap m a)), ⟨σ⁻¹ (d.nMap m a), rfl⟩⟩)
    (fun m hm ↦ by
      simp only [Finset.mem_range]
      by_contra! hle
      have h0 := Classical.choose_spec (d.nMap_eventually_zero a) m hle
      exact hm (by simp [h0]))⟩

@[simp]
private theorem phiMapAux_toFinsupp (a : R) (σ : ConformalAut K ℛ)
    (d : ConformalLinearMap K ℛ ℛ) (m : ℕ) :
    (phiMapAux ℛ a σ d).toFinsupp m =
      ⟨adHom ℛ (σ⁻¹ (d.nMap m a)), ⟨σ⁻¹ (d.nMap m a), rfl⟩⟩ := by
  simp [phiMapAux]

/-- **Lemma 4.3**:
For `a : R` and `σ : ConformalAut K ℛ`, the `K[X]`-linear map
`φ_a^σ : CDer_σ(R) →ₗ[K[X]] AdConfPoly ℛ` sending `d` to
`m ↦ ⟨adHom ℛ (σ⁻¹ (d.nMap m a)), ⟨σ⁻¹ (d.nMap m a), rfl⟩⟩`. -/
def phiMap (a : R) (σ : ConformalAut K ℛ) :
    cderSigmaSubmodule ℛ σ →ₗ[K[X]] AdConfPoly ℛ where
  toFun d := phiMapAux ℛ a σ d.1
  map_add' f g := AdConfPoly.ext ℛ fun m ↦ by
    simp only [phiMapAux_toFinsupp, AdConfPoly.add_toFinsupp, Submodule.coe_add,
      ConformalLinearMap.add_nMap, map_add]
    rfl
  map_smul' p f := by
    simp only [RingHom.id_apply]
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [add_smul, add_smul, Submodule.coe_add]
      have hadd : phiMapAux ℛ a σ ((p • f).1 + (q • f).1) =
          phiMapAux ℛ a σ (p • f).1 + phiMapAux ℛ a σ (q • f).1 :=
        AdConfPoly.ext ℛ fun m ↦ by
          simp only [phiMapAux_toFinsupp, AdConfPoly.add_toFinsupp, ConformalLinearMap.add_nMap,
            map_add]
          rfl
      rw [hadd, hp, hq]
    | monomial k c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, mul_smul]
      suffices hX : ∀ (r : ℕ) (g : ConformalLinearMap K ℛ ℛ),
          phiMapAux ℛ a σ ((Polynomial.X ^ r : K[X]) • g) =
            (Polynomial.X ^ r : K[X]) • phiMapAux ℛ a σ g by
        have hC1 : (Polynomial.C c : K[X]) • ((Polynomial.X ^ k : K[X]) • f) =
            c • ((Polynomial.X ^ k : K[X]) • f) := algebraMap_smul K[X] c _
        have hC2 : (Polynomial.C c : K[X]) • ((Polynomial.X ^ k : K[X]) • phiMapAux ℛ a σ f.1) =
            c • ((Polynomial.X ^ k : K[X]) • phiMapAux ℛ a σ f.1) :=
          algebraMap_smul K[X] c _
        rw [hC1, hC2]
        apply AdConfPoly.ext ℛ
        intro m
        have hm := DFunLike.congr_fun (congrArg AdConfPoly.toFinsupp (hX k f.1)) m
        simp only [AdConfPoly.smul_toFinsupp, phiMapAux_toFinsupp] at hm ⊢
        ext1
        have hσ_smul : (σ⁻¹ : ConformalAut K ℛ) (c • ((Polynomial.X ^ k : K[X]) • f.1).nMap m a) =
            c • (σ⁻¹ : ConformalAut K ℛ) (((Polynomial.X ^ k : K[X]) • f.1).nMap m a) := by
          rw [← algebraMap_smul K[X] c, (σ⁻¹).toLinearEquiv.map_smul, algebraMap_smul K[X] c]
        change adHom ℛ (σ⁻¹ (c • ((Polynomial.X ^ k : K[X]) • f.1).nMap m a)) =
          c • ((Polynomial.X ^ k : K[X]) • phiMapAux ℛ a σ f.1).toFinsupp m
        rw [hσ_smul, adHom_smul_K, ← hm]
      intro r
      induction r with
      | zero =>
        intro g
        simp
      | succ r ihr =>
        intro g
        rw [pow_succ', mul_smul, mul_smul, ← ihr g]
        apply AdConfPoly.ext ℛ
        intro m
        simp only [phiMapAux_toFinsupp, AdConfPoly.partial_toFinsupp,
          ConformalLinearMap.partial_nMap]
        split_ifs with hm0
        · simp
        · ext1
          have hσ_neg_smul :
              (σ⁻¹ : ConformalAut K ℛ)
                  (-((m : K) • ((Polynomial.X ^ r : K[X]) • g).nMap (m - 1) a)) =
                -((m : K) •
                  (σ⁻¹ : ConformalAut K ℛ)
                    (((Polynomial.X ^ r : K[X]) • g).nMap (m - 1) a)) := by
            rw [map_neg, ← algebraMap_smul K[X] (m : K), (σ⁻¹).toLinearEquiv.map_smul,
              algebraMap_smul K[X] (m : K)]
          change adHom ℛ (σ⁻¹ (-((m : K) • ((Polynomial.X ^ r : K[X]) • g).nMap (m - 1) a))) =
            -((m : K) • (phiMapAux ℛ a σ ((Polynomial.X ^ r : K[X]) • g)).toFinsupp (m - 1))
          rw [hσ_neg_smul, map_neg, adHom_smul_K, phiMapAux_toFinsupp]

/-- Coefficient evaluation of `phiMap ℛ a σ d` at degree `m`. -/
@[simp, grind =]
theorem phiMap_apply (a : R) (σ : ConformalAut K ℛ) (d : cderSigmaSubmodule ℛ σ) (m : ℕ) :
    (phiMap ℛ a σ d).toFinsupp m =
      ⟨adHom ℛ (σ⁻¹ (d.1.nMap m a)), ⟨σ⁻¹ (d.1.nMap m a), rfl⟩⟩ :=
  phiMapAux_toFinsupp ℛ a σ d.1 m

/-- **Lemma 4.3**:
`phiMap ℛ a σ` is additive and `K[X]`-linear. -/
theorem lemma_4_3_phiMap_linear (a : R) (σ : ConformalAut K ℛ) :
    (∀ f g : cderSigmaSubmodule ℛ σ, phiMap ℛ a σ (f + g) = phiMap ℛ a σ f + phiMap ℛ a σ g) ∧
      (∀ (p : K[X]) (f : cderSigmaSubmodule ℛ σ), phiMap ℛ a σ (p • f) = p • phiMap ℛ a σ f) :=
  ⟨fun f g ↦ (phiMap ℛ a σ).map_add f g, fun p f ↦ (phiMap ℛ a σ).map_smul p f⟩

end Lemma43

/-! ### Proposition 4.4 -/

section Prop44

variable {K R : Type*} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
  [Module K[X] R] [IsScalarTower K K[X] R]
  (ℛ : ZMod 2 → Submodule K R) [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ]

/-- **Proposition 4.4 (kernel characterization, pointwise)**:
`d ∈ ker(φ_a^σ)` if and only if `d_{(m)}(a) ∈ Z(R)` for every `m : ℕ`. -/
theorem prop_4_4_mem_ker_phiMap (a : R) (σ : ConformalAut K ℛ) (d : cderSigmaSubmodule ℛ σ) :
    d ∈ LinearMap.ker (phiMap ℛ a σ) ↔ ∀ m : ℕ, d.1.nMap m a ∈ center ℛ := by
  rw [LinearMap.mem_ker]
  refine ⟨fun h m ↦ ?_, fun h ↦ AdConfPoly.ext ℛ fun m ↦ ?_⟩
  · have hm := DFunLike.congr_fun (congrArg AdConfPoly.toFinsupp h) m
    rw [phiMap_apply, AdConfPoly.zero_toFinsupp, Subtype.ext_iff, Submodule.coe_zero] at hm
    have hker : σ⁻¹ (d.1.nMap m a) ∈ LinearMap.ker (adHom ℛ) := hm
    rw [ker_adHom, aut_inv_mem_center_iff ℛ σ] at hker
    exact hker
  · rw [phiMap_apply, AdConfPoly.zero_toFinsupp, Subtype.ext_iff, Submodule.coe_zero]
    have hker : σ⁻¹ (d.1.nMap m a) ∈ LinearMap.ker (adHom ℛ) := by
      rw [ker_adHom, aut_inv_mem_center_iff ℛ σ]
      exact h m
    exact hker

/-- **Proposition 4.4 (kernel set identity)**:
`ker(φ_a^σ) = {d ∈ CDer_σ(R) | ∀ m, d_{(m)}(a) ∈ Z(R)}`. -/
theorem prop_4_4_ker_phiMap (a : R) (σ : ConformalAut K ℛ) :
    (LinearMap.ker (phiMap ℛ a σ) : Set (cderSigmaSubmodule ℛ σ)) =
      {d : cderSigmaSubmodule ℛ σ | ∀ m : ℕ, d.1.nMap m a ∈ center ℛ} := by
  ext d
  exact prop_4_4_mem_ker_phiMap ℛ a σ d

private theorem cderSigmaAt_nMap_center_mem_center (σ : ConformalAut K ℛ) {θ : ZMod 2}
    {f : ConformalLinearMap K ℛ ℛ} (hf : f ∈ cderSigmaAtSubmodule ℛ σ θ)
    {x : R} (hx : x ∈ center ℛ) (p : ℕ) :
    f.nMap p x ∈ center ℛ := by
  suffices hhom : ∀ (ℓ : ZMod 2) (y : R), y ∈ ℛ ℓ → y ∈ center ℛ → f.nMap p y ∈ center ℛ by
    have hdecomp : proj ℛ 0 x + proj ℛ 1 x = x := proj_zero_add_proj_one ℛ x
    rw [← hdecomp, map_add]
    exact (center ℛ).add_mem
      (hhom 0 _ (proj_mem ℛ 0 x) (proj_mem_center ℛ hx 0))
      (hhom 1 _ (proj_mem ℛ 1 x) (proj_mem_center ℛ hx 1))
  intro ℓ y hy hy_cen
  refine center_of_bracketRightPoly_aut_eq_zero_of_element ℛ σ f y (fun b ↦ ?_) p
  have hev := ((mem_cderSigmaTauAtSubmodule ℛ σ 1 θ f).mp hf).2 b hy
  have hleft : f.evalOnConfPolyRight ℛ (lambdaBracket ℛ y b) = 0 := by
    ext ⟨u, v⟩
    have hv := (mem_center_iff ℛ).mp hy_cen v b
    simp only [ConformalLinearMap.evalOnConfPolyRight_apply, lambdaBracket_apply, hv,
      smul_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hvar : bracketRightVarPoly ℛ ((1 : ConformalAut K ℛ) y) (f.evalLambda b) = 0 := by
    ext ⟨u, v⟩
    have hv := (mem_center_iff ℛ).mp hy_cen v (f.evalLambda b u)
    simp only [bracketRightVarPoly_apply, ConformalAut.one_apply, hv, smul_zero,
      Finsupp.coe_zero, Pi.zero_apply]
  rw [hleft, hvar, smul_zero, add_zero] at hev
  exact hev.symm

/-- **Proposition 4.4 (bracket closure on homogeneous elements)**:
If `f, g ∈ CDer_σ(R)` are homogeneous (`f ∈ Cend(R)_i`, `g ∈ Cend(R)_j`) and satisfy
`∀ m, f_{(m)}(a) ∈ Z(R)` and `∀ m, g_{(m)}(a) ∈ Z(R)`, then for every `r m : ℕ`,
`[f_{(r)} g]_{(m)}(a) ∈ Z(R)`. -/
theorem prop_4_4_ker_closed (a : R) (σ : ConformalAut K ℛ) {i j : ZMod 2}
    {f g : ConformalLinearMap K ℛ ℛ}
    (hf_mem : f ∈ cderSigmaSubmodule ℛ σ) (hg_mem : g ∈ cderSigmaSubmodule ℛ σ)
    (hf_hom : f ∈ ConformalLinearMap.chomGrading ℛ ℛ i)
    (hg_hom : g ∈ ConformalLinearMap.chomGrading ℛ ℛ j)
    (hf_cen : ∀ m : ℕ, f.nMap m a ∈ center ℛ)
    (hg_cen : ∀ m : ℕ, g.nMap m a ∈ center ℛ)
    (r m : ℕ) :
    (ConformalLinearMap.gcBracketMode ℛ f g r).nMap m a ∈ center ℛ := by
  have hf_at := mem_cderSigmaAtSubmodule_of_mem_chomGrading ℛ hf_mem hf_hom
  have hg_at := mem_cderSigmaAtSubmodule_of_mem_chomGrading ℛ hg_mem hg_hom
  rw [ConformalLinearMap.gcBracketMode_of_mem ℛ hf_hom hg_hom r]
  change (ConformalLinearMap.leftCompMode ℛ f g r).nMap m a -
    koszulSign i j • (ConformalLinearMap.rightCompMode ℛ f g r).nMap m a ∈ center ℛ
  simp only [ConformalLinearMap.leftCompMode_nMap, ConformalLinearMap.rightCompMode_nMap]
  refine (center ℛ).sub_mem ?_ (((center ℛ).restrictScalars ℤ).smul_mem (koszulSign i j) ?_)
  · refine (center ℛ).sum_mem fun u _ ↦ ((center ℛ).restrictScalars K).smul_mem _ ?_
    exact cderSigmaAt_nMap_center_mem_center ℛ σ hf_at (hg_cen (r - u + m)) u
  · refine (center ℛ).sum_mem fun u _ ↦ ((center ℛ).restrictScalars K).smul_mem _ ?_
    exact cderSigmaAt_nMap_center_mem_center ℛ σ hg_at (hf_cen u) (r - u + m)

private theorem cderSigmaSubmodule_decomp_mem_center_of_hom {σ : ConformalAut K ℛ} {k : ZMod 2}
    {a : R} (ha : a ∈ ℛ k) {f : ConformalLinearMap K ℛ ℛ} (hf : f ∈ cderSigmaSubmodule ℛ σ)
    (hf_cen : ∀ m : ℕ, f.nMap m a ∈ center ℛ) :
    ∃ f₀ ∈ cderSigmaAtSubmodule ℛ σ 0, ∃ f₁ ∈ cderSigmaAtSubmodule ℛ σ 1,
      f = f₀ + f₁ ∧ (∀ m : ℕ, f₀.nMap m a ∈ center ℛ) ∧ (∀ m : ℕ, f₁.nMap m a ∈ center ℛ) := by
  have hsup : f ∈ cderSigmaAtSubmodule ℛ σ 0 ⊔ cderSigmaAtSubmodule ℛ σ 1 := hf
  rw [Submodule.mem_sup] at hsup
  obtain ⟨f₀, hf₀, f₁, hf₁, rfl⟩ := hsup
  refine ⟨f₀, hf₀, f₁, hf₁, rfl, fun m ↦ ?_, fun m ↦ ?_⟩
  · have hm0 : f₀.nMap m a ∈ ℛ (k + 0) := hf₀.1 m ha
    have hm1 : f₁.nMap m a ∈ ℛ (k + 1) := hf₁.1 m ha
    have hp := proj_mem_center ℛ (hf_cen m) (k + 0)
    have hne : k + 1 ≠ k + 0 := by rcases eq_zero_or_eq_one k with rfl | rfl <;> decide
    rwa [ConformalLinearMap.add_nMap, map_add, proj_of_mem_same ℛ hm0,
      proj_of_mem_ne ℛ hm1 hne, add_zero] at hp
  · have hm0 : f₀.nMap m a ∈ ℛ (k + 0) := hf₀.1 m ha
    have hm1 : f₁.nMap m a ∈ ℛ (k + 1) := hf₁.1 m ha
    have hp := proj_mem_center ℛ (hf_cen m) (k + 1)
    have hne : k + 0 ≠ k + 1 := by rcases eq_zero_or_eq_one k with rfl | rfl <;> decide
    rwa [ConformalLinearMap.add_nMap, map_add, proj_of_mem_ne ℛ hm0 hne,
      proj_of_mem_same ℛ hm1, zero_add] at hp

/-- **Proposition 4.4 (general homogeneous-input bracket center-vanishing)**:
When `a ∈ ℛ k` is homogeneous, for arbitrary (possibly inhomogeneous)
`f, g ∈ ker(φ_a^σ)` and any `r m : ℕ`, `[f_{(r)} g]_{(m)}(a) ∈ Z(R)`. -/
theorem prop_4_4_ker_closed_of_mem_grading {k : ZMod 2} {a : R} (ha : a ∈ ℛ k)
    (σ : ConformalAut K ℛ) {f g : cderSigmaSubmodule ℛ σ}
    (hf : f ∈ LinearMap.ker (phiMap ℛ a σ)) (hg : g ∈ LinearMap.ker (phiMap ℛ a σ))
    (r m : ℕ) :
    (ConformalLinearMap.gcBracketMode ℛ f.1 g.1 r).nMap m a ∈ center ℛ := by
  rw [prop_4_4_mem_ker_phiMap] at hf hg
  obtain ⟨f₀, hf₀, f₁, hf₁, hfeq, hf₀c, hf₁c⟩ :=
    cderSigmaSubmodule_decomp_mem_center_of_hom ℛ ha f.2 hf
  obtain ⟨g₀, hg₀, g₁, hg₁, hgeq, hg₀c, hg₁c⟩ :=
    cderSigmaSubmodule_decomp_mem_center_of_hom ℛ ha g.2 hg
  rw [hfeq, hgeq, gcBracketMode_add_left, gcBracketMode_add_right, gcBracketMode_add_right]
  simp only [ConformalLinearMap.add_nMap]
  have hmem : ∀ {i j : ZMod 2} {u v : ConformalLinearMap K ℛ ℛ},
      u ∈ cderSigmaAtSubmodule ℛ σ i → v ∈ cderSigmaAtSubmodule ℛ σ j →
      (∀ p : ℕ, u.nMap p a ∈ center ℛ) → (∀ p : ℕ, v.nMap p a ∈ center ℛ) →
      (ConformalLinearMap.gcBracketMode ℛ u v r).nMap m a ∈ center ℛ :=
    fun {i j u v} hu hv huc hvc ↦
      prop_4_4_ker_closed ℛ a σ (by
        rcases eq_zero_or_eq_one i with rfl | rfl
        · exact Submodule.mem_sup_left hu
        · exact Submodule.mem_sup_right hu)
        (by
          rcases eq_zero_or_eq_one j with rfl | rfl
          · exact Submodule.mem_sup_left hv
          · exact Submodule.mem_sup_right hv)
        hu.1 hv.1 huc hvc r m
  exact (center ℛ).add_mem
    ((center ℛ).add_mem (hmem hf₀ hg₀ hf₀c hg₀c) (hmem hf₀ hg₁ hf₀c hg₁c))
    ((center ℛ).add_mem (hmem hf₁ hg₀ hf₁c hg₀c) (hmem hf₁ hg₁ hf₁c hg₁c))

/-- When `σ = 1`, `CDer_1(R) = CDer(R)` is closed under every mode `gcBracketMode ℛ · · r`. -/
theorem prop_4_4_bracket_mem_one {f g : cderSigmaSubmodule ℛ 1} (r : ℕ) :
    ConformalLinearMap.gcBracketMode ℛ f.1 g.1 r ∈ cderSigmaSubmodule ℛ 1 :=
  (cor_2_5_closed_of_subset_cder ℛ (σ := 1) (by simp)
    (fun _ _ ↦ by ext n x; simp)
    (le_of_eq (cderSigmaSubmodule_one_eq_cder ℛ).symm) f.2 g.2 r).1

/-- **Proposition 4.4 (subalgebra closure at `σ = 1`)**:
When `σ = 1` and `a ∈ ℛ k` is homogeneous, `ker(φ_a^1)` is closed under every bracket mode
`gcBracketMode ℛ · · r` inside `cderSigmaSubmodule ℛ 1` (whereas for general `σ`, even
involutive `σ`, `ker(φ_a^σ)` need not be closed under `[-_λ -]`). -/
theorem prop_4_4_ker_subalgebra_of_one {k : ZMod 2} {a : R} (ha : a ∈ ℛ k)
    {f g : cderSigmaSubmodule ℛ 1}
    (hf : f ∈ LinearMap.ker (phiMap ℛ a 1)) (hg : g ∈ LinearMap.ker (phiMap ℛ a 1))
    (r : ℕ) :
    (⟨ConformalLinearMap.gcBracketMode ℛ f.1 g.1 r,
        prop_4_4_bracket_mem_one ℛ r⟩ : cderSigmaSubmodule ℛ 1) ∈
      LinearMap.ker (phiMap ℛ a 1) :=
  (prop_4_4_mem_ker_phiMap ℛ a 1 _).mpr fun m ↦
    prop_4_4_ker_closed_of_mem_grading ℛ ha 1 hf hg r m

end Prop44

/-! ### Corollary 4.5 -/

section Cor45

variable {K R : Type*} [Field K] [CharZero K] [AddCommGroup R] [Module K R]
  [Module K[X] R] [IsScalarTower K K[X] R]
  (ℛ : ZMod 2 → Submodule K R) [DirectSum.Decomposition ℛ] [LieConformalSuperalgebra K ℛ]

/-- Equivalence between `d.evalLambda a₀ ≠ 0` and `∃ m, d.nMap m a₀ ≠ 0`. -/
theorem cor_4_5_evalLambda_ne_zero_iff (σ : ConformalAut K ℛ) (a₀ : R) :
    (∀ d ∈ cderSigmaSubmodule ℛ σ, d ≠ 0 → d.evalLambda a₀ ≠ 0) ↔
      (∀ d ∈ cderSigmaSubmodule ℛ σ, d ≠ 0 → ∃ m : ℕ, d.nMap m a₀ ≠ 0) := by
  refine ⟨fun h d hd hne ↦ ?_, fun h d hd hne ↦ ?_⟩
  · by_contra! hall
    apply h d hd hne
    ext m
    simp [ConformalLinearMap.evalLambda_apply, hall m]
  · obtain ⟨m, hm⟩ := h d hd hne
    intro hev
    have h0 := DFunLike.congr_fun hev m
    simp only [ConformalLinearMap.evalLambda_apply, Finsupp.coe_zero, Pi.zero_apply,
      smul_eq_zero, inv_eq_zero, Nat.cast_eq_zero, Nat.factorial_ne_zero, false_or] at h0
    exact hm h0

/-- **Corollary 4.5 (injectivity of `φ_{a₀}^σ`)**:
If `Z(R) = ⊥` and `d_λ(a₀) ≠ 0` for every nonzero `d ∈ CDer_σ(R)`, then `φ_{a₀}^σ` is injective. -/
theorem cor_4_5_phiMap_injective (σ : ConformalAut K ℛ) (hz : center ℛ = ⊥) {a₀ : R}
    (ha₀ : ∀ d ∈ cderSigmaSubmodule ℛ σ, d ≠ 0 → d.evalLambda a₀ ≠ 0) :
    Function.Injective (phiMap ℛ a₀ σ) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro d hd
  rw [prop_4_4_mem_ker_phiMap] at hd
  by_contra hne
  have hd1_ne : d.1 ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
  apply ha₀ d.1 d.2 hd1_ne
  ext m
  have hm := hd m
  rw [hz, Submodule.mem_bot] at hm
  simp [ConformalLinearMap.evalLambda_apply, hm]

/-- **Corollary 4.5 (sharp rank bound into `ad(R)[λ]`)**:
When `Z(R) = ⊥` and `d_λ(a₀) ≠ 0` for every nonzero `d ∈ CDer_σ(R)`, the `K[X]`-linear map
`φ_{a₀}^σ : CDer_σ(R) →ₗ[K[X]] AdConfPoly ℛ` (`ad(R)[λ]`) is injective, giving
`Module.rank K[X] (cderSigmaSubmodule ℛ σ) ≤ Module.rank K[X] (AdConfPoly ℛ)`. -/
theorem cor_4_5_rank_le_adConfPoly
    (σ : ConformalAut K ℛ) (hz : center ℛ = ⊥) {a₀ : R}
    (ha₀ : ∀ d ∈ cderSigmaSubmodule ℛ σ, d ≠ 0 → d.evalLambda a₀ ≠ 0) :
    Module.rank K[X] (cderSigmaSubmodule ℛ σ) ≤ Module.rank K[X] (AdConfPoly ℛ) :=
  LinearMap.rank_le_of_injective (phiMap ℛ a₀ σ) (cor_4_5_phiMap_injective ℛ σ hz ha₀)

/-- **Corollary 4.5 (rank bound from a `K[X]`-linear embedding into `ad(R)`)**:
When `Z(R) = ⊥`, `adHom ℛ : R ≃ₗ[K[X]] LinearMap.range (adHom ℛ)` is an isomorphism of
`K[X]`-modules, so any `K[X]`-submodule `M` of `CDer_σ(R)` admitting an injective `K[X]`-linear map
`ψ : M →ₗ[K[X]] LinearMap.range (adHom ℛ)` embeds `K[X]`-linearly into `R` and satisfies
`Module.rank K[X] M ≤ Module.rank K[X] R`. -/
theorem cor_4_5_rank_le_of_linearMap
    (σ : ConformalAut K ℛ) (hz : center ℛ = ⊥)
    (M : Submodule K[X] (cderSigmaSubmodule ℛ σ))
    (ψ : M →ₗ[K[X]] LinearMap.range (adHom ℛ)) (hψ : Function.Injective ψ) :
    Module.rank K[X] M ≤ Module.rank K[X] R := by
  have had_inj : Function.Injective (adHom ℛ) := by
    rw [← LinearMap.ker_eq_bot, ker_adHom, hz]
  let e : R ≃ₗ[K[X]] LinearMap.range (adHom ℛ) := LinearEquiv.ofInjective (adHom ℛ) had_inj
  let emb : M →ₗ[K[X]] R := e.symm.toLinearMap.comp ψ
  have hemb_inj : Function.Injective emb := e.symm.injective.comp hψ
  exact LinearMap.rank_le_of_injective emb hemb_inj

end Cor45

end

end Papers.arxiv_2105_09292
