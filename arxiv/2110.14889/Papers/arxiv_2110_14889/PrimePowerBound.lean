module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manik Dhar, "The Kakeya Set Conjecture for
   $\mathbb{Z}/N\mathbb{Z}$ for general $N$", arXiv:2110.14889,
   https://arxiv.org/abs/2110.14889, DOI: https://doi.org/10.19086/aic.2024.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2110_14889.CrankKronecker
public import Papers.arxiv_2110_14889.CyclotomicReduction
public import Papers.arxiv_2110_14889.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Papers.arxiv_2110_14889.HasseDecoding
import Papers.arxiv_2110_14889.VandermondeRank

/-!
# Prime-Power Kakeya Bounds over $\mathbb{Z}/p^k\mathbb{Z}$

Formalizes Section 4 (`\label{sec:pkBd}`), Theorem 1.8 prime-power part (`\label{thm:Smain}`),
Theorem 1.6 (`\label{power}`), and Theorem 1.7 (`\label{power2}`) of Manik Dhar,
*"The Kakeya Set Conjecture for $\mathbb{Z}/N\mathbb{Z}$ for general $N$"* (`arXiv:2110.14889v3`),
under standard Lean axioms:

- Lifted directions `liftedDirs` in $(\mathbb{Z}/p^\ell\mathbb{Z})^n$ reducing modulo $p^k$ to a
  subset $D \subseteq \mathbb{P}(\mathbb{Z}/p^k\mathbb{Z})^{n-1}$.
- Random rotation lower bound (`liftedDirs_gl_rotation_rank_ge`,
  `liftedDirs_gl_rotation_rank_ge_realBinom`, `liftedDirs_gl_rotation_rank_ell_one_ge`,
  `liftedDirs_gl_rotation_counterexample`, Lemma 4.1) via double counting over
  $\mathrm{GL}_n(\mathbb{Z}/p^k\mathbb{Z})$.
- Rich-line rank upper bound (`primePow_rich_rank_le`, Lemma 4.3) via Hasse decoding along
  $m$-rich lines and `crank` monotonicity.
- Prime-power $(m, \varepsilon)$-Kakeya bounds (`card_isMEpsKakeya_primePow_ge`,
  `card_isMEpsKakeya_primePow_ge_of_gt`, Theorem 1.8) and recovery of Arsovski's prime-power
  bounds (`card_isKakeya_primePow_arsovski_ge`, Theorem 1.6; `card_isMEpsKakeya_arsovski_ge`,
  Theorem 1.7).

## Main declarations

- `liftedDirs`, `mem_liftedDirs_iff`
- `liftedDirs_gl_rotation_rank_ge`, `liftedDirs_gl_rotation_rank_ge_realBinom`,
  `liftedDirs_gl_rotation_rank_ell_one_ge`, `liftedDirs_gl_rotation_counterexample`
- `primePow_rich_rank_le`
- `card_isMEpsKakeya_primePow_ge`, `card_isMEpsKakeya_primePow_ge_of_gt`
- `card_isKakeya_primePow_arsovski_ge`, `card_isMEpsKakeya_arsovski_ge`,
  `primePower_kakeya_nondegenerate_witness`

## Source correspondence

- Lemma 4.1 (`\label{fm:rdRo}`, `body.tex:445-448`): `liftedDirs_gl_rotation_rank_ge`,
  `liftedDirs_gl_rotation_rank_ge_realBinom`, `liftedDirs_gl_rotation_rank_ell_one_ge`,
  `liftedDirs_gl_rotation_counterexample`
- Lemma 4.3 (`\label{fm:rkBd}`, `body.tex:466-492`): `primePow_rich_rank_le`
- Theorem 1.8 prime-power part (`\label{thm:Smain}`, `body.tex:62-67`, `497-520`):
  `card_isMEpsKakeya_primePow_ge`, `card_isMEpsKakeya_primePow_ge_of_gt`
- Theorem 1.6 (`\label{power}`, `body.tex:44-47`): `card_isKakeya_primePow_arsovski_ge`
- Theorem 1.7 (`\label{power2}`, `body.tex:51-55`): `card_isMEpsKakeya_arsovski_ge`

## Formalization Notes

In `arXiv:2110.14889v3`, Lemma 4.1 (`body.tex:445-448`) inherits the unstated $\ell \ge 2$
restriction from Lemma 3.6: at $\ell = 1, k = 1, n = 1, \varepsilon = 1$, for every prime $p$ and
every $W \in \mathrm{GL}_1(\mathbb{Z}/p\mathbb{Z})$, the $\mathbb{F}_p$-rank of
$M_{p, 1}(D'_W)$ is at most $p < p + 1 = \lceil \binom{p \cdot 1^{-1} + 1}{1} \rceil$
(`liftedDirs_gl_rotation_counterexample`). The sharp $\ell = 1$ bound is
$\varepsilon \binom{p - 1 + n}{n}$ (`liftedDirs_gl_rotation_rank_ell_one_ge`), and the literal
binomial bound holds for all $\ell \ge 2$ (`liftedDirs_gl_rotation_rank_ge`,
`liftedDirs_gl_rotation_rank_ge_realBinom`).
-/

public section

namespace Papers.arxiv_2110_14889

open Finset Matrix Polynomial
open scoped Papers.arxiv_2110_14889

section LiftedDirections

/-- The set $D' = \{u' \in (\mathbb{Z}/p^\ell\mathbb{Z})^n \mid u' \bmod p^k \in D\}$ of lifted
directions whose modulo-$p^k$ reduction is unimodular and represents a direction in $D$. -/
noncomputable def liftedDirs (p k ℓ n : ℕ) [hp : Fact p.Prime] (_hk : 1 ≤ k) (hkℓ : k ≤ ℓ)
    (D : Finset (ProjectiveSpaceZMod (p ^ k) n)) : Finset (Fin n → ZMod (p ^ ℓ)) :=
  let _ : NeZero (p ^ ℓ) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.out.pos)⟩
  @Finset.filter (Fin n → ZMod (p ^ ℓ))
    (fun u' ↦ ∃ h : IsUnimodular (p ^ k) n
      (fun i ↦ ZMod.castHom (pow_dvd_pow p hkℓ) (ZMod (p ^ k)) (u' i)),
      ProjectiveSpaceZMod.mk _ h ∈ D)
    (Classical.decPred _) Finset.univ

@[simp]
theorem mem_liftedDirs_iff {p k ℓ n : ℕ} [hp : Fact p.Prime] {hk : 1 ≤ k} {hkℓ : k ≤ ℓ}
    {D : Finset (ProjectiveSpaceZMod (p ^ k) n)} {u' : Fin n → ZMod (p ^ ℓ)} :
    u' ∈ liftedDirs p k ℓ n hk hkℓ D ↔
      ∃ h : IsUnimodular (p ^ k) n
        (fun i ↦ ZMod.castHom (pow_dvd_pow p hkℓ) (ZMod (p ^ k)) (u' i)),
        ProjectiveSpaceZMod.mk _ h ∈ D := by
  simp only [liftedDirs, Finset.mem_filter, Finset.mem_univ, true_and]

end LiftedDirections

section RandomRotationLemma

private lemma rank_le_of_row_map {F m₁ m₂ k : Type*} [Field F] [Finite m₂] [Fintype k]
    (M₁ : Matrix m₁ k F) (M₂ : Matrix m₂ k F)
    (V : Finset m₁) (hV : LinearIndependent F (fun r : V ↦ M₁.row r.1))
    (φ : V → m₂) (hφ_row : ∀ r : V, M₂.row (φ r) = M₁.row r.1) :
    V.card ≤ M₂.rank := by
  classical
  cases nonempty_fintype m₂
  have hli : LinearIndependent F (fun r : V ↦ M₂.row (φ r)) := by
    have hfn : (fun r : V ↦ M₂.row (φ r)) = fun r : V ↦ M₁.row r.1 := funext hφ_row
    rwa [hfn]
  have hspan : Submodule.span F (Set.range fun r : V ↦ M₂.row (φ r)) ≤
      Submodule.span F (Set.range M₂.row) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    exact Submodule.subset_span ⟨φ r, rfl⟩
  rw [Matrix.rank_eq_finrank_span_row]
  calc
    V.card = Fintype.card V := (Fintype.card_coe V).symm
    _ = Module.finrank F (Submodule.span F (Set.range fun r : V ↦ M₂.row (φ r))) :=
          (finrank_span_eq_card hli).symm
    _ ≤ Module.finrank F (Submodule.span F (Set.range M₂.row)) := Submodule.finrank_mono hspan

private lemma glAct_inv_fiber_card {p k n : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k)
    [Fintype (Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ k)))]
    (d₀ d : ProjectiveSpaceZMod (p ^ k) n) :
    (Finset.univ.filter fun W : Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ k)) ↦
        ProjectiveSpaceZMod.glAct W⁻¹ d₀ = d).card =
      (Finset.univ.filter fun W : Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ k)) ↦
        ProjectiveSpaceZMod.glAct W⁻¹ d₀ = d₀).card := by
  obtain ⟨W_d, hW_d⟩ := ProjectiveSpaceZMod.glAct_primePow_transitive hp.out hk d₀ d
  refine Finset.card_bij (fun W _ ↦ W * W_d) ?_ ?_ ?_
  · intro W hW
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
    rw [_root_.mul_inv_rev, ProjectiveSpaceZMod.glAct_mul, hW, ← hW_d,
      ← ProjectiveSpaceZMod.glAct_mul, inv_mul_cancel, ProjectiveSpaceZMod.glAct_one]
  · intro W₁ _ W₂ _ h
    exact mul_right_cancel h
  · intro W' hW'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW'
    refine ⟨W' * W_d⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp [mul_assoc]⟩
    rw [_root_.mul_inv_rev, inv_inv, ProjectiveSpaceZMod.glAct_mul, hW', hW_d]

private lemma card_glAct_mem_image {p k n : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k)
    [NeZero (p ^ k)] [Fintype (Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ k)))]
    (D : Finset (ProjectiveSpaceZMod (p ^ k) n)) (d₀ : ProjectiveSpaceZMod (p ^ k) n) :
    Fintype.card (ProjectiveSpaceZMod (p ^ k) n) *
        (Finset.univ.filter fun W : Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ k)) ↦
          d₀ ∈ D.image (ProjectiveSpaceZMod.glAct W)).card =
      D.card * Fintype.card (Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ k))) := by
  classical
  let G := Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ k))
  let c₀ : ℕ := (Finset.univ.filter fun W : G ↦ ProjectiveSpaceZMod.glAct W⁻¹ d₀ = d₀).card
  have hmem_iff : ∀ W : G,
      d₀ ∈ D.image (ProjectiveSpaceZMod.glAct W) ↔
        ProjectiveSpaceZMod.glAct W⁻¹ d₀ ∈ D := by
    intro W
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨d, hd, rfl⟩
      rwa [← ProjectiveSpaceZMod.glAct_mul, inv_mul_cancel, ProjectiveSpaceZMod.glAct_one]
    · intro hinv
      refine ⟨ProjectiveSpaceZMod.glAct W⁻¹ d₀, hinv, ?_⟩
      rw [← ProjectiveSpaceZMod.glAct_mul, mul_inv_cancel, ProjectiveSpaceZMod.glAct_one]
  have hsplit : ∀ s : Finset (ProjectiveSpaceZMod (p ^ k) n),
      (Finset.univ.filter fun W : G ↦ ProjectiveSpaceZMod.glAct W⁻¹ d₀ ∈ s).card =
        s.card * c₀ := by
    intro s
    have hbi : Finset.univ.filter (fun W : G ↦ ProjectiveSpaceZMod.glAct W⁻¹ d₀ ∈ s) =
        s.biUnion fun d ↦
          Finset.univ.filter fun W : G ↦ ProjectiveSpaceZMod.glAct W⁻¹ d₀ = d := by
      ext W
      simp [Finset.mem_biUnion]
    rw [hbi, Finset.card_biUnion]
    · calc
        ∑ d ∈ s, (Finset.univ.filter fun W : G ↦ ProjectiveSpaceZMod.glAct W⁻¹ d₀ = d).card
          = ∑ _d ∈ s, c₀ := Finset.sum_congr rfl fun d _ ↦ glAct_inv_fiber_card hk d₀ d
        _ = s.card * c₀ := by rw [Finset.sum_const, smul_eq_mul]
    · intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro W h₁ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact hne (h₁.symm.trans h₂)
  have hfilter_eq :
      (Finset.univ.filter fun W : G ↦ d₀ ∈ D.image (ProjectiveSpaceZMod.glAct W)) =
        Finset.univ.filter fun W : G ↦ ProjectiveSpaceZMod.glAct W⁻¹ d₀ ∈ D := by
    ext W
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hmem_iff W
  have hG : Fintype.card G = Fintype.card (ProjectiveSpaceZMod (p ^ k) n) * c₀ := by
    have huniv : (Finset.univ.filter fun W : G ↦
        ProjectiveSpaceZMod.glAct W⁻¹ d₀ ∈
          (Finset.univ : Finset (ProjectiveSpaceZMod (p ^ k) n))) =
        Finset.univ := by
      ext W; simp
    have hs := hsplit Finset.univ
    rw [huniv, Finset.card_univ, Finset.card_univ] at hs
    exact hs
  rw [hfilter_eq, hsplit D, hG]
  ring

private lemma liftedDirs_gl_rotation_rank_ge_of_le {p k ℓ n R : ℕ} [hp : Fact p.Prime]
    (hk : 1 ≤ k) (hkℓ : k ≤ ℓ) (hn : 1 ≤ n) {ε : ℝ} (_hε : 0 ≤ ε)
    (D : Finset (ProjectiveSpaceZMod (p ^ k) n))
    (hD : ε * (Fintype.card (ProjectiveSpaceZMod (p ^ k) n) : ℝ) ≤ (D.card : ℝ))
    (hR : R ≤ polyRank (zPowSubOne (ZMod p) p ℓ) (vandermondeZModMat p ℓ n)) :
    ∃ W : Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ k)),
      ε * (R : ℝ) ≤
        (polyRank (zPowSubOne (ZMod p) p ℓ)
          (vandermondeZModSubmat p ℓ n
            (Subtype.val :
              liftedDirs p k ℓ n hk hkℓ (D.image (ProjectiveSpaceZMod.glAct W)) →
                (Fin n → ZMod (p ^ ℓ)))) : ℝ) := by
  classical
  have hℓ : 1 ≤ ℓ := le_trans hk hkℓ
  have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.out.pos
  have hpℓ1 : 1 ≤ p ^ ℓ := Nat.one_le_pow ℓ p hp.out.pos
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.out.pos)⟩
  have : NeZero (p ^ ℓ) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.out.pos)⟩
  let f := zPowSubOne (ZMod p) p ℓ
  let Mproj := vandermondeZModSubmat p ℓ n (ProjectiveSpaceZMod.rep (N := p ^ ℓ) (n := n))
  have hR_proj : R ≤ (coeffMatrix f Mproj).rank := by
    rwa [← polyRank_coeffMatrix, polyRank_vandermondeZMod_projective p ℓ n hℓ hn]
  obtain ⟨V₀, hV₀_card, hV₀_li⟩ := exists_finset_linearIndependent_rows (coeffMatrix f Mproj)
  have hV_sub : ∃ V ⊆ V₀, V.card = R := Finset.exists_subset_card_eq (hV₀_card.symm ▸ hR_proj)
  obtain ⟨V, hVV₀, hV_card⟩ := hV_sub
  have hV_li : LinearIndependent (ZMod p) (fun r : V ↦ (coeffMatrix f Mproj).row r.1) :=
    hV₀_li.comp (fun r : V ↦ ⟨r.1, hVV₀ r.2⟩)
      fun r₁ r₂ h ↦ Subtype.ext (congrArg (fun x : V₀ ↦ x.1) h)
  let G := Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ k))
  let castP : ProjectiveSpaceZMod (p ^ ℓ) n → ProjectiveSpaceZMod (p ^ k) n :=
    ProjectiveSpaceZMod.cast hpℓ1 hpk1 (pow_dvd_pow p hkℓ)
  let hit : G → Finset (Fin f.natDegree × ProjectiveSpaceZMod (p ^ ℓ) n) := fun W ↦
    V.filter fun r ↦ castP r.2 ∈ D.image (ProjectiveSpaceZMod.glAct W)
  have hhit_rank : ∀ W : G,
      (hit W).card ≤ polyRank f
        (vandermondeZModSubmat p ℓ n
          (Subtype.val :
            liftedDirs p k ℓ n hk hkℓ (D.image (ProjectiveSpaceZMod.glAct W)) →
              (Fin n → ZMod (p ^ ℓ)))) := by
    intro W
    let DW := liftedDirs p k ℓ n hk hkℓ (D.image (ProjectiveSpaceZMod.glAct W))
    let MW := vandermondeZModSubmat p ℓ n (Subtype.val : DW → (Fin n → ZMod (p ^ ℓ)))
    have hmem_DW : ∀ r ∈ hit W, r.2.rep ∈ DW := by
      intro r hr
      have hcast_mem : castP r.2 ∈ D.image (ProjectiveSpaceZMod.glAct W) :=
        (Finset.mem_filter.mp hr).2
      rw [mem_liftedDirs_iff]
      refine ⟨r.2.rep_isUnimodular.cast hpℓ1 hpk1 (pow_dvd_pow p hkℓ), ?_⟩
      have hcast_eq : ProjectiveSpaceZMod.mk
          (fun i ↦ ZMod.castHom (pow_dvd_pow p hkℓ) (ZMod (p ^ k)) (r.2.rep i))
          (r.2.rep_isUnimodular.cast hpℓ1 hpk1 (pow_dvd_pow p hkℓ)) = castP r.2 := by
        dsimp only [castP]
        conv_rhs => rw [← ProjectiveSpaceZMod.mk_rep r.2, ProjectiveSpaceZMod.cast_mk]
      rwa [hcast_eq]
    have hsub_li : LinearIndependent (ZMod p) (fun r : hit W ↦ (coeffMatrix f Mproj).row r.1) :=
      hV_li.comp (fun r : hit W ↦ ⟨r.1, (Finset.mem_filter.mp r.2).1⟩)
        fun r₁ r₂ h ↦ Subtype.ext (congrArg (fun x : V ↦ x.1) h)
    let φ : hit W → Fin f.natDegree × DW := fun r ↦ ⟨r.1.1, ⟨r.1.2.rep, hmem_DW r.1 r.2⟩⟩
    have hφ_row : ∀ r : hit W, (coeffMatrix f MW).row (φ r) = (coeffMatrix f Mproj).row r.1 := by
      rintro ⟨⟨deg, d⟩, hr⟩
      ext v
      simp only [φ, Matrix.row_apply, coeffMatrix_apply, MW, Mproj, vandermondeZModSubmat_apply]
    rw [polyRank_coeffMatrix]
    exact rank_le_of_row_map (coeffMatrix f Mproj) (coeffMatrix f MW)
      (hit W) hsub_li φ hφ_row
  have hsum_swap : ∑ W : G, (hit W).card =
      ∑ r ∈ V, (Finset.univ.filter fun W : G ↦
        castP r.2 ∈ D.image (ProjectiveSpaceZMod.glAct W)).card := by
    simp only [hit, Finset.card_filter]
    rw [Finset.sum_comm]
  have hG_ne : (Finset.univ : Finset G).Nonempty := ⟨1, Finset.mem_univ 1⟩
  obtain ⟨W₀, _, hW₀_max⟩ := Finset.exists_max_image Finset.univ (fun W : G ↦ (hit W).card) hG_ne
  let Pcard := Fintype.card (ProjectiveSpaceZMod (p ^ k) n)
  have hP_pos : 0 < Pcard := by
    obtain ⟨d⟩ := ProjectiveSpaceZMod.nonempty_of_pos hpk1 hn
    exact Fintype.card_pos_iff.mpr ⟨d⟩
  have hG_pos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  have hmul_sum : Pcard * ∑ W : G, (hit W).card = (R * D.card) * Fintype.card G := by
    rw [hsum_swap, Finset.mul_sum]
    calc
      ∑ r ∈ V, Pcard * (Finset.univ.filter fun W : G ↦
          castP r.2 ∈ D.image (ProjectiveSpaceZMod.glAct W)).card
        = ∑ _r ∈ V, D.card * Fintype.card G :=
            Finset.sum_congr rfl fun r _ ↦ card_glAct_mem_image hk D (castP r.2)
      _ = V.card * (D.card * Fintype.card G) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (R * D.card) * Fintype.card G := by rw [hV_card, mul_assoc]
  have hsum_le : ∑ W : G, (hit W).card ≤ Fintype.card G * (hit W₀).card := by
    calc
      ∑ W : G, (hit W).card ≤ ∑ _W ∈ (Finset.univ : Finset G), (hit W₀).card :=
          Finset.sum_le_sum fun W hW ↦ hW₀_max W hW
      _ = Fintype.card G * (hit W₀).card := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hnat_mul : (R * D.card) * Fintype.card G ≤ (Pcard * (hit W₀).card) * Fintype.card G := by
    rw [← hmul_sum]
    calc
      Pcard * ∑ W : G, (hit W).card ≤ Pcard * (Fintype.card G * (hit W₀).card) :=
          Nat.mul_le_mul_left Pcard hsum_le
      _ = (Pcard * (hit W₀).card) * Fintype.card G := by ring
  have hnat : R * D.card ≤ Pcard * (hit W₀).card := Nat.le_of_mul_le_mul_right hnat_mul hG_pos
  have hnat_real : (R : ℝ) * (D.card : ℝ) ≤ (Pcard : ℝ) * ((hit W₀).card : ℝ) := by
    exact_mod_cast hnat
  have hP_real_pos : (0 : ℝ) < (Pcard : ℝ) := by exact_mod_cast hP_pos
  have hε_mul : (Pcard : ℝ) * (ε * (R : ℝ)) ≤ (Pcard : ℝ) * ((hit W₀).card : ℝ) := by
    calc
      (Pcard : ℝ) * (ε * (R : ℝ)) = (R : ℝ) * (ε * (Pcard : ℝ)) := by ring
      _ ≤ (R : ℝ) * (D.card : ℝ) := mul_le_mul_of_nonneg_left hD (by positivity)
      _ ≤ (Pcard : ℝ) * ((hit W₀).card : ℝ) := hnat_real
  have hε_hit : ε * (R : ℝ) ≤ ((hit W₀).card : ℝ) := le_of_mul_le_mul_left hε_mul hP_real_pos
  have hrank_real : ((hit W₀).card : ℝ) ≤
      (polyRank f
        (vandermondeZModSubmat p ℓ n
          (Subtype.val :
            liftedDirs p k ℓ n hk hkℓ (D.image (ProjectiveSpaceZMod.glAct W₀)) →
              (Fin n → ZMod (p ^ ℓ)))) : ℝ) := by
    exact_mod_cast hhit_rank W₀
  exact ⟨W₀, hε_hit.trans hrank_real⟩

/-- Lemma 4.1 (`\label{fm:rdRo}`, `body.tex:426-429`) for $\ell \ge 2$ with integer binomial
bound: if $D \subseteq \mathbb{P}(\mathbb{Z}/p^k\mathbb{Z})^{n-1}$ has size at least
$\varepsilon |\mathbb{P}(\mathbb{Z}/p^k\mathbb{Z})^{n-1}|$, then there exists
$W \in \mathrm{GL}_n(\mathbb{Z}/p^k\mathbb{Z})$ such that
$\mathrm{rank}_{\mathbb{F}_p} M_{p^\ell, n}(D'_W) \ge \varepsilon \binom{\lceil p^\ell / \ell
\rceil + n}{n}$. -/
theorem liftedDirs_gl_rotation_rank_ge {p k ℓ n : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k)
    (hkℓ : k ≤ ℓ) (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    (D : Finset (ProjectiveSpaceZMod (p ^ k) n))
    (hD : ε * (Fintype.card (ProjectiveSpaceZMod (p ^ k) n) : ℝ) ≤ (D.card : ℝ)) :
    ∃ W : Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ k)),
      ε * ((Nat.choose ((p ^ ℓ + ℓ - 1) / ℓ + n) n : ℕ) : ℝ) ≤
        (polyRank (zPowSubOne (ZMod p) p ℓ)
          (vandermondeZModSubmat p ℓ n
            (Subtype.val :
              liftedDirs p k ℓ n hk hkℓ (D.image (ProjectiveSpaceZMod.glAct W)) →
                (Fin n → ZMod (p ^ ℓ)))) : ℝ) :=
  liftedDirs_gl_rotation_rank_ge_of_le hk hkℓ hn hε D hD
    (polyRank_vandermondeZModMat_ge p ℓ n hℓ)

/-- Lemma 4.1 (`\label{fm:rdRo}`, `body.tex:426-429`) for $\ell \ge 2$ with real generalized
binomial ceiling bound $\varepsilon \lceil \binom{p^\ell \ell^{-1} + n}{n} \rceil$. -/
theorem liftedDirs_gl_rotation_rank_ge_realBinom {p k ℓ n : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k)
    (hkℓ : k ≤ ℓ) (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    (D : Finset (ProjectiveSpaceZMod (p ^ k) n))
    (hD : ε * (Fintype.card (ProjectiveSpaceZMod (p ^ k) n) : ℝ) ≤ (D.card : ℝ)) :
    ∃ W : Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ k)),
      ε * (Nat.ceil (∏ i ∈ Finset.range n,
          (((p : ℝ) ^ ℓ * (ℓ : ℝ)⁻¹ + (i + 1 : ℝ)) / (i + 1 : ℝ))) : ℝ) ≤
        (polyRank (zPowSubOne (ZMod p) p ℓ)
          (vandermondeZModSubmat p ℓ n
            (Subtype.val :
              liftedDirs p k ℓ n hk hkℓ (D.image (ProjectiveSpaceZMod.glAct W)) →
                (Fin n → ZMod (p ^ ℓ)))) : ℝ) :=
  liftedDirs_gl_rotation_rank_ge_of_le hk hkℓ hn hε D hD
    (polyRank_vandermondeZModMat_ge_realBinom p ℓ n hℓ)

/-- Sharp $\ell = 1$ version of Lemma 4.1 (`\label{fm:rdRo}`): for $k = \ell = 1$, there exists
$W \in \mathrm{GL}_n(\mathbb{Z}/p\mathbb{Z})$ such that
$\mathrm{rank}_{\mathbb{F}_p} M_{p, n}(D'_W) \ge \varepsilon \binom{p - 1 + n}{n}$. -/
theorem liftedDirs_gl_rotation_rank_ell_one_ge {p n : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 ≤ ε) (D : Finset (ProjectiveSpaceZMod (p ^ 1) n))
    (hD : ε * (Fintype.card (ProjectiveSpaceZMod (p ^ 1) n) : ℝ) ≤ (D.card : ℝ)) :
    ∃ W : Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ 1)),
      ε * ((Nat.choose (p - 1 + n) n : ℕ) : ℝ) ≤
        (polyRank (zPowSubOne (ZMod p) p 1)
          (vandermondeZModSubmat p 1 n
            (Subtype.val :
              liftedDirs p 1 1 n (le_refl 1) (le_refl 1) (D.image (ProjectiveSpaceZMod.glAct W)) →
                (Fin n → ZMod (p ^ 1)))) : ℝ) :=
  liftedDirs_gl_rotation_rank_ge_of_le (le_refl 1) (le_refl 1) hn hε D hD
    (polyRank_vandermondeZModMat_ell_one_ge p n)

/-- Counterexample refuting the literal $\ell = 1$ statement of Lemma 4.1 (`\label{fm:rdRo}`): at
$\ell = 1, k = 1, n = 1, \varepsilon = 1$, for every prime $p$ and every
$W \in \mathrm{GL}_1(\mathbb{Z}/p\mathbb{Z})$, the $\mathbb{F}_p$-rank of $M_{p, 1}(D'_W)$
is at most $p < p + 1 = \lceil \binom{p \cdot 1^{-1} + 1}{1} \rceil$. -/
theorem liftedDirs_gl_rotation_counterexample (p : ℕ) [hp : Fact p.Prime] :
    let D : Finset (ProjectiveSpaceZMod (p ^ 1) 1) := Finset.univ
    (1 : ℝ) * (Fintype.card (ProjectiveSpaceZMod (p ^ 1) 1) : ℝ) ≤ (D.card : ℝ) ∧
      ∀ W : Matrix.GeneralLinearGroup (Fin 1) (ZMod (p ^ 1)),
        polyRank (zPowSubOne (ZMod p) p 1)
          (vandermondeZModSubmat p 1 1
            (Subtype.val :
              liftedDirs p 1 1 1 (le_refl 1) (le_refl 1)
                (D.image (ProjectiveSpaceZMod.glAct W)) → (Fin 1 → ZMod (p ^ 1)))) ≤ p ∧
        (polyRank (zPowSubOne (ZMod p) p 1)
          (vandermondeZModSubmat p 1 1
            (Subtype.val :
              liftedDirs p 1 1 1 (le_refl 1) (le_refl 1)
                (D.image (ProjectiveSpaceZMod.glAct W)) → (Fin 1 → ZMod (p ^ 1)))) : ℝ) <
          (1 : ℝ) * (Nat.ceil (∏ i ∈ Finset.range 1,
            (((p : ℝ) ^ 1 * (1 : ℝ)⁻¹ + (i + 1 : ℝ)) / (i + 1 : ℝ))) : ℝ) := by
  classical
  have : NeZero (p ^ 1) := ⟨by simp [hp.out.ne_zero]⟩
  refine ⟨by simp, fun W ↦ ?_⟩
  have hle : polyRank (zPowSubOne (ZMod p) p 1)
      (vandermondeZModSubmat p 1 1
        (Subtype.val :
          liftedDirs p 1 1 1 (le_refl 1) (le_refl 1)
            (Finset.univ.image (ProjectiveSpaceZMod.glAct W)) → (Fin 1 → ZMod (p ^ 1)))) ≤ p := by
    rw [polyRank_coeffMatrix]
    refine (Matrix.rank_le_card_width _).trans_eq ?_
    simp
  have hceil : Nat.ceil (∏ i ∈ Finset.range 1,
      (((p : ℝ) ^ 1 * (1 : ℝ)⁻¹ + (i + 1 : ℝ)) / (i + 1 : ℝ))) = p + 1 := by
    have hprod : (∏ i ∈ Finset.range 1,
        (((p : ℝ) ^ 1 * (1 : ℝ)⁻¹ + (i + 1 : ℝ)) / (i + 1 : ℝ))) = ((p + 1 : ℕ) : ℝ) := by
      simp
    rw [hprod, Nat.ceil_natCast]
  refine ⟨hle, ?_⟩
  rw [hceil, one_mul]
  exact_mod_cast (Nat.lt_succ_of_le hle)

end RandomRotationLemma

section RichLineRankUpperBound

private lemma rank_le_card_of_rows_in_range {m k T F : Type*} [Field F] [Finite m] [Fintype k]
    [Fintype T] (M : Matrix m k F) (φ : T → (k → F))
    (hrows : ∀ i : m, M.row i = 0 ∨ ∃ t : T, M.row i = φ t) :
    M.rank ≤ Fintype.card T := by
  classical
  cases nonempty_fintype m
  rw [Matrix.rank_eq_finrank_span_row]
  have hsub : Submodule.span F (Set.range M.row) ≤ Submodule.span F (Set.range φ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    rcases hrows i with h0 | ⟨t, ht⟩
    · rw [h0]
      exact Submodule.zero_mem _
    · rw [ht]
      exact Submodule.subset_span ⟨t, rfl⟩
  calc
    Module.finrank F (Submodule.span F (Set.range M.row))
      ≤ Module.finrank F (Submodule.span F (Set.range φ)) := Submodule.finrank_mono hsub
    _ ≤ (Set.range φ).toFinset.card := finrank_span_le_card (Set.range φ)
    _ ≤ Fintype.card T := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le.trans_eq Finset.card_univ

private lemma crank_evalHasseTorusMat_le {p k ℓ n b : ℕ} [hp : Fact p.Prime] (hb : 1 ≤ b)
    {ι : Type*} [Finite ι] (S : Finset (Fin n → ZMod (p ^ k))) :
    crank (zPowSubOne (ZetaField p k) p ℓ)
        (fun _ : ι ↦ evalHasseTorusMat p k ℓ n b S) ≤
      S.card * Nat.choose (b + n - 1) n := by
  classical
  have : NeZero (p ^ ℓ) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.out.pos)⟩
  let f := zPowSubOne (ZetaField p k) p ℓ
  have hf_deg : 0 < f.natDegree := by
    rw [natDegree_zPowSubOne _ hp.out.pos ℓ]
    exact Nat.pow_pos hp.out.pos
  let fam : ι → Matrix (S × BoundedMultiIndex n b) (Fin n → ZMod (p ^ ℓ)) (TQRing p k ℓ) :=
    fun _ ↦ evalHasseTorusMat p k ℓ n b S
  let φ : S × BoundedMultiIndex n b → ((Fin n → ZMod (p ^ ℓ)) → ZetaField p k) :=
    fun (x, α) v ↦ evalHasseTorusRow p k ℓ n α.1 x.1 () v
  have hrows : ∀ r : Fin f.natDegree × (ι × (S × BoundedMultiIndex n b)),
      (coeffMatrix f (concatCols fam)).row r = 0 ∨
        ∃ t : S × BoundedMultiIndex n b, (coeffMatrix f (concatCols fam)).row r = φ t := by
    rintro ⟨deg, ⟨_, ⟨x, α⟩⟩⟩
    by_cases hdeg0 : deg.1 = 0
    · right
      refine ⟨(x, α), ?_⟩
      ext v
      simp only [Matrix.row_apply, coeffMatrix_apply, concatCols_apply, fam,
        evalHasseTorusMat_apply, φ]
      rw [polyRem_algebraMap_const hf_deg]
      simp [hdeg0]
    · left
      ext v
      simp only [Matrix.row_apply, coeffMatrix_apply, concatCols_apply, fam,
        evalHasseTorusMat_apply, Pi.zero_apply]
      rw [polyRem_algebraMap_const hf_deg]
      simp [hdeg0]
  rw [crank_def, polyRank_coeffMatrix]
  refine (rank_le_card_of_rows_in_range (coeffMatrix f (concatCols fam)) φ hrows).trans ?_
  rw [Fintype.card_prod, Fintype.card_coe, card_boundedMultiIndex n b hb]

private lemma ceilDiv_spec {A m : ℕ} (hA : 1 ≤ A) (hm : 1 ≤ m) :
    1 ≤ (A + m - 1) / m ∧ A ≤ m * ((A + m - 1) / m) ∧ m * ((A + m - 1) / m - 1) ≤ A := by
  have hb1 : 1 ≤ (A + m - 1) / m := by
    rw [Nat.le_div_iff_mul_le hm, one_mul]
    omega
  have hmb : A ≤ m * ((A + m - 1) / m) := by
    have hdiv := Nat.div_add_mod (A + m - 1) m
    have hmod := Nat.mod_lt (A + m - 1) hm
    omega
  have hmb_sub : m * ((A + m - 1) / m - 1) ≤ A := by
    have hmb_le : m * ((A + m - 1) / m) ≤ A + m - 1 := Nat.mul_div_le (A + m - 1) m
    have hb_eq : m * ((A + m - 1) / m - 1) + m = m * ((A + m - 1) / m) := by
      rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_right m hb1
    omega
  exact ⟨hb1, hmb, hmb_sub⟩

private lemma real_div_le_ceilDiv {A m : ℕ} (hA : 1 ≤ A) (hm : 1 ≤ m) :
    (A : ℝ) / (m : ℝ) ≤ (((A + m - 1) / m : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcast : (A : ℝ) ≤ (m : ℝ) * (((A + m - 1) / m : ℕ) : ℝ) := by
    exact_mod_cast (ceilDiv_spec hA hm).2.1
  rw [div_le_iff₀ hm_pos]
  linarith

/-- Lemma 4.3 (`\label{fm:rkBd}`, `body.tex:466-492`): if every direction $d \in D$ has an
$m$-rich line $L_d$ with respect to $S \subseteq (\mathbb{Z}/p^k\mathbb{Z})^n$, then
$\mathrm{rank}_{\mathbb{F}_p} M_{p^\ell, n}(D') \le$
$|S| \binom{\lceil p^\ell / m \rceil + n - 1}{n}$.
-/
theorem primePow_rich_rank_le {p k ℓ n m : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k) (hkℓ : k ≤ ℓ)
    (hm : 1 ≤ m) {S : Finset (Fin n → ZMod (p ^ k))}
    (D : Finset (ProjectiveSpaceZMod (p ^ k) n))
    (a : ProjectiveSpaceZMod (p ^ k) n → (Fin n → ZMod (p ^ k)))
    (hD : ∀ d ∈ D, IsRichLine (p ^ k) n m S (projectiveLine (a d) d)) :
    polyRank (zPowSubOne (ZMod p) p ℓ)
        (vandermondeZModSubmat p ℓ n
          (Subtype.val : liftedDirs p k ℓ n hk hkℓ D → (Fin n → ZMod (p ^ ℓ)))) ≤
      S.card * Nat.choose ((p ^ ℓ + m - 1) / m + n - 1) n := by
  classical
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.out.pos)⟩
  have : NeZero (p ^ ℓ) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.out.pos)⟩
  let b := (p ^ ℓ + m - 1) / m
  have hpℓ1 : 1 ≤ p ^ ℓ := Nat.one_le_pow ℓ p hp.out.pos
  obtain ⟨hb1, hmb, _⟩ := ceilDiv_spec hpℓ1 hm
  let DW := liftedDirs p k ℓ n hk hkℓ D
  have hdec : ∀ u' : DW,
      ∃ (C_pad : Matrix Unit (S × BoundedMultiIndex n b) (TQRing p k ℓ))
        (M_int : Matrix Unit (Fin n → ZMod (p ^ ℓ)) (TRing p k ℓ)),
        C_pad * evalHasseTorusMat p k ℓ n b S = M_int.map (tRingToTQ p k ℓ) ∧
        M_int.map (psiTRing p k ℓ hk) = vandermondeZModRow p ℓ n u'.1 := by
    intro u'
    obtain ⟨hu, hd⟩ := mem_liftedDirs_iff.mp u'.2
    let u : Fin n → ZMod (p ^ k) :=
      fun i ↦ ZMod.castHom (pow_dvd_pow p hkℓ) (ZMod (p ^ k)) (u'.1 i)
    let d := ProjectiveSpaceZMod.mk u hu
    let S_L := S ∩ projectiveLine (a d) d
    have hS_sub : S_L ⊆ affineLine (a d) u := by
      rw [← projectiveLine_mk (a d) u hu]
      exact Finset.inter_subset_right
    have hS_rich : p ^ ℓ ≤ S_L.card * b := by
      have hm_le : m ≤ S_L.card := (isRichLine_iff.mp (hD d hd))
      exact hmb.trans (Nat.mul_le_mul_right b hm_le)
    obtain ⟨C_sub, M_int, hCM, hMpsi⟩ :=
      exists_decoding_subset_row_matrix hk hkℓ b (a d) u hu u'.1 (fun _ ↦ rfl) S_L hS_sub hS_rich
    let C_pad : Matrix Unit (S × BoundedMultiIndex n b) (TQRing p k ℓ) :=
      Matrix.of fun r (x, α) ↦ if hx : x.1 ∈ S_L then C_sub r (⟨x.1, hx⟩, α) else 0
    refine ⟨C_pad, M_int, ?_, hMpsi⟩
    rw [← hCM]
    ext ⟨⟩ v
    let emb : S_L × BoundedMultiIndex n b ↪ S × BoundedMultiIndex n b :=
      { toFun := fun (x, α) ↦ (⟨x.1, Finset.inter_subset_left x.2⟩, α)
        inj' := fun p₁ p₂ h ↦ by
          have hx : p₁.1 = p₂.1 := Subtype.ext (congrArg (fun q ↦ q.1.1) h)
          exact Prod.ext hx (congrArg (fun q : S × BoundedMultiIndex n b ↦ q.2) h) }
    let fullFn : S × BoundedMultiIndex n b → TQRing p k ℓ :=
      fun p_idx ↦ C_pad () p_idx * evalHasseTorusMat p k ℓ n b S p_idx v
    change ∑ p_idx, fullFn p_idx =
      ∑ p_sub : S_L × BoundedMultiIndex n b,
        C_sub () p_sub * evalHasseTorusMat p k ℓ n b S_L p_sub v
    have hsub_sum : ∑ p_idx ∈ Finset.univ.map emb, fullFn p_idx =
        ∑ p_sub : S_L × BoundedMultiIndex n b,
          C_sub () p_sub * evalHasseTorusMat p k ℓ n b S_L p_sub v := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun ⟨x, α⟩ _ ↦ ?_
      have hemb : emb (x, α) = (⟨x.1, Finset.inter_subset_left x.2⟩, α) := rfl
      rw [hemb]
      simp only [fullFn, C_pad, Matrix.of_apply, evalHasseTorusMat_apply, x.2, ↓reduceDIte]
    rw [← hsub_sum]
    refine (Finset.sum_subset (Finset.subset_univ _) fun p_idx _ hnotmem ↦ ?_).symm
    rcases p_idx with ⟨x, α⟩
    have hx_not : x.1 ∉ S_L := fun hx ↦
      hnotmem (Finset.mem_map.mpr ⟨(⟨x.1, hx⟩, α), Finset.mem_univ _, rfl⟩)
    simp [fullFn, C_pad, hx_not]
  choose C_pad M_int hCM hMpsi using hdec
  have hcrank_eq :
      polyRank (zPowSubOne (ZMod p) p ℓ)
          (vandermondeZModSubmat p ℓ n (Subtype.val : DW → (Fin n → ZMod (p ^ ℓ)))) =
        crank (zPowSubOne (ZMod p) p ℓ) (fun u' : DW ↦ (M_int u').map (psiTRing p k ℓ hk)) := by
    let eR : (DW × Unit) ≃ DW := Equiv.prodPUnit DW
    have hconcat : concatCols (fun u' : DW ↦ (M_int u').map (psiTRing p k ℓ hk)) =
        (vandermondeZModSubmat p ℓ n (Subtype.val : DW → (Fin n → ZMod (p ^ ℓ)))).submatrix
          eR id := by
      ext ⟨u', r⟩ v
      simp only [concatCols_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq, eR,
        Equiv.prodPUnit_apply, vandermondeZModSubmat_apply]
      have := congrArg (fun M : Matrix Unit _ (TBar p ℓ) ↦ M r v) (hMpsi u')
      simpa [vandermondeZModRow_apply] using this
    have hcoeff :
        coeffMatrix (zPowSubOne (ZMod p) p ℓ)
            (concatCols (fun u' : DW ↦ (M_int u').map (psiTRing p k ℓ hk))) =
          Matrix.reindex (Equiv.prodCongr (Equiv.refl _) eR.symm) (Equiv.refl _)
            (coeffMatrix (zPowSubOne (ZMod p) p ℓ)
              (vandermondeZModSubmat p ℓ n (Subtype.val : DW → (Fin n → ZMod (p ^ ℓ))))) := by
      ext ⟨deg, ⟨u', r⟩⟩ v
      simp [hconcat, coeffMatrix_apply]
    rw [polyRank_coeffMatrix, crank_def, polyRank_coeffMatrix, hcoeff, Matrix.rank_reindex]
  have hfQ_deg : 0 < (zPowSubOne (ZetaField p k) p ℓ).natDegree := by
    rw [natDegree_zPowSubOne _ hp.out.pos ℓ]
    exact Nat.pow_pos hp.out.pos
  calc
    polyRank (zPowSubOne (ZMod p) p ℓ)
        (vandermondeZModSubmat p ℓ n (Subtype.val : DW → (Fin n → ZMod (p ^ ℓ))))
      = crank (zPowSubOne (ZMod p) p ℓ) (fun u' : DW ↦ (M_int u').map (psiTRing p k ℓ hk)) :=
          hcrank_eq
    _ ≤ crank (zPowSubOne (ZetaField p k) p ℓ)
          (fun u' : DW ↦ (M_int u').map (tRingToTQ p k ℓ)) := crank_psiTRing_le hk M_int
    _ = crank (zPowSubOne (ZetaField p k) p ℓ)
          (fun u' : DW ↦ C_pad u' * evalHasseTorusMat p k ℓ n b S) := by
          congr 1; funext u'; exact (hCM u').symm
    _ ≤ crank (zPowSubOne (ZetaField p k) p ℓ)
          (fun _ : DW ↦ evalHasseTorusMat p k ℓ n b S) :=
          crank_left_mul_le hfQ_deg C_pad (fun _ : DW ↦ evalHasseTorusMat p k ℓ n b S)
    _ ≤ S.card * Nat.choose (b + n - 1) n := crank_evalHasseTorusMat_le hb1 S

private lemma primePow_rich_rank_glImage_le {p k ℓ n m : ℕ} [hp : Fact p.Prime]
    (hk : 1 ≤ k) (hkℓ : k ≤ ℓ) (hm : 1 ≤ m) {S : Finset (Fin n → ZMod (p ^ k))}
    (W : Matrix.GeneralLinearGroup (Fin n) (ZMod (p ^ k))) :
    polyRank (zPowSubOne (ZMod p) p ℓ)
        (vandermondeZModSubmat p ℓ n
          (Subtype.val :
            liftedDirs p k ℓ n hk hkℓ
              ((richDirections (p ^ k) n m S).image (ProjectiveSpaceZMod.glAct W)) →
              (Fin n → ZMod (p ^ ℓ)))) ≤
      S.card * Nat.choose ((p ^ ℓ + m - 1) / m + n - 1) n := by
  classical
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.out.pos)⟩
  let S' := S.image W.val.mulVec
  have hinj : Function.Injective W.val.mulVec := by
    intro x y h
    calc
      x = (W⁻¹.val * W.val).mulVec x := by simp
      _ = W⁻¹.val.mulVec (W.val.mulVec x) := (Matrix.mulVec_mulVec x _ _).symm
      _ = W⁻¹.val.mulVec (W.val.mulVec y) := by rw [h]
      _ = (W⁻¹.val * W.val).mulVec y := Matrix.mulVec_mulVec y _ _
      _ = y := by simp
  have hS'_card : S'.card = S.card := Finset.card_image_of_injective S hinj
  have hDW_eq : (richDirections (p ^ k) n m S).image (ProjectiveSpaceZMod.glAct W) =
      richDirections (p ^ k) n m S' :=
    (richDirections_image_gl W S).symm
  have ha'_ex :
      ∀ d' ∈ (richDirections (p ^ k) n m S).image (ProjectiveSpaceZMod.glAct W),
        ∃ a' : Fin n → ZMod (p ^ k), IsRichLine (p ^ k) n m S' (projectiveLine a' d') := by
    intro d' hd'
    rw [hDW_eq, mem_richDirections_iff] at hd'
    exact hd'
  let a' : ProjectiveSpaceZMod (p ^ k) n → (Fin n → ZMod (p ^ k)) := fun d' ↦
    if hd' : d' ∈ (richDirections (p ^ k) n m S).image (ProjectiveSpaceZMod.glAct W) then
      (ha'_ex d' hd').choose
    else 0
  have ha' :
      ∀ d' ∈ (richDirections (p ^ k) n m S).image (ProjectiveSpaceZMod.glAct W),
        IsRichLine (p ^ k) n m S' (projectiveLine (a' d') d') := by
    intro d' hd'
    simp only [a', hd', ↓reduceDIte]
    exact (ha'_ex d' hd').choose_spec
  have hrich := primePow_rich_rank_le hk hkℓ hm
    ((richDirections (p ^ k) n m S).image (ProjectiveSpaceZMod.glAct W)) a' ha'
  rwa [hS'_card] at hrich

end RichLineRankUpperBound

section PrimePowerKakeyaBounds

private lemma real_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfa_ga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfa_ga
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      hs_nn (ha_nn.trans hfa_ga)

private lemma real_prod_eq_natCast_choose (M : ℕ) :
    ∀ n : ℕ, (∏ i ∈ Finset.range n, (((M : ℝ) + (i + 1 : ℝ)) / (i + 1 : ℝ))) =
      ((Nat.choose (M + n) n : ℕ) : ℝ) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have hnat : (M + (n + 1)).choose (n + 1) * (n + 1) = (M + n + 1) * (M + n).choose n := by
      simpa [add_assoc] using (Nat.add_one_mul_choose_eq (M + n) n).symm
    have hreal : (((M + (n + 1)).choose (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) =
        ((M : ℝ) + (n : ℝ) + 1) * (((M + n).choose n : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [mul_div_assoc', div_eq_iff hn_ne]
    linarith [hreal]

private lemma real_prod_add_eq_natCast_choose_sub (b n : ℕ) (hb : 1 ≤ b) :
    ((Nat.choose (b + n - 1) n : ℕ) : ℝ) =
      ∏ i ∈ Finset.range n, (((b : ℝ) + (i : ℝ)) / (i + 1 : ℝ)) := by
  have hsub : b + n - 1 = (b - 1) + n := by omega
  rw [hsub, ← real_prod_eq_natCast_choose (b - 1) n]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hb_cast : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by exact_mod_cast (Nat.sub_add_cancel hb)
  rw [show ((b - 1 : ℕ) : ℝ) + (i + 1 : ℝ) = (((b - 1 : ℕ) : ℝ) + 1) + (i : ℝ) by ring, hb_cast]

private lemma card_isMEpsKakeya_dim_one {N m : ℕ} [NeZero N] {ε : ℝ} (hε : 0 < ε)
    {S : Finset (Fin 1 → ZMod N)} (hS : IsMEpsKakeya N 1 m ε S) :
    ε ≤ 1 ∧ m ≤ S.card := by
  have hS_mem := isMEpsKakeya_iff.mp hS
  rw [ProjectiveSpaceZMod.card_dim_one, Nat.cast_one, mul_one] at hS_mem
  have hcard_le : (richDirections N 1 m S).card ≤ 1 := by
    calc
      (richDirections N 1 m S).card ≤ Fintype.card (ProjectiveSpaceZMod N 1) :=
        Finset.card_le_univ _
      _ = 1 := ProjectiveSpaceZMod.card_dim_one
  have hε1 : ε ≤ 1 := hS_mem.trans (by exact_mod_cast hcard_le)
  have hne : (richDirections N 1 m S).Nonempty := by
    rw [← Finset.card_pos]
    have hpos_real : (0 : ℝ) < ((richDirections N 1 m S).card : ℝ) := hε.trans_le hS_mem
    exact_mod_cast hpos_real
  obtain ⟨d, hd⟩ := hne
  obtain ⟨a, ha⟩ := mem_richDirections_iff.mp hd
  have hm_le : m ≤ S.card :=
    (isRichLine_iff.mp ha).trans (Finset.card_le_card Finset.inter_subset_left)
  exact ⟨hε1, hm_le⟩

private lemma le_p_pow_of_isMEpsKakeya {p k n m : ℕ} [hp : Fact p.Prime] (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε) {S : Finset (Fin n → ZMod (p ^ k))}
    (hS : IsMEpsKakeya (p ^ k) n m ε S) :
    m ≤ p ^ k := by
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.out.pos)⟩
  have hS_mem := isMEpsKakeya_iff.mp hS
  have hne : (richDirections (p ^ k) n m S).Nonempty := by
    obtain ⟨d⟩ := ProjectiveSpaceZMod.nonempty_of_pos (Nat.one_le_pow k p hp.out.pos) hn
    have hP_pos : (0 : ℝ) < (Fintype.card (ProjectiveSpaceZMod (p ^ k) n) : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨d⟩)
    exact Finset.card_pos.mp (by exact_mod_cast (mul_pos hε hP_pos).trans_le hS_mem)
  obtain ⟨d, hd⟩ := hne
  obtain ⟨a, ha⟩ := mem_richDirections_iff.mp hd
  calc
    m ≤ (S ∩ projectiveLine a d).card := isRichLine_iff.mp ha
    _ ≤ (projectiveLine a d).card := Finset.card_le_card Finset.inter_subset_right
    _ = p ^ k := card_projectiveLine a d

private lemma le_p_pow_ceil_logb {p n : ℕ} (hp : 1 < p) (hn : 1 ≤ n) :
    n ≤ p ^ Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle_ceil : Real.logb (p : ℝ) (n : ℝ) ≤ (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ) :=
    Nat.le_ceil _
  have hrpow : (p : ℝ) ^ Real.logb (p : ℝ) (n : ℝ) ≤
      (p : ℝ) ^ (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp1.le hle_ceil
  rw [Real.rpow_logb (by positivity) hp1.ne' hn_pos, Real.rpow_natCast] at hrpow
  exact_mod_cast hrpow

/-- Theorem 1.8 prime-power part (`\label{thm:Smain}`, `body.tex:62-67`, `478-502`): any
$(m, \varepsilon)$-Kakeya set $S \subseteq (\mathbb{Z}/p^k\mathbb{Z})^n$ ($1 \le k, 1 \le n$)
satisfies $|S| \ge \varepsilon \left(\frac{m}{2(k + \lceil \log_p n \rceil)}\right)^n$. -/
theorem card_isMEpsKakeya_primePow_ge {p k n m : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k)
    (hn : 1 ≤ n) {ε : ℝ} {S : Finset (Fin n → ZMod (p ^ k))}
    (hS : IsMEpsKakeya (p ^ k) n m ε S) :
    ε * ((m : ℝ) / (2 * ((k : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ)))) ^ n ≤
      (S.card : ℝ) := by
  by_cases hε0 : ε ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hε0 (by positivity)).trans (Nat.cast_nonneg _)
  have hε : 0 < ε := lt_of_not_ge hε0
  by_cases hm0 : m = 0
  · subst hm0
    have hn0 : n ≠ 0 := by omega
    simp [hn0]
  have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
  by_cases hn1 : n = 1
  · subst hn1
    obtain ⟨hε1, hm_le⟩ := card_isMEpsKakeya_dim_one hε hS
    have hdenom1 : (1 : ℝ) ≤ 2 * ((k : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (1 : ℝ)) : ℝ)) := by
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hceil_r : 0 ≤ (Nat.ceil (Real.logb (p : ℝ) (1 : ℝ)) : ℝ) := Nat.cast_nonneg _
      linarith
    calc
      ε * ((m : ℝ) / (2 * ((k : ℝ) + (Nat.ceil (Real.logb (p : ℝ) ((1 : ℕ) : ℝ)) : ℝ)))) ^ 1
        = ε * ((m : ℝ) / (2 * ((k : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (1 : ℝ)) : ℝ)))) := by
            simp
      _ ≤ 1 * (m : ℝ) := by
            refine mul_le_mul hε1 (div_le_self (by positivity) hdenom1)
              (by positivity) zero_le_one
      _ = (m : ℝ) := one_mul _
      _ ≤ (S.card : ℝ) := by exact_mod_cast hm_le
  · have hn2 : 2 ≤ n := by omega
    have hm_le_pk : m ≤ p ^ k := le_p_pow_of_isMEpsKakeya hn hε hS
    let a := Nat.ceil (Real.logb (p : ℝ) (n : ℝ))
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    have hn1_r : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
    have ha1 : 1 ≤ a := Nat.ceil_pos.mpr (Real.logb_pos hp1 hn1_r)
    have hna : n ≤ p ^ a := le_p_pow_ceil_logb hp.out.one_lt hn
    let ℓ := k + a
    have hkℓ : k ≤ ℓ := Nat.le_add_right k a
    have hℓ2 : 2 ≤ ℓ := by omega
    let D := richDirections (p ^ k) n m S
    have hD : ε * (Fintype.card (ProjectiveSpaceZMod (p ^ k) n) : ℝ) ≤ (D.card : ℝ) :=
      isMEpsKakeya_iff.mp hS
    obtain ⟨W, hW_rank⟩ := liftedDirs_gl_rotation_rank_ge hk hkℓ hℓ2 hn hε.le D hD
    have hrich := primePow_rich_rank_glImage_le hk hkℓ hm (S := S) W
    let M := (p ^ ℓ + ℓ - 1) / ℓ
    let b := (p ^ ℓ + m - 1) / m
    have hpℓ1 : 1 ≤ p ^ ℓ := Nat.one_le_pow ℓ p hp.out.pos
    have hb1 : 1 ≤ b := (ceilDiv_spec hpℓ1 hm).1
    have hmb_sub : m * (b - 1) ≤ p ^ ℓ := (ceilDiv_spec hpℓ1 hm).2.2
    have hM_real : (p : ℝ) ^ ℓ / (ℓ : ℝ) ≤ (M : ℝ) := by
      simpa [Nat.cast_pow] using real_div_le_ceilDiv hpℓ1 (by omega : 1 ≤ ℓ)
    have hch_M : ((Nat.choose (M + n) n : ℕ) : ℝ) =
        ∏ i ∈ Finset.range n, (((M : ℝ) + (i + 1 : ℝ)) / (i + 1 : ℝ)) :=
      (real_prod_eq_natCast_choose M n).symm
    have hch_b : ((Nat.choose (b + n - 1) n : ℕ) : ℝ) =
        ∏ i ∈ Finset.range n, (((b : ℝ) + (i : ℝ)) / (i + 1 : ℝ)) :=
      real_prod_add_eq_natCast_choose_sub b n hb1
    have hfactor : ∀ i ∈ Finset.range n,
        ((m : ℝ) / (2 * (ℓ : ℝ))) * (((b : ℝ) + (i : ℝ)) / (i + 1 : ℝ)) ≤
          ((M : ℝ) + (i + 1 : ℝ)) / (i + 1 : ℝ) := by
      intro i hi
      have hin : i < n := Finset.mem_range.mp hi
      have hi_le_pa : i + 1 ≤ p ^ a := hin.trans_le hna
      have hm_nat : m * ((b - 1) + (i + 1)) ≤ 2 * p ^ ℓ := by
        rw [mul_add]
        have hmi : m * (i + 1) ≤ p ^ ℓ := by
          calc
            m * (i + 1) ≤ p ^ k * p ^ a := Nat.mul_le_mul hm_le_pk hi_le_pa
            _ = p ^ ℓ := (pow_add p k a).symm
        omega
      have hm_real : (m : ℝ) * ((b : ℝ) + (i : ℝ)) ≤ 2 * (p : ℝ) ^ ℓ := by
        have hcast : (m : ℝ) * (((b - 1 : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ)) ≤ 2 * (p : ℝ) ^ ℓ := by
          exact_mod_cast hm_nat
        have hb_cast : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by
          exact_mod_cast (Nat.sub_add_cancel hb1)
        have hbi : ((b - 1 : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ) = (b : ℝ) + (i : ℝ) := by
          push_cast; linarith
        rwa [← hbi]
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
      have hi1_pos : (0 : ℝ) < (i + 1 : ℝ) := by positivity
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hi1_pos]
      calc
        ((m : ℝ) / (2 * (ℓ : ℝ))) * ((b : ℝ) + (i : ℝ))
          = ((m : ℝ) * ((b : ℝ) + (i : ℝ))) / (2 * (ℓ : ℝ)) := by ring
        _ ≤ (2 * (p : ℝ) ^ ℓ) / (2 * (ℓ : ℝ)) :=
              div_le_div_of_nonneg_right hm_real (by positivity)
        _ = (p : ℝ) ^ ℓ / (ℓ : ℝ) := by field_simp [hℓ_pos.ne']
        _ ≤ (M : ℝ) := hM_real
        _ ≤ (M : ℝ) + (i + 1 : ℝ) := by linarith
    have hprod_le : ((m : ℝ) / (2 * (ℓ : ℝ))) ^ n * ((Nat.choose (b + n - 1) n : ℕ) : ℝ) ≤
        ((Nat.choose (M + n) n : ℕ) : ℝ) := by
      have h := real_prod_le_prod_of_nonneg (Finset.range n) (fun _ _ ↦ by positivity) hfactor
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← hch_b, ← hch_M] at h
      exact h
    have hcomb : ε * ((m : ℝ) / (2 * (ℓ : ℝ))) ^ n * ((Nat.choose (b + n - 1) n : ℕ) : ℝ) ≤
        (S.card : ℝ) * ((Nat.choose (b + n - 1) n : ℕ) : ℝ) := by
      have hrank_real : (polyRank (zPowSubOne (ZMod p) p ℓ)
          (vandermondeZModSubmat p ℓ n
            (Subtype.val :
              liftedDirs p k ℓ n hk hkℓ (D.image (ProjectiveSpaceZMod.glAct W)) →
                (Fin n → ZMod (p ^ ℓ)))) : ℝ) ≤
          (S.card : ℝ) * ((Nat.choose (b + n - 1) n : ℕ) : ℝ) := by
        exact_mod_cast hrich
      calc
        ε * ((m : ℝ) / (2 * (ℓ : ℝ))) ^ n * ((Nat.choose (b + n - 1) n : ℕ) : ℝ)
          = ε * (((m : ℝ) / (2 * (ℓ : ℝ))) ^ n * ((Nat.choose (b + n - 1) n : ℕ) : ℝ)) := by ring
        _ ≤ ε * ((Nat.choose (M + n) n : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hprod_le hε.le
        _ ≤ (S.card : ℝ) * ((Nat.choose (b + n - 1) n : ℕ) : ℝ) := hW_rank.trans hrank_real
    have hch_pos : (0 : ℝ) < ((Nat.choose (b + n - 1) n : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : n ≤ b + n - 1)
    have hres := le_of_mul_le_mul_right hcomb hch_pos
    have hℓ_cast : (ℓ : ℝ) = (k : ℝ) + (a : ℝ) := by exact_mod_cast rfl
    rwa [← hℓ_cast]

/-- Stronger prime-power $(m, \varepsilon)$-Kakeya bound from Theorem 1.8 (`\label{thm:Smain}`,
`body.tex:65-67`, `501-502`) when $p > n$:
$|S| \ge \varepsilon \left(\frac{m}{k + 1}\right)^n (1 + n/p)^{-n}$. -/
theorem card_isMEpsKakeya_primePow_ge_of_gt {p k n m : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k)
    (hn : 1 ≤ n) (hnp : n < p) {ε : ℝ} {S : Finset (Fin n → ZMod (p ^ k))}
    (hS : IsMEpsKakeya (p ^ k) n m ε S) :
    ε * ((m : ℝ) / ((k : ℝ) + 1)) ^ n * (1 + (n : ℝ) / (p : ℝ)) ^ (-(n : ℝ)) ≤
      (S.card : ℝ) := by
  by_cases hε0 : ε ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hε0 (by positivity)) (by positivity)).trans
      (Nat.cast_nonneg _)
  have hε : 0 < ε := lt_of_not_ge hε0
  by_cases hm0 : m = 0
  · subst hm0
    have hn0 : n ≠ 0 := by omega
    simp [hn0]
  have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
  by_cases hn1 : n = 1
  · subst hn1
    obtain ⟨hε1, hm_le⟩ := card_isMEpsKakeya_dim_one hε hS
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
    have h1np : (1 : ℝ) ≤ 1 + (1 : ℝ) / (p : ℝ) := le_add_of_nonneg_right (by positivity)
    have hinv : (1 + (1 : ℝ) / (p : ℝ)) ^ (-(1 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by positivity), Real.rpow_one]
      exact inv_le_one_of_one_le₀ h1np
    calc
      ε * ((m : ℝ) / ((k : ℝ) + 1)) ^ 1 * (1 + ((1 : ℕ) : ℝ) / (p : ℝ)) ^ (-((1 : ℕ) : ℝ))
        = (ε * ((m : ℝ) / ((k : ℝ) + 1))) * (1 + (1 : ℝ) / (p : ℝ)) ^ (-(1 : ℝ)) := by simp
      _ ≤ (1 * (m : ℝ)) * 1 := by
            refine mul_le_mul (mul_le_mul hε1 (div_le_self (by positivity) hk1)
              (by positivity) zero_le_one) hinv (by positivity) (by positivity)
      _ = (m : ℝ) := by ring
      _ ≤ (S.card : ℝ) := by exact_mod_cast hm_le
  · have hn2 : 2 ≤ n := by omega
    have hm_le_pk : m ≤ p ^ k := le_p_pow_of_isMEpsKakeya hn hε hS
    let ℓ := k + 1
    have hkℓ : k ≤ ℓ := Nat.le_add_right k 1
    have hℓ2 : 2 ≤ ℓ := by omega
    let D := richDirections (p ^ k) n m S
    have hD : ε * (Fintype.card (ProjectiveSpaceZMod (p ^ k) n) : ℝ) ≤ (D.card : ℝ) :=
      isMEpsKakeya_iff.mp hS
    obtain ⟨W, hW_rank⟩ := liftedDirs_gl_rotation_rank_ge hk hkℓ hℓ2 hn hε.le D hD
    have hrich := primePow_rich_rank_glImage_le hk hkℓ hm (S := S) W
    let M := (p ^ ℓ + ℓ - 1) / ℓ
    let b := (p ^ ℓ + m - 1) / m
    have hpℓ1 : 1 ≤ p ^ ℓ := Nat.one_le_pow ℓ p hp.out.pos
    have hb1 : 1 ≤ b := (ceilDiv_spec hpℓ1 hm).1
    have hmb_sub : m * (b - 1) ≤ p ^ ℓ := (ceilDiv_spec hpℓ1 hm).2.2
    have hM_real : (p : ℝ) ^ ℓ / (ℓ : ℝ) ≤ (M : ℝ) := by
      simpa [Nat.cast_pow] using real_div_le_ceilDiv hpℓ1 (by omega : 1 ≤ ℓ)
    have hch_M : ((Nat.choose (M + n) n : ℕ) : ℝ) =
        ∏ i ∈ Finset.range n, (((M : ℝ) + (i + 1 : ℝ)) / (i + 1 : ℝ)) :=
      (real_prod_eq_natCast_choose M n).symm
    have hch_b : ((Nat.choose (b + n - 1) n : ℕ) : ℝ) =
        ∏ i ∈ Finset.range n, (((b : ℝ) + (i : ℝ)) / (i + 1 : ℝ)) :=
      real_prod_add_eq_natCast_choose_sub b n hb1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
    have h1np_pos : (0 : ℝ) < 1 + (n : ℝ) / (p : ℝ) := by positivity
    have hfactor : ∀ i ∈ Finset.range n,
        ((m : ℝ) / (ℓ : ℝ) * (1 + (n : ℝ) / (p : ℝ))⁻¹) * (((b : ℝ) + (i : ℝ)) / (i + 1 : ℝ)) ≤
          ((M : ℝ) + (i + 1 : ℝ)) / (i + 1 : ℝ) := by
      intro i hi
      have hin : i < n := Finset.mem_range.mp hi
      have hm_nat : m * ((b - 1) + (i + 1)) ≤ p ^ ℓ + p ^ k * n := by
        rw [mul_add]
        have hmi : m * (i + 1) ≤ p ^ k * n := Nat.mul_le_mul hm_le_pk hin
        omega
      have hm_real : (m : ℝ) * ((b : ℝ) + (i : ℝ)) ≤ (p : ℝ) ^ ℓ * (1 + (n : ℝ) / (p : ℝ)) := by
        have hcast : (m : ℝ) * (((b - 1 : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ)) ≤
            (p : ℝ) ^ ℓ + (p : ℝ) ^ k * (n : ℝ) := by
          exact_mod_cast hm_nat
        have hb_cast : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by
          exact_mod_cast (Nat.sub_add_cancel hb1)
        have hbi : ((b - 1 : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ) = (b : ℝ) + (i : ℝ) := by
          push_cast; linarith
        have hrhs : (p : ℝ) ^ ℓ + (p : ℝ) ^ k * (n : ℝ) =
            (p : ℝ) ^ ℓ * (1 + (n : ℝ) / (p : ℝ)) := by
          have hpow_r : (p : ℝ) ^ ℓ = (p : ℝ) ^ k * (p : ℝ) := by
            rw [show ℓ = k + 1 from rfl, pow_succ]
          rw [hpow_r]
          field_simp [hp_pos.ne']
        rw [hbi] at hcast
        exact hcast.trans_eq hrhs
      have hi1_pos : (0 : ℝ) < (i + 1 : ℝ) := by positivity
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right hi1_pos]
      calc
        ((m : ℝ) / (ℓ : ℝ) * (1 + (n : ℝ) / (p : ℝ))⁻¹) * ((b : ℝ) + (i : ℝ))
          = ((m : ℝ) * ((b : ℝ) + (i : ℝ))) / ((ℓ : ℝ) * (1 + (n : ℝ) / (p : ℝ))) := by
              field_simp [hℓ_pos.ne', h1np_pos.ne']
        _ ≤ ((p : ℝ) ^ ℓ * (1 + (n : ℝ) / (p : ℝ))) / ((ℓ : ℝ) * (1 + (n : ℝ) / (p : ℝ))) :=
              div_le_div_of_nonneg_right hm_real (by positivity)
        _ = (p : ℝ) ^ ℓ / (ℓ : ℝ) := by field_simp [hℓ_pos.ne', h1np_pos.ne']
        _ ≤ (M : ℝ) := hM_real
        _ ≤ (M : ℝ) + (i + 1 : ℝ) := by linarith
    have hprod_le : ((m : ℝ) / (ℓ : ℝ)) ^ n * (1 + (n : ℝ) / (p : ℝ)) ^ (-(n : ℝ)) *
          ((Nat.choose (b + n - 1) n : ℕ) : ℝ) ≤
        ((Nat.choose (M + n) n : ℕ) : ℝ) := by
      have h := real_prod_le_prod_of_nonneg (Finset.range n) (fun _ _ ↦ by positivity) hfactor
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, mul_pow,
        ← hch_b, ← hch_M] at h
      have hrpow : (1 + (n : ℝ) / (p : ℝ)) ^ (-(n : ℝ)) = ((1 + (n : ℝ) / (p : ℝ))⁻¹) ^ n := by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]
      rwa [← hrpow] at h
    have hcomb : ε * ((m : ℝ) / (ℓ : ℝ)) ^ n * (1 + (n : ℝ) / (p : ℝ)) ^ (-(n : ℝ)) *
          ((Nat.choose (b + n - 1) n : ℕ) : ℝ) ≤
        (S.card : ℝ) * ((Nat.choose (b + n - 1) n : ℕ) : ℝ) := by
      have hrank_real : (polyRank (zPowSubOne (ZMod p) p ℓ)
          (vandermondeZModSubmat p ℓ n
            (Subtype.val :
              liftedDirs p k ℓ n hk hkℓ (D.image (ProjectiveSpaceZMod.glAct W)) →
                (Fin n → ZMod (p ^ ℓ)))) : ℝ) ≤
          (S.card : ℝ) * ((Nat.choose (b + n - 1) n : ℕ) : ℝ) := by
        exact_mod_cast hrich
      calc
        ε * ((m : ℝ) / (ℓ : ℝ)) ^ n * (1 + (n : ℝ) / (p : ℝ)) ^ (-(n : ℝ)) *
            ((Nat.choose (b + n - 1) n : ℕ) : ℝ)
          = ε * (((m : ℝ) / (ℓ : ℝ)) ^ n * (1 + (n : ℝ) / (p : ℝ)) ^ (-(n : ℝ)) *
              ((Nat.choose (b + n - 1) n : ℕ) : ℝ)) := by ring
        _ ≤ ε * ((Nat.choose (M + n) n : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hprod_le hε.le
        _ ≤ (S.card : ℝ) * ((Nat.choose (b + n - 1) n : ℕ) : ℝ) := hW_rank.trans hrank_real
    have hch_pos : (0 : ℝ) < ((Nat.choose (b + n - 1) n : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : n ≤ b + n - 1)
    have hres := le_of_mul_le_mul_right hcomb hch_pos
    have hℓ_cast : (ℓ : ℝ) = (k : ℝ) + 1 := by exact_mod_cast rfl
    rwa [← hℓ_cast]

/-- Theorem 1.6 (`\label{power}`, `body.tex:44-47`, Arsovski's prime-power Kakeya bound): for any
prime $p$ and $1 \le k, 1 \le n$, every Kakeya set $S \subseteq (\mathbb{Z}/p^k\mathbb{Z})^n$
satisfies $|S| \ge (k n)^{-n} p^{k n}$. -/
theorem card_isKakeya_primePow_arsovski_ge {p k n : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k)
    (hn : 1 ≤ n) {S : Finset (Fin n → ZMod (p ^ k))} (hS : IsKakeya (p ^ k) n S) :
    (((k : ℝ) * (n : ℝ))⁻¹) ^ n * (p : ℝ) ^ (k * n) ≤ (S.card : ℝ) := by
  have hME := (isKakeya_iff_isMEpsKakeya S).mp hS
  by_cases hn1 : n = 1
  · subst hn1
    obtain ⟨_, hpk_le⟩ := card_isMEpsKakeya_dim_one zero_lt_one hME
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_inv : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
    calc
      (((k : ℝ) * ((1 : ℕ) : ℝ))⁻¹) ^ 1 * (p : ℝ) ^ (k * 1)
        = (k : ℝ)⁻¹ * ((p ^ k : ℕ) : ℝ) := by simp
      _ ≤ 1 * ((p ^ k : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hk_inv (by positivity)
      _ = ((p ^ k : ℕ) : ℝ) := one_mul _
      _ ≤ (S.card : ℝ) := by exact_mod_cast hpk_le
  · have hn2 : 2 ≤ n := by omega
    let D := richDirections (p ^ k) n (p ^ k) S
    have hD : (1 : ℝ) * (Fintype.card (ProjectiveSpaceZMod (p ^ k) n) : ℝ) ≤ (D.card : ℝ) :=
      isMEpsKakeya_iff.mp hME
    by_cases hk1 : k = 1
    · subst hk1
      obtain ⟨W, hW_rank⟩ := liftedDirs_gl_rotation_rank_ell_one_ge hn zero_le_one D hD
      have hrich := primePow_rich_rank_glImage_le (le_refl 1) (le_refl 1)
        (Nat.one_le_pow 1 p hp.out.pos) (S := S) W
      have hb1 : (p ^ 1 + p ^ 1 - 1) / p ^ 1 = 1 := by
        have hp2 := hp.out.two_le
        have hlt : p ^ 1 + p ^ 1 - 1 < 2 * p ^ 1 := by simp only [pow_one]; omega
        have hge : 1 * p ^ 1 ≤ p ^ 1 + p ^ 1 - 1 := by simp only [pow_one]; omega
        have hpos : 0 < p ^ 1 := Nat.pow_pos hp.out.pos
        exact Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos).mpr
          (by simpa [mul_comm] using hlt))) ((Nat.le_div_iff_mul_le hpos).mpr hge)
      rw [hb1, Nat.add_sub_cancel_left 1 n, Nat.choose_self, mul_one] at hrich
      have hch_le_S : ((Nat.choose (p - 1 + n) n : ℕ) : ℝ) ≤ (S.card : ℝ) := by
        have h1 : (1 : ℝ) * ((Nat.choose (p - 1 + n) n : ℕ) : ℝ) ≤ (S.card : ℝ) :=
          hW_rank.trans (by exact_mod_cast hrich)
        rwa [one_mul] at h1
      have hch_p : ((Nat.choose (p - 1 + n) n : ℕ) : ℝ) =
          ∏ i ∈ Finset.range n, (((p : ℝ) + (i : ℝ)) / (i + 1 : ℝ)) := by
        rw [← real_prod_eq_natCast_choose (p - 1) n]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hp_cast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
          exact_mod_cast (Nat.sub_add_cancel hp.out.pos)
        rw [show ((p - 1 : ℕ) : ℝ) + (i + 1 : ℝ) = (((p - 1 : ℕ) : ℝ) + 1) + (i : ℝ) by ring,
          hp_cast]
      have hfactor : ∀ i ∈ Finset.range n,
          (p : ℝ) / (n : ℝ) ≤ ((p : ℝ) + (i : ℝ)) / (i + 1 : ℝ) := by
        intro i hi
        have hin : i + 1 ≤ n := Finset.mem_range.mp hi
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hi1_pos : (0 : ℝ) < (i + 1 : ℝ) := by positivity
        rw [div_le_div_iff₀ hn_pos hi1_pos]
        have hnat : p * (i + 1) ≤ (p + i) * n :=
          (Nat.mul_le_mul_left p hin).trans (Nat.mul_le_mul_right n (Nat.le_add_right p i))
        exact_mod_cast hnat
      have hprod_le : ((p : ℝ) / (n : ℝ)) ^ n ≤ ((Nat.choose (p - 1 + n) n : ℕ) : ℝ) := by
        have h := real_prod_le_prod_of_nonneg (Finset.range n) (fun _ _ ↦ by positivity) hfactor
        rw [Finset.prod_const, Finset.card_range, ← hch_p] at h
        exact h
      have hrew :
          (((1 : ℕ) : ℝ) * (n : ℝ))⁻¹ ^ n * (p : ℝ) ^ (1 * n) = ((p : ℝ) / (n : ℝ)) ^ n := by
        simp [div_eq_mul_inv, mul_pow, mul_comm]
      rw [hrew]
      exact hprod_le.trans hch_le_S
    · have hk2 : 2 ≤ k := by omega
      obtain ⟨W, hW_rank⟩ :=
        liftedDirs_gl_rotation_rank_ge hk (le_refl k) hk2 hn zero_le_one D hD
      have hpk1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.out.pos
      have hrich := primePow_rich_rank_glImage_le hk (le_refl k) hpk1 (S := S) W
      have hb1 : (p ^ k + p ^ k - 1) / p ^ k = 1 := by
        have hlt : p ^ k + p ^ k - 1 < 2 * p ^ k := by omega
        have hge : 1 * p ^ k ≤ p ^ k + p ^ k - 1 := by omega
        exact Nat.le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr
          (by simpa [mul_comm] using hlt))) ((Nat.le_div_iff_mul_le (by omega)).mpr hge)
      rw [hb1, Nat.add_sub_cancel_left 1 n, Nat.choose_self, mul_one] at hrich
      let M := (p ^ k + k - 1) / k
      have hch_le_S : ((Nat.choose (M + n) n : ℕ) : ℝ) ≤ (S.card : ℝ) := by
        have h1 : (1 : ℝ) * ((Nat.choose (M + n) n : ℕ) : ℝ) ≤ (S.card : ℝ) :=
          hW_rank.trans (by exact_mod_cast hrich)
        rwa [one_mul] at h1
      have hM_real : (p : ℝ) ^ k / (k : ℝ) ≤ (M : ℝ) := by
        simpa [Nat.cast_pow] using real_div_le_ceilDiv hpk1 hk
      have hfactor : ∀ i ∈ Finset.range n,
          ((k : ℝ) * (n : ℝ))⁻¹ * (p : ℝ) ^ k ≤ ((M : ℝ) + (i + 1 : ℝ)) / (i + 1 : ℝ) := by
        intro i hi
        have hin : i + 1 ≤ n := Finset.mem_range.mp hi
        have hi1_le_n : (i + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hin
        have hi1_pos : (0 : ℝ) < (i + 1 : ℝ) := by positivity
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        calc
          ((k : ℝ) * (n : ℝ))⁻¹ * (p : ℝ) ^ k = ((p : ℝ) ^ k / (k : ℝ)) / (n : ℝ) := by ring
          _ ≤ (M : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hM_real hn_pos.le
          _ ≤ (M : ℝ) / (i + 1 : ℝ) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg M) hi1_pos hi1_le_n
          _ ≤ ((M : ℝ) + (i + 1 : ℝ)) / (i + 1 : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hi1_pos.le
      have hprod_le : (((k : ℝ) * (n : ℝ))⁻¹ * (p : ℝ) ^ k) ^ n ≤
          ((Nat.choose (M + n) n : ℕ) : ℝ) := by
        have h := real_prod_le_prod_of_nonneg (Finset.range n) (fun _ _ ↦ by positivity) hfactor
        rw [Finset.prod_const, Finset.card_range, real_prod_eq_natCast_choose M n] at h
        exact h
      have hrew : (((k : ℝ) * (n : ℝ))⁻¹) ^ n * (p : ℝ) ^ (k * n) =
          (((k : ℝ) * (n : ℝ))⁻¹ * (p : ℝ) ^ k) ^ n := by
        rw [mul_pow, ← pow_mul]
      rw [hrew]
      exact hprod_le.trans hch_le_S

/-- Theorem 1.7 (`\label{power2}`, `body.tex:51-55`, Arsovski's prime-power
$(m, \varepsilon)$-Kakeya bound): there exists a universal constant $C > 1$ such that for all
primes $p$, $1 \le k, 1 \le n$, $\varepsilon \ge 0$, and $m \in \mathbb{N}$, every
$(m, \varepsilon)$-Kakeya set
$S \subseteq (\mathbb{Z}/p^k\mathbb{Z})^n$ satisfies
$|S| \ge (C k n^2 p)^{-n} \varepsilon^n m^n$. -/
theorem card_isMEpsKakeya_arsovski_ge :
    ∃ C > (1 : ℝ), ∀ (k n p m : ℕ) [Fact p.Prime], 1 ≤ k → 1 ≤ n →
      ∀ (ε : ℝ), 0 ≤ ε → ∀ (S : Finset (Fin n → ZMod (p ^ k))),
        IsMEpsKakeya (p ^ k) n m ε S →
          ((C * (k : ℝ) * (n : ℝ) ^ 2 * (p : ℝ))⁻¹ ^ n) * (ε ^ n * (m : ℝ) ^ n) ≤
            (S.card : ℝ) := by
  refine ⟨4, by norm_num, fun k n p m hp hk hn ε hε S hS ↦ ?_⟩
  by_cases hε0 : ε = 0
  · subst hε0
    have hn0 : n ≠ 0 := by omega
    simp [hn0]
  have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
  have : NeZero (p ^ k) := ⟨Nat.ne_of_gt (Nat.pow_pos hp.out.pos)⟩
  have hε1 : ε ≤ 1 := by
    obtain ⟨d⟩ := ProjectiveSpaceZMod.nonempty_of_pos (Nat.one_le_pow k p hp.out.pos) hn
    have hP_pos : (0 : ℝ) < (Fintype.card (ProjectiveSpaceZMod (p ^ k) n) : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨d⟩)
    have hD_le : ((richDirections (p ^ k) n m S).card : ℝ) ≤
        (Fintype.card (ProjectiveSpaceZMod (p ^ k) n) : ℝ) := by
      exact_mod_cast Finset.card_le_univ _
    exact le_of_mul_le_mul_right
      ((isMEpsKakeya_iff.mp hS).trans hD_le |>.trans_eq (one_mul _).symm) hP_pos
  have hε_pow : ε ^ n ≤ ε := by
    calc
      ε ^ n ≤ ε ^ 1 := pow_le_pow_of_le_one hε hε1 hn
      _ = ε := pow_one ε
  have hceil_le_n : Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) ≤ n := by
    rw [Nat.ceil_le]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    have hn_le_pn : n ≤ p ^ n :=
      (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_left hp.out.two_le n)
    have hn_le_r : (n : ℝ) ≤ (p : ℝ) ^ (n : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hn_le_pn
    have hlog := Real.logb_le_logb_of_le hp1 (by exact_mod_cast hn : (0 : ℝ) < (n : ℝ)) hn_le_r
    rwa [Real.logb_rpow (by positivity) hp1.ne'] at hlog
  have hdenom_le : 2 * ((k : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ)) ≤
      4 * (k : ℝ) * (n : ℝ) ^ 2 * (p : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
    have hceil_r : (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hceil_le_n
    have hkn : (k : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ 2 * (p : ℝ) := by
      have hn2_ge : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hnp_ge : (1 : ℝ) ≤ (n : ℝ) ^ 2 * (p : ℝ) := by nlinarith
      calc
        (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
        _ ≤ (k : ℝ) * ((n : ℝ) ^ 2 * (p : ℝ)) :=
              mul_le_mul_of_nonneg_left hnp_ge (by positivity)
        _ = (k : ℝ) * (n : ℝ) ^ 2 * (p : ℝ) := by ring
    have hkp : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ) * (p : ℝ) := by
      have hkn1 : (1 : ℝ) ≤ (k : ℝ) * (n : ℝ) := by nlinarith
      nlinarith
    have hnk : (n : ℝ) ≤ (k : ℝ) * (n : ℝ) ^ 2 * (p : ℝ) := by
      calc
        (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) * ((k : ℝ) * (n : ℝ) * (p : ℝ)) :=
              mul_le_mul_of_nonneg_left hkp (by positivity)
        _ = (k : ℝ) * (n : ℝ) ^ 2 * (p : ℝ) := by ring
    linarith
  have hdenom1_pos : 0 < 2 * ((k : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ)) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hceil0 : 0 ≤ (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ) := Nat.cast_nonneg _
    linarith
  have hdiv_le : (m : ℝ) / (4 * (k : ℝ) * (n : ℝ) ^ 2 * (p : ℝ)) ≤
      (m : ℝ) / (2 * ((k : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ))) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg m) hdenom1_pos hdenom_le
  have hmain := card_isMEpsKakeya_primePow_ge hk hn hS
  calc
    ((4 * (k : ℝ) * (n : ℝ) ^ 2 * (p : ℝ))⁻¹ ^ n) * (ε ^ n * (m : ℝ) ^ n)
      = ε ^ n * ((m : ℝ) / (4 * (k : ℝ) * (n : ℝ) ^ 2 * (p : ℝ))) ^ n := by
          rw [div_eq_mul_inv, mul_pow]; ring
    _ ≤ ε * ((m : ℝ) / (2 * ((k : ℝ) + (Nat.ceil (Real.logb (p : ℝ) (n : ℝ)) : ℝ)))) ^ n := by
          exact mul_le_mul hε_pow (pow_le_pow_left₀ (by positivity) hdiv_le n)
            (by positivity) hε
    _ ≤ (S.card : ℝ) := hmain

/-- Non-degenerate prime-power witness: $(\mathbb{Z}/3^2\mathbb{Z})^2 \setminus \{0\}$ is a
proper nonempty Kakeya and $(7, 1/2)$-Kakeya set satisfying the Theorem 1.8 and Theorem 1.6
lower bounds. -/
theorem primePower_kakeya_nondegenerate_witness :
    let S : Finset (Fin 2 → ZMod (3 ^ 2)) := Finset.univ.erase 0
    IsKakeya (3 ^ 2) 2 S ∧
      IsMEpsKakeya (3 ^ 2) 2 7 (1 / 2) S ∧
      S ≠ Finset.univ ∧
      S.Nonempty ∧
      (1 / 2 : ℝ) *
          ((7 : ℝ) / (2 * ((2 : ℝ) + (Nat.ceil (Real.logb (3 : ℝ) (2 : ℝ)) : ℝ)))) ^ 2 ≤
        (S.card : ℝ) ∧
      (1 / 2 : ℝ) * ((7 : ℝ) / ((2 : ℝ) + 1)) ^ 2 * (1 + (2 : ℝ) / (3 : ℝ)) ^ (-(2 : ℝ)) ≤
        (S.card : ℝ) ∧
      (((2 : ℝ) * (2 : ℝ))⁻¹) ^ 2 * (3 : ℝ) ^ (2 * 2) ≤ (S.card : ℝ) := by
  intro S
  have : NeZero (3 ^ 2) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨hKak, hne, hnonempty⟩ :=
    isKakeya_univ_erase_zero (N := 3 ^ 2) (n := 2) (by decide) (by decide)
  have hME : IsMEpsKakeya (3 ^ 2) 2 7 (1 / 2) S := by
    have h91 : IsMEpsKakeya (3 ^ 2) 2 (3 ^ 2) 1 S :=
      (isKakeya_iff_isMEpsKakeya S).mp hKak
    rw [isMEpsKakeya_iff] at h91 ⊢
    have hsub : richDirections (3 ^ 2) 2 (3 ^ 2) S ⊆ richDirections (3 ^ 2) 2 7 S := by
      intro d hd
      rw [mem_richDirections_iff] at hd ⊢
      obtain ⟨a, ha⟩ := hd
      rw [isRichLine_iff] at ha
      refine ⟨a, ?_⟩
      rw [isRichLine_iff]
      omega
    have hcard : ((richDirections (3 ^ 2) 2 (3 ^ 2) S).card : ℝ) ≤
        ((richDirections (3 ^ 2) 2 7 S).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hhalf : (1 / 2 : ℝ) * (Fintype.card (ProjectiveSpaceZMod (3 ^ 2) 2) : ℝ) ≤
        1 * (Fintype.card (ProjectiveSpaceZMod (3 ^ 2) 2) : ℝ) := by
      gcongr
      norm_num
    linarith
  refine ⟨hKak, hME, hne, hnonempty, ?_, ?_, ?_⟩
  · exact card_isMEpsKakeya_primePow_ge (p := 3) (k := 2) (n := 2) (m := 7)
      (by decide) (by decide) hME
  · exact card_isMEpsKakeya_primePow_ge_of_gt (p := 3) (k := 2) (n := 2) (m := 7)
      (by decide) (by decide) (by decide) hME
  · exact card_isKakeya_primePow_arsovski_ge (p := 3) (k := 2) (n := 2)
      (by decide) (by decide) hKak

end PrimePowerKakeyaBounds

end Papers.arxiv_2110_14889
