module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingzhai Fan, Xiaochun Fang, "Comparison
   properties of asymptotically tracially approximation C*-algebras", arXiv:2101.09881v1,
   https://arxiv.org/abs/2101.09881v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09881.MatrixCPApprox
public import Papers.arxiv_2101_09881.SimpleCorners

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Invariance of $\mathrm{ATA}\mathcal{P}$ Under Isomorphisms and Matrix Amplifications

Invariance of Fu--Lin's class $\mathrm{ATA}\mathcal{P}$ under $*$-algebra equivalences
(`InATAClass.congr`), identification of unital hereditary $C^*$-subalgebras with projection
corners $p A p$ (`exists_unital_hereditary_corner_equiv`), vanishing of $\gamma_n$ for
finite-dimensional simple $C^*$-algebras, transfer of $F$-$\varepsilon$ approximate embeddings to
matrix amplifications, and permanence of $\mathrm{ATA}\mathcal{P}$ under $\mathrm{M}_m(-)$ for
$m \ge 1$ (`InATAClass.cstarMatrix`, part of Lemma 2.4 of `arXiv:2101.09881v1`), formalized in
Lean with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.09881».InATAClass.congr`: invariance of $\mathrm{ATA}\mathcal{P}$ under
  $*$-algebra equivalences.
- `Papers.«arxiv-2101.09881».exists_unital_hereditary_corner_equiv`: any injective unital
  hereditary $C^*$-subalgebra embedding $\iota : D \hookrightarrow A$ identifies $D \simeq_{\star}
  p A p$ for the projection $p = \iota(1)$.
- `Papers.«arxiv-2101.09881».InATAClass.cstarMatrix`: permanence of $\mathrm{ATA}\mathcal{P}$
  under $m \times m$ matrix amplification $\mathrm{M}_m(-)$ ($m \ge 1$).

## Source correspondence

Source: Qingzhai Fan and Xiaochun Fang, `arXiv:2101.09881v1`.
- Section 2, Lemma 2.4 (`\label{lem:2.6}`, lines 172--176): matrix amplification closure of
  $\mathrm{ATA}\mathcal{P}$.
-/

public section
noncomputable section

open Filter
open scoped CStarAlgebra ComplexOrder ComplexStarModule Matrix Topology

universe u

namespace Papers.arxiv_2101_09881

section ATAMatrixPermanence

/-- Invariance of $\mathrm{ATA}\mathcal{P}$ under $*$-algebra equivalences. -/
theorem InATAClass.congr
    {P : CStarProperty.{u}}
    {A A' : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra A'] [PartialOrder A'] [StarOrderedRing A']
    (e : A ≃⋆ₐ[ℂ] A') (hA : InATAClass P A) : InATAClass P A' := by
  classical
  rw [inATAClass_def] at hA ⊢
  rcases hA with ⟨hS, hATA⟩
  refine ⟨e.isSimpleCStarAlgebra_iff.mp hS, fun ε hε F' a' ha' ha'0 ↦ ?_⟩
  let F : Finset A := F'.image e.symm
  let a : A := e.symm a'
  have ha : 0 ≤ a := map_nonneg e.symm.toNonUnitalStarAlgHom ha'
  have ha0 : a ≠ 0 := fun h0 ↦ ha'0 <| by
    have he := (e.apply_symm_apply a').symm
    rwa [show e.symm a' = a from rfl, h0, map_zero] at he
  obtain ⟨B, iCS, iPO, iSOR, hPB, α, β, γ, hβc, hγc, horth, ⟨hα1, hproj⟩, hrem,
    ⟨hαmul, hαnorm⟩, ⟨hβmul, hβnorm⟩, hcuntz⟩ := hATA ε hε F a ha ha0
  let _ : CStarAlgebra B := iCS; let _ : PartialOrder B := iPO; let _ : StarOrderedRing B := iSOR
  let eCP : A →CP A' :=
    CompletelyPositiveMapClass.toCompletelyPositiveLinearMap e.toNonUnitalStarAlgHom
  let eSymmCP : A' →CP A :=
    CompletelyPositiveMapClass.toCompletelyPositiveLinearMap e.symm.toNonUnitalStarAlgHom
  refine ⟨B, iCS, iPO, iSOR, hPB, compCP α eSymmCP, fun n ↦ compCP eCP (β n),
    fun n ↦ compCP eCP (compCP (γ n) eSymmCP), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n x; change ‖e (β n x)‖ ≤ ‖x‖
    rw [StarAlgEquiv.norm_map]; exact (isContractiveCP_iff.mp (hβc n)) x
  · intro n x'; change ‖e (γ n (e.symm x'))‖ ≤ ‖x'‖
    rw [StarAlgEquiv.norm_map]
    exact ((isContractiveCP_iff.mp (hγc n)) (e.symm x')).trans_eq (StarAlgEquiv.norm_map e.symm x')
  · intro n x' y; obtain ⟨h1, h2⟩ := horth n (e.symm x') y
    exact ⟨by change e (γ n (e.symm x')) * e (β n y) = 0; rw [← map_mul, h1, map_zero],
      by change e (β n y) * e (γ n (e.symm x')) = 0; rw [← map_mul, h2, map_zero]⟩
  · refine ⟨by change α (e.symm 1) = 1; rw [map_one e.symm, hα1], fun n ↦ ?_⟩
    obtain ⟨hpβ, hpγ, hsum⟩ := hproj n
    refine ⟨hpβ.map e.toNonUnitalStarAlgHom, ?_, ?_⟩
    · change IsStarProjection (e (γ n (e.symm 1)))
      rw [map_one e.symm]; exact hpγ.map e.toNonUnitalStarAlgHom
    · change e (β n 1) + e (γ n (e.symm 1)) = 1
      rw [map_one e.symm, ← map_add, hsum, map_one e]
  · intro x' hx' n
    change ‖x' - e (γ n (e.symm x')) - e (β n (α (e.symm x')))‖ < ε
    have heq : x' - e (γ n (e.symm x')) - e (β n (α (e.symm x'))) =
        e (e.symm x' - γ n (e.symm x') - β n (α (e.symm x'))) := by simp [map_sub]
    rw [heq, StarAlgEquiv.norm_map]
    exact hrem (e.symm x') (Finset.mem_image_of_mem e.symm hx') n
  · rw [isApproxEmbedding_iff]
    refine ⟨fun x' hx' y' hy' ↦ ?_, fun x' hx' ↦ ?_⟩
    · change ‖α (e.symm (x' * y')) - α (e.symm x') * α (e.symm y')‖ < ε; rw [map_mul]
      exact hαmul _ (Finset.mem_image_of_mem e.symm hx') _ (Finset.mem_image_of_mem e.symm hy')
    · change ‖x'‖ - ε < ‖α (e.symm x')‖; rw [← StarAlgEquiv.norm_map e.symm x']
      exact hαnorm _ (Finset.mem_image_of_mem e.symm hx')
  · refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · have heq : (fun n ↦ ‖e (β n (x * y)) - e (β n x) * e (β n y)‖) =
          fun n ↦ ‖β n (x * y) - β n x * β n y‖ :=
        funext fun n ↦ by rw [← map_mul, ← map_sub, StarAlgEquiv.norm_map]
      exact heq ▸ hβmul x y
    · exact (funext fun n ↦ StarAlgEquiv.norm_map e (β n x)) ▸ hβnorm x
  · intro n; change CStarAlgebra.CuntzSubequiv (e (γ n (e.symm 1))) a'
    rw [map_one e.symm, ← e.apply_symm_apply a']
    exact (CStarAlgebra.cuntzSubequiv_map_equiv_iff e).mpr (hcuntz n)

/-- Any injective non-unital $*$-algebra homomorphism $\iota : D \hookrightarrow A$ from a unital
$C^*$-algebra $D$ onto a hereditary $C^*$-subalgebra of $A$ identifies $D$ with the corner
$p A p$ at the projection $p = \iota(1)$. -/
theorem exists_unital_hereditary_corner_equiv {A D : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra D]
    (ι : D →⋆ₙₐ[ℂ] A) (hι : Function.Injective ι)
    (hHer : (NonUnitalStarAlgHom.range ι).IsHereditary) :
    ∃ (p : A) (hp : IsStarProjection p), Nonempty (D ≃⋆ₐ[ℂ] hp.corner) := by
  classical
  let p : A := ι 1
  have hp : IsStarProjection p := ⟨by change ι 1 * ι 1 = ι 1; rw [← map_mul, one_mul],
    by change star (ι 1) = ι 1; rw [← map_star, star_one]⟩
  have hmem : ∀ y : D, ι y ∈ hp.corner := fun y ↦ by
    rw [hp.mem_corner_iff]; change ι 1 * ι y * ι 1 = ι y
    rw [← map_mul, ← map_mul, one_mul, mul_one]
  have hp_mem : p ∈ NonUnitalStarAlgHom.range ι := ⟨1, rfl⟩
  have hsurj_sa : ∀ w : hp.corner, IsSelfAdjoint w → ∃ y : D, ι y = w := fun w hw ↦ by
    have hneg : 0 ≤ (w : A) + ‖(w : A)‖ • p := by
      have hle : -(‖w‖ • (1 : hp.corner)) ≤ w := by
        have h1 := hw.neg.le_algebraMap_norm_self
        rw [norm_neg, Algebra.algebraMap_eq_smul_one] at h1
        exact neg_le.mp h1
      have h0 : 0 ≤ w + ‖w‖ • (1 : hp.corner) := neg_le_iff_add_nonneg.mp hle
      exact (h0 : (0 : A) ≤ ((w + ‖w‖ • (1 : hp.corner) : hp.corner) : A))
    have hupper : (w : A) + ‖(w : A)‖ • p ≤ (2 * ‖(w : A)‖) • p := by
      have hle : w ≤ ‖w‖ • (1 : hp.corner) := by
        simpa [Algebra.algebraMap_eq_smul_one] using hw.le_algebraMap_norm_self
      have hle' : w + ‖w‖ • (1 : hp.corner) ≤ ‖w‖ • (1 : hp.corner) + ‖w‖ • (1 : hp.corner) :=
        add_le_add_left hle (‖w‖ • (1 : hp.corner))
      have hA : ((w + ‖w‖ • (1 : hp.corner) : hp.corner) : A) ≤
          ((‖w‖ • (1 : hp.corner) + ‖w‖ • (1 : hp.corner) : hp.corner) : A) := hle'
      change (w : A) + ‖w‖ • p ≤ ‖w‖ • p + ‖w‖ • p at hA
      simpa [two_mul, add_smul] using hA
    have hrhs_mem : ((2 * ‖(w : A)‖) • p) ∈ NonUnitalStarAlgHom.range ι :=
      (NonUnitalStarAlgHom.range ι).smul_mem (((2 * ‖(w : A)‖ : ℝ) : ℂ)) hp_mem
    obtain ⟨u, hu⟩ := hHer.mem_of_nonneg_of_le hrhs_mem hneg hupper
    refine ⟨u - ‖(w : A)‖ • (1 : D), ?_⟩
    rw [map_sub, ← Complex.coe_smul, map_smul, Complex.coe_smul]
    change ι u - ‖(w : A)‖ • p = (w : A)
    have hu' : ι u = (w : A) + ‖(w : A)‖ • p := hu
    rw [hu']
    exact add_sub_cancel_right _ _
  have hsurj : ∀ z : hp.corner, ∃ y : D, ι y = z := fun z ↦ by
    obtain ⟨y₁, hy₁⟩ := hsurj_sa (ℜ z : hp.corner) (ℜ z).2
    obtain ⟨y₂, hy₂⟩ := hsurj_sa (ℑ z : hp.corner) (ℑ z).2
    refine ⟨y₁ + Complex.I • y₂, ?_⟩
    rw [map_add, map_smul, hy₁, hy₂]
    exact congrArg Subtype.val (realPart_add_I_smul_imaginaryPart z)
  let f : D →⋆ₐ[ℂ] hp.corner :=
    { toFun := fun y ↦ ⟨ι y, hmem y⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun x y ↦ Subtype.ext (map_mul ι x y)
      map_zero' := Subtype.ext (map_zero ι)
      map_add' := fun x y ↦ Subtype.ext (map_add ι x y)
      commutes' := fun c ↦ Subtype.ext <| by
        change ι (algebraMap ℂ D c) = ↑(algebraMap ℂ hp.corner c)
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul]; rfl
      map_star' := fun x ↦ Subtype.ext (map_star ι x) }
  exact ⟨p, hp, ⟨StarAlgEquiv.ofBijective f
    ⟨fun _ _ h ↦ hι (congrArg Subtype.val h), fun z ↦ by
      obtain ⟨y, hy⟩ := hsurj z; exact ⟨y, Subtype.ext hy⟩⟩⟩⟩

private lemma exists_shift_gamma_eq_zero_of_finiteDimensional {P : CStarProperty.{u}}
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hS : CStarAlgebra.IsSimpleCStarAlgebra A) (hFin : FiniteDimensional ℂ A)
    (hATA : ∀ (ε : ℝ), 0 < ε → ∀ (F : Finset A) (a : A), 0 ≤ a → a ≠ 0 →
      ∃ (B : Type u) (_ : CStarAlgebra B) (_ : PartialOrder B) (_ : StarOrderedRing B),
        P B ∧
        ∃ (α : A →CP B) (β : ℕ → B →CP A) (γ : ℕ → A →CP A),
          (∀ n, IsContractiveCP (β n)) ∧ (∀ n, IsContractiveCP (γ n)) ∧
          (∀ n (x : A) (y : B), γ n x * β n y = 0 ∧ β n y * γ n x = 0) ∧
          (α 1 = 1 ∧ ∀ n, IsStarProjection (β n 1) ∧ IsStarProjection (γ n 1) ∧
            β n 1 + γ n 1 = 1) ∧
          (∀ x ∈ F, ∀ n, ‖x - γ n x - β n (α x)‖ < ε) ∧ IsApproxEmbedding α F ε ∧
          ((∀ x y : B, Tendsto (fun n ↦ ‖β n (x * y) - β n x * β n y‖) atTop (𝓝 0)) ∧
            (∀ x : B, Tendsto (fun n ↦ ‖β n x‖) atTop (𝓝 ‖x‖))) ∧
          (∀ n, CStarAlgebra.CuntzSubequiv (γ n 1) a))
    {ε : ℝ} (hε : 0 < ε) (F : Finset A) :
    ∃ (B : Type u) (_ : CStarAlgebra B) (_ : PartialOrder B) (_ : StarOrderedRing B),
      P B ∧
      ∃ (α : A →CP B) (β : ℕ → B →CP A),
        (∀ n, IsContractiveCP (β n)) ∧
        (α 1 = 1 ∧ ∀ n, β n 1 = 1) ∧
        (∀ x ∈ F, ∀ n, ‖x - β n (α x)‖ < ε) ∧ IsApproxEmbedding α F ε ∧
        ((∀ x y : B, Tendsto (fun n ↦ ‖β n (x * y) - β n x * β n y‖) atTop (𝓝 0)) ∧
          (∀ x : B, Tendsto (fun n ↦ ‖β n x‖) atTop (𝓝 ‖x‖))) := by
  classical
  have _ : Nontrivial A := (CStarAlgebra.isSimpleCStarAlgebra_iff A).mp hS |>.1
  let b := Module.finBasis ℂ A
  let C : ℝ := ∑ i, ‖(b.coord i).toContinuousLinearMap‖
  let δ : ℝ := min ε (1 / (4 * (C + 1)))
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hδ_pos : 0 < δ := lt_min hε (by positivity)
  let F' : Finset A := insert 1 (F ∪ Finset.image b Finset.univ)
  obtain ⟨B, iCS, iPO, iSOR, hPB, α, β, γ, hβc, _, horth, ⟨hα1, hproj⟩, hrem, hαemb,
    ⟨hβmul, hβnorm⟩, _⟩ := hATA δ hδ_pos F' 1 zero_le_one one_ne_zero
  let _ : CStarAlgebra B := iCS; let _ : PartialOrder B := iPO; let _ : StarOrderedRing B := iSOR
  have hcomm_basis (n : ℕ) (i : Fin (Module.finrank ℂ A)) :
      ‖(β n 1) * b i - b i * (β n 1)‖ ≤ 2 * δ := by
    let p : A := β n 1
    let q : A := γ n 1
    obtain ⟨hp_proj, hq_proj, hpq_sum⟩ := hproj n
    have hiF' : b i ∈ F' := Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem b (Finset.mem_univ i)))
    have hrem_i := hrem (b i) hiF' n
    have hpγ : p * γ n (b i) = 0 := (horth n (b i) 1).2
    have hβq : β n (α (b i)) * q = 0 := (horth n 1 (α (b i))).2
    have hγp : γ n (b i) * p = 0 := (horth n (b i) 1).1
    have hqβ : q * β n (α (b i)) = 0 := (horth n 1 (α (b i))).1
    have hp_x_q : ‖p * b i * q‖ < δ := by
      have heq : p * (b i - γ n (b i) - β n (α (b i))) * q = p * b i * q := by
        calc p * (b i - γ n (b i) - β n (α (b i))) * q
            = p * b i * q - (p * γ n (b i)) * q - p * (β n (α (b i)) * q) := by noncomm_ring
          _ = p * b i * q := by rw [hpγ, hβq]; simp
      rw [← heq]
      calc ‖p * (b i - γ n (b i) - β n (α (b i))) * q‖
          ≤ ‖p‖ * ‖b i - γ n (b i) - β n (α (b i))‖ * ‖q‖ := norm_mul₃_le
        _ ≤ 1 * ‖b i - γ n (b i) - β n (α (b i))‖ * 1 := by
            gcongr
            · exact hp_proj.norm_le
            · exact hq_proj.norm_le
        _ < δ := by simpa using hrem_i
    have hq_x_p : ‖q * b i * p‖ < δ := by
      have heq : q * (b i - γ n (b i) - β n (α (b i))) * p = q * b i * p := by
        calc q * (b i - γ n (b i) - β n (α (b i))) * p
            = q * b i * p - q * (γ n (b i) * p) - (q * β n (α (b i))) * p := by noncomm_ring
          _ = q * b i * p := by rw [hγp, hqβ]; simp
      rw [← heq]
      calc ‖q * (b i - γ n (b i) - β n (α (b i))) * p‖
          ≤ ‖q‖ * ‖b i - γ n (b i) - β n (α (b i))‖ * ‖p‖ := norm_mul₃_le
        _ ≤ 1 * ‖b i - γ n (b i) - β n (α (b i))‖ * 1 := by
            gcongr
            · exact hq_proj.norm_le
            · exact hp_proj.norm_le
        _ < δ := by simpa using hrem_i
    have hdiff_eq : p * b i - b i * p = p * b i * q - q * b i * p := by
      have hq_eq : q = 1 - p := eq_sub_of_add_eq' hpq_sum
      rw [hq_eq]; noncomm_ring
    rw [hdiff_eq]
    exact (norm_sub_le _ _).trans (by linarith)
  have htri (n : ℕ) : β n 1 = 0 ∨ γ n 1 = 0 := by
    by_contra hboth; push Not at hboth
    rcases hboth with ⟨hp0, hq0⟩
    obtain ⟨w, hw0⟩ := exists_mul_mul_ne_zero_of_isSimple hS hp0 hq0
    let p : A := β n 1
    let q : A := γ n 1
    let x : A := (‖p * w * q‖⁻¹ : ℝ) • (p * w * q)
    have hnorm_pos : 0 < ‖p * w * q‖ := norm_pos_iff.mpr hw0
    have hx_norm : ‖x‖ = 1 := by
      dsimp [x]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    obtain ⟨hp_proj, _, hpq_sum⟩ := hproj n
    have hqp : q * p = 0 := by
      have hq_eq : q = 1 - p := eq_sub_of_add_eq' hpq_sum
      rw [hq_eq, sub_mul, one_mul, hp_proj.isIdempotentElem.eq, sub_self]
    have hpx : p * x = x := by
      dsimp [x]; rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, hp_proj.isIdempotentElem.eq]
    have hxp : x * p = 0 := by
      dsimp [x]; rw [smul_mul_assoc, mul_assoc p w q, mul_assoc p (w * q) p]
      have hwqp : (w * q) * p = 0 := by rw [mul_assoc, hqp, mul_zero]
      rw [hwqp, mul_zero, smul_zero]
    have h1 : ‖p * x - x * p‖ = 1 := by rw [hpx, hxp, sub_zero, hx_norm]
    have hx_repr : x = ∑ i, b.coord i x • b i := (b.sum_repr x).symm
    have hcomm_x : ‖p * x - x * p‖ ≤ 2 * δ * C := by
      have hdecomp : p * x - x * p = ∑ i, b.coord i x • (p * b i - b i * p) := by
        conv_lhs => rw [hx_repr]
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_smul_comm, smul_mul_assoc, smul_sub]
      rw [hdecomp]
      calc ‖∑ i, b.coord i x • (p * b i - b i * p)‖
          ≤ ∑ i, ‖b.coord i x • (p * b i - b i * p)‖ := norm_sum_le _ _
        _ = ∑ i, ‖b.coord i x‖ * ‖p * b i - b i * p‖ := by simp [norm_smul]
        _ ≤ ∑ i, (‖(b.coord i).toContinuousLinearMap‖ * ‖x‖) * (2 * δ) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul
              ((b.coord i).toContinuousLinearMap.le_opNorm x) (hcomm_basis n i) (norm_nonneg _)
              (by positivity)
        _ = ∑ i, ‖(b.coord i).toContinuousLinearMap‖ * (2 * δ) := by
            simp only [hx_norm, mul_one]
        _ = 2 * δ * C := by
            rw [← Finset.sum_mul]; dsimp [C]; ring
    have h2δC_lt : 2 * δ * C < 1 := by
      have hδ_le : δ ≤ 1 / (4 * (C + 1)) := min_le_right _ _
      have h1' : 2 * δ * C ≤ 2 * (1 / (4 * (C + 1))) * C := by gcongr
      have h2' : 2 * (1 / (4 * (C + 1))) * C = C / (2 * (C + 1)) := by
        field_simp [show C + 1 ≠ 0 by positivity]; ring
      have h3' : C / (2 * (C + 1)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    linarith
  have hev_p0 : ∀ᶠ n in atTop, β n 1 ≠ 0 := by
    have h1_ev : ∀ᶠ n in atTop, 1 / 2 < ‖β n 1‖ := by
      have hδ_le : δ ≤ 1 / 4 := (min_le_right _ _).trans (by
        have h1 : 1 ≤ C + 1 := by linarith
        rw [div_le_iff₀ (by positivity)]
        linarith)
      have hB : Nontrivial B := ⟨⟨1, 0, fun h10 ↦ by
        have hgt := hαemb.2 1 (Finset.mem_insert_self 1 _)
        rw [norm_one, hα1, h10, norm_zero] at hgt
        linarith⟩⟩
      exact (tendsto_order.mp (hβnorm 1)).1 (1 / 2) (by rw [norm_one]; norm_num)
    filter_upwards [h1_ev] with n hn
    intro h0; rw [h0, norm_zero] at hn; norm_num at hn
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_p0
  have hγ_zero (n : ℕ) : γ (n + N₀) 1 = 0 :=
    (htri (n + N₀)).resolve_left (hN₀ (n + N₀) (Nat.le_add_left N₀ n))
  refine ⟨B, iCS, iPO, iSOR, hPB, α, fun n ↦ β (n + N₀), fun n ↦ hβc (n + N₀), ⟨hα1, fun n ↦ ?_⟩,
    fun x hx n ↦ ?_, ⟨fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩,
    ⟨fun x y ↦ (hβmul x y).comp (tendsto_add_atTop_nat N₀),
     fun x ↦ (hβnorm x).comp (tendsto_add_atTop_nat N₀)⟩⟩
  · have hsum := (hproj (n + N₀)).2.2
    rw [hγ_zero n, add_zero] at hsum; exact hsum
  · have hγx : γ (n + N₀) x = 0 := by
      have hcp := (γ (n + N₀)).norm_apply_le x
      rw [hγ_zero n, norm_zero, zero_mul] at hcp
      exact norm_eq_zero.mp (le_antisymm hcp (norm_nonneg _))
    have hlt := hrem x (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)) (n + N₀)
    rw [hγx, sub_zero] at hlt
    exact hlt.trans_le (min_le_left _ _)
  · exact (hαemb.1 x (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
      y (Finset.mem_insert_of_mem (Finset.mem_union_left _ hy))).trans_le (min_le_left _ _)
  · have hle_m : δ ≤ ε := min_le_left _ _
    have hgt := hαemb.2 x (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
    linarith

private lemma isApproxEmbedding_cstarMatrixCP {A : Type u} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {m : ℕ} (hm : 1 ≤ m) (F : Finset (CStarMatrix (Fin m) (Fin m) A))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (F_A : Finset A) (δ : ℝ), 0 < δ ∧
      ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
        (α : A →CP B), α 1 = 1 → IsApproxEmbedding α F_A δ →
        IsApproxEmbedding (cstarMatrixCP m α) F ε := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let dOf (X : CStarMatrix (Fin m) (Fin m) A) : ℕ :=
    if hX : X = 0 then 0
    else
      let r : ℝ := max (‖X‖ - ε) (‖X‖ / 2)
      let hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
      let hr_nn : 0 ≤ r / ‖X‖ := div_nonneg (lt_max_of_lt_right (half_pos hX_pos)).le hX_pos.le
      let hr_lt : r / ‖X‖ < 1 :=
        (div_lt_one hX_pos).mpr (max_lt (sub_lt_self _ hε) (half_lt_self hX_pos))
      let hlim : Tendsto (fun d : ℕ ↦ (r / ‖X‖) ^ (2 ^ (d + 1))) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).comp
          ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1))
      ((tendsto_order.mp hlim).2 (1 / (4 * (m : ℝ) ^ 2)) (by positivity)).exists.choose
  have hdOf_spec (X : CStarMatrix (Fin m) (Fin m) A) (hX : X ≠ 0) :
      (max (‖X‖ - ε) (‖X‖ / 2)) ^ (2 ^ (dOf X + 1)) <
        ‖X‖ ^ (2 ^ (dOf X + 1)) / (4 * (m : ℝ) ^ 2) := by
    have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
    have hr_nn : 0 ≤ max (‖X‖ - ε) (‖X‖ / 2) / ‖X‖ :=
      div_nonneg (lt_max_of_lt_right (half_pos hX_pos)).le hX_pos.le
    have hr_lt : max (‖X‖ - ε) (‖X‖ / 2) / ‖X‖ < 1 :=
      (div_lt_one hX_pos).mpr (max_lt (sub_lt_self _ hε) (half_lt_self hX_pos))
    have hlim : Tendsto (fun d : ℕ ↦ (max (‖X‖ - ε) (‖X‖ / 2) / ‖X‖) ^ (2 ^ (d + 1)))
        atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).comp
        ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1))
    have hchosen :=
      ((tendsto_order.mp hlim).2 (1 / (4 * (m : ℝ) ^ 2)) (by positivity)).exists.choose_spec
    have hd_eq : dOf X =
        ((tendsto_order.mp hlim).2 (1 / (4 * (m : ℝ) ^ 2)) (by positivity)).exists.choose := by
      dsimp only [dOf]; split_ifs with h
      · exact absurd h hX
      · rfl
    rw [← hd_eq, div_pow] at hchosen
    have h1 := (div_lt_iff₀ (pow_pos hX_pos (2 ^ (dOf X + 1)))).mp hchosen
    linarith [show 1 / (4 * (m : ℝ) ^ 2) * ‖X‖ ^ (2 ^ (dOf X + 1)) =
      ‖X‖ ^ (2 ^ (dOf X + 1)) / (4 * (m : ℝ) ^ 2) by ring]
  let entries (M : CStarMatrix (Fin m) (Fin m) A) : Finset A :=
    Finset.univ.biUnion fun i : Fin m ↦ Finset.univ.image fun j : Fin m ↦ M i j
  have hmem_entries (M : CStarMatrix (Fin m) (Fin m) A) (i j : Fin m) :
      M i j ∈ entries M :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
  let F_X (X : CStarMatrix (Fin m) (Fin m) A) : Finset A :=
    entries X ∪ entries (star X) ∪
      (Finset.range (2 ^ dOf X + 1)).biUnion fun r ↦ entries ((star X * X) ^ r)
  let F_A : Finset A := F.biUnion F_X
  let cX (X : CStarMatrix (Fin m) (Fin m) A) : ℝ :=
    if X = 0 then 1
    else
      let d := dOf X
      let M := ‖X‖ ^ 2 + 1
      let denom := max 1 (((2 ^ d : ℕ) : ℝ) * M ^ (2 ^ d) * (m : ℝ) ^ 3 +
        ((2 ^ d - 1 : ℕ) : ℝ) * M ^ (2 ^ d) * (m : ℝ) ^ 3 + 1)
      (‖X‖ ^ (2 ^ (d + 1)) / (4 * (m : ℝ) ^ 2)) / denom
  have hcX_pos (X : CStarMatrix (Fin m) (Fin m) A) : 0 < cX X := by
    by_cases hX : X = 0
    · simp [cX, hX]
    · have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
      simp only [cX, hX, ↓reduceIte]; positivity
  let δ : ℝ := Finset.fold min (ε / ((m : ℝ) ^ 3 + 1)) cX F
  have hfold_pos : ∀ s : Finset (CStarMatrix (Fin m) (Fin m) A),
      0 < Finset.fold min (ε / ((m : ℝ) ^ 3 + 1)) cX s := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.fold_empty]; positivity
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]; exact lt_min (hcX_pos a) ih
  have hfold_le_init : ∀ s : Finset (CStarMatrix (Fin m) (Fin m) A),
      Finset.fold min (ε / ((m : ℝ) ^ 3 + 1)) cX s ≤ ε / ((m : ℝ) ^ 3 + 1) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.fold_insert ha]; exact (min_le_right _ _).trans ih
  have hfold_le_mem : ∀ (s : Finset (CStarMatrix (Fin m) (Fin m) A)), ∀ X ∈ s,
      Finset.fold min (ε / ((m : ℝ) ^ 3 + 1)) cX s ≤ cX X := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => intro _ h; exact absurd h (Finset.notMem_empty _)
    | insert a s ha ih =>
      intro X hX
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hX with rfl | hXs
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih X hXs)
  refine ⟨F_A, δ, hfold_pos F, fun B _ _ _ α hα1 hαemb ↦ ⟨fun X hX Y hY ↦ ?_, fun X hX ↦ ?_⟩⟩
  · have hδ_le : δ ≤ ε / ((m : ℝ) ^ 3 + 1) := hfold_le_init F
    have hmul_le : ∀ i j l : Fin m, ‖α (X i l * Y l j) - α (X i l) * α (Y l j)‖ ≤ δ :=
      fun i j l ↦ (hαemb.1 (X i l) (Finset.mem_biUnion.mpr ⟨X, hX, Finset.mem_union_left _
        (Finset.mem_union_left _ (hmem_entries X i l))⟩)
        (Y l j) (Finset.mem_biUnion.mpr ⟨Y, hY, Finset.mem_union_left _
          (Finset.mem_union_left _ (hmem_entries Y l j))⟩)).le
    have hnorm := norm_cstarMatrixCP_mul_sub_le α X Y hmul_le
    calc ‖cstarMatrixCP m α (X * Y) - cstarMatrixCP m α X * cstarMatrixCP m α Y‖
        ≤ (m : ℝ) ^ 3 * δ := hnorm
      _ ≤ (m : ℝ) ^ 3 * (ε / ((m : ℝ) ^ 3 + 1)) := by gcongr
      _ < ε := by
          have hm3 : (m : ℝ) ^ 3 < (m : ℝ) ^ 3 + 1 := by linarith
          calc (m : ℝ) ^ 3 * (ε / ((m : ℝ) ^ 3 + 1))
              = ε * ((m : ℝ) ^ 3 / ((m : ℝ) ^ 3 + 1)) := by ring
            _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr hm3) hε
            _ = ε := mul_one ε
  · by_cases hX0 : X = 0
    · subst hX0; simpa using hε
    · have hX_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX0
      let d : ℕ := dOf X
      let W : CStarMatrix (Fin m) (Fin m) A := star X * X
      let Z : CStarMatrix (Fin m) (Fin m) A := W ^ (2 ^ d)
      let M : ℝ := ‖X‖ ^ 2 + 1
      have hM1 : 1 ≤ M := by dsimp [M]; linarith [sq_nonneg ‖X‖]
      have hαc : IsContractiveCP α := isContractiveCP_of_map_one hα1
      have hαm_c : IsContractiveCP (cstarMatrixCP m α) := isContractiveCP_cstarMatrixCP m hαc
      have hW_le : ‖W‖ ≤ M := by
        dsimp [W, M]; rw [CStarRing.norm_star_mul_self, sq]; linarith
      obtain ⟨i₀, j₀, hij₀⟩ := exists_entry_norm_ge hm Z
      rw [norm_star_mul_self_pow_two_pow X d] at hij₀
      let denom : ℝ := max 1 (((2 ^ d : ℕ) : ℝ) * M ^ (2 ^ d) * (m : ℝ) ^ 3 +
        ((2 ^ d - 1 : ℕ) : ℝ) * M ^ (2 ^ d) * (m : ℝ) ^ 3 + 1)
      have hdenom_ge1 : 1 ≤ denom := le_max_left _ _
      have hδ_le_cX : δ ≤ (‖X‖ ^ (2 ^ (d + 1)) / (4 * (m : ℝ) ^ 2)) / denom := by
        simpa only [cX, hX0, ↓reduceIte, d, M, denom] using hfold_le_mem F X hX
      have hδ_le_q : δ ≤ ‖X‖ ^ (2 ^ (d + 1)) / (4 * (m : ℝ) ^ 2) :=
        hδ_le_cX.trans (div_le_self (by positivity) hdenom_ge1)
      have hZ_mem : Z i₀ j₀ ∈ F_A :=
        Finset.mem_biUnion.mpr ⟨X, hX, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨2 ^ d, Finset.mem_range.mpr (Nat.lt_succ_self _),
            hmem_entries Z i₀ j₀⟩)⟩
      have h3 : ‖X‖ ^ (2 ^ (d + 1)) / (m : ℝ) ^ 2 - ‖X‖ ^ (2 ^ (d + 1)) / (4 * (m : ℝ) ^ 2) <
          ‖α (Z i₀ j₀)‖ := by
        have hlt := hαemb.2 (Z i₀ j₀) hZ_mem
        linarith
      have h1 : ‖cstarMatrixCP m α Z - (cstarMatrixCP m α W) ^ (2 ^ d)‖ ≤
          ‖X‖ ^ (2 ^ (d + 1)) / (4 * (m : ℝ) ^ 2) := by
        have hk : 2 ^ d = (2 ^ d - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
        have hmul_r : ∀ r ≤ 2 ^ d - 1, ∀ i j l : Fin m,
            ‖α ((W ^ r) i l * W l j) - α ((W ^ r) i l) * α (W l j)‖ ≤ δ := fun r hr i j l ↦ by
          have hr_lt : r < 2 ^ d + 1 := Nat.lt_succ_of_le (hr.trans (Nat.sub_le _ 1))
          have h1mem : (W ^ r) i l ∈ F_A := Finset.mem_biUnion.mpr ⟨X, hX,
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr_lt,
              hmem_entries (W ^ r) i l⟩)⟩
          have h2mem : W l j ∈ F_A := Finset.mem_biUnion.mpr ⟨X, hX,
            Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨1,
              Finset.mem_range.mpr (Nat.lt_succ_of_le Nat.one_le_two_pow),
              by simpa only [pow_one] using hmem_entries W l j⟩)⟩
          exact (hαemb.1 _ h1mem _ h2mem).le
        have hmp := map_pow_approx_cstarMatrix α hαc hM1 hW_le (2 ^ d - 1) (hfold_pos F).le hmul_r
        rw [← hk] at hmp
        have hcoeff : ((2 ^ d - 1 : ℕ) : ℝ) * M ^ (2 ^ d) * (m : ℝ) ^ 3 ≤ denom :=
          (by linarith [show 0 ≤ ((2 ^ d : ℕ) : ℝ) * M ^ (2 ^ d) * (m : ℝ) ^ 3 by positivity] :
            _ ≤ ((2 ^ d : ℕ) : ℝ) * M ^ (2 ^ d) * (m : ℝ) ^ 3 +
              ((2 ^ d - 1 : ℕ) : ℝ) * M ^ (2 ^ d) * (m : ℝ) ^ 3 + 1).trans (le_max_right _ _)
        calc ‖cstarMatrixCP m α Z - (cstarMatrixCP m α W) ^ (2 ^ d)‖
            ≤ ((2 ^ d - 1 : ℕ) : ℝ) * M ^ (2 ^ d) * (m : ℝ) ^ 3 * δ := hmp
          _ ≤ denom * δ := mul_le_mul_of_nonneg_right hcoeff (hfold_pos F).le
          _ ≤ denom * ((‖X‖ ^ (2 ^ (d + 1)) / (4 * (m : ℝ) ^ 2)) / denom) :=
              mul_le_mul_of_nonneg_left hδ_le_cX (by positivity)
          _ = ‖X‖ ^ (2 ^ (d + 1)) / (4 * (m : ℝ) ^ 2) :=
              mul_div_cancel₀ _ (by positivity)
      have h2 : ‖(cstarMatrixCP m α W) ^ (2 ^ d) -
            (star (cstarMatrixCP m α X) * cstarMatrixCP m α X) ^ (2 ^ d)‖ ≤
          ‖X‖ ^ (2 ^ (d + 1)) / (4 * (m : ℝ) ^ 2) := by
        have hu : ‖cstarMatrixCP m α W‖ ≤ M := (hαm_c W).trans hW_le
        have hv : ‖star (cstarMatrixCP m α X) * cstarMatrixCP m α X‖ ≤ M := by
          rw [CStarRing.norm_star_mul_self, ← sq]
          exact (pow_le_pow_left₀ (norm_nonneg _) (hαm_c X) 2).trans (by dsimp [M]; linarith)
        have hpow := norm_pow_sub_pow_le_cstar _ _ hM1 hu hv (2 ^ d)
        have hmul_star : ∀ i j l : Fin m,
            ‖α ((star X) i l * X l j) - α ((star X) i l) * α (X l j)‖ ≤ δ := fun i j l ↦ by
          have h1mem : (star X) i l ∈ F_A := Finset.mem_biUnion.mpr ⟨X, hX,
            Finset.mem_union_left _ (Finset.mem_union_right _ (hmem_entries (star X) i l))⟩
          have h2mem : X l j ∈ F_A := Finset.mem_biUnion.mpr ⟨X, hX,
            Finset.mem_union_left _ (Finset.mem_union_left _ (hmem_entries X l j))⟩
          exact (hαemb.1 _ h1mem _ h2mem).le
        have hprod_le := norm_cstarMatrixCP_mul_sub_le α (star X) X hmul_star
        have hpow' : ‖(cstarMatrixCP m α W) ^ (2 ^ d) -
              (star (cstarMatrixCP m α X) * cstarMatrixCP m α X) ^ (2 ^ d)‖ ≤
            ((2 ^ d : ℕ) : ℝ) * M ^ (2 ^ d) *
              ‖cstarMatrixCP m α (star X * X) -
                cstarMatrixCP m α (star X) * cstarMatrixCP m α X‖ := by
          have heq_star : star (cstarMatrixCP m α X) = cstarMatrixCP m α (star X) :=
            (cstarMatrixCP_star m α X).symm
          rwa [← heq_star]
        have hcoeff : ((2 ^ d : ℕ) : ℝ) * M ^ (2 ^ d) * (m : ℝ) ^ 3 ≤ denom :=
          (by linarith [show 0 ≤ ((2 ^ d - 1 : ℕ) : ℝ) * M ^ (2 ^ d) * (m : ℝ) ^ 3 by positivity] :
            _ ≤ ((2 ^ d : ℕ) : ℝ) * M ^ (2 ^ d) * (m : ℝ) ^ 3 +
              ((2 ^ d - 1 : ℕ) : ℝ) * M ^ (2 ^ d) * (m : ℝ) ^ 3 + 1).trans (le_max_right _ _)
        calc ‖(cstarMatrixCP m α W) ^ (2 ^ d) -
                (star (cstarMatrixCP m α X) * cstarMatrixCP m α X) ^ (2 ^ d)‖
            ≤ ((2 ^ d : ℕ) : ℝ) * M ^ (2 ^ d) *
                ‖cstarMatrixCP m α (star X * X) -
                  cstarMatrixCP m α (star X) * cstarMatrixCP m α X‖ := hpow'
          _ ≤ ((2 ^ d : ℕ) : ℝ) * M ^ (2 ^ d) * ((m : ℝ) ^ 3 * δ) :=
              mul_le_mul_of_nonneg_left hprod_le (by positivity)
          _ = ((2 ^ d : ℕ) : ℝ) * M ^ (2 ^ d) * (m : ℝ) ^ 3 * δ := by ring
          _ ≤ denom * δ := mul_le_mul_of_nonneg_right hcoeff (hfold_pos F).le
          _ ≤ denom * ((‖X‖ ^ (2 ^ (d + 1)) / (4 * (m : ℝ) ^ 2)) / denom) :=
              mul_le_mul_of_nonneg_left hδ_le_cX (by positivity)
          _ = ‖X‖ ^ (2 ^ (d + 1)) / (4 * (m : ℝ) ^ 2) := mul_div_cancel₀ _ (by positivity)
      have hlt_r := lt_norm_cstarMatrixCP_of_pow_approx hm α X d (hdOf_spec X hX0) h1 h2 h3
      exact lt_of_le_of_lt (le_max_left _ _) hlt_r

/-- Permanence of $\mathrm{ATA}\mathcal{P}$ under $m \times m$ matrix amplification ($m \ge 1$),
assuming $\mathcal{P}$ is closed under $\mathrm{M}_m(-)$. -/
theorem InATAClass.cstarMatrix
    {P : CStarProperty.{u}} {m : ℕ}
    (hP_mat : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P B → P (CStarMatrix (Fin m) (Fin m) B))
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hm : 1 ≤ m) (hA : InATAClass P A) :
    InATAClass P (CStarMatrix (Fin m) (Fin m) A) := by
  classical
  rw [inATAClass_def] at hA ⊢
  rcases hA with ⟨hS, hATA⟩
  refine ⟨isSimpleCStarAlgebra_cstarMatrix_of_isSimple hm hS, fun ε hε F a ha ha0 ↦ ?_⟩
  obtain ⟨F_emb, δ₁, hδ₁, hEmb⟩ := isApproxEmbedding_cstarMatrixCP hm F hε
  let entries (M : CStarMatrix (Fin m) (Fin m) A) : Finset A :=
    Finset.univ.biUnion fun i : Fin m ↦ Finset.univ.image fun j : Fin m ↦ M i j
  let F_A : Finset A := F_emb ∪ F.biUnion entries
  let δ : ℝ := min δ₁ (ε / ((m : ℝ) ^ 2 + 1))
  have hδ_pos : 0 < δ := lt_min hδ₁ (by positivity)
  have hmem_F_A (X : CStarMatrix (Fin m) (Fin m) A) (hX : X ∈ F) (i j : Fin m) :
      X i j ∈ F_A :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨X, hX,
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩⟩)
  by_cases hFin : FiniteDimensional ℂ A
  · obtain ⟨B, iCS, iPO, iSOR, hPB, α, β, hβc, ⟨hα1, hβ1⟩, hrem, hαemb, ⟨hβmul, hβnorm⟩⟩ :=
      exists_shift_gamma_eq_zero_of_finiteDimensional hS hFin hATA hδ_pos F_A
    let _ : CStarAlgebra B := iCS; let _ : PartialOrder B := iPO
    let _ : StarOrderedRing B := iSOR
    refine ⟨CStarMatrix (Fin m) (Fin m) B, inferInstance, inferInstance, inferInstance,
      hP_mat B hPB, cstarMatrixCP m α, fun n ↦ cstarMatrixCP m (β n),
      fun _ ↦ zeroCP _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun n ↦ isContractiveCP_cstarMatrixCP m (hβc n)
    · exact fun _ X ↦ by simp
    · exact fun _ _ _ ↦ by simp
    · refine ⟨?_, fun n ↦ ⟨?_, .zero _, ?_⟩⟩
      · ext i j; by_cases hij : i = j
        · subst hij; simp [hα1]
        · simp [hij]
      · refine isStarProjection_cstarMatrixCP_one m ?_
        rw [hβ1 n]; exact .one A
      · ext i j; by_cases hij : i = j
        · subst hij; simp [hβ1 n]
        · simp [hij]
    · intro X hX n
      have hentry : ∀ i j : Fin m,
          ‖(X - zeroCP _ _ X - cstarMatrixCP m (β n) (cstarMatrixCP m α X)) i j‖ ≤ δ :=
        fun i j ↦ by
          simp only [zeroCP_apply, sub_zero, CStarMatrix.sub_apply, cstarMatrixCP_apply]
          exact (hrem (X i j) (hmem_F_A X hX i j) n).le
      calc ‖X - zeroCP _ _ X - cstarMatrixCP m (β n) (cstarMatrixCP m α X)‖
          ≤ (m : ℝ) ^ 2 * δ := norm_cstarMatrix_le_card_sq_mul _ hentry
        _ ≤ (m : ℝ) ^ 2 * (ε / ((m : ℝ) ^ 2 + 1)) := by
            gcongr; exact min_le_right _ _
        _ < ε := by
            have hm2 : (m : ℝ) ^ 2 < (m : ℝ) ^ 2 + 1 := by linarith
            calc (m : ℝ) ^ 2 * (ε / ((m : ℝ) ^ 2 + 1))
                = ε * ((m : ℝ) ^ 2 / ((m : ℝ) ^ 2 + 1)) := by ring
              _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr hm2) hε
              _ = ε := mul_one ε
    · refine hEmb B α hα1 ⟨fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩
      · exact (hαemb.1 x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy)).trans_le
          (min_le_left _ _)
      · have hle_d : δ ≤ δ₁ := min_le_left _ _
        have hgt := hαemb.2 x (Finset.mem_union_left _ hx)
        linarith
    · exact ⟨fun X Y ↦ tendsto_cstarMatrixCP_mul_sub hβmul X Y,
        fun X ↦ tendsto_cstarMatrixCP_norm hm hβc hβmul hβnorm X⟩
    · intro n; simp
  · obtain ⟨j₀, ha_jj_nn, ha_jj0, hdiag_le⟩ := exists_diag_pos_and_le_ofMatrixPos ha ha0
    obtain ⟨a₀, ha₀, ha₀0, hm_a₀_le⟩ :=
      exists_pos_nsmul_le_of_not_finiteDimensional hS hFin m ha_jj_nn ha_jj0
    obtain ⟨B, iCS, iPO, iSOR, hPB, α, β, γ, hβc, hγc, horth, ⟨hα1, hproj⟩, hrem, hαemb,
      ⟨hβmul, hβnorm⟩, hcuntz⟩ := hATA δ hδ_pos F_A a₀ ha₀ ha₀0
    let _ : CStarAlgebra B := iCS; let _ : PartialOrder B := iPO
    let _ : StarOrderedRing B := iSOR
    refine ⟨CStarMatrix (Fin m) (Fin m) B, inferInstance, inferInstance, inferInstance,
      hP_mat B hPB, cstarMatrixCP m α, fun n ↦ cstarMatrixCP m (β n),
      fun n ↦ cstarMatrixCP m (γ n), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun n ↦ isContractiveCP_cstarMatrixCP m (hβc n)
    · exact fun n ↦ isContractiveCP_cstarMatrixCP m (hγc n)
    · intro n X Y; constructor <;> ext i j <;>
      · simp only [CStarMatrix.mul_apply, cstarMatrixCP_apply, CStarMatrix.zero_apply]
        exact Finset.sum_eq_zero fun l _ ↦ by first | exact (horth n _ _).1 | exact (horth n _ _).2
    · refine ⟨?_, fun n ↦ ⟨isStarProjection_cstarMatrixCP_one m (hproj n).1,
        isStarProjection_cstarMatrixCP_one m (hproj n).2.1, ?_⟩⟩
      · ext i j; by_cases hij : i = j
        · subst hij; simp [hα1]
        · simp [hij]
      · ext i j; by_cases hij : i = j
        · subst hij; simp [(hproj n).2.2]
        · simp [hij]
    · intro X hX n
      have hentry : ∀ i j : Fin m,
          ‖(X - cstarMatrixCP m (γ n) X - cstarMatrixCP m (β n) (cstarMatrixCP m α X)) i j‖ ≤ δ :=
        fun i j ↦ (hrem (X i j) (hmem_F_A X hX i j) n).le
      calc ‖X - cstarMatrixCP m (γ n) X - cstarMatrixCP m (β n) (cstarMatrixCP m α X)‖
          ≤ (m : ℝ) ^ 2 * δ := norm_cstarMatrix_le_card_sq_mul _ hentry
        _ ≤ (m : ℝ) ^ 2 * (ε / ((m : ℝ) ^ 2 + 1)) := by gcongr; exact min_le_right _ _
        _ < ε := by
            have hm2 : (m : ℝ) ^ 2 < (m : ℝ) ^ 2 + 1 := by linarith
            calc (m : ℝ) ^ 2 * (ε / ((m : ℝ) ^ 2 + 1))
                = ε * ((m : ℝ) ^ 2 / ((m : ℝ) ^ 2 + 1)) := by ring
              _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr hm2) hε
              _ = ε := mul_one ε
    · refine hEmb B α hα1 ⟨fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩
      · exact (hαemb.1 x (Finset.mem_union_left _ hx) y (Finset.mem_union_left _ hy)).trans_le
          (min_le_left _ _)
      · have hle_d : δ ≤ δ₁ := min_le_left _ _
        have hgt := hαemb.2 x (Finset.mem_union_left _ hx)
        linarith
    · exact ⟨fun X Y ↦ tendsto_cstarMatrixCP_mul_sub hβmul X Y,
        fun X ↦ tendsto_cstarMatrixCP_norm hm hβc hβmul hβnorm X⟩
    · intro n
      have hγ_nn : 0 ≤ cstarMatrixCP m (γ n) 1 :=
        (isStarProjection_cstarMatrixCP_one m (hproj n).2.1).nonneg
      have hγ_eq : cstarMatrixCP m (γ n) 1 =
          CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin m ↦ γ n 1) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      have hW_le : CuntzSemigroup.ofMatrixPos (cstarMatrixCP m (γ n) 1) hγ_nn ≤
          CuntzSemigroup.ofMatrixPos a ha := by
        have h1 : CuntzSemigroup.ofMatrixPos (cstarMatrixCP m (γ n) 1) hγ_nn ≤
            m • CuntzSemigroup.ofLevelOne (γ n 1) (hproj n).2.1.nonneg := by
          have heq : CuntzSemigroup.ofMatrixPos (cstarMatrixCP m (γ n) 1) hγ_nn =
              CuntzSemigroup.ofMatrixPos
                (CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin m ↦ γ n 1))
                (MatrixPositive.nonneg_ofMatrix_diagonal fun _ ↦ (hproj n).2.1.nonneg) := by
            rw [CuntzSemigroup.ofMatrixPos_def, CuntzSemigroup.ofMatrixPos_def]
            congr 1; exact MatrixPositive.eq_of_size_eq rfl fun i j ↦
              congrArg (fun M : CStarMatrix (Fin m) (Fin m) A ↦ M i j) hγ_eq
          rw [heq]; exact nsmul_ofLevelOne_le_cstarMatrix (hproj n).2.1.nonneg
        have h2 : CuntzSemigroup.ofLevelOne (γ n 1) (hproj n).2.1.nonneg ≤
            CuntzSemigroup.ofLevelOne a₀ ha₀ :=
          (CuntzSemigroup.ofLevelOne_le_ofLevelOne_iff (hproj n).2.1.nonneg ha₀).mpr (hcuntz n)
        exact h1.trans ((nsmul_le_nsmul_right h2 m).trans (hm_a₀_le.trans hdiag_le))
      exact (CuntzSemigroup.ofMatrixPos_le_ofMatrixPos_iff hγ_nn ha).mp hW_le

end ATAMatrixPermanence

end Papers.arxiv_2101_09881
