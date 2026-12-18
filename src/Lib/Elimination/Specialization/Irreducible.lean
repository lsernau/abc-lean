import Lib.Elimination.Specialization.Reduction
import Lib.Elimination.Variety.GenericSection

/-!
# Irreducibility of a variety of bounded height modulo a large prime

This file proves an effective form of the Bertini–Noether theorem, in which a zero of full dimension
of the reduction is assumed, not constructed. Let `I` be a prime ideal of complex polynomials with
zero set of dimension at most `n`. Let it be cut out by polynomials with algebraic coefficients,
with the number of variables and all degrees and heights bounded in terms of `σ s`, where `σ` grows
at least like a tower of exponentials (`GrowthScale`, with `σ.Absorbs id`). Let `p > σ (s + c)` be
prime, with `c` an absolute constant. Let these coefficients lie in the valuation ring `Λ`, in a
field `K ⊆ ℂ`, of a place of `ℂ` over `p`, and let `ρ` map `Λ` to the residue field `k` of the
place, an algebraic closure of `𝔽_p`. The
*reduction* of `I` consists of the images under `ρ` of the members of `I` with coefficients in `Λ`.

A zero `y` of the reduction with transcendence degree at least `n` over `k` is generic: every
polynomial over `k` that vanishes at `y` vanishes at every zero of the reduction
(`PadicPlace.specializesOver_of_le_pointDim`). The idea is that numbers of small height satisfy
the same small equations as their residues, so zeros and equations over `k` have partners over `ℂ`
(`PadicPlace.exists_partner`, `PadicPlace.exists_complex_polynomial`). The last and the main result
serve `New.Period.IntegralModel.GoodPrimes.Fibre`.

Reference: Fried, Jarden, Field Arithmetic, 3rd ed., 2008, p. 179, Prop. 10.4.2 (Bertini–Noether);
Ostrowski, 1919; Noether, 1922.
-/

open MvPolynomial Set Size IsLocalRing

namespace PadicPlace

variable {p : ℕ} [Fact p.Prime] (v : PadicPlace p) {K L ι : Type} [Field K] [Algebra K ℂ]
  [Field L] [Algebra v.Residue L] [Fintype ι] {σ : GrowthScale} {s : ℕ} {y : ι → L}
  {I : Ideal (MvPolynomial ι ℂ)} (hσ : σ.Absorbs id) (large : σ (s + 130) < p)
  (card : Fintype.card ι ≤ σ s) (cut : I.IsCutOutBy
    (map (algebraMap (v.integers K) ℂ) '' smallPolys (σ s) ι))
include card cut

local notation "k" => Residue v
local notation:max "j" => algebraMap (integers v K) ℂ
local notation:max "ρ" => algebraMap (integers v K) k

/-- The roots of nonzero integer polynomials of degree and logarithmic height at most `σ s`. -/
local notation "S" => smallPolyRoots (σ s) ∅

/-- **A zero of the reduction has a complex partner**, that is, a zero of `I` of no smaller
dimension with the same small equations. Let `Λ` be the integers of `K` at `v`, with the inclusion
`j` in `ℂ` and the map `ρ` to the residue field `k`, and let `S` be its elements of size (degree and
logarithmic height) `σ s`. Let the ideal `I`, in at most `σ s` variables, be cut out by polynomials
of size `σ s` over `S`. Let `σ` grow fast (`σ.Absorbs id`).
Let the finite set `H ⊆ ℂ × k` hold the pairs `(j a, ρ a)`, `a ∈ S`, and let its first and
second components satisfy the same integer equations of size `σ (t + 11)`, where `s ≤ t`. Let `y` be
a common zero of the images under `ρ` of the members of `I` of size `σ s` over `S`. Then some zero
`w` of `I` has at least the transcendence degree of `y` and satisfies the same equations of size
`σ t`, where the constants are the first components of `H` for `w` and the second for `y`. -/
theorem exists_partner {H : Set (ℂ × k)} (subset : (j).prod ρ '' S ⊆ H) {t : ℕ} (le : s ≤ t)
    (alike : SameSmallRelationsAt σ H (t + 11))
    (hy : ∀ P ∈ smallPolys (σ s) ι, map j P ∈ I → aeval y (map ρ P) = 0) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (w : ι → Ω), w ∈ zeroLocus Ω I ∧
      pointDim k y ≤ pointDim ℂ w ∧ ∀ P ∈ smallPolysOver (σ t) H ι,
        aeval w (map (.fst ℂ k) P) = 0 ↔ aeval y (map (.snd ℂ k) P) = 0 := by
  -- Take a point `w` with the same small equations as `y`, keeping a transcendence basis `T` among
  -- the coordinates independent.
  obtain ⟨T, card_eq : T.card = pointDim k y, free : AlgebraicIndependent k fun i : T ↦ y i, -⟩ :=
    exists_finset_algebraicIndependent_card_eq_pointDim (K := k) y
  obtain ⟨w, free_w : AlgebraicIndependent ℂ fun i : T ↦ w i, same⟩ :=
    alike.exists_algebraicIndependent_aeval_eq_zero_iff (by small) free
  refine ⟨_, _, _, w, cut.mem_zeroLocus fun Q mem hQ ↦ ?_,
    by simpa [card_eq] using free_w.card_le_pointDim (x := w), same⟩
  -- It is a zero of the small members `Q` of `I`, which come from `Λ`.
  obtain ⟨R, small, rfl : map j R = Q⟩ := hQ
  have pair : map ((j).prod ρ) R ∈ smallPolysOver (σ t) H ι :=
    smallPolysOver_mono (σ.mono le) subset ((image_map_smallPolysOver _).le ⟨R, small, rfl⟩)
  have transfer : aeval w (map j R) = 0 ↔ aeval y (map ρ R) = 0 := by
    simpa [map_map] using same _ pair
  exact transfer.2 (hy R small mem)

include hσ large

/-- **Transfer of an equation to characteristic zero.** Let `I`, `j`, `ρ` and `S` be as in
`exists_partner`, let `σ` grow fast (`σ.Absorbs id`) and `p > σ (s + 130)`. Let `I` be prime with a
zero set of dimension at most `n`. For a polynomial `F` over `k` of degree at most `σ (s + 81)`
there is a complex polynomial `G`, all of whose monomials occur in `F`, with two properties.
1. If `F` vanishes at the reduction of a point `a` of size `σ s`, then `G` vanishes at `a`.
2. If `G` lies in `I`, then `F` vanishes at each zero `y` of the reduction of `I`. Conversely, if
   `F` vanishes at one such `y` of transcendence degree at least `n`, then `G` lies in `I`. -/
theorem exists_complex_polynomial [I.IsPrime] {n : ℕ} (dim : ZerosDimLE I n)
    {F : MvPolynomial ι k} (degree : F.totalDegree ≤ σ (s + 81)) :
    ∃ G : MvPolynomial ι ℂ, G.support ⊆ F.support ∧
      (∀ a : ι → v.ring, (∀ i, (a i).1 ∈ S) →
        eval (residue _ ∘ a) F = 0 → eval (a · : ι → ℂ) G = 0) ∧
      ∀ {L : Type} [Field L] [Algebra k L] {y : ι → L},
        (∀ P, map j P ∈ I → aeval y (map ρ P) = 0) →
          (G ∈ I → aeval y F = 0) ∧ (n ≤ pointDim k y → aeval y F = 0 → G ∈ I) := by
  -- Small numbers satisfy the same small equations as their reductions. Match the coefficients of
  -- `F` with complex numbers too, so that `F` is the second component of a polynomial `P` whose
  -- constants lie in a set `H ⊆ ℂ × k` of matched pairs. `P` has level `s + 83`; this lifting and
  -- `exists_partner` cost `11` levels each.
  have constants :
      SameSmallRelationsAt σ (v.ring.subtype.prod (residue _) '' S) (s + 83 + 11 + 11) :=
    v.sameSmallRelationsAt (E := ℂ) hσ large (by omega) _
  obtain ⟨H, subset, alike : SameSmallRelationsAt σ H (s + 83 + 11), lift⟩ :=
    constants.exists_small_polynomial_of_totalDegree_le (by small) (fun _ : Unit ↦ degree)
      (σ.one_le _)
  obtain ⟨P, hP : P ∈ smallPolysOver (σ (s + 83)) H ι, rfl : map (.snd ℂ k) P = F⟩ := lift ()
  have low : SameSmallRelations (σ (s + 83)) H := (alike.of_le (by omega)).sameSmallRelations
  have reduction (a : v.ring) (small : a.1 ∈ S) : (a.1, residue _ a) ∈ H :=
    subset ⟨a, (map_mem_smallPolyRoots_iff v.ring.subtype_injective).1 (by simpa), rfl⟩
  refine ⟨map (.fst ℂ k) P, (low.support_map_eq hP).le, fun a small ↦ ?points,
    fun {_ _ _ y} hy ↦ ?zeros⟩
  case points =>
    -- The pairs of coordinates lie in `H`, so the two points satisfy the same small equations.
    have point : Prod.map (algebraMap ℂ ℂ) (algebraMap k k) '' H ∪
        pairs (a ·) (residue _ ∘ a) ⊆ H :=
      union_subset (by simp) (range_subset_iff.2 fun i ↦ reduction (a i) (small i))
    exact (sameSmallRelations_image_algebraMap_union_pairs.1 (low.mono le_rfl point) P hP).2
  case zeros =>
    -- The partner `w` of `y` is a zero of `I`, and a generic one if `y` has full dimension.
    have matched : (j).prod ρ '' S ⊆ H := image_subset_iff.2 fun a small ↦
      reduction (algebraMap _ _ a) (map_mem_smallPolyRoots integers.injective (by simp) small)
    obtain ⟨Ω, _, _, w, zero : w ∈ zeroLocus Ω I, le : pointDim k y ≤ pointDim ℂ w, same⟩ :=
      v.exists_partner card cut matched le_self_add alike fun P _ ↦ hy P
    replace same : aeval w (map (.fst ℂ k) P) = 0 ↔ aeval y (map (.snd ℂ k) P) = 0 := same P hP
    refine ⟨fun mem ↦ same.1 (zero _ mem), fun full root ↦ ?_⟩
    have generic : RingHom.ker (aeval w) = I := by
      simpa [Ideal.minimalPrimes_eq_subsingleton_self] using dim.ker_mem zero (full.trans le)
    exact generic.le (same.2 root)

/-- **Bertini–Noether**, given a zero of full dimension. Let the sequence `σ` grow fast
(`σ.Absorbs id`). Let `Λ` be the integers of `K` at a place over a prime `p > σ (s + 130)`, with the
inclusion `j` in `ℂ` and the map `ρ` to the residue field `k`. Let the prime ideal `I`, in at most
`σ s` variables, be cut out by polynomials over `Λ` of size (degree and logarithmic height) `σ s`,
and have a zero set of dimension at most `n`. Let `y` and `z` be zeros of the reduction of `I` to
`k`. If the transcendence degree of `y` is at least `n`, then `y` specializes to `z`: every
polynomial over `k` that vanishes at `y` vanishes at `z`. -/
theorem specializesOver_of_le_pointDim [I.IsPrime] {n : ℕ} (dim : ZerosDimLE I n)
    (hy : ∀ P, map j P ∈ I → aeval y (map ρ P) = 0) (le : n ≤ pointDim k y)
    {L' : Type} [Field L'] [Algebra k L'] {z : ι → L'}
    (hz : ∀ P, map j P ∈ I → aeval z (map ρ P) = 0) :
    SpecializesOver k y z := by
  -- Let `E` be the reductions of the small members of `I`. Each zero `ξ` of `E` has a partner on
  -- the zero set of `I`, so its dimension is at most `n`.
  let E := map ρ '' {P ∈ smallPolys (σ s) ι | map j P ∈ I}
  have dim_E : ZerosDimLE (.span E) n := fun _ _ _ ξ zero ↦ by
    obtain ⟨_, _, _, w, root, dim_le : pointDim k ξ ≤ pointDim ℂ w, -⟩ :=
      v.exists_partner card cut subset_rfl le_rfl (v.sameSmallRelationsAt hσ large le_self_add ρ)
        fun P small mem ↦ zero _ (Ideal.subset_span ⟨P, ⟨small, mem⟩, rfl⟩)
    exact dim_le.trans (dim root)
  -- So `y` is the generic point of a component, which is cut out by its equations `F` of small
  -- degree.
  have component : RingHom.ker (aeval y) ∈ (Ideal.span E).minimalPrimes :=
    dim_E.ker_mem ((zeroLocus_span E).ge (forall_mem_image.2 fun P hP ↦ hy P hP.2)) le
  have small : E ⊆ smallPolysOver (σ s) (ρ '' S) ι :=
    (image_mono (sep_subset ..)).trans (image_map_smallPolysOver ρ).le
  have family : IsSmallFamily σ (s + 11) (ρ '' S) (range y) :=
    isSmallFamily_of_mem_minimalPrimes (by small) (fun _ hF ↦ by small [small hF]) component
  refine family.specializesOver_of_totalDegree_le Submodule.subset_span fun F root degree ↦ ?_
  -- The complex counterpart `G` of `F` lies in `I`, as `F` vanishes at `y`. So `F` vanishes at `z`.
  obtain ⟨G, -, -, zeros⟩ := v.exists_complex_polynomial hσ large card cut dim degree
  have mem : G ∈ I := (zeros hy).2 le (root y rfl)
  exact (zeros hz).1 mem

end PadicPlace
