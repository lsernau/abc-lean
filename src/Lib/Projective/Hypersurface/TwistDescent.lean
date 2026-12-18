import Lib.Elimination.Arithmetic.HeightBound
import Lib.Height.GaloisDescent
import Lib.Projective.Hypersurface.Isomorphism

/-!
# Descent of a translate of small height to the base field

This file bounds the height of an equation over a number field `K` for a hypersurface, given a
bounded equation for it over the algebraic closure `L`. Let `y` be a form over `K` of degree `d ≥ 3`
in `n` variables, with good reduction in the given coordinates outside a finite set `S` of primes.
Its translates are the forms `y ∘ g`, `g ∈ GL n`. Heights are compared with
`cond S = 1 + ∑_{v ∈ S} log N v + log |disc K|`.

Suppose that each coefficient of a translate `y ∘ g` over `L` is a root of a nonzero polynomial
`P(X, c)`, where `P` has integer coefficients and bounded degree and height, and `c` is a bounded
number of elements of `K` of height `O(cond S)`. Then some translate over `K` has height `O(cond S)`
(`HasSmallTranslate.exists_pullback_mem_lowNumbersOfLevel`). Indeed the entries of the cocycle
`g⁻¹ σ(g)` satisfy equations of the same kind, as it carries `y ∘ g` to its conjugate and `d ≥ 3`
(`entry_mem_smallPolyRoots`). Also `g` is integral wherever both forms have good reduction. So the
cocycle is trivial on inertia outside few primes (`map_eq_self_of_mem_inertia`), and an effective
form of Hilbert's Theorem 90 applies. In the statements every bound is a term `𝓈 s` of one
fast-growing sequence (a `GrowthScale`, which for the descent has to absorb `id`).
`New.Faltings.Shafarevich.Hypersurfaces.SmallTranslate` uses the result.

Reference: Javanpeykar, Loughran, Complete intersections: moduli, Torelli, and good reduction, 2017
(arXiv 1505.02249), Thm 4.10 (finitely many twists with good reduction).
-/

open MvPolynomial Form NumberField IsDedekindDomain Module Hypersurface Size Matrix

namespace Shafarevich.Hypersurface

open Set

variable {n d s : ℕ} {𝓈 : GrowthScale} {K L : Type} [Field K] [Field L] [Algebra K L]

/-- **Inertia fixes an integral matrix whose cocycle is small.** Let the entries of the cocycle
`g⁻¹ σ(g)` be roots of nonzero polynomials over `ℤ[W]` of degree and logarithmic height at most a
term `𝓈 s` of a fast-growing sequence (`smallPolyRoots`). Let the valuation ring `O` contain all
such roots for `𝓈 (s + 12)`, and let `g ∈ GL_n(O)`. Then the inertia group of `O` fixes `g`. -/
theorem map_eq_self_of_mem_inertia {W : Set L} {O : ValuationSubring L} {g : GL (Fin n) L}
    (cocycle : ∀ (σ : Gal(L/K)) i j, (g⁻¹.val * g.val.map σ) i j ∈ smallPolyRoots (𝓈 s) W)
    (integral : smallPolyRoots (𝓈 (s + 12)) W ⊆ O) (hg : g ∈ O.toSubring.generalLinear (Fin n))
    {σ : Gal(L/K)} (inertial : σ ∈ O.inertia Gal(L/K)) : g.val.map σ = g := by
  -- The cocycle is congruent to its value at the identity, and congruent small roots are equal.
  refine (Units.mul_right_inj g⁻¹).1 (Matrix.ext fun i j ↦
    eq_of_valuation_sub_lt_one integral (cocycle σ i j) (cocycle 1 i j) ?_)
  calc _ = O.valuation (∑ k, g⁻¹ i k * (σ (g k j) - g k j)) := by simp [Matrix.mul_apply, mul_sub]
    _ < 1 := O.valuation.map_sum_lt one_ne_zero fun k _ ↦
      O.valuation_mul_lt_one (hg.2 i k) (inertial _ (hg.1 k j))

variable [NumberField K] {C : Set K} [Finite C] {S : Finset (HeightOneSpectrum (𝓞 K))}
  (absorbs : 𝓈.Absorbs id)
include absorbs

/-- **Effective Hilbert 90.** A small cocycle that is unramified outside `S` is a small coboundary.
Let `L` be Galois over the number field `K`, and let the inertia groups outside `S` fix
`g ∈ GL_n(L)`. Let the entries of the cocycle `g⁻¹ σ(g)` be roots of nonzero polynomials over `ℤ[C]`
of degree and logarithmic height at most `𝓈 s ≥ #C, n` (`smallPolyRoots`). Then for some
`γ ∈ GL_n(K)` the entries of `g⁻¹ γ` are such roots for `𝓈 (s + 50)`, over `C` and the numbers of
`K` of height `O(cond S)` (`lowNumbersOfLevel`). -/
theorem exists_inv_mul_mem_smallPolyRoots_of_cocycle [IsGalois K L] (few : C.ncard ≤ 𝓈 s)
    (short : n ≤ 𝓈 s) {g : GL (Fin n) L} (cocycle : ∀ (σ : Gal(L/K)) i j,
      (g⁻¹.val * g.val.map σ) i j ∈ smallPolyRoots (𝓈 s) (algebraMap K L '' C))
    (unramified : ∀ l ∉ S, ∀ O : ValuationSubring L, O.LiesOver l.valuationRing →
      ∀ σ ∈ O.inertia Gal(L/K), g.val.map σ = g) :
    ∃ γ : GL (Fin n) K, ∀ i j, (g⁻¹.val * γ.val.map (algebraMap K L)) i j ∈
      smallPolyRoots (𝓈 (s + 50)) (algebraMap K L '' (lowNumbersOfLevel S 𝓈 (s + 40) ∪ C)) := by
  -- Descend the columns of `g`, in the coordinates given by `g⁻¹`. The coordinates of their
  -- conjugates are the entries of the cocycle.
  have columns : Submodule.span L (range g.val.col) = ⊤ :=
    span_flip_eq_top_iff_linearIndependent.2 (linearIndependent_row_iff_isUnit.2 g.isUnit)
  have injective : Function.Injective g⁻¹.val.mulVecLin := mulVec_injective_iff_isUnit.2 g⁻¹.isUnit
  obtain ⟨u, hu⟩ := exists_basis_descent_of_inertia_fixes absorbs
    (by grw [ncard_image_le, few]) (by simpa) injective columns
    (small := forall_mem_range.2 fun j σ i ↦ cocycle σ i j)
    (fixed := fun l hl O above σ hσ ↦
      forall_mem_range.2 fun j ↦ congr(Matrix.col $(unramified l hl O above σ hσ) j))
  -- Let `γ` have the basis `u` of `Kⁿ` as its columns.
  obtain ⟨γ, γ_eq⟩ : IsUnit (of u)ᵀ := linearIndependent_col_iff_isUnit.1 u.linearIndependent
  exact ⟨γ, fun i j ↦ by simpa only [γ_eq, image_union] using! hu j i⟩

/-- **An equation of small height descends to `K`.** Let the form `y` of degree `d ≥ 3` be integral
and smooth outside `S`; put `cond S = 1 + log |disc K| + ∑_S log N v`. Let `e = 𝓈 s ≥ n + d + #C` be
a term of a fast-growing sequence, and let `C ⊆ K` have height `≤ ([K : ℚ] + 2) ^ e cond S`. Suppose
that, after a linear substitution over any algebraically closed extension, each coefficient of `y`
is a root of some `P(X, c) ≠ 0`, with `c` in `C` and `P` over `ℤ` of degree and log height `≤ e`.
Then after one over `K` they obey the height bound of `C`, with `𝓈 (s + 152)` for `e`. -/
theorem HasSmallTranslate.exists_pullback_mem_lowNumbersOfLevel {y : Form K n d}
    (defined : HasSmallTranslate y (𝓈 s) C) (hd : 3 ≤ d)
    (size : n + d + C.ncard ≤ 𝓈 s) (good : ∀ v ∉ S, IsSmoothOver v.valuationRing y)
    (low : C ⊆ lowNumbersOfLevel S 𝓈 s) :
    ∃ γ : GL (Fin n) K, ∀ α, y.pullback γ α ∈ lowNumbersOfLevel S 𝓈 (s + 152) := by
  -- Let `F' = F ∘ g` have coefficients of bounded size over `C`, with `g` over the algebraic
  -- closure `L`.
  let L := AlgebraicClosure K
  obtain ⟨v, hv⟩ := S.exists_notMem
  obtain ⟨g, small⟩ := defined L
  have vars : n + d ≤ 𝓈 s := le_of_add_le_left size
  set F : Form L n d := algebraMap K L ∘ y
  set F' := F.pullback g
  have smooth' : F'.IsSmooth := ((good v hv).isSmooth.comp _).pullback g
  have translate (M : Matrix (Fin n) (Fin n) L) : F'.pullback (g⁻¹.val * M) = F.pullback M := by
    rw [← pullback_mul, Units.mul_inv_cancel_left]
  -- The cocycle of `g` consists of isomorphisms from `F'` to its conjugates, so its entries have
  -- bounded size.
  have cocycle (σ : Gal(L/K)) : ∀ i j,
    (g⁻¹.val * g.val.map σ) i j ∈ smallPolyRoots (𝓈 (s + 40)) (algebraMap K L '' C) := by
    have conjugate : F'.pullback (g⁻¹ * g.map (σ : L →+* L)).val = (σ : L →+* L) ∘ F' := by
      rw [Units.val_mul, translate, comp_pullback,
        show (σ : L →+* L) ∘ F = F from funext fun α ↦ σ.commutes (y α)]
      rfl
    refine entry_mem_smallPolyRoots absorbs hd vars smooth' small
      (g := g⁻¹ * g.map (σ : L →+* L)) fun α ↦ ?_
    rw [conjugate]
    exact map_mem_smallPolyRoots σ.injective (by simp [image_image, L]) (small α)
  -- Outside a small set `S' ⊇ S` the small roots are integral. There `F` and `F'` are smooth, so
  -- `g` is integral, and inertia fixes it.
  obtain ⟨S', cond_le, outside⟩ :=
    exists_cond_le_forall_smallPolyRoots_subset (L := L) (s := s + 60)
    absorbs (low.trans lowNumbersOfLevel_mono) (by small)
  have unramified (l) (hl : l ∉ S') (O : ValuationSubring L) (above : O.LiesOver l.valuationRing)
      (σ) (inertial : σ ∈ O.inertia Gal(L/K)) : g.val.map σ = g := by
    have integral : smallPolyRoots (𝓈 (s + 60)) (algebraMap K L '' C) ⊆ O :=
      (outside l hl).2 O above
    have smooth_F : IsSmoothOver O F := (good l (outside l hl).1).comp _ above.ge
    have smooth_F' : IsSmoothOver O F' :=
      smooth'.definesSmoothSystemOver_of_smallPolyRoots_subset absorbs vars (fun _ ↦ small)
        integral
    exact map_eq_self_of_mem_inertia cocycle (integral.trans' (by small))
      (mem_generalLinear_of_isSmoothOver_pullback hd smooth_F smooth_F') inertial
  -- So the entries of some `g⁻¹ γ` are small over a set `T` of numbers of height `O(cond S)`.
  let T := lowNumbersOfLevel S' 𝓈 (s + 80) ∪ C
  have T_low : T ⊆ lowNumbersOfLevel S 𝓈 (s + 90) :=
    union_subset (lowNumbersOfLevel_subset_of_cond_le cond_le) (low.trans lowNumbersOfLevel_mono)
  obtain ⟨γ, entry_mem⟩ : ∃ γ : GL (Fin n) K, ∀ i j,
      (g⁻¹.val * γ.val.map (algebraMap K L)) i j ∈ smallPolyRoots (𝓈 (s + 90))
        (algebraMap K L '' T) :=
    exists_inv_mul_mem_smallPolyRoots_of_cocycle absorbs (by small) (by small) cocycle unramified
  -- Hence so are the coefficients of `F ∘ γ = F' ∘ (g⁻¹ γ)`.
  refine ⟨γ, fun α ↦ ?_⟩
  have coeff_mem (α) : F' α ∈ smallPolyRoots (𝓈 (s + 90)) (algebraMap K L '' T) :=
    smallPolyRoots_mono (by small) (image_mono subset_union_right) (small α)
  have root : y.pullback γ α ∈ smallPolyRoots (𝓈 (s + 110)) T := by
    rw [← map_mem_smallPolyRoots_iff (algebraMap K L).injective,
      ← Function.comp_apply (f := algebraMap K L), comp_pullback, ← translate]
    exact smallPolyValues_subset_smallPolyRoots absorbs subset_rfl
      (mem_smallPolyValues_of_le (pullback_mem_smallPolyValues vars coeff_mem entry_mem α)
        (by omega))
  exact mem_lowNumbersOfLevel_of_mem_smallPolyRoots T_low root

end Shafarevich.Hypersurface

