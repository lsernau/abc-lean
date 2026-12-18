import Lib.Lie.Norm.Basic
import Lib.Lie.Semisimple.Derivation
import Lib.Chevalley.Building.Valued

/-!
# Gradings from `p`-adic growth

This file recovers a grading of a `p`-adic Lie algebra from the growth of denominators along a
family of automorphisms. Let `𝔤 = ℚ_pⁿ` have integer structure constants (`LieLattice`) and a
nondegenerate Killing form, and let `g t`, for `t ∈ ℚ_pˣ`, be any automorphisms of `𝔤`. A vector `x`
has the *slope* `c ∈ ℤ` if `t ^ c g t x` is integral for all `t` (`HasSlope`); the model is
`g t = ν(t)⁻¹` for a cocharacter `ν`. Main result (`exists_lie_eq_smul_of_hasSlope`): if the vectors
that have a slope span `𝔤`, then some `ad z` multiplies each of them by its slope. Slopes add under
the bracket, and the Killing form pairs only opposite slopes. So multiplication by the slope is a
derivation, and derivations are inner (`exists_ad_eq`). Read by `Crystalline.Extension`.

## Glossary

The folder compares the `p`-power levels of a Shimura variety with the de Rham bundle of its
integral model (`Crystalline.Main`). Below, `μ` is the Hodge cocharacter, `G` the group of the
automorphisms of `𝔤` that preserve its conjugacy class, and `M` the centraliser of `μ`.

* *tower*: a projective model of the variety with all its congruence covers. A *point* `ξ` of it is
  a ring map from the modular forms of all levels to a field, off the boundary of the model.
* *symmetry*: a Hecke map times a deck map. It moves `ξ` to the *translate* `ξ ψ`, and `ψ_p` is its
  component at `p` on the noncompact factors (`hodgeComponent`).
* *isogeny* (`isogenyGroup`): a symmetry whose component at `p` is integral on the compact
  factors.
* *de Rham prime* (`DeRhamPrime`): a large split prime of good reduction at which the de Rham bundle
  extends to the integral model. A *chart* is an affine open set with a basis of that bundle.
* *complete field* (`CompleteField`): a complete algebraically closed field over `ℚ_p`, like `ℂ_p`.
* *period frame* (`IsPeriodFrame`): a basis over `B_dR` of the `ℤ_p`-lattice of Fontaine and
  Laffaille in a fibre of the bundle; the model is a basis of a Tate module.
* *period point* (`PeriodPoint`): a lift of a point of a chart to `A_inf`, with a period frame.
* *Hecke matrix* (`IsHeckeMatrix`): the matrix of a symmetry in period frames below `ξ` and `ξ ψ`.
* *crystalline frame* (`IsCrystalline`): a period frame `X` below `ξ` such that the lattice below
  `ξ ψ` has the basis `X ψ_p`, for all isogenies `ψ`.
* *Gauss point*: a point that reduces to the generic point of a chart modulo `p`; on a polydisc, one
  at which each power series with a unit among its coefficients is a unit.
* *Igusa lift* (`IsIgusa`): a period point on which the Frobenius of `A_inf` induces a Hecke map of
  type `μ(p)`, like `q ↦ [q♭]` on a modular curve.
* *vertex*, *parent*: a coset `g G(ℤ_p)`, thought of as a lattice, and a vertex `g μ(p) G(ℤ_p)`,
  which depends on the choice of `g`.
* *compatible pair* (`IsCompatiblePair`): two matrices, the second integral if the first is, with a
  partial converse; it makes a set of pairs the graph of a map of vertices.
* *limit* (`CompleteField.Limit`): the image of a family under an embedding of an ultraproduct of
  complete fields in another one.
* *natural* (`IsNatural`): said of sets of values at points whose formation commutes with limits.
* *rim*: the points of the `p`-adic disc at which the coordinate is a unit.
* *flat frame* (`FlatFrame`): a crystalline frame, carried by parallel transport to the fibre at a
  point over `W(𝔽̄_p)`.
-/

open Matrix

variable {n p : ℕ} [Fact p.Prime]

local notation "ι" => algebraMap ℤ_[p] ℚ_[p]

/-- Let `m ∈ ℤ` and `x ∈ ℚ_p`. If `t ^ m * x` is a `p`-adic integer for all `t ≠ 0` in `ℚ_p`, then
`m * x = 0`, that is, `m = 0` or `x = 0`. -/
theorem Padic.intCast_mul_eq_zero {m : ℤ} {x : ℚ_[p]}
    (integral : ∀ t : ℚ_[p]ˣ, (t ^ m).1 * x ∈ (ι).range) : m * x = 0 := by
  -- Otherwise the valuation `j m + v(x)` at `t = p ^ j` is negative for `j = -m (v(x) + 1)`.
  rw [mul_eq_zero, Int.cast_eq_zero]
  by_contra! ⟨hm, hx⟩
  have nonneg (j : ℤ) : 0 ≤ j * m + x.valuation := by
    obtain ⟨y, hy⟩ := integral ((IsUnit.natCast p).unit ^ j)
    simpa [mul_comm j] using PadicInt.valuation_coe_nonneg.trans_eq
      ((congrArg valuation hy).trans (valuation_mul (Units.ne_zero _) hx))
  nlinarith [nonneg 0, nonneg (-m * (x.valuation + 1)), mul_self_pos.2 hm]

namespace LieLattice

variable {L : LieLattice n} {g : ℚ_[p]ˣ → GL (Fin n) ℚ_[p]} {c c' : ℤ} {x x' : Fin n → ℚ_[p]}

variable (g c x) in
/-- The vector `x` has the *slope* `c` along the family `g` of matrices indexed by `t ∈ ℚ_pˣ`: all
vectors `t ^ c g t x` have coordinates in `ℤ_p`. For `g t = ν(t)⁻¹` with a cocharacter `ν`, the
integral vectors of degree `c` for `ν` have the slope `c`. The notion serves to find such a grading
when only the lattices `(g t)⁻¹ ℤ_pⁿ` are known. -/
def HasSlope : Prop := ∀ t, ∃ y, ι ∘ y = (t ^ c).1 • (g t).1 *ᵥ x

variable (hg : ∀ t, g t ∈ L.autGroup ℚ_[p])
include hg

/-- Slopes add under the bracket. -/
theorem HasSlope.lie (hx : HasSlope g c x) (hx' : HasSlope g c' x') :
    HasSlope g (c + c') ⁅x, x'⁆ := fun t ↦ by
  obtain ⟨y, hy⟩ := hx t
  obtain ⟨y', hy'⟩ := hx' t
  exact ⟨⁅y, y'⁆, by simp only [comp_lie, hy, hy', smul_lie, lie_smul, (hg t).mulVec_lie,
    _root_.zpow_add, Units.val_mul, smul_smul, mul_comm]⟩

/-- The Killing form `B` pairs only opposite slopes: if `x`, `x'` have the slopes `c`, `c'`, then
`(c + c') B(x, x') = 0`. The reason is that `B` is invariant and integral. -/
theorem HasSlope.mul_killing_eq_zero (hx : HasSlope g c x) (hx' : HasSlope g c' x') :
    ↑(c + c') * x ⬝ᵥ L.killing _ *ᵥ x' = 0 := Padic.intCast_mul_eq_zero fun t ↦ by
  obtain ⟨y, hy⟩ := hx t
  obtain ⟨y', hy'⟩ := hx' t
  refine ⟨y ⬝ᵥ L.killing _ *ᵥ y', ?_⟩
  rw [map_dotProduct_killing_mulVec, hy, hy', ← (hg t).mulVec_dotProduct_killing x x' (g t).isUnit]
  simp [mulVec_smul, zpow_add₀, mul_left_comm, mul_assoc]

/-- The vectors that have a slope span a subalgebra. -/
theorem isSubalgebra_span_hasSlope :
    (Submodule.span ℚ_[p] {x | ∃ c, HasSlope g c x}).IsSubalgebra :=
  fun _ ha _ hb ↦ Submodule.lie_mem_of_mem_span ha hb fun _ ⟨_, hx⟩ _ ⟨_, hx'⟩ ↦
    Submodule.subset_span ⟨_, hx.lie hg hx'⟩

/-- **Slopes are eigenvalues.** Let the Killing form be nondegenerate and `g t`, `t ∈ ℚ_pˣ`, be
automorphisms. A vector `x` has the slope `m` if all `t ^ m g t x` are integral. If the vectors
that have a slope span `𝔤`, there is a `z ∈ 𝔤` with `[z, x] = m x` for each `x` of slope `m`. So the
slopes are the degrees of an inner grading. -/
theorem exists_lie_eq_smul_of_hasSlope (perfect : IsUnit (L.killing ℚ_[p]))
    (spans : Submodule.span ℚ_[p] {x | ∃ c, HasSlope g c x} = ⊤) :
    ∃ z, ∀ m x, HasSlope g m x → ⁅z, x⁆ = (m : ℚ_[p]) • x := by
  -- Choose a basis `b` of vectors with slopes `c`.
  obtain ⟨b, slope⟩ := (Pi.basisFun ℚ_[p] (Fin n)).exists_forall_mem_of_span_eq_top spans
  choose c slope using slope
  -- Let `Q x` be the vector of the products `B(b k, x)`, and define `δ` by
  -- `B(b k, δ x) = -c k B(b k, x)`. It multiplies each vector that has a slope by this slope.
  obtain ⟨Q, hQ : _ = of b * L.killing _⟩ :=
    (linearIndependent_row_iff_isUnit.1 b.linearIndependent).mul perfect
  have product (x k) : (Q.1 *ᵥ x) k = b k ⬝ᵥ L.killing _ *ᵥ x := by rw [hQ, ← mulVec_mulVec]; rfl
  let δ := Q⁻¹.1 * (diagonal (fun k ↦ -(c k : ℚ_[p])) * Q)
  have acts {m x} (hx : HasSlope g m x) : δ *ᵥ x = (m : ℚ_[p]) • x := by
    rw [← mulVec_mulVec, GeneralLinearGroup.inv_mulVec_eq_iff, ← mulVec_mulVec, mulVec_smul]
    funext k
    rw [mulVec_diagonal, Pi.smul_apply, product, smul_eq_mul]
    linear_combination (norm := (push_cast; ring1)) (slope k).mul_killing_eq_zero hg hx
  -- Slopes add, so `δ` is a derivation, and inner.
  obtain ⟨z, ad_eq⟩ := exists_ad_eq (δ := δ) perfect spans fun x ⟨_, hx⟩ y ⟨_, hy⟩ ↦ by
    simp [acts (hx.lie hg hy), acts hx, acts hy, add_smul]
  exact ⟨z, fun m x hx ↦ by rw [← ad_mulVec, ad_eq, acts hx]⟩

end LieLattice
