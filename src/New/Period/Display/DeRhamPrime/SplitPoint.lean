import Lib.Definable.Correspond.Basic
import New.Period.Display.DeRhamPrime.Basis
import New.Period.Display.DeRhamBundle

/-!
# Points at which the flat bundle splits over `ℤ_p`

This file gives a criterion for the fibre of the flat bundle of Lie algebras on `Γ\X` at a point `y`
to come from the split Lie algebra `H` over `ℤ_p`. Here `T` is a small canonical tower
(`CongruenceTower.IsSmall`, `IsCanonical`: the congruence covers of `Γ\X`, with equations of bounded
size), `θ` are the projective coordinates of its lowest model, and `ℚ_p ⊂ ℂ` by a `p`-adic place `v`
of `ℂ` at which `T` has good reduction. Sizes are measured by a scale `σ`, an increasing sequence of
bounds in which each construction costs a fixed number of steps; the *small roots* over `S ⊂ ℂ` are
the roots of nonzero polynomials of bounded size over `S`.

The *jets* at `y` are the low derivatives of the gradients of the ratios `θ_i / θ_0`. On a chart
(`JetChart`) some of them are a basis of the bundle, and the structure constants of the fibre are
computed from their Killing products. The point `y` is *split* (`IsSplitAt`) if all ratios
`θ_i / θ_j` at `y` lie in `ℤ_p` and a matrix over `ℤ_p` that respects the Hodge filtration takes
these constants to those of `H`.
The main result, `IsSmall.isSplitAt`: if the fibre at `y` is identified with `H ⊗ ℂ`,
respecting the Hodge gradings, and the small roots over the ratios lie in `ℤ_p`, then `y` is split.
For the structure constants are such roots, and a solvable system of small equations has a solution
in small roots. `DeRhamPrime.Existence` applies this to the base point, `Display.HasReductionAt` to
any point.
-/

open Matrix MvPolynomial Size

variable {n m s : ℕ} {σ : GrowthScale}

/-- **A splitting descends from `ℂ` to `ℤ_p`.** Let the structure constants `t` of a bracket on
`ℂᵐ`, with `m` at most `σ s`, be roots of polynomials of degree and logarithmic height `σ s` over
`C`, and let `ℤ_p` contain such roots for `σ (s + 100)`. If some triangular matrix over `ℂ` is an
isomorphism from `t` to the split Lie algebra `H ⊗ ℂ`, then so is one that is invertible over `ℤ_p`.
Here `σ` is a fast growing sequence of bounds, and `100` steps bound some solution of the
equations. -/
theorem MinusculeChevalleyLattice.IsSplitBracket.exists_padicInt {d p : ℕ}
    {H : MinusculeChevalleyLattice m d}
    {t : StructureConstants m ℂ} (split : H.IsSplitBracket t) (hσ : σ.Absorbs id) (dim_le : m ≤ σ s)
    {C : Set ℂ} (small : ∀ k i j, t k i j ∈ smallPolyRoots (σ s) C) [Fact p.Prime]
    {v : PadicPlace p}
    (padic : smallPolyRoots (σ (s + 100)) C ⊆ v.padicInt) :
    ∃ Q ∈ H.triangularMod H.μ (⊥ : Ideal ℤ_[p]),
      Q.map (v.ofPadic.comp PadicInt.Coe.ringHom) • t = H.table ℂ := by
  -- The structure constants form a set `A` of few small roots over `C`.
  let A : Set ℂ := Set.range fun (k, i, j) ↦ t k i j
  have finite : A.Finite := Set.finite_range _
  have mem (k i j) : t k i j ∈ A := ⟨(k, i, j), rfl⟩
  have subset : A ⊆ smallPolyRoots (σ s) C := Set.range_subset_iff.2 fun (k, i, j) ↦ small k i j
  have few : A.ncard + Fintype.card (Bool × Fin m × Fin m) ≤ σ (s + 40) := by
    simp only [A, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    small
  -- A vector `x` lists the entries of two matrices `Q x true` and `Q x false`. Let `Z` say that
  -- they are inverse, and that the first is triangular and takes `t` to the bracket of `H`.
  let Q {K : Type} (x : Bool × Fin m × Fin m → K) (b) := of fun i j ↦ x (b, i, j)
  let Z : Set (Bool × Fin m × Fin m → ℂ) := {x | Q x true * Q x false = 1 ∧
    (∀ i j, H.degree H.μ i < H.degree H.μ j → Q x true i j = 0) ∧
    ∀ k, Q x true * t k = H.ad ℂ ((Q x true).col k) * Q x true}
  -- These are few polynomial equations of low degree. Their coefficients are members of `A` and
  -- the small structure constants of `H`.
  have equations : IsConstructibleOfSize (σ (s + 40)) A Z := by
    obtain ⟨-, constant_le⟩ : H.SizeLE (σ (s + 2)) := H.sizeLE_dim_add_three.mono (by small)
    refine .of_agree hσ finite ?_
    simp only [Z, Q, LieLattice.ad_eq_sum]
    corresponds
  -- The given splitting and its inverse solve them.
  have solvable : Z.Nonempty := by
    obtain ⟨Q₀, upper, lie⟩ := split
    exact ⟨fun (b, i, j) ↦ (cond b Q₀ Q₀⁻¹).1 i j, Q₀.mul_inv, upper,
      by simpa using! StructureConstants.smul_eq_iff.1 lie⟩
  -- So there is a solution `x` in small roots over `A`. It is the image of a vector `y` over `ℤ_p`.
  obtain ⟨x, ⟨inverse, upper, lie⟩, root : ∀ i, x i ∈ smallPolyRoots (σ (s + 82)) A⟩ :=
    equations.exists_mem_smallPolyRoots finite hσ few solvable
  have integral (i) : x i ∈ v.padicInt :=
    padic (mem_smallPolyRoots_of_subset_smallPolyRoots hσ (root i) subset)
  let f := v.ofPadic.comp PadicInt.Coe.ringHom
  choose y eq using fun i ↦ v.mem_padicInt_iff.1 (integral i)
  obtain rfl : f ∘ y = x := funext eq
  -- As `f : ℤ_p → ℂ` is injective, `Q y true` is invertible and triangular over `ℤ_p`.
  have injective : Function.Injective f := v.ofPadic.injective.comp Subtype.val_injective
  have inverse' : Q y true * Q y false = 1 :=
    map_injective injective (by simpa [Matrix.map_mul] using! inverse)
  exact ⟨.mkOfMulEqOne _ _ inverse', fun i j lt ↦ (map_eq_zero_iff f injective).1 (upper i j lt),
    StructureConstants.smul_eq_iff.2 (by simpa using! lie)⟩

/-! ### The numbers that split a point -/

namespace HermitianDatum.CongruenceTower.IsSmall

open GoodReduction JetChart

variable {D : HermitianDatum n} {T : D.CongruenceTower} (hT : T.IsSmall σ s) {y : D.domain}
include hT

/-- **The products of jets have small values.** *Size* means degree and logarithmic height, and `σ`
is a fast growing sequence of bounds. Let the covers `T` of `Γ\X` have equations of size `σ s` in
the projective coordinates `θ`. Let `y` lie in the chart `J`, and let `x` be a product of jets of
the ratios of the `θ (J i)` under the Killing form (`jetProducts`), a meromorphic function on `X`.
If `S` contains the affine coordinates `θ_i / θ_j` of `y`, then `x(y)` is a root of a polynomial of
size `σ (s + 5000)` over `S`. -/
theorem value_mem_smallPolyRoots_of_mem_jetProducts {J : T.WronskianChart} {S : Set ℂ}
    (ne : T.baseModel.θ y (J 0) ≠ 0) (ratios : HasRatiosIn S (T.baseModel.θ y)) {x}
    (hx : x ∈ D.fixedChart.jetProducts (D.affineCoord (T.baseModel.θ · ∘ J))) :
    x.value y ∈ smallPolyRoots (σ (s + 5000)) S := by
  -- The product is a small polynomial `N` in the ratios `θ_i / θ_(J 0)`.
  have hσ := hT.absorbs.id_of_ack
  obtain ⟨N, N_small, rfl⟩ := hT.isSmall_baseModel.jetProducts_subset_image J hσ T.isFaithful hx
  rw [Model.value_aeval_div ne]
  exact mem_smallPolyRoots_of_le (aeval_mem_smallPolyRoots hσ N_small
    (Set.forall_mem_image.2 fun _ ↦ algebraMap_mem_smallPolyRoots)
    fun i ↦ mem_smallPolyRoots_of_mem (ratios i (J 0))) (by omega)

/-- **Split points.** Let the canonical tower `T` have size `σ s` and good reduction at a place `v`
over `p`. Let `E` project `𝔤_ℂ` onto a factor `H ⊗ ℂ` whose inclusion `S` takes `μ` to the Hodge
cocharacter of `y` (`IsHodgeProjection`). Let the set `C` contain all ratios `θ_i / θ_j` of the
coordinates of `y`. If the roots of the polynomials of size `σ (s + 5200)` over `C` lie in `ℤ_p`,
then these ratios and the fibre of the flat bundle at `y` are defined over `ℤ_p` (`IsSplitAt`).
*Size* means degree and logarithmic height; `5200` steps bound the products of jets (`5000`), the
structure constants (`100`) and the splitting (`100`). -/
theorem isSplitAt [T.IsCanonical] {H : MinusculeChevalleyLattice m D.dim} {E S}
    (frame : D.IsHodgeProjection H (hodgeCocharacter y.1) E S)
    {p : ℕ} [Fact p.Prime] {v : PadicPlace p} [T.GoodReduction v] {C}
    (ratios : HasRatiosIn C (T.baseModel.θ y))
    (split : smallPolyRoots (σ (s + 5200)) C ⊆ v.padicInt) : T.IsSplitAt v H y where
  hasRatiosIn i j := split (mem_smallPolyRoots_of_mem (ratios i j))
  exists_smul_table_eq c x hx := by
    -- The products of the jets at `y` are small roots over the ratios.
    have hσ := hT.absorbs.id_of_ack
    have m_le : m ≤ σ s := frame.dim_le.trans hT.isSmallWithSpecialBasePoint.sizeLE.dim_le
    have products (o i j) :
        x (c.killingProducts (.inl o) i j) ∈ smallPolyRoots (σ (s + 5000)) C := by
      rw [← map_apply (f := x), map_killingProducts_eq_value hx, jets,
        sheetCoord_of_mem_deckGroup (one_mem _)]
      exact hT.value_mem_smallPolyRoots_of_mem_jetProducts (θ_ne_zero hx) ratios
        (Chart.productMatrix_mem_jetProducts (.inl o) i j)
    -- So are the entries of the inverse Gram matrix, and then the structure constants.
    have inverse : (c.gram.map x)⁻¹ = c.gram⁻¹.map x :=
      inv_eq_left_inv (by simp [← Matrix.map_mul, c.isUnit_det_gram])
    have dual (i j) : x (c.gram⁻¹ i j) ∈ smallPolyRoots (σ (s + 5025)) C := by
      rw [← map_apply (f := x), ← inverse]
      exact inv_apply_mem_smallPolyRoots (by small) (products none) i j
    have table (k i j) : c.table.map x k i j ∈ smallPolyRoots (σ (s + 5100)) C := by
      have entry : c.table.map x k i j = ∑ a,
          (∑ b, x (c.gram⁻¹ b k) * x (c.killingProducts (.inl b) i a)) * x (c.gram⁻¹ a j) := by
        simp [StructureConstants.map, JetChart.table, Matrix.mul_apply, Matrix.sum_apply]
      rw [entry]
      small
    -- The fibre is split over `ℂ`, and the splitting descends.
    exact (isSplitBracket hx frame).exists_padicInt hσ (by small) table split

end HermitianDatum.CongruenceTower.IsSmall

