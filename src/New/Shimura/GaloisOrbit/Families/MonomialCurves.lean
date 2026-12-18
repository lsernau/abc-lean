import Lib.Ramification.Arc
import Lib.Ramification.Jung
import Lib.Padic.Place.Liouville
import Lib.NumberField.Place.FewPlaces
import New.Shimura.GaloisOrbit.Families.SmallVarietyThrough

/-!
# Monomial curves: few varieties and small orders at most places

The step "Dichotomy" bounds the set of places at which a point of a Shimura variety meets a
conjugate or the boundary. This file has two ingredients of the proof that the pair, a point `S` of
affine space over a number field `k`, lies above one of few monomial curves at most of the places
at which it is integral. Sets of `p`-adic places of `ℂ` are measured by their *mass*
(`OutsideFewPlaces`): the places that divide an integer `N` have mass at most `log N`. Only places
at which `k` has a small ramification index count (`RamificationLE`). The bounds have the form
`ε H`, for a bound `H` on heights, and adding them makes `ε` larger. They are written with the terms
`σ s` of a `GrowthScale`, which grow fast.

Deform `S` to a generic point `ξ` of a variety of bounded size on which `S` has no further small
equation. Jung's method (`Lib.Ramification.Jung`) stands in for resolution of singularities: few
systems of free coordinates serve all places but the divisors of one integer, in that along the
monomial curve through the point the `ξ i` and their differences are zero or start with units
(`IsResolvedAt`). Each system has a small discriminant and gives a variety of bounded size
(`exists_smallVarietyThrough`, `exists_outsideFewPlaces_isResolvedAt`). This is the first
ingredient. The exponents of the curve are the orders of the coordinates of the point of affine
space below `S`. The second ingredient is that a point over `k` of small height with nonzero
coordinates has small orders at most places (`outsideFewPlaces_exists_hasOrders`), as by the product
formula a number of small growth rarely has a high order (`outsideFewPlaces_pow_lt_valuation`).
`Families.DegeneratePlaces` applies this to the point below `S`, and `Families.Main` combines the
two.
-/

open MvPolynomial NumberField Size Ramification Set AffineBranch IntermediateField LaurentSeries
open PadicPlace Pointwise

variable {σ : GrowthScale} {H : ℝ}

/-! ### Resolved varieties and orders -/

namespace Size

variable {κ : Type} {S : κ → ℂ} {c d n X Z q r s : ℕ} {k : IntermediateField ℚ ℂ}

section Orders

variable [NumberField k] {a : Fin d → ℂ} (rational : ∀ i, a i ∈ k)
  (low : affineAbsLogHeight a ≤ σ r * H)
include rational low

/-- **A number of small growth rarely has a high order.** Let the point `a` of affine space be
defined over `k`, with height at most `σ r H`. Let `z ≠ 0` be bounded like an integer polynomial in
`a` of degree `D > 0` and `ℓ¹`-norm `2 ^ g` (`IsIntegralOfGrowth`), with `g ≤ H`. Take the places at
which `k` has ramification index at most `σ r` and `z` is divisible by `ϖ ^ (D σ (r + 3))` for a
uniformiser `ϖ` of `k`. Their mass (the sum of the `log p`, by places) is at most
`H / σ (r + 2)`. -/
theorem outsideFewPlaces_pow_lt_valuation {z : ℂ} (ne : z ≠ 0) {g D : ℕ} (hg : g ≤ H) (hD : 0 < D)
    (growth : IsIntegralOfGrowth g D a z) : OutsideFewPlaces (H / σ (r + 2)) fun w ↦
      w.v.RamificationLE k (σ r) →
        uniformizerSize w.v k ^ (D * σ (r + 3)) < w.v.ring.valuation z := by
  -- The growth of `z` bounds its height.
  obtain ⟨algebraic, height_le⟩ : IsAlgebraic ℚ z ∧
      absLogHeight₁ z ≤ D * affineAbsLogHeight a + g * Real.log 2 :=
    growth.isAlgebraic_and_absLogHeight₁_le rational
  let A := σ (r + 3)
  have A_pos : 0 < A := σ.one_le _
  have nonneg := g.cast_nonneg.trans hg
  have share := calc σ r * absLogHeight₁ z / (D * A : ℕ)
    _ ≤ σ r * (D * (σ r * H) + H * D) / (D * A) := by
      grw [height_le, Real.log_two_le_one, Nat.one_le_cast.2 hD, Nat.cast_mul, hg, low]
    _ = σ r * (σ r + 1) * (H / A) := by field
    _ ≤ σ (r + 2) * (H / A) := mul_le_mul_of_nonneg_right (by small) (by positivity)
  -- By the product formula, at few places `p ^ (D A)` divides `z ^ σ r`.
  have few : OutsideFewPlaces (H / σ (r + 2)) fun w ↦ w.v.abs w.l ^ (D * A) < w.v.abs z ^ σ r :=
    (OutsideFewPlaces.pow_lt_abs_pow algebraic ne (by positivity) (σ r)).absorb share (by omega)
  refine few.mono fun w large ramification ↦ ?_
  -- This happens if `ϖ ^ (D A)` divides `z`, because `p` divides `ϖ ^ σ r`.
  obtain ⟨ϖ, size⟩ := exists_valuation_eq_uniformizerSize w.v k
  have nonunit : w.v.ring.valuation ϖ < 1 := size.trans_lt uniformizerSize_mem_Ioo.2
  rw [← size]
  by_contra! divisible
  exact large.not_ge (ramification.pow_le_pow ϖ.2 nonunit divisible)

/-- **The orders are small.** Let the point `a` of affine space have `d ≤ σ r` coordinates, all
nonzero and in `k`, and height at most `σ r H`. Take the places at which `k` has ramification index
at most `σ r` and the point is integral. Outside a set of mass (the sum of the `log p`, by places)
at most `H / σ (r + 1)`, its coordinates have orders below `σ (r + 3)` in a uniformiser of `k`. -/
theorem outsideFewPlaces_exists_hasOrders (ne : ∀ i, a i ≠ 0) (nonneg : 0 ≤ H) (hd : d ≤ σ r) :
    OutsideFewPlaces (H / σ (r + 1)) fun w ↦ w.v.RamificationLE k (σ r) → (∀ i, a i ∈ w.v.ring) →
      ∃ b : Fin d → Fin (σ (r + 3)), ∀ i, HasOrder w.v k (a i) (b i) := by
  -- The coordinates grow like polynomials of degree one and norm one, so each rarely has a high
  -- order.
  have rare (i) : OutsideFewPlaces (H / σ (r + 2)) fun w ↦ w.v.RamificationLE k (σ r) →
      uniformizerSize w.v k ^ σ (r + 3) < w.v.ring.valuation (a i) := by
    simpa only [one_mul] using
      outsideFewPlaces_pow_lt_valuation rational low (ne i) (mod_cast nonneg) one_pos (.self a i)
  -- Add the masses for the `d` coordinates. At another place take their orders `b`.
  refine (OutsideFewPlaces.forall_of_card_le (q := r) rare nonneg (by simpa)
    (levels := by omega)).mono fun w not_divisible ramification integral ↦ ?_
  choose b lt order using fun i ↦
    exists_lt_hasOrder (rational i) (integral i) (not_divisible i ramification)
  exact ⟨fun i ↦ ⟨b i, lt i⟩, order⟩

end Orders

namespace SmallVarietyThrough

variable (𝓜 : SmallVarietyThrough S d X Z)

/-- The variety is *resolved* at the place `w`: the point of affine space below `S` is integral, and
along the monomial curve through it the `ξ i` and their differences are zero or a power of the
parameter `T` times an unramified unit (`Resolves`). This turns ramification at `w` into
ramification of power series at `T = 0`. The picture is the curve `(3 T, 5 T ^ 2)` through
`(3 p, 5 p ^ 2)`, for `p > 5`. -/
def IsResolvedAt (w : ValuationSubring ℂ) : Prop := (∀ i, 𝓜.image i ∈ w) ∧
  Resolves w 𝓜.place.toSpecialization (smallPolyRoots X (range 𝓜.t)) 𝓜.t (range 𝓜.ξ)

/-- The place is a homomorphism on the functions that are integral over `ℤ[t]`. So the value of a
function has the same growth over the point below `S`. -/
theorem isIntegralOfGrowth_image {f : ℂ} {g D : ℕ} (growth : IsIntegralOfGrowth g D 𝓜.t f) :
    IsIntegralOfGrowth g D 𝓜.image (𝓜.place.toSpecialization f) := by
  -- The ring of the place contains `t`, and it is integrally closed.
  have t_mem : range 𝓜.t ⊆ 𝓜.place.ring :=
    (subset_insert ..).trans (subset_integralOver.trans 𝓜.integralOver_subset_ring)
  have in_ring := growth.subring (A := 𝓜.place.ring.toSubring) (t_mem ⟨·, rfl⟩)
    (integralOver_subset t_mem growth.isIntegral)
  simpa [Function.comp_def, ← 𝓜.place.toSpecialization_coe] using! in_ring.map 𝓜.place.hom

/-- A function `f ≠ 0` with an equation over `ℤ[t]` of degree and logarithmic height at most `σ q`
does not vanish above `S`, if `S` is generic up to a larger bound. -/
theorem toSpecialization_ne_zero (𝓜 : SmallVarietyThrough S d X (σ s)) {f : ℂ} (ne : f ≠ 0)
    (root : f ∈ smallPolyRoots (σ q) (range 𝓜.t)) (hs : q + 10 ≤ s) :
    𝓜.place.toSpecialization f ≠ 0 := by
  -- The place is injective on small roots.
  have generic : 𝓜.place.toSpecialization.IsGenericUpTo (σ s) (range 𝓜.t) :=
    𝓜.isGenericUpTo.mono le_self_add subset_union_left
  exact fun zero ↦ ne (generic.injOn hs root zero_mem_smallPolyRoots (by simpa))

variable [NumberField k]

/-- A finite extension inside `ℂ` lies in a finite Galois extension, its normal closure. -/
theorem _root_.IntermediateField.exists_le_isGalois {K : Type} [Field K]
    [Algebra K ℂ] (F : IntermediateField K ℂ) [FiniteDimensional K F] :
    ∃ N ≥ F, FiniteDimensional K N ∧ IsGalois K N :=
  have : Normal K (normalClosure K F ℂ) :=
    (Algebra.IsAlgebraic.isNormalClosure_normalClosure fun _ ↦ IsAlgClosed.splits _).normal
  ⟨normalClosure K F ℂ, le_normalClosure F, inferInstance, {}⟩

/-- **Values at `S` are sums of Puiseux series.** Fix exponents `b` and a finite extension `F` of
`ℚ(t)`. There are a field `N ⊇ F` and a ramification index `e > 0` that serve every `p`-adic place
`w` at which the variety is resolved (`IsResolvedAt`) and the values of the `t i` lie in `k` with
orders `b i`. At such `w` there are an expansion `β` of `N` in series, `t i ↦ t i * (X ^ e) ^ b i`
(`PadicBranch`), and a normal ring `C` of functions with no unramified cover inside `N`
(`IsRingOfGerms`), such that the value above `S` of each member of `C` is the `w`-adic sum of its
series (`summable`), `C` contains the `t i`, and the `ξ i` and their differences are zero or units
of `C`. -/
theorem exists_forall_isRingOfGerms (F : IntermediateField 𝓜.baseField ℂ)
    [FiniteDimensional 𝓜.baseField F] (b : Fin d → ℕ) :
    ∃ (N : IntermediateField 𝓜.baseField ℂ) (e : ℕ) (_ : NeZero e),
      F ≤ N ∧ ∀ ⦃p⦄ [Fact p.Prime] ⦃w : PadicPlace p⦄, 𝓜.IsResolvedAt w.ring →
        (∀ i, HasOrder w k (𝓜.image i) (b i)) → ∃ β : PadicBranch w e 𝓜.place k b N,
          ∃ C ≤ β.summable, IsRingOfGerms w.ring 𝓜.place.toSpecialization N C ∧ range 𝓜.t ⊆ C ∧
            range 𝓜.ξ ∪ (range 𝓜.ξ - range 𝓜.ξ) ⊆ C.unitsOrZero := by
  -- Let `N` be finite Galois over `F` and the field `Θ` of the finitely many small roots.
  let Θ := adjoin 𝓜.baseField (smallPolyRoots X (range 𝓜.t))
  have : Finite (smallPolyRoots X (range 𝓜.t)) := finite_smallPolyRoots (finite_range 𝓜.t)
  have : FiniteDimensional 𝓜.baseField Θ := finiteDimensional_adjoin fun _ root ↦
    (isAlgebraic_of_mem_smallPolyRoots (subset_adjoin ..) root).isIntegral
  obtain ⟨N, le, _, _⟩ := (F ⊔ Θ).exists_le_isGalois
  -- By Puiseux's theorem `N` has an expansion with the exponents `b`, of some index `e`.
  obtain ⟨e, _, φ, branch⟩ := exists_isPuiseuxBranch N 𝓜.algebraicIndependent b
  refine ⟨N, e, ‹_›, le_sup_left.trans le, fun p _ w ⟨_, resolves⟩ orders ↦ ?_⟩
  -- It gives a branch through the point at `w`. Some such branch sums a ring of germs `C`.
  obtain ⟨β₀⟩ := nonempty_padicBranch orders branch
  obtain ⟨β, C, sums, units : range 𝓜.t ⊆ C.unitsOrZero, germs⟩ :=
    β₀.exists_isRingOfGerms 𝓜.algebraicIndependent
  -- The variety is resolved for the small roots, so for the larger set `N`.
  have roots : smallPolyRoots X (range 𝓜.t) ⊆ N := adjoin_le_iff.1 (le_sup_right.trans le)
  exact ⟨β, C, sums, germs, fun _ ha ↦ (units ha).1, resolves.mono roots germs units⟩

end SmallVarietyThrough

variable [Fintype κ]

/-- **A variety from new free coordinates.** Let the `ξ i` satisfy equations of size (degree and
logarithmic height) `σ r` over independent ones `u` among them. Let the place `π` be finite at all
roots of polynomials over `u` of a far larger size `σ s` (`IsGenericUpTo`). Let `u` and `v` satisfy
equations of size `σ r` over each other, and let `ξ` and `u` have at most `σ.dim r` members each.
If `s` leaves room (`hs`), there is a variety of size `σ (r + 30)` through the values of `ξ` at `π`,
generic for `c` more levels; the proof takes `v` for its free coordinates and `ξ` for its generic
point. It is resolved (`IsResolvedAt`) at each place where the values of `v` are integral and, along
the monomial curve through them, the `ξ i` and their differences are zero or start with units
(`Resolves`, with the roots of equations of size `σ r` over `u` as auxiliary functions). -/
theorem exists_smallVarietyThrough (hκ : Fintype.card κ ≤ σ.dim r)
    (hd : d ≤ σ.dim r) {π : FunctionField.PlaceOver AlgebraicNumber ℂ ℂ} {ξ : κ → ℂ}
    {u v : Fin d → ℂ} (independent : AlgebraicIndependent ℚ u) (among : range u ⊆ range ξ)
    (small : range ξ ⊆ smallPolyRoots (σ r) (range u))
    (new : range v ⊆ smallPolyRoots (σ r) (range u))
    (old : range u ⊆ smallPolyRoots (σ r) (range v))
    (generic : π.toSpecialization.IsGenericUpTo (σ s) (range u)) (hs : r + c + 41 ≤ s) :
    ∃ 𝓜 : SmallVarietyThrough (π.toSpecialization ∘ ξ) d (σ (r + 30)) (σ (r + 30 + c)),
      ∀ w, (∀ i, π.toSpecialization (v i) ∈ w) →
        Resolves w π.toSpecialization (smallPolyRoots (σ r) (range u)) v (range ξ) →
          𝓜.IsResolvedAt w := by
  -- The `u i` are algebraic over as many `v i`, so these are independent. What is small over `u`,
  -- such as `ξ`, is small over `v`.
  have free : AlgebraicIndependent ℚ v := independent.of_isAlgebraic_of_card_le
    (fun i ↦ isAlgebraic_of_mem_smallPolyRoots Algebra.subset_adjoin (old ⟨i, rfl⟩)) le_rfl
  have over_v : smallPolyRoots (σ r) (range u) ⊆ smallPolyRoots (σ (r + 10)) (range v) :=
    fun _ root ↦ mem_smallPolyRoots_trans (finite_range u) (by small) root old
  have ξ_small (i) : ξ i ∈ smallPolyRoots (σ (r + 10)) (range v) := over_v (small ⟨i, rfl⟩)
  -- The place stays generic on the few small roots `v i` and `ξ i` over `u`.
  have few : (range v ∪ range ξ).ncard ≤ σ.dim (r + c + 31) := by
    grw [ncard_union_le, ncard_range_le_card, ncard_range_le_card, Fintype.card_fin]
    small
  have roots : range v ∪ range ξ ⊆ smallPolyRoots (σ (r + c + 31)) (range u) :=
    subset_smallPolyRoots_of_le (union_subset new small) (by omega)
  have both : π.toSpecialization.IsGenericUpTo (σ (r + 30 + c) + 1) (range v ∪ range ξ) :=
    (generic.union (toFinite _) few roots).mono (by small) subset_union_right
  -- The discriminant is small and nonzero, so it does not vanish at the place.
  obtain ⟨disc, isDiscriminant : IsDiscriminant v ξ disc (σ (r + 30))⟩ :=
    exists_isDiscriminant (by small) ξ_small
  have disc_small : aeval v disc ∈ smallPolyValues (σ (r + 30 + c)) (range v ∪ range ξ) :=
    smallPolyValues_mono (σ.mono le_self_add) subset_union_left
      (isDiscriminant.polySizeLE.aeval_mem v)
  have disc_ne : π.toSpecialization (aeval v disc) ≠ 0 :=
    fun zero ↦ isDiscriminant.ne (both.eq_zero_of_map_eq_zero disc_small zero)
  -- The few small roots `ξ i` have small degree over `K = ℚ(v)`.
  let K := adjoin ℚ (range v)
  obtain ⟨-, degree_le : Module.finrank K (adjoin K (range ξ)) ≤ σ (r + 11)⟩ :=
    finrank_adjoin_range_le ((subset_adjoin ℚ _).trans Subtype.range_coe.ge) (by small) ξ_small
  -- These data make the variety. More auxiliary functions resolve it as well.
  let 𝓜 : SmallVarietyThrough (π.toSpecialization ∘ ξ) d (σ (r + 30)) (σ (r + 30 + c)) :=
    { ξ, disc, isDiscriminant
      t := v
      place := π
      algebraicIndependent := free
      finrank_le := degree_le.trans (by small)
      t_mem_smallPolyRoots j := smallPolyRoots_mono (by small) among (new ⟨j, rfl⟩)
      isGenericUpTo := both
      toSpecialization_ξ _ := rfl
      toSpecialization_disc_ne_zero := disc_ne }
  exact ⟨𝓜, fun w integral resolves ↦
    ⟨integral, resolves.mono (subset_smallPolyRoots_of_le over_v (by omega))⟩⟩

/-- **At most places one of few varieties is resolved.** Let `σ` be a fast growing sequence, and
call a bound for degree and logarithmic height a size. Let `S` have at most `n` coordinates, and
choose a gap `c`. For some level `r > n` there are at most `σ r` varieties through `S` of size
`σ (r + 30)`, on which `S` has no further equation up to the size `σ (r + 30 + c)`, with this
property. At each place where `S` is integral, outside a set of mass (the sum of the `log p`) at
most `H / σ r`, one of them is resolved (`IsResolvedAt`): along a monomial curve in a parameter `T`
its coordinates and their differences are zero or units times powers of `T`. Here `σ s ≤ H`, and `s`
is so large that the dimension can drop `n` times in the search for a generic point. -/
theorem exists_outsideFewPlaces_isResolvedAt (S : κ → ℂ) (card_le : Fintype.card κ ≤ n)
    (hs : (c + 42 * n + 82) * (n + 1) ≤ s) (top : σ s ≤ H) :
    ∃ r > n, r + 30 + c ≤ s ∧ ∃ d ≤ n,
      ∃ 𝒮 : Finset (SmallVarietyThrough S d (σ (r + 30)) (σ (r + 30 + c))), 𝒮.card ≤ σ r ∧
        OutsideFewPlaces (H / σ r) fun w ↦
          (∀ i, S i ∈ w.v.ring) → ∃ 𝓜 ∈ 𝒮, 𝓜.IsResolvedAt w.v.ring := by
  classical
  -- Deform `S` to `ξ`, of level `j` over independent coordinates `u = ξ ∘ T`. The place `π` that
  -- takes `ξ` to `S` is generic for `gap` more levels, enough for Jung's method.
  set gap := c + 42 * n + 71 with gap_eq
  obtain ⟨j, ⟨le_j : n ≤ j, j_le : j ≤ n + gap * Fintype.card κ⟩, π, ξ, d, d_le, T, rfl,
      independent, small, generic⟩ :=
    exists_placeOver_isGenericUpTo AlgebraicNumber ℂ (Algebra.aleph0_le_trdeg_of_uncountable ..)
      S gap (s := n)
  set u := ξ ∘ T
  change π.toSpecialization.IsGenericUpTo (σ (j + gap)) (range u) at generic
  replace small : range ξ ⊆ smallPolyRoots (σ j) (range u) := range_subset_iff.2 small
  replace independent : AlgebraicIndependent ℚ u :=
    independent.restrictScalars (algebraMap ℚ _).injective
  replace d_le : d ≤ n := d_le.trans card_le
  -- At every level from `n` on, the `ξ i` and the `u i` are few.
  have ξ_few {t} (ht : n ≤ t) : Fintype.card κ ≤ σ.dim t := σ.le_dim_of_le_add_two (by omega)
  have u_few {t} (ht : n ≤ t) : d ≤ σ.dim t := σ.le_dim_of_le_add_two (by omega)
  -- Jung's method gives a set `𝒱` of at most `σ r` systems of new coordinates `v`, small over the
  -- old ones and conversely, one of which resolves `ξ` at each place prime to `m`.
  set r := j + 20 + 42 * d with r_eq
  obtain ⟨m, 𝒱, atlas : IsResolvingAtlas π.toSpecialization (σ r) u (range ξ) m 𝒱⟩ :=
    exists_forall_resolves ((ξ_few le_j).trans (σ.dim_le_size _)) small (u_few le_j)
  -- The levels: `r` lies above `n` and well inside the gap. As the dimension has dropped at most
  -- `n` times, there is also room below `s`.
  have lt_r : n < r := by omega
  have in_gap : r + c + 41 ≤ j + gap := by omega
  have room : r + 30 + c ≤ s := by nlinarith only [r_eq, gap_eq, j_le, card_le, hs, d_le]
  -- Each `v` is a system of free coordinates of a variety `𝓜 v`, resolved where `v` resolves `ξ`.
  have variety (v : 𝒱) :
      ∃ 𝓜 : SmallVarietyThrough (π.toSpecialization ∘ ξ) d (σ (r + 30)) (σ (r + 30 + c)),
        ∀ w, (∀ i, π.toSpecialization (v.1 i) ∈ w) →
          Resolves w π.toSpecialization (smallPolyRoots (σ r) (range u)) v.1 (range ξ) →
            𝓜.IsResolvedAt w := by
    obtain ⟨new, old⟩ := atlas.small v v.2
    exact exists_smallVarietyThrough (ξ_few lt_r.le) (u_few lt_r.le) independent
      (range_comp_subset_range T ξ) (subset_smallPolyRoots_of_le small (by omega)) new old generic
      in_gap
  choose 𝓜 resolved using variety
  let 𝒮 := Finset.univ.image 𝓜
  have few : 𝒮.card ≤ σ r := Finset.card_image_le.trans (by simpa using atlas.card_le)
  -- The places that divide `m ≤ 2 ^ σ r` have small mass.
  have prime : OutsideFewPlaces (H / σ r) (·.v.ring.valuation m = 1) :=
    .valuation_natCast_eq_one top atlas.mem_Ioc.1 atlas.mem_Ioc.2 (by omega : max r r < s)
  refine ⟨r, lt_r, room, d, d_le, 𝒮, few, prime.mono fun w unit integral ↦ ?_⟩
  -- At a place prime to `m` take the `v` that resolves `ξ`.
  obtain ⟨v, hv, v_integral, resolves⟩ := atlas.exists_resolves w.v.ring unit (integral <| T ·)
  exact ⟨𝓜 ⟨v, hv⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
    resolved ⟨v, hv⟩ _ v_integral resolves⟩

end Size


