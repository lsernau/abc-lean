import Lib.Theta.Estimates.MonomialNulls
import Lib.Theta.Height.Division
import New.Shimura.GaloisOrbit.UniformizedModel.Value

/-!
# Level covers from division points of abelian varieties

The step "Dichotomy" needs *level covers* (`HasLevelCovers`): covers of size polynomial in `2 ^ j`
that carry the level structures modulo `2 ^ j`. This file builds them from torsion and division
points of abelian varieties, for Siegel space (`New.Shimura.SiegelVariety.Basic`) and mixed Shimura
varieties (`New.Mixed.Dichotomy.LevelCovers`), whose points include points of line bundles. Let `M`
be a uniformised model (`UniformizedModel`), a free quotient embedded in projective space over
`ℚ(ζ)`. Let an abelian variety with period matrix `τ x` vary with the point `x`, and with it a tuple
`P` of points of its theta line bundle (`ThetaBundleSection`). Up to common factors, let the theta
nulls be monomials in the coordinates of `M` and the theta coordinates of `P` be among these
coordinates, compatibly with its boundary; and let conjugate points have conjugate tori, by a
marking that is `1` modulo `32`. A point of the bundle is a pair `(v, a)`, a real vector with the
logarithm of a scalar, in the Heisenberg group `(v, a) (w, b) = (v + w, a + b + 16 π i E(v, w))`
(`BundlePoint`). Its multiples are `t (v, a) = (t v, t² a)`. The *periods* `c = (z, 2 π i m)`, with
`z` and `m` integral, do not change its theta coordinates, and the `r`-division points of `P` are
the `(c P) / r`, the multiples of the `c P` by `1 / r`. For the origin `P = (0, 0)` they lie over
the `r`-torsion points `z / r`.

The main result (`ThetaBundleSection.hasLevelCovers`): for `r = 2 ^ j` there is a cover of size
polynomial in `r`, unramified away from `2` and the boundary, on which an automorphism of `ℂ` that
takes `x` to `x'` matches the `r`-division points of all multiples of `P` (`KeepsDivisionPoints`).
Its coordinates are monomials in the theta coordinates of division points, scaled to be integral
over the affine coordinates of `x` (`divisionCoverCoord`). Galois permutes them by affine maps of
the periods (`affineMap`), and they stay distinct at odd places off the boundary
(`eq_of_valuation_sub_lt_one`).
-/

open Matrix ProfiniteInt Set SiegelSpace Filter Topology

noncomputable section

namespace UniformizedModel

variable {Pt : Type} [TopologicalSpace Pt] (M : UniformizedModel Pt) (ι O : Type) [Fintype ι]
  [DecidableEq ι]

/-- Abelian varieties that vary over a model `M`, with a continuous tuple `P` of points of the theta
line bundle whose theta coordinates are coordinates of `M`. The variety over `x` has period matrix
`τ x`, and the tuple is indexed by `O`. Example: the origin of the universal abelian variety
over Siegel space, whose coordinates are the theta nulls. -/
structure ThetaBundleSection where
  /-- The period matrix of the torus over a point of the model. -/
  τ : Pt → SiegelSpace ι
  /-- The tuple over a point of the model, written as in `SiegelSpace.bundleCoord`. -/
  point : Pt → O → BundlePoint ι
  continuous_τ : Continuous τ
  continuous_vector (o) : Continuous fun x => (point x o).vector
  continuous_central (o) : Continuous fun x => (point x o).central
  /-- Up to a common factor, the theta coordinates of level four of the tuple are coordinates of the
  model. For each boundary monomial, each point of the tuple has one among its variables. -/
  isMonomialIn : IsMonomialIn M.boundary Unit (fun x => (τ x).bundleCoord (point x)) Prod.fst M.θ
  /-- The theta nulls are monomials in the coordinates of the model. -/
  hasMonomialNulls : HasMonomialNulls τ M.θ M.boundary
  /-- Conjugate points have conjugate tori, by a marking (`SiegelSpace.IsMarking`, the matrix over
  `ℤ̂` that matches torsion points) that is `1` modulo `32`, so fixes characteristics of level four.
  -/
  exists_isMarking {σ x x'} : M.IsConjugate σ x x' →
    ∃ u, IsMarking σ (τ x) (τ x') u ∧ u.map (reduce (2 * 4 ^ 2)) = 1

variable {M ι O} {i₀ : M.κ} {x x' : Pt} {σ : ℂ ≃+* ℂ}

/-! ### Functions that are monomials in the coordinates

Theta values are defined on the model only up to a common factor. The aim is to rescale them into
integral functions on a chart, with enough units among them at each place off the boundary. The
hypothesis `IsMonomialIn M.boundary L z π M.θ` says that for each boundary monomial `B`, given as
its set of variables, the functions `z c` are, up to a common factor that depends on the point,
monomials of degree `#L` in the coordinates `θ`. Moreover each *block*, that is fibre of `π`, has a
member whose monomial has only variables of `B`. The theta nulls are an example, with one block for
each characteristic modulo `2`, and so are the theta coordinates of the tuple, with one block for
each of its points. The *scale* is the common factor divided by `θ_{i₀} ^ #L`. A scaled function is
*large* at a place if its absolute value is at least `1`. -/

section Monomial

variable {J S L : Type} [Fintype L] {z : Pt → J → ℂ} {π : J → S}
  (h : IsMonomialIn M.boundary L z π M.θ) (B : M.boundary)

variable (i₀ x) in
/-- The *scale* at `x`. For the boundary monomial `B`, the hypothesis `h` (`IsMonomialIn`) gives
monomials of degree `#L` in the coordinates `θ x`, one for each function `z · c`, and a number `a`
such that `a * z x c` is the monomial of `c` for all `c`. The scale is `a / θ_{i₀} ^ #L`, so it
turns the `z x c` into the same monomials in the affine coordinates `θ_i / θ_{i₀}` (`scale_mul`). -/
def scale : ℂ := ((h B B.2).choose_spec.1 x).choose / M.θ x i₀ ^ Fintype.card L

/-- The scaled functions are monomials in the affine coordinates. -/
theorem scale_mul (c) : scale i₀ x h B * z x c = ∏ l, M.ratio i₀ x ((h B B.2).choose c l) := by
  simp [scale, div_mul_eq_mul_div, ((h B B.2).choose_spec.1 x).choose_spec, ratio]

/-- The scale is continuous where the continuous functions that it scales do not all vanish. -/
theorem continuousAt_scale (ne : M.θ x i₀ ≠ 0) (hz : ∀ c, Continuous (z · c)) (z_ne : z x ≠ 0) :
    ContinuousAt (scale i₀ · h B) x := by
  -- Near `x` it is the quotient of a monomial by a function `z c` that does not vanish.
  obtain ⟨c, c_ne : z x c ≠ 0⟩ := Function.ne_iff.1 z_ne
  have quotient : ContinuousAt (fun y => (∏ l, M.ratio i₀ y ((h B B.2).choose c l)) / z y c) x := by
    unfold ratio
    fun_prop (disch := assumption)
  exact quotient.congr <| ((hz c).continuousAt.eventually_ne c_ne).mono fun _ ne =>
    div_eq_of_eq_mul ne (scale_mul ..).symm

/-- Conjugate points have conjugate values of the scaled functions. -/
theorem IsConjugate.map_scale_mul (hσ : M.IsConjugate σ x x') (c) :
    σ (scale i₀ x h B * z x c) = scale i₀ x' h B * z x' c := by
  simp only [scale_mul, map_prod, ← hσ.comp_ratio, Function.comp]

/-- The scaled functions are integral over `ℤ[t]` and at most `max (1, ‖t‖) ^ #L`, for `t` the
affine coordinates. -/
theorem isIntegralOfGrowth_scale_mul (c) :
    Size.IsIntegralOfGrowth 0 (Fintype.card L) (M.ratio i₀ x) (scale i₀ x h B * z x c) := by
  simpa [scale_mul] using
    Size.IntegrallyDominates.prod (I := .univ) fun _ _ => Size.IsIntegralOfGrowth.self ..

/-- Let the variables of the boundary monomial `B` be largest coordinates at a valuation ring. Then
each block, that is fibre of `π`, has a member that is large when scaled. -/
theorem exists_large_in_block {V : ValuationSubring ℂ} (ne : M.θ x i₀ ≠ 0)
    (charts : ∀ j ∈ B.1, InChart (M.θ x) j V) (s) :
    ∃ c, π c = s ∧ 1 ≤ V.valuation (scale i₀ x h B * z x c) := by
  -- Take a member whose monomial has only variables of `B`. Each of its factors is large.
  obtain ⟨c, block, mem⟩ := (h B B.2).choose_spec.2 s
  refine ⟨c, block, ?_⟩
  rw [scale_mul, map_prod]
  refine Finset.one_le_prod fun l _ => ?_
  rw [ratio, map_div₀, one_le_div₀ (V.valuation.pos_iff.2 ne)]
  exact (charts _ (mem l)).valuation_le i₀

end Monomial

namespace ThetaBundleSection

variable (D : M.ThetaBundleSection ι O) {r : ℕ} {a : DivisionClass ι O r}

/-- The coordinates of the cover by division points: monomials of degree `r²` in the theta
coordinates `X Q` of the `r`-division point `Q` of the class `a` over `x`. The value at the indices
`d`, `i` is `s (2 ^ |ι| s₀ (X Q)_d) ^ (r² - 1) (X Q)_i` (`SiegelSpace.divisionCoord`).
Here `s₀` and `s` are the factors (`scale`) that turn the theta nulls and the theta
coordinates of the tuple into monomials in the `θ_i / θ_{i₀}`, and `2 ^ |ι|` makes the values
integral. All `B` and `d` are kept, as the
choice that makes the values large depends on the place. -/
def divisionCoverCoord (a : DivisionClass ι O r) (i₀ : M.κ) (x : Pt) (B : M.boundary) :=
  (D.τ x).divisionCoord (2 ^ Fintype.card ι * scale i₀ x D.hasMonomialNulls B)
    (scale i₀ x D.isMonomialIn B) (D.point x) a

/-- The coordinates of the cover are continuous on the affine chart `θ_{i₀} ≠ 0`. -/
theorem continuousAt_divisionCoverCoord (ne : M.θ x i₀ ≠ 0) (B d i) :
    ContinuousAt (D.divisionCoverCoord a i₀ · B d i) x := by
  -- A value is a product of two scales and of theta coordinates of division points.
  have vector := D.continuous_vector
  have central := D.continuous_central
  have nulls : ContinuousAt (scale i₀ · D.hasMonomialNulls B) x :=
    continuousAt_scale _ B ne (fun _ => continuous_theta_comp D.continuous_τ continuous_const)
      ((D.τ x).thetaNull_ne_zero_of_even (by decide))
  have tuple : ContinuousAt (scale i₀ · D.isMonomialIn B) x :=
    have ⟨c, ne_zero⟩ := (D.τ x).exists_bundleCoord_ne_zero (D.point x) i.1
    continuousAt_scale _ B ne (continuous_bundleCoord D.continuous_τ vector central)
      (Function.ne_iff.2 ⟨_, ne_zero⟩)
  have coord (i) : ContinuousAt (fun x => (D.τ x).bundleCoord (a.divide (D.point x)) i) x := by
    refine (continuous_bundleCoord D.continuous_τ ?_ ?_ i).continuousAt <;>
      simp [DivisionClass.divide, multiple, bilinForm_apply] <;> fun_prop
  exact (tuple.mul (((nulls.const_mul _).mul (coord d)).pow _)).mul (coord i)

/-- The values at `r`-division points, for `r = 2 ^ j`, are integral over `ℤ[t]`, for `t` the affine
coordinates, and of growth at most `r² (2 |ι| + 1)`. -/
theorem isIntegralOfGrowth_divisionCoverCoord {j : ℕ} (a : DivisionClass ι O (2 ^ j)) (B d i) :
    Size.IsIntegralOfGrowth ((2 ^ j) ^ 2 * (2 * Fintype.card ι + 1))
      ((2 ^ j) ^ 2 * (2 * Fintype.card ι + 1)) (M.ratio i₀ x)
      (D.divisionCoverCoord a i₀ x B d i) :=
  -- The scaled nulls have degree `|ι|` in `t`, and the scaled coordinates of the tuple degree one.
  isIntegralOfGrowth_divisionCoord (by omega)
    (fun c => (isIntegralOfGrowth_scale_mul D.hasMonomialNulls B c).mono le_rfl (by omega))
    (fun c => (isIntegralOfGrowth_scale_mul D.isMonomialIn B c).mono zero_le (by simp)) a d i

local notation "R" => 2 * r ^ 2

/-- Self-maps of the set of `r`-division points, among them all that Galois conjugation induces
(`exists_affineMap`); they need not be bijective. A division point
`(c P) / r` is named by a period `c = (z, m)`, a lattice vector with a central integer, up to the
changes that keep the point (`DivisionClass`). The map sends `c` to the product `(g z, χ m) k`. Here
the matrix `g` is the action on torsion points, `χ` the cyclotomic character, both needed only
modulo `R = 2 r²` (the square, since division by `r` divides the centre by `r²`), and the period `k`
says where `P / r²` goes. -/
def affineMap : Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod R) × ZMod R × DivisionClass ι O (r ^ 2) →
    DivisionClass ι O r → DivisionClass ι O r
  | (g, χ, k), a => ⟦conjugatePeriod g χ a.out * k.out⟧

/-- An `affineMap` is given by a matrix and a number modulo `R = 2 r²` and a class of periods. For
tori of dimension `|ι|` and tuples of `|O|` points there are at most `(2 r) ^ (20 (|ι| + |O|)²)`
such triples. This bounds the degree of the cover by `r`-division points. The factor `20` is crude.
-/
theorem card_parameters_le [NeZero r] [Fintype O] [Nonempty O] :
    Nat.card (Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod R) × ZMod R × DivisionClass ι O (r ^ 2)) ≤
      (2 * r) ^ (20 * (Fintype.card ι + Fintype.card O) ^ 2) := by
  -- For `g = |ι|` and `n = |O|` there are `4 g² + 1` parameters modulo `2 r²` and `(2 g + 1) n`
  -- parameters modulo `2 r⁴`: at most `5 (g + n)²` residues, with moduli at most `q = (2 r)⁴`.
  set g := Fintype.card ι
  set n := Fintype.card O
  let q := (2 * r) ^ 4
  have number : 4 * g ^ 2 + 1 + (2 * g + 1) * n ≤ 5 * (g + n) ^ 2 := by
    nlinarith [show 0 < n from Fintype.card_pos]
  have moduli : R ≤ 2 * r ^ 4 ∧ 2 * r ^ 4 ≤ q :=
    ⟨by grw [pow_le_pow_right₀ NeZero.one_le (show 2 ≤ 4 by decide)], by grind⟩
  calc _ ≤ R ^ (4 * g ^ 2 + 1) * (2 * r ^ 4) ^ ((2 * g + 1) * n) := by
        grw [Nat.card_prod, Nat.card_prod,
          Nat.card_le_card_of_surjective _ (DivisionClass.surjective_residues _)]
        simpa [Matrix, Nat.card_fun, g, n] using le_of_eq (by ring)
    _ ≤ q ^ (5 * (g + n) ^ 2) := by
        grw [moduli.1, moduli.2, ← pow_add]
        exact Nat.pow_le_pow_right (NeZero.pos _) number
    _ = _ := by
        rw [← pow_mul]
        ring

/-- If `σ` takes `x` to `x'`, it carries the `r`-division points of the tuple over `x` to those over
`x'` along one of the maps `affineMap`. -/
theorem exists_affineMap [NeZero r] [Nonempty O] (h : M.IsConjugate σ x x') :
    ∃ d, ∀ a : DivisionClass ι O r, IsConjugateBundlePoint σ (D.τ x) (D.τ x')
      (a.divide (D.point x)) ((affineMap d a).divide (D.point x')) := by
  -- It carries `P` to `P'`, whose coordinates are coordinates of the model up to a factor.
  have carries : IsConjugateBundlePoint σ (D.τ x) (D.τ x') (D.point x) (D.point x') :=
    D.isMonomialIn.proportional_comp (M.isOffZeroLocus x) h.proportional
  -- Take the marking, the cyclotomic character, and `k` such that `P / r²` goes to `(k P') / r²`.
  obtain ⟨u, marking, level⟩ := D.exists_isMarking h
  obtain ⟨k, root⟩ := marking.exists_isConjugateBundlePoint_divisionPoint (r ^ 2) level carries
  let g := u.map (reduce R)
  let χ := reduce R (cyclotomic σ)
  refine ⟨(g, χ, k), fun a => ?_⟩
  -- Then `(c P) / r` goes to `(c' (k P')) / r = ((c' k) P') / r`, for the conjugate `c'` of `c`.
  have image : IsConjugateBundlePoint σ (D.τ x) (D.τ x') (a.divide (D.point x))
      (divisionPoint r (conjugatePeriod g χ a.out * k.out) (D.point x')) := by
    simpa only [DivisionClass.divide, divisionPoint, map_mul period, mul_assoc] using
      marking.isConjugateBundlePoint_divisionPoint level root a.out
  exact image.trans (proportional_divisionPoint_out ..).symm

variable {j : ℕ} {a b : DivisionClass ι O (2 ^ j)}

/-- If `σ` takes `x` to `x'` and carries the division point `a` over `x` to the division point `b`
over `x'`, it takes the values of `a` at `x` to those of `b` at `x'`. -/
theorem map_divisionCoverCoord (h : M.IsConjugate σ x x')
    (carries : IsConjugateBundlePoint σ (D.τ x) (D.τ x') (a.divide (D.point x))
      (b.divide (D.point x'))) (i₀ B d i) :
    σ (D.divisionCoverCoord a i₀ x B d i) = D.divisionCoverCoord b i₀ x' B d i := by
  -- The scales are conjugate. The factor `2 ^ |ι|` in the scale of the nulls is fixed.
  obtain ⟨_, marking, level⟩ := D.exists_isMarking h
  exact marking.map_divisionCoord level carries (h.map_scale_mul D.isMonomialIn B)
    (by simp [mul_assoc, map_ofNat, ← h.map_scale_mul D.hasMonomialNulls]) d i

variable [Nonempty O]

/-- **Division points stay distinct at good places.** Let `V` be a valuation ring of `ℂ`, with `2` a
unit, at which the point `x` of the chart `i₀` reduces off the boundary. Two `2 ^ j`-division points
over `x` whose coordinates (`divisionCoverCoord`) are congruent modulo the maximal ideal are
equal. -/
theorem eq_of_valuation_sub_lt_one {V : ValuationSubring ℂ} (ne : M.θ x i₀ ≠ 0)
    (off : IsOffZeroLocus M.boundary (M.θ x) V) (unit : V.valuation (2 : ℕ) = 1)
    (close : ∀ B d i, V.valuation
      (D.divisionCoverCoord a i₀ x B d i - D.divisionCoverCoord b i₀ x B d i) < 1) : a = b := by
  -- Each block of nulls has a largest null, so the reduction is good.
  have good : (D.τ x).HasGoodThetaReduction V.valuation := by
    refine ⟨unit, fun s => ?_⟩
    obtain ⟨c, parity, largest : InChart ((D.τ x).thetaNull 4) c V⟩ :=
      D.hasMonomialNulls.exists_inChart off (fun _ mem => prod_mem fun l _ => mem l) s
    exact ⟨c, parity, (maxValue_eq_of_forall_le largest.valuation_le).symm⟩
  -- For the scales `s₀`, `s` of a boundary monomial `B` that is a unit, a null and a coordinate of
  -- each point of the tuple are large. The factor `2 ^ |ι|` is a unit.
  obtain ⟨B, hB, charts⟩ := off
  let s₀ := 2 ^ Fintype.card ι * scale i₀ x D.hasMonomialNulls ⟨B, hB⟩
  let s := scale i₀ x D.isMonomialIn ⟨B, hB⟩
  have null : 1 ≤ maxValue V.valuation (s₀ • (D.τ x).thetaNull 4) := by
    obtain ⟨c, -, large⟩ := exists_large_in_block D.hasMonomialNulls ⟨B, hB⟩ ne charts 0
    exact (le_maxValue _ _ c).trans' (by simpa [s₀, good.apply_two] using large)
  have top (o) : 1 ≤ maxValue V.valuation (s • ((D.τ x).bundleCoord (D.point x) ⟨o, ·⟩)) := by
    obtain ⟨⟨_, i⟩, rfl, large⟩ := exists_large_in_block D.isMonomialIn ⟨B, hB⟩ ne charts o
    exact (le_maxValue _ _ i).trans' large
  -- So the values separate the division points.
  exact divisionClass_eq_of_divisionCoord_sub_lt good null top (close ⟨B, hB⟩)

/-- The automorphism `σ` of `ℂ` *keeps the `r`-division points* of all multiples of the section. Let
`P` and `P'` be the tuples of points of the theta line bundles over `x` and `x'`. Multiply them by
an integer `t ≥ 0`, translate by periods `c` and divide by `r`: then `σ` carries the first result
to the second, up to one common scalar (`IsConjugateBundlePoint`). For a point
`z` of an elliptic curve `ℂ / Λ` the analogues are the `(t z + c) / r` with
`c ∈ Λ`; for `t = 0` they are the `r`-torsion points, so this is a level `r` structure. -/
def KeepsDivisionPoints (r : ℕ) (σ : ℂ ≃+* ℂ) (x x' : Pt) : Prop := ∀ (t : ℕ) c,
  IsConjugateBundlePoint σ (D.τ x) (D.τ x') (divisionPoint r c (multiple t (D.point x)))
    (divisionPoint r c (multiple t (D.point x')))

variable {D} in
/-- If `σ` keeps the `r`-division points, its markings of level `32` are `1` modulo `r`. -/
theorem KeepsDivisionPoints.map_reduce_eq_one [NeZero r] (keeps : D.KeepsDivisionPoints r σ x x')
    {u} (marking : IsMarking σ (D.τ x) (D.τ x') u) (level : u.map (reduce (2 * 4 ^ 2)) = 1) :
    u.map (reduce r) = 1 := ZMod.ext_iff_mulVec_intCast.2 fun z ↦ by
  -- The division point of the origin `0 P` with the periods `(z, 0)` lies over the torsion point
  -- `z / r`. So the marking fixes `z` modulo `r`.
  have conjugate : IsConjugatePoint σ (D.τ x) (D.τ x') u (z · / r) (z · / r) := by
    simpa [multiple, period, Pi.smul_def, Pi.add_def, inv_mul_eq_div] using
      marking.isConjugatePoint_vector level (keeps 0 fun _ ↦ ⟨z, 0⟩) (Classical.arbitrary O)
  have fixes : MulVecModEq r u z z := marking.isConjugatePoint_div_iff.1 conjugate
  rwa [one_mulVec]

variable [Fintype O]

variable (j) in
/-- **The cover by division points**: the finite cover of the model whose points above `x` record
the `2 ^ j`-division points over `x`. It is unramified off the boundary at places prime to `2`.

The coordinates are the functions `divisionCoverCoord`, monomials in the theta coordinates of the
points `(c P) / 2 ^ j`. Here `D` is the family of abelian varieties, of dimension `|ι|`, with its
tuple `P` of points indexed by `O`. An index `(a, B, d, i)` consists of the class `a` of `c`; a
monomial `B` among those that cut out the boundary, which fixes the normalisation; and two theta
coordinates `d` and `i`, each a point of the tuple with a characteristic of level four, of which
`d` occurs to the power `4 ^ j - 1` and `i` once. The twists, by which Galois conjugation permutes
the values, move `a` by an `affineMap` and keep `B`, `d`, `i`. The size, polynomial in `2 ^ j`, is
the bound for the number of affine maps (`card_parameters_le`). -/
def cover : M.Cover where
  Index := DivisionClass ι O (2 ^ j) × M.boundary × (O × ThetaChar ι 4) × (O × ThetaChar ι 4)
  value i₀ x | (a, B, d, i) => D.divisionCoverCoord a i₀ x B d i
  twists := range fun d => Prod.map (affineMap d) id
  id_mem :=
    have ⟨d, moves⟩ := D.exists_affineMap (isConjugate_refl M.connected.toNonempty.some)
    ⟨d, funext fun a => Prod.ext (by simpa using DivisionClass.mk_eq_mk.2 (moves a.1).symm) rfl⟩
  exists_map_value h :=
    have ⟨d, moves⟩ := D.exists_affineMap h
    ⟨_, ⟨d, rfl⟩, fun i₀ (a, _) => D.map_divisionCoverCoord h (moves a) i₀ ..⟩
  continuousAt_value ne a := D.continuousAt_divisionCoverCoord ne ..
  size := (2 * 2 ^ j) ^ (20 * (Fintype.card ι + Fintype.card O) ^ 2)
  ncard_twists_le := (Finite.card_range_le _).trans card_parameters_le
  isIntegralOfGrowth_value _ _ := by
    have two_le : 2 ≤ 2 * 2 ^ j := by grind
    have degree := calc (2 ^ j) ^ 2 * (2 * Fintype.card ι + 1)
      _ ≤ (2 * 2 ^ j) ^ 2 * (2 * 2 ^ j) ^ (2 * Fintype.card ι) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (Nat.lt_pow_self two_le)
      _ ≤ (2 * 2 ^ j) ^ (20 * (Fintype.card ι + Fintype.card O) ^ 2) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by nlinarith [Fintype.card_pos (α := O)])
    exact (D.isIntegralOfGrowth_divisionCoverCoord ..).mono degree degree
  N := 2
  separated ne off unit := by
    rintro ⟨d, rfl⟩ ⟨d', rfl⟩ close
    exact funext fun a => Prod.ext (D.eq_of_valuation_sub_lt_one ne off unit
      fun B d i => close (a.1, B, d, i)) rfl

/-- An automorphism that takes `x` to `x'` on the cover by `2 ^ j`-division points carries each
division point `(c P) / 2 ^ j` over `x` to the one over `x'` with the same periods `c`. -/
theorem isConjugateBundlePoint_divisionPoint (h : (D.cover j).IsConjugate σ x x') (c) :
    IsConjugateBundlePoint σ (D.τ x) (D.τ x') (divisionPoint (2 ^ j) c (D.point x))
      (divisionPoint (2 ^ j) c (D.point x')) := by
  -- The classes move by an affine map. The twist that it induces is trivial, so it fixes them.
  obtain ⟨d, moves⟩ := D.exists_affineMap (r := 2 ^ j) h.1
  have trivial : Prod.map (affineMap d) id = @id (D.cover j).Index :=
    h.twist_eq_id ⟨d, rfl⟩ fun i₀ (a, _) => D.map_divisionCoverCoord h.1 (moves a) i₀ ..
  obtain ⟨B, hB, -⟩ := M.isOffZeroLocus x
  have fixes : affineMap d ⟦c⟧ = ⟦c⟧ :=
    congrArg Prod.fst (congrFun trivial (⟦c⟧, ⟨B, hB⟩, Classical.arbitrary _))
  have keeps := moves ⟦c⟧
  rw [fixes] at keeps
  -- The division point depends only on the class of `c`.
  exact ((proportional_divisionPoint_out ..).map σ).symm.trans
    (keeps.trans (proportional_divisionPoint_out ..))

/-- **Level covers from division points.** Let `b = 40 (|ι| + |O|)²`. For each `r = 2 ^ j` there is
a cover of size at most `(2 r) ^ b`, unramified off the boundary at places prime to some `N ≤ 2 ^ b`
(namely `2`), that sees the `r`-division points of all multiples of the tuple: if `σ ∈ Aut ℂ` takes
`x` to `x'` and the coordinates of the cover at `x` to those at `x'`, it keeps these points. -/
theorem hasLevelCovers : M.HasLevelCovers (fun r _ => D.KeepsDivisionPoints r)
    (40 * (Fintype.card ι + Fintype.card O) ^ 2) := fun j => by
  -- Take the cover by the division points of order `r²`. Its size is `(2 r²) ^ (b / 2)`.
  refine ⟨D.cover (j * 2), ?size, Nat.le_self_pow (by positivity) 2, fun σ x x' h => ?_⟩
  case size =>
    simp only [cover, ← pow_succ', ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by nlinarith)
  -- They determine the division points of order `r` of all multiples.
  obtain ⟨u, marking, congruent⟩ := D.exists_isMarking h.1
  refine marking.isConjugateBundlePoint_divisionPoint_multiple congruent fun c => ?_
  simpa only [pow_mul] using D.isConjugateBundlePoint_divisionPoint h c

end ThetaBundleSection

end UniformizedModel
