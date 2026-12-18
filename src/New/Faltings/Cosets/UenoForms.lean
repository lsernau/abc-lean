import Lib.Abelian.LogGroup.UenoFibration
import New.GeneralType.BigPairs.BoundaryPrimes
import New.GeneralType.BigPairs.SmallTensors

/-!
# Small forms on the base of Ueno's fibration

This folder proves the effective Faltings theorems, for subvarieties of abelian varieties and of
other commutative group varieties, such as tori. The height bounds of `New.GeneralType.BigPairs`
apply to ratios of pluricanonical forms of bounded degree and height with logarithmic poles, and
invariant forms supply these. By Ueno's theorem, or its logarithmic form, a subvariety `Y` has a
rational map `Y → Z` whose general fibres are cosets and whose base is of log general type, like
`C × A → C` in `Jac C × A` for a curve `C` of genus at least two and an elliptic curve `A`. This
bounds the height of the points on no infinite coset (`OffCosets`), and gives every point a coset
through a point of bounded height (`Coset`); both bounds depend on the boundary primes of the given
point. Read this file, these two, and then `Main`, which has the theorems. The notions that these
files share (`CutsOutSubvariety`, `boundaryPrimes`) are defined below, before the forms.

Let `G ⊆ ℙ^r` be the group, over a field `k`, and take a point of a subvariety `e = 0` over a number
field `F`. Cut projective space by equations of bounded degree and height through the point as long
as there is one. This leaves a variety `Y` on which the point satisfies no further equation of a
much larger size (`exists_isGenericAtLevel_comp_eq`). The present file takes `Y` as given: `L` is
its function field, `X` an affine model, and `z` evaluates functions at the point. First, if `e`
is small, then `Y` lies in `e = 0`, so the coordinates of `X` are those of a point `P ∈ G(L)`
(`exists_inChart_of_isGenericAtLevel`). Second, in characteristic zero, if the invariant forms are
closed and have small coefficients, coordinates on `Z` are algebraic over ratios of small forms, as
the log tensor bound requires (`exists_isAlgebraicOverTensorRatios`); only `Coset` needs this.

The map to `Z` is the Gauss map, which sends a point to its tangent space translated to the origin,
together with its higher derivatives (the jets). Take a curve `Y` in `𝔾_m²` and the vector field
`D = x d/dx`, which is dual to `dx / x`. On `x y = 2` the form `dy / y` has the constant value `-1`
on `D`, so `Z` is a point and `Y` is a coset. On `x + y = 1` the value is `x / (x - 1)`, so `Z = Y`.

## Glossary

* Scale, level (`Size.𝒮`, in `Lib.Growth.Ackermann`): the bounds `𝒮 s = ack 5 s`, a row of
  Ackermann's function, for degrees and heights; as bounds for numbers of variables they are written
  `𝒮.dim s`. They grow so fast that an algebraic operation on bounded data raises the level `s` by a
  constant. Offsets such as `s + 20` only count steps; only their order matters. The last bound of
  `OffCosets` is on a faster scale.
* Size, small (`smallPolysOver`, `smallPolyRoots`): an integer polynomial has size `c` if its degree
  is at most `c` and its coefficients have absolute sum at most `2 ^ c`. A root of size `c` over `S`
  is a root of a nonzero polynomial of size `c` in one unknown and members of `S`. Small: of size
  `𝒮 s`, for a level `s` under control. Few: at most `𝒮.dim s` or `𝒮 s`.
* Constants: a finite subset `𝔠` of `k` whose members count as having size one,
  whatever their height. In `OffCosets` it holds numbers over which the equations are small; in
  `Coset` it is empty.
* Function of level `s` (`smallFunctions`): a member of `L` that is a root of size `𝒮 s` over the
  constants and the transcendence basis chosen among the generators `X.x` of the affine model
  (`AffineModel`). `IsSmallModel` says that the generators are few and have level `s`.
* Specialization (`Specialization`): a homomorphism `z` from a subring `z.domain` of `L` to `F`,
  such as evaluation at a point; `IsAlgHomOn k z z.domain` says that it is one over `k`. The locus
  of a point `P` is the set of the points that satisfy its equations (`Specializes`).
* Generic up to level `t` (`IsGenericAtLevel 𝒮 s t`, hypotheses named `tame`): `X` has level `s`
  and `z` is defined on all functions of level `t`. Inverses of small functions are small, so
  nonzero small functions have nonzero values: the point is on no small hypersurface, except those
  that contain the variety. The height bounds ask for a point that is generic up to a high level,
  `3000` above that of the forms.
* Group with logarithmic forms (`GroupWithLogForms`): a commutative group variety in `ℙ^r` with
  invariant one-forms that span its cotangent spaces and have at most logarithmic poles on the
  boundary, the complement of the
  group in its closure. Their coefficients are `formCoeff` and their values on a vector field
  `logDeriv`; `G.proj P` is the point of `ℙ^r` that underlies `P`.
* Chart without boundary: in the chart `x o ≠ 0` the boundary is cut out by the coordinates listed
  in `G.boundaryCoords o` (`Λ o` below), and the chart has no boundary if the list is empty;
  `InChart` gives affine coordinates in such a chart. For `𝔾_m`, embedded by `(1 : t : 1 / t)` in
  the conic `x₀² = x₁ x₂`, take `Λ 0 = ∅` and `Λ 1 = Λ 2 = {0}`; the form `dt / t` is `x₂ dx₁` in
  the chart `0` and `-dx₀ / x₀` in the chart `1`.
* Boundary ring, boundary prime (`boundaryRings`, `boundaryPrimes`): a valuation ring of `L`, or a
  prime `v` of `F`, at which the point reduces into the boundary, that is, into no chart without
  boundary; `truncatedCount` is `∑ log N v / [F : ℚ]`. `MeetsBoundaryOnlyAt` links the two.
* Tangent vector field at a valuation ring `O` (`IsTangentAt`): a derivation `δ` with `δ b / b ∈ O`
  for the units `b`, and for all `b` if `O` is a boundary ring. Here only small `b` are tested.
  Examples at `t = 0` are `d/dt` off the boundary and `t d/dt` on it.
* Dual frame, jets, jet field (`IsDualFrame`, `jets`, `jetField`): a basis `D` of the derivations of
  `L` dual to some of the forms; the iterated `D`-derivatives of the values of the forms on `D` (no
  relation to Witt jets); the elements algebraic over the jets of order at most `dim L`, which form
  the function field of `Z`.
* Small moduli (`IsAlgebraicOverTensorRatios`): independent small functions that are algebraic over
  ratios of small pluricanonical forms with logarithmic poles. No moduli space is involved in this
  folder.
* Error term (`degreeDiscrError F B`): `(1 + log d) ^ B + log |disc F| / d`, where `d = [F : ℚ]`.
-/

open MvPolynomial NumberField IsDedekindDomain Set Function Size FunctionField IntermediateField
  Module
variable {k F L E ι : Type} [Field k] [Field F] [Field L] [Field E] [Algebra k L] [Algebra F E]
  {r m s t : ℕ} {z : Specialization L F}

namespace Faltings.GroupWithLogForms

variable {G : GroupWithLogForms k r} {e : ι → MvPolynomial (Fin (r + 1)) k}

variable (G) in
/-- The valuation rings of `L` at which the point `x` of `ℙ^r` reduces into the boundary, that is,
into no chart without boundary: the coordinates `x o` of these charts all vanish in the reduction.
At these rings the forms may have logarithmic poles. -/
noncomputable def boundaryRings (x : Fin (r + 1) → L) : Set (ValuationSubring L) :=
  commonZeroValuations x (fun o : {o // G.boundaryCoords o = ∅} ↦ X (R := k) o.1) fun _ ↦ 1

/-- A valuation ring is off the boundary if and only if the point reduces into a chart without
boundary. -/
theorem notMem_boundaryRings_iff {x : Fin (r + 1) → L} (ne : x ≠ 0) {O : ValuationSubring L} :
    O ∉ G.boundaryRings x ↔ ∃ o, G.boundaryCoords o = ∅ ∧ _root_.InChart x o O := by
  simp [boundaryRings, notMem_commonZeroValuations_iff ne, _root_.InChart, and_left_comm]

variable (G) in
/-- The primes of `F` at which the point with homogeneous coordinates `y` reduces into the boundary.
For the point `(1 : t : 1 / t)` of `𝔾_m` these are the primes at which `t` is not a unit. Their
count enters the height bounds. -/
def boundaryPrimes [NumberField F] [Algebra k F] (y : Fin (r + 1) → F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | v.valuationRing ∈ G.boundaryRings y}

/-! ### Subvarieties and their generic points -/

variable (G e) in
/-- The homogeneous polynomials `e` cut out, over the field `E`, a closed subset of the zero set of
the equations of `G`, and `V` is the set of the points of `G` in it. -/
structure CutsOutSubvariety [Algebra k E] (V : Set (G.Point E)) : Prop where
  homogeneous : ∀ i, ∃ d, (e i).IsHomogeneous d
  /-- The common zeros of `e` in `ℙ^r(E)` satisfy the equations of `G`. -/
  aeval_eq_zero : ∀ y : Fin (r + 1) → E, y ≠ 0 → (∀ i, aeval y (e i) = 0) →
    ∀ i, aeval y (G.equation i) = 0
  /-- A point lies in `V` if and only if the forms `e` vanish at it. -/
  mem_iff {p} : p ∈ V ↔ ∀ i, aeval (G.proj p).rep (e i) = 0

variable {𝔠 : Finset k} {X : AffineModel k L (Fin (r + 1)) 𝔠} {P : G.Point L}
  {o : Fin (r + 1)} {D : Basis (Fin X.n) L (Derivation k L L)}

/-- **Derivatives along a small frame are small.** A function has *level* `s` if it has an equation
of degree and logarithmic height at most `𝒮 s` over the transcendence basis of `X`. Let the
characteristic be zero and the dimension at most `𝒮 t`, and let `D` be a basis of vector fields in
which the partial derivatives `X.D i` have coefficients of level `t + 30`. Then each `D j` takes
functions of level `t` to functions of level `t + 40`: a partial derivative costs `30` levels, and
Cramer's rule the rest. -/
theorem _root_.Module.Basis.apply_mem_smallFunctions [CharZero k] (card : X.n ≤ 𝒮 t)
    (entries : ∀ j i, D.repr (X.D i) j ∈ X.smallFunctions 𝒮 (t + 30)) {a : L}
    (ha : a ∈ X.smallFunctions 𝒮 t) (j) : D j a ∈ X.smallFunctions 𝒮 (t + 40) := by
  -- The matrix `A` of the change of basis takes the `D j a` to the partial derivatives of `a`.
  let A := D.toMatrix X.D
  have rows : LinearIndependent L A := by
    obtain ⟨B, eq : B = X.D⟩ := X.basis.exists_basis_eq_partials
    exact Matrix.linearIndependent_rows_of_det_ne_zero (eq ▸ D.isUnit_det B).ne_zero
  have partials (i) : ∑ j, D j a * A j i ∈ X.smallFunctions 𝒮 (t + 30) := by
    simpa [D.derivation_apply_eq_sum_repr_mul (X.D i), mul_comm] using!
      X.basis.apply_mem_smallPolyRoots ha i
  have cramer : D j a ∈ smallPolyRoots (𝒮 (t + 5)) (X.smallFunctions 𝒮 (t + 30)) :=
    mem_smallPolyRoots_of_linearIndependent
      (by simpa) rows (mem_smallPolyValues_of_mem <| entries · ·)
      (mem_smallPolyValues_of_mem <| partials ·) j
  exact mem_smallPolyRoots_of_subset_smallPolyRoots absorbs_id cramer le_rfl

open AffineModel in
/-- **The jets are small.** *Size* means degree and logarithmic height, and a function has *level*
`s` if it has an equation of size `𝒮 s` over the transcendence basis of `X`. Let `k` have
characteristic zero, let the coordinates `X.x` of `P`, in a chart without boundary, have level `s`,
and let the coefficients of
the forms be polynomials of size `𝒮 s` in them and in roots of size `𝒮 s` over the constants.
Let `D` be a basis of vector fields dual to some of the forms. Then the values of the forms on `D`
and their derivatives of order `≤ m` along `D` (the jets) have level `s + 160 + 40 * m`. Here `160`
is a crude allowance for the values, and each derivative costs `40` levels. -/
theorem Point.IsDualFrame.jets_subset_smallFunctions [CharZero k] (frame : P.IsDualFrame D)
    (chart : P.InChart o X.x) (hX : X.IsSmallModel 𝒮 s)
    (small : ∀ a l, G.formCoeff a o l ∈ smallPolysOver (𝒮 s) (smallPolyRoots (𝒮 s) 𝔠) _) (m) :
    P.jets D m ⊆ X.smallFunctions 𝒮 (s + 160 + 40 * m) := by
  -- The value of a form on a field `δ` is a sum of products of coefficients and the `δ (X.x l)`.
  -- This costs `25` levels.
  have form {δ t} (hδ : ∀ l, δ (X.x l) ∈ X.smallFunctions 𝒮 t) (a) (le : s + 20 ≤ t) :
      G.logDeriv P δ a ∈ X.smallFunctions 𝒮 (t + 25) := by
    set A := fun l ↦ aeval X.x (G.formCoeff a o l)
    have coefficient (l) : A l ∈ X.smallFunctions 𝒮 (s + 20) :=
      hX.aeval_mem_smallFunctions absorbs_id (small a l)
    have few : r + 1 ≤ 𝒮.dim s := by simpa using hX.card_le
    have small_sum : ∑ l, A l * δ (X.x l) ∈ X.smallFunctions 𝒮 (t + 25) := by small
    rwa [chart.logDeriv_eq_sum]
  -- The values on the partial derivatives are the coordinates of these in the frame.
  have partials (i l) : X.D i (X.x l) ∈ X.smallFunctions 𝒮 (s + 30) :=
    X.basis.apply_mem_smallPolyRoots (hX.x_mem l) i
  have coordinates (j i) : D.repr (X.D i) j ∈ X.smallFunctions 𝒮 (s + 55) := by
    obtain ⟨a, dual⟩ := frame j
    rw [dual]
    exact form (partials i) a (by omega)
  -- So a derivative along the frame costs `40` levels, as soon as `s + 55 ≤ t + 30`.
  have along {f t} (hf : f ∈ X.smallFunctions 𝒮 t) (le : s + 25 ≤ t) (j) :
      D j f ∈ X.smallFunctions 𝒮 (t + 40) :=
    D.apply_mem_smallFunctions (by small [hX.n_le]) (by small) hf j
  have moves (j l) : D j (X.x l) ∈ X.smallFunctions 𝒮 (s + 65) :=
    along (by small [hX.x_mem l]) le_rfl j
  intro f hf
  induction hf with
  | base m hf =>
    obtain ⟨⟨j, a⟩, rfl⟩ := hf
    have value : G.logDeriv P (D j) a ∈ X.smallFunctions 𝒮 (s + 90) := form (moves j) a (by omega)
    exact smallFunctions_mono (by omega) value
  | @deriv m f j _ ih =>
    exact show D j f ∈ X.smallFunctions 𝒮 (s + 160 + 40 * m + 40) from along ih (by omega) j

/-- **Logarithmic forms are integral on logarithmic vector fields.** Let `O ⊇ k` be a valuation
ring, and let `δ` be tangent to the boundary at `O` (`IsTangentAt`). Then the values of the
invariant forms on `δ` lie in `O`. Tangency is only needed for the ratios of the coordinates of `P`
and their translates by `1`; if the coordinates have level `s` (equations of size `𝒮 s`), these have
level `s + 20`. -/
theorem Point.logDeriv_mem (has : (G.proj P).HasCoordinates X.x) (hX : X.IsSmallModel 𝒮 s)
    {O : ValuationSubring L} (hO : O.IsOver k) {δ}
    (hδ : IsTangentAt (G.boundaryRings X.x) O δ (X.smallFunctions 𝒮 (s + 20)))
    (a) : G.logDeriv P δ a ∈ O := by
  -- Compute the forms in a chart `b` whose ratios lie in `O`, without boundary if possible.
  obtain ⟨b, off, ne, y_mem⟩ :
      ∃ b, (O ∉ G.boundaryRings X.x → G.boundaryCoords b = ∅) ∧
        _root_.InChart X.x b O := by
    by_cases boundary : O ∈ G.boundaryRings X.x
    · simpa [boundary] using FunctionField.exists_inChart has.ne_zero O
    · simpa [boundary] using (notMem_boundaryRings_iff has.ne_zero).1 boundary
  let y (l) := X.x l / X.x b
  have y_small (l) : y l ∈ X.smallFunctions 𝒮 (s + 10) := by small [hX.x_mem]
  have value : G.logDeriv P δ a = ∑ l,
      (G.formCoeff a b l).aeval y * if l ∈ G.boundaryCoords b then δ (y l) / y l else δ (y l) :=
    G.value_eq (has.div ne) (div_self ne) δ a
  refine value ▸ sum_mem fun l _ ↦ mul_mem (eval₂_mem (fun _ _ ↦ hO _) y_mem) ?_
  split_ifs with pole
  · -- The form has a pole along `y l = 0`. So `O` lies on the boundary, to which `δ` is tangent.
    exact hδ _ (by small) fun notMem ↦ absurd (off notMem) (Finset.ne_empty_of_mem pole)
  · exact hδ.apply_mem (y_mem l) (pair_subset (by small) (by small))

/-- A vector field `δ` that is tangent to the boundary at `O` is regular there for `P`: the forms
are integral on it, and it at most doubles the poles of the jets. The coordinates and the jets have
level `s` (equations of size `𝒮 s`), and tangency is tested on the functions of level `s + 20`. -/
theorem Point.isRegularField_of_isTangentAt (has : (G.proj P).HasCoordinates X.x)
    (hX : X.IsSmallModel 𝒮 s) (jets : P.jets D (Fintype.card (Fin X.n)) ⊆ X.smallFunctions 𝒮 s)
    {O : ValuationSubring L} (hO : O.IsOver k) {δ}
    (hδ : IsTangentAt (G.boundaryRings X.x) O δ (X.smallFunctions 𝒮 (s + 20))) :
    P.IsRegularField D O δ where
  logDeriv_mem := logDeriv_mem has hX hO hδ
  sq_mul_apply_mem {a _} ha := by
    -- Tangency is needed for `a`, `a⁻¹` and their translates by `1`, which are small.
    have tested {f} (hf : f ∈ X.smallFunctions 𝒮 (s + 2)) :
        {f, 1 + f} ⊆ X.smallFunctions 𝒮 (s + 20) := pair_subset (by small) (by small)
    have inv : a⁻¹ ∈ X.smallFunctions 𝒮 (s + 2) := inv_mem_smallPolyRoots (jets ha)
    exact hδ.sq_mul_apply_mem (union_subset (tested (by small [jets ha])) (tested inv))

open AffineModel in
/-- **Small forms on the base of Ueno's fibration.** In characteristic zero, let `P` lie in a chart
without boundary, let the invariant forms be closed, and let `D` be a basis of vector fields dual to
some of them. Then the jet field (`jetField`) has a transcendence basis `τ` of level `t` that is
algebraic over ratios of small tensors with at most logarithmic poles on the boundary
(`IsAlgebraicOverTensorRatios`). The jet field is the function field of the base of Ueno's
fibration; the cosets, its fibres, are not part of this statement (see
`exists_addSubgroup_coset_specializes`). The proof uses forms `f (dτ₁ ∧ … ∧ dτₚ) ^ w`, `f ∈ L`; for
the product of a curve of genus at least two and an abelian variety they are pluricanonical forms of
the curve. Under this hypothesis, and if there are no constants, `BigPairs.LogTensorBound` bounds
the heights of the values of `τ` at a point that is generic up to level `t + 3000`.

The coordinates of `P` and the coefficients of the invariant forms have level `s`, that is,
equations of size `𝒮 s`. The level `t` is at least that of the jets of order `r + 1` (`margin`, see
`jets_subset_smallFunctions`). -/
theorem Point.IsDualFrame.exists_isAlgebraicOverTensorRatios [CharZero k] (frame : P.IsDualFrame D)
    (h : P.InChart o X.x) (closed : G.HasClosedForms) (hX : X.IsSmallModel 𝒮 s)
    (small : ∀ a l, G.formCoeff a o l ∈ smallPolysOver (𝒮 s) (smallPolyRoots (𝒮 s) 𝔠) _)
    (margin : s + 160 + 40 * (r + 1) ≤ t) :
    ∃ (p : ℕ) (τ : Fin p → P.jetField D), IsTranscendenceBasis k τ ∧
      X.IsAlgebraicOverTensorRatios 𝒮 t (G.boundaryRings X.x) (algebraMap _ L ∘ τ) := by
  -- The jets are small, and Ueno's form times a jet is a form with logarithmic poles. So the jets
  -- lie in the field of ratios of small forms. Choose a maximal independent family `u` of jets.
  set n := Fintype.card (Fin X.n)
  have n_le : n ≤ r + 1 := by simpa [n] using X.n_le_card
  have jets : P.jets D n ⊆ X.smallFunctions 𝒮 t :=
    (frame.jets_subset_smallFunctions h hX small n).trans (smallFunctions_mono (by omega))
  obtain ⟨p, u, free, jet, algebraic⟩ := X.fg.exists_algebraicIndependent_subset (P.jets D n)
  have u_small : range u ⊆ X.smallFunctions 𝒮 t := jet.trans jets
  -- The jet field is algebraic over the jets, hence over `u`.
  let τ (i) : P.jetField D := ⟨u i, subset_algebraicHull (jet ⟨i, rfl⟩)⟩
  have hτ : IsTranscendenceBasis k τ := isTranscendenceBasis_of_isAlgebraic free fun _ mem ↦
    (mem_algebraicHull.1 mem).of_intermediateField_adjoin algebraic
  refine ⟨p, τ, hτ, ?_⟩
  set Δ := G.boundaryRings X.x
  have hX' : X.IsSmallModel 𝒮 t := hX.mono (by omega)
  -- Ueno's form `(γ du) ^ w`, of weight `w = 3 ^ n`, and its multiples by the jets have values in
  -- `O` on regular fields.
  let w := 3 ^ n
  have weight : w ≤ 𝒮 t :=
    𝒮.le_size_of_level_le (s := s + 3) (by small [hX.card_fin_le]) (by omega)
  obtain ⟨γ, γ_ne : γ ≠ 0, ueno : ∀ O : ValuationSubring L, O.IsOver k →
      ∀ δ, (∀ j, P.IsRegularField D O (δ j)) →
        ∀ a ∈ insert 1 (P.jets D n), (γ * jacobian δ u) ^ w * a ∈ O⟩ :=
    frame.exists_mul_jacobian_pow_mul_mem closed h X.adjoin_x hτ
  -- Fields that are tangent to the boundary are regular, so these are forms with logarithmic poles,
  -- and the jets are ratios of them.
  have ratios : P.jets D n ⊆ adjoin k (X.tensorRatios 𝒮 t Δ u 0) := by
    refine hX'.subset_adjoin_tensorRatios absorbs_ack u_small free weight
      (pow_ne_zero w γ_ne) fun O hO δ tangent ↦ ?_
    simpa only [mul_pow] using ueno O hO δ fun j ↦
      isRegularField_of_isTangentAt h.hasCoordinates hX' jets hO (tangent j)
  -- The `u i` are jets, so they lie in the field of these ratios.
  exact ⟨u_small, free, 0, fun i ↦ .of_mem (ratios (jet ⟨i, rfl⟩))⟩

/-! ### A point over a number field, and the variety on which it is generic -/

variable [Algebra k F] [Algebra k E] {P₀ : G.Point E} {y : Fin (r + 1) → F}

/-- **A point of the group meets the boundary only at its boundary primes** (`MeetsBoundaryOnlyAt`),
if it is generic up to the level `t + 3000` that the height bounds ask for. These primes are finite
in number, as the generic point lies in a chart without boundary. The forms that cut out the
boundary are coordinates, which have level `s`, so their quotients have level `s + 10 ≤ t`. -/
theorem meetsBoundaryOnlyAt [NumberField F] (tame : X.IsGenericAtLevel 𝒮 s (t + 3000) z)
    (hom : IsAlgHomOn k z z.domain) (chart : P.InChart o X.x) (margin : s + 10 ≤ t) :
    X.MeetsBoundaryOnlyAt 𝒮 t (G.boundaryRings X.x) z (G.boundaryPrimes (z ∘ X.x)) := by
  -- The boundary is the common zero set of the coordinates `x o` of the charts without boundary.
  have quotient (i o) : X.x i / X.x o ∈ X.smallFunctions 𝒮 t :=
    mem_smallPolyRoots_of_le (div_mem_smallPolyRoots (tame.x_mem i) (tame.x_mem o)) margin
  -- The coordinate of the chart of the generic point is `1`, so it does not vanish at `z`.
  have off : z (X.x o) ≠ 0 := by simp [chart.eq_one]
  exact (tame.mono (by omega)).meetsBoundaryOnlyAt_commonZeroValuations hom
    (by simpa using fun i o _ ↦ quotient i o) ⟨⟨o, chart.interior⟩, by simpa using off⟩

/-- A point with homogeneous coordinates `y` in `F` has affine coordinates `x` in `F` in some chart
without boundary, and `x` and `y` have the same boundary primes and the same height. -/
theorem _root_.Projectivization.HasCoordinates.exists_inChart [NumberField F]
    (has : (G.proj P₀).HasCoordinates (algebraMap F E ∘ y)) :
    ∃ o x, P₀.InChart o (algebraMap F E ∘ x) ∧ G.boundaryPrimes x = G.boundaryPrimes y ∧
      absLogHeight x = absLogHeight y := by
  -- Divide by a nonzero coordinate `y o`. Boundary and height are invariant under scaling.
  obtain ⟨o, interior, ne⟩ := has.exists_interior
  have y_ne : y o ≠ 0 := by simpa using ne
  have coordinates : (G.proj P₀).HasCoordinates (algebraMap F E ∘ (y · / y o)) := by
    simpa [comp_def] using has.div ne
  have rings : G.boundaryRings (y · / y o) = G.boundaryRings y :=
    commonZeroValuations_div (fun _ ↦ isHomogeneous_X ..) y_ne
  refine ⟨o, (y · / y o), ⟨interior, coordinates, by simp [y_ne]⟩,
    by simp only [boundaryPrimes, rings], ?_⟩
  simpa only [div_eq_inv_mul] using absLogHeight_const_mul y (inv_ne_zero y_ne)

/-- **A generic point lies on a subvariety if a sufficiently general point does.** Let a variety `Y`
have the function field `L` and the affine model `X`, and let `z` be evaluation at a point
`P₀` of `Y` that lies on the subvariety `V` of the group cut out by `e`, where the values of `X.x`
are affine coordinates of `P₀` in a chart without boundary. Let the equations `e` and
their coefficients have degree and logarithmic height at most `𝒮 s`, where the members of the finite
set `𝔠` count as having size one (`small`). Let `X` have level `s`, and let `z` be defined on the
functions of level `t ≥ s + 300` (`tame`), so that no such equation vanishes at `P₀` unless it
vanishes on `Y`. Then `X.x` are affine coordinates of a point `P` of the group
over `L`, and all specializations of `P` to points over the algebraically closed field `E ⊇ F` lie
in `V`. In characteristic zero and for `𝔠 = ∅`, every `P₀` has such a `Y` once `s` is raised, by
`exists_isGenericAtLevel_comp_eq`. -/
theorem CutsOutSubvariety.exists_inChart_of_isGenericAtLevel [IsScalarTower k F E]
    [IsAlgClosed E] {V : Set (G.Point E)} (h : G.CutsOutSubvariety e V)
    (small : ∀ i, e i ∈ smallPolysOver (𝒮 s) (smallPolyRoots (𝒮 s) 𝔠) _)
    (tame : X.IsGenericAtLevel 𝒮 s t z) (hom : IsAlgHomOn k z z.domain)
    (inChart : P₀.InChart o (algebraMap F E ∘ z ∘ X.x)) (mem : P₀ ∈ V)
    (le : s + 300 ≤ t := by omega) :
    ∃ P : G.Point L, P.InChart o X.x ∧ ∀ p : G.Point E, P.Specializes k p → p ∈ V := by
  -- The small equations of the point hold at the generic point.
  choose d form using h.homogeneous
  have equations (i) : aeval X.x (e i) = 0 := by
    have at_value : aeval (algebraMap F E ∘ z ∘ X.x) (e i) = 0 :=
      (inChart.hasCoordinates.aeval_rep_eq_zero_iff (form i)).1 (h.mem_iff.1 mem i)
    rw [aeval_algebraMap_eq_zero_iff] at at_value
    exact tame.aeval_eq_zero hom (small i) at_value
  have x_eq_one : X.x o = 1 := tame.x_eq_one (by simpa using inChart.eq_one)
  -- So do the equations of `G`, by the Nullstellensatz. This gives a point `P` of the subvariety.
  have on_G (i) : aeval X.x (G.equation i) = 0 :=
    (vanishingIdeal_setOf_specializesOver E X.x).le fun a ha ↦
      have one : a o = algebraMap k E 1 := ha.apply_eq_algebraMap (by simp [x_eq_one])
      h.aeval_eq_zero a (fun zero ↦ by simp [zero] at one) (fun j ↦ ha _ (equations j)) i
  obtain ⟨P, hP : (G.proj P).HasCoordinates X.x⟩ :=
    G.exists_has_iff.2 ⟨on_G, o, inChart.interior, ne_zero_of_eq_one x_eq_one⟩
  have on_e (i) : aeval (G.proj P).rep (e i) = 0 :=
    (hP.aeval_rep_eq_zero_iff (form i)).2 (equations i)
  exact ⟨P, ⟨inChart.interior, hP, x_eq_one⟩, fun p hp ↦
    h.mem_iff.2 fun i ↦ hp _ _ (form i) (on_e i)⟩

end Faltings.GroupWithLogForms
