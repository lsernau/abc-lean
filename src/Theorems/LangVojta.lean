import Theorems.Bridge.VarietySize
import New.GeneralType.Heights.Algorithm

/-!
# The Lang–Vojta conjecture, and Lang's conjectures on hyperbolic varieties

On a variety of logarithmic general type and positive dimension the integral points are not
Zariski dense; a hyperbolic projective variety is of general type and has finitely many rational
points. The finiteness statements are followed by explicit height bounds for algebraic points of
any degree.

An irreducible projective variety `X` over `k` is given by its function field `K` and the
coordinates `x` of its generic point, numbered and scaled so that `x 0 = 1`; its points are the
specializations of `x` (`IsProjectiveSpecialization`). The *boundary* `D` is the set of common zeros
of forms `B j` of degrees `e j`; neither `X` nor `D` need be smooth, and `D` may have any
codimension. An integer polynomial has *size* `g` if its
degree is at most `g` and its `ℓ¹`-norm at most `2 ^ g`; `Definitions.Size.Variety` extends this to
polynomials over `k` and to varieties. In the bounds, `logHeight` is the height relative to the
number field `F`, that is, `[F : ℚ]` times the absolute height, `boundaryPrimeSum` is the sum of
`log N(v)` over the primes `v` of `F` at which the point meets `D`, and `ack` is Ackermann's
function. The constants are computable but astronomically large. `Theorems.BombieriLang` treats
the case without boundary for varieties given by their homogeneous prime ideals.

Reference: Lang, Hyperbolic and Diophantine analysis, 1986; Vojta, Diophantine Approximations and
Value Distribution Theory, 1987; Kobayashi, Hyperbolic Manifolds and Holomorphic Mappings, 1970.
-/

open MvPolynomial NumberField IsDedekindDomain Module Height FunctionField Size

namespace Theorems

/-! ### Integral points on varieties of logarithmic general type -/

/-- **The Lang–Vojta conjecture.** Let `X ∖ D` be of logarithmic general type and positive dimension
over a number field `k`. Let `L ⊇ k` be a number field and `S` a finite set of primes of `L`. The
`S`-integral points of `X ∖ D` over `L`, those that meet `D` at no prime outside `S`, are not
Zariski dense: some form that does not vanish on `X` vanishes at all of them. For curves this is
the theorem of Siegel, Mahler and Faltings. If `D = X` there are no integral points. The comparison
of `IsLogGeneralType` with sections of `m (K + D)` on a smooth model is not formalised. -/
theorem lang_vojta {k K ρ : Type} [Field k] [NumberField k] [Field K] [Algebra k K] [Finite ρ]
    {M : ℕ} {x : Fin (M + 1) → K} (x_zero : x 0 = 1)
    (generates : IntermediateField.adjoin k (Set.range x) = ⊤) (dim_pos : 0 < Algebra.trdeg k K)
    {B : ρ → MvPolynomial (Fin (M + 1)) k} {e : ρ → ℕ}
    (homogeneous : ∀ j, (B j).IsHomogeneous (e j))
    (logGeneralType : IsLogGeneralType k K (commonZeroValuations x B e))
    (L : Type) [Field L] [NumberField L] [Algebra k L] (S : Finset (HeightOneSpectrum (𝓞 L))) :
    ∃ (G : MvPolynomial (Fin (M + 1)) k) (d : ℕ), G.IsHomogeneous d ∧ aeval x G ≠ 0 ∧
      ∀ y : Fin (M + 1) → L, IsProjectiveSpecialization k x y →
        (∀ v ∉ S, (v.valuation L).valuationSubring ∉ commonZeroValuations y B e) →
        aeval y G = 0 :=
  exists_isHomogeneous_vanishing_on_integralPoints x_zero generates homogeneous
    (isLogGeneralType_iff.1 logGeneralType) dim_pos L S

/-- **The strong Lang–Vojta conjecture over finitely generated fields.** Let `X ∖ D` be of
logarithmic general type over a field `k` that is finitely generated over `ℚ`. There is one
hypersurface `G = 0` over `k`, not containing `X`, such that for every finitely generated field
`L ⊇ k` and every finite set `T ⊆ L` only finitely many `T`-integral points over `L` lie off
`G = 0`. A point is `T`-integral if it meets `D` at no valuation ring of `L` that contains `T`. The
boundary `1 = 0` is empty, which gives `Theorems.bombieri_lang_strong`. That the exceptional set
is the closure of the images of semiabelian varieties is not claimed. -/
theorem lang_vojta_strong {k K ρ : Type} [Field k] [CharZero k] [Algebra.EssFiniteType ℚ k]
    [Field K] [Algebra k K] [Finite ρ] {M : ℕ} {x : Fin (M + 1) → K} (x_zero : x 0 = 1)
    (generates : IntermediateField.adjoin k (Set.range x) = ⊤)
    {B : ρ → MvPolynomial (Fin (M + 1)) k} {e : ρ → ℕ}
    (homogeneous : ∀ j, (B j).IsHomogeneous (e j))
    (logGeneralType : IsLogGeneralType k K (commonZeroValuations x B e)) :
    ∃ (G : MvPolynomial (Fin (M + 1)) k) (d : ℕ), G.IsHomogeneous d ∧ aeval x G ≠ 0 ∧
      ∀ (L : Type) [Field L] [Algebra k L] [Algebra.EssFiniteType k L] (T : Finset L),
        {y : Projectivization L (Fin (M + 1) → L) | IsProjectiveSpecialization k x y.rep ∧
          aeval y.rep G ≠ 0 ∧ ∀ O : ValuationSubring L, (∀ c ∈ T, c ∈ O) →
            O ∉ commonZeroValuations y.rep B e}.Finite :=
  exists_isHomogeneous_finite_integralPoints x_zero generates homogeneous
    (isLogGeneralType_iff.1 logGeneralType)

/-- **An explicit Lang–Vojta inequality.** Let `X ⊆ ℙ^M` and the forms that cut out `D ≠ X` have
size `g ≥ M` over a number field `k`, where `X` has the transcendence basis `x (T l)` as
parameters, and let `X ∖ D` be of logarithmic general type. Let `y` be a point of `X` with
`y₀ ≠ 0` over a number field `F ⊇ k`. Either the parameters `y_(T l) / y₀` satisfy a nonzero
integer polynomial of size `ack 8 (g + 1)`, so that `y` lies on one of finitely many hypersurfaces
that do not contain `X` and do not depend on `F`, or its height is bounded linearly by the truncated
counting function and `1 + log |D_F|`; only the factor of the latter depends on `[F : ℚ]`.
This is an inequality of Vojta's type with large factors in place of `1 + ε`; for `ℙ¹` minus
`0`, `1`, `∞` it is a weak but effective form of the `abc` conjecture. For `y ∈ D` the counting
function is read as `0`. -/
theorem lang_vojta_effective {k K ρ : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    {g M n : ℕ} (M_le : M ≤ g) {x : Fin (M + 1) → K} {T : Fin n → Fin (M + 1)}
    (size : IsGenericPointOfSize k g x T) {B : ρ → MvPolynomial (Fin (M + 1)) k} {e : ρ → ℕ}
    (forms : ∀ j, (B j).IsHomogeneous (e j) ∧ AlgebraicPolySizeLE g (B j))
    (proper : ∃ j, aeval x (B j) ≠ 0)
    (logGeneralType : IsLogGeneralType k K (commonZeroValuations x B e))
    {F : Type} [Field F] [NumberField F] [Algebra k F] {y : Fin (M + 1) → F}
    (point : IsProjectiveSpecialization k x y) (chart : y 0 ≠ 0) :
    HasRelationOfSize (ack 8 (g + 1)) (fun l ↦ y (T l) / y 0) ∨
      logHeight y ≤ ack 8 (g + 1) * boundaryPrimeSum y B e +
        ack 8 (g + finrank ℚ F + 1) * (1 + Real.log |(discr F : ℝ)|) :=
  size.hasRelationOfSize_or_relativeHeightLE M_le forms chart proper
    (isLogGeneralType_iff.1 logGeneralType) point

/-- **Points of large height lie on small subvarieties that are not of logarithmic general type.**
Let forms of size `g ≥ M` cut out `D ⊆ ℙ^M`, and let `y ∉ D` be a point with `y₀ ≠ 0` over a
number field `F ⊇ k`. Either `y` satisfies the bound of `Theorems.lang_vojta_effective`, or it
lies on a variety `Z` over `k` of positive dimension and size `ack 8 (g + 1)` such that `Z ∖ D` is
not of logarithmic general type. Moreover `Z` satisfies all affine equations of size `g` that
`y` satisfies, so it lies in every variety through `y` that is cut out by such equations. These
`Z` stand in for Lang's special set; it is not claimed that they are covered by images of
algebraic groups. -/
theorem lang_vojta_special_set {k ρ : Type} [Field k] [NumberField k] {g M : ℕ} (M_le : M ≤ g)
    {B : ρ → MvPolynomial (Fin (M + 1)) k} {e : ρ → ℕ}
    (forms : ∀ j, (B j).IsHomogeneous (e j) ∧ AlgebraicPolySizeLE g (B j))
    {F : Type} [Field F] [NumberField F] [Algebra k F] {y : Fin (M + 1) → F} (chart : y 0 ≠ 0)
    (off_boundary : ∃ j, aeval y (B j) ≠ 0) :
    logHeight y ≤ ack 8 (g + 1) * boundaryPrimeSum y B e +
        ack 8 (g + finrank ℚ F + 1) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (n : ℕ) (x : Fin (M + 1) → K)
        (T : Fin n → Fin (M + 1)), 0 < n ∧ IsGenericPointOfSize k (ack 8 (g + 1)) x T ∧
        IsProjectiveSpecialization k x y ∧
        (∀ P : MvPolynomial (Fin (M + 1)) k, AlgebraicPolySizeLE g P →
          aeval (fun i ↦ y i / y 0) P = 0 → aeval x P = 0) ∧
        ¬ IsLogGeneralType k K (commonZeroValuations x B e) := by
  simpa only [isLogGeneralType_iff] using!
    relativeHeightLE_or_exists_isGenericPointOfSize M_le forms chart off_boundary

/-- **Points of large height lie on small subvarieties that are not of general type**, the case of
`Theorems.lang_vojta_special_set` without boundary. The exceptional variety satisfies all affine
equations of size `g` that `y` satisfies. So on a variety cut out by equations of size `g`, all of
whose subvarieties over `k` are of general type, every point with `y₀ ≠ 0` satisfies the height
bound. -/
theorem lang_special_set (k : Type) [Field k] [NumberField k] {g M : ℕ} (M_le : M ≤ g)
    {F : Type} [Field F] [NumberField F] [Algebra k F] {y : Fin (M + 1) → F} (chart : y 0 ≠ 0) :
    logHeight y ≤ ack 8 (g + finrank ℚ F + 1) * (1 + Real.log |(discr F : ℝ)|) ∨
      ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (n : ℕ) (x : Fin (M + 1) → K)
        (T : Fin n → Fin (M + 1)), 0 < n ∧ IsGenericPointOfSize k (ack 8 (g + 1)) x T ∧
        IsProjectiveSpecialization k x y ∧
        (∀ P : MvPolynomial (Fin (M + 1)) k, AlgebraicPolySizeLE g P →
          aeval (fun i ↦ y i / y 0) P = 0 → aeval x P = 0) ∧
        ¬ IsGeneralType k K := by
  -- The form `1` cuts out the empty boundary.
  simpa only [commonZeroValuations_one, boundaryPrimeSum_one, isLogGeneralType_empty_iff, mul_zero,
    zero_add] using lang_vojta_special_set M_le
      (fun _ : Unit ↦ ⟨isHomogeneous_one _ k, algebraicPolySizeLE_one⟩) chart (by simp)

/-! ### Hyperbolic varieties -/

/-- **Hyperbolic implies general type**, as conjectured by Kobayashi and Lang. Let `X` be an
irreducible projective variety over a countable field `k ⊆ ℂ`; every complex variety is defined over
such a field. If every entire curve in `X(ℂ)` is constant, then `X` is of general type. No converse
is claimed (Lang, Green–Griffiths), nor Kobayashi's form, that the canonical bundle of a smooth `X`
is ample. The case `k = ℂ` needs a descent to a countable field of definition, which is not part of
the statement. -/
theorem kobayashi_lang {k K : Type} [Field k] [Countable k] [Algebra k ℂ] [Field K] [Algebra k K]
    {M : ℕ} {x : Fin (M + 1) → K} (x_zero : x 0 = 1)
    (generates : IntermediateField.adjoin k (Set.range x) = ⊤)
    (hyperbolic : IsBrodyHyperbolic {Y | IsProjectiveSpecialization k x Y}) :
    IsGeneralType k K := by
  -- By Brody's theorem `X(ℂ)` is Kobayashi hyperbolic. The form `1` cuts out the empty boundary.
  have : CharZero k := (algebraMap k ℂ).charZero
  have kobayashi : IsHyperbolicModulo {Y | IsProjectiveSpecialization k x Y} ∅ :=
    hyperbolic.isHyperbolicModulo (k := k) (E := {P | (∃ a, P.IsHomogeneous a) ∧ aeval x P = 0})
      (fun _ ↦ And.left) (by simp [IsProjectiveSpecialization])
  simpa only [commonZeroValuations_one, ← isLogGeneralType_iff, isLogGeneralType_empty_iff] using
    isOfLogGeneralType_of_hyperbolicModulo generates x_zero (fun _ : Unit ↦ isHomogeneous_one _ k)
      (by simp) (fun _ ↦ And.left) ⟨1, by simp⟩ kobayashi

/-- **Hyperbolic implies logarithmic general type**, modulo a hypersurface. Let `X` be an
irreducible projective variety over a countable field `k ⊆ ℂ` with boundary `D ≠ X`. If
`(X ∖ D)(ℂ)` is Kobayashi hyperbolic modulo a hypersurface `h = 0` that does not contain `X`, then
`X ∖ D` is of logarithmic general type. If `h` is not homogeneous, read for the hypersurface the
common zeros of its homogeneous components. No converse is claimed. -/
theorem kobayashi_lang_logarithmic {k K ρ : Type} [Field k] [Countable k] [Algebra k ℂ] [Field K]
    [Algebra k K] [Finite ρ] {M : ℕ} {x : Fin (M + 1) → K} (x_zero : x 0 = 1)
    (generates : IntermediateField.adjoin k (Set.range x) = ⊤)
    {B : ρ → MvPolynomial (Fin (M + 1)) k} {e : ρ → ℕ}
    (homogeneous : ∀ j, (B j).IsHomogeneous (e j)) (proper : ∃ j, aeval x (B j) ≠ 0)
    {h : MvPolynomial (Fin (M + 1)) k} (h_ne : aeval x h ≠ 0)
    (hyperbolic : IsHyperbolicModulo
      {Y | IsProjectiveSpecialization k x Y ∧ ∃ j, aeval Y (B j) ≠ 0} {Y | aeval Y h = 0}) :
    IsLogGeneralType k K (commonZeroValuations x B e) :=
  have : CharZero k := (algebraMap k ℂ).charZero
  isLogGeneralType_iff.2 <| isOfLogGeneralType_of_hyperbolicModulo generates x_zero homogeneous
    proper (fun _ ↦ id) ⟨h, h_ne, fun _ ↦ id⟩ hyperbolic

/-- **Lang's conjecture on hyperbolic varieties.** Let `X` be the projective variety over a number
field `k ⊆ ℂ` cut out by the forms in `E`; it may be reducible. If every entire curve in `X(ℂ)` is
constant, then `X` has finitely many points over every number field `L ⊇ k`. The converse is not
claimed. -/
theorem lang_hyperbolic {k : Type} [Field k] [NumberField k] [Algebra k ℂ] {N : ℕ}
    {E : Set (MvPolynomial (Fin N) k)} (homogeneous : ∀ P ∈ E, ∃ a, P.IsHomogeneous a)
    (hyperbolic : IsBrodyHyperbolic {Y | Y ≠ 0 ∧ ∀ P ∈ E, aeval Y P = 0})
    (L : Type) [Field L] [NumberField L] [Algebra k L] :
    {y : Projectivization L (Fin N → L) | ∀ P ∈ E, aeval y.rep P = 0}.Finite :=
  finite_of_isBrodyHyperbolic homogeneous hyperbolic

/-- **An explicit height bound on hyperbolic projective varieties.** Let `X ⊆ ℙ^M` be cut out by
forms of size `g ≥ M` over a number field `k ⊆ ℂ`, and let every entire curve in `X(ℂ)` be constant.
Then the height of every point over a number field `F ⊇ k` is at most `1 + log |D_F|` times
a factor that depends on `g` and `[F : ℚ]` only. -/
theorem lang_hyperbolic_effective {k : Type} [Field k] [NumberField k] [Algebra k ℂ] {g M : ℕ}
    (M_le : M ≤ g) {E : Set (MvPolynomial (Fin (M + 1)) k)}
    (equations : ∀ P ∈ E, (∃ a, P.IsHomogeneous a) ∧ AlgebraicPolySizeLE g P)
    (hyperbolic : IsBrodyHyperbolic {Y | Y ≠ 0 ∧ ∀ P ∈ E, aeval Y P = 0})
    {F : Type} [Field F] [NumberField F] [Algebra k F] {y : Fin (M + 1) → F} (y_ne : y ≠ 0)
    (on_variety : ∀ P ∈ E, aeval y P = 0) :
    logHeight y ≤ ack 8 (g + finrank ℚ F + 1) * (1 + Real.log |(discr F : ℝ)|) :=
  logHeight_le_of_hyperbolicModulo (G := fun g ↦ ack 8 (g + 1)) (fun _ ↦ le_rfl) (by omega)
    (fun P hP ↦ (equations P hP).imp_right (·.mem_smallPolys)) (isHomogeneous_one _ k) y_ne
    on_variety (by simp) (hyperbolic.isHyperbolicModulo (fun P hP ↦ (equations P hP).1) (by simp))

/-- **An explicit height bound on hyperbolic varieties with boundary.** Let `X ⊆ ℙ^M` and `D` be cut
out by forms of size `g ≥ M` over a number field `k ⊆ ℂ`. Let `(X ∖ D)(ℂ)` be Kobayashi hyperbolic
modulo a hypersurface `h = 0` over `k`, of any size. Then every point of `X ∖ D` off this
hypersurface, over a number field `F ⊇ k`, satisfies the bound of `Theorems.lang_vojta_effective`.
The form `1` gives the empty boundary, or the empty hypersurface. -/
theorem lang_vojta_hyperbolic_effective {k ρ : Type} [Field k] [NumberField k] [Algebra k ℂ]
    [Finite ρ] {g M : ℕ} (M_le : M ≤ g) {E : Set (MvPolynomial (Fin (M + 1)) k)}
    (equations : ∀ P ∈ E, (∃ a, P.IsHomogeneous a) ∧ AlgebraicPolySizeLE g P)
    {B : ρ → MvPolynomial (Fin (M + 1)) k} {e : ρ → ℕ}
    (forms : ∀ j, (B j).IsHomogeneous (e j) ∧ AlgebraicPolySizeLE g (B j))
    {h : MvPolynomial (Fin (M + 1)) k} {a : ℕ} (h_homogeneous : h.IsHomogeneous a)
    (hyperbolic : IsHyperbolicModulo
      {Y | Y ≠ 0 ∧ (∀ P ∈ E, aeval Y P = 0) ∧ ∃ j, aeval Y (B j) ≠ 0} {Y | aeval Y h = 0})
    {F : Type} [Field F] [NumberField F] [Algebra k F] {y : Fin (M + 1) → F} (y_ne : y ≠ 0)
    (on_variety : ∀ P ∈ E, aeval y P = 0) (off_boundary : ∃ j, aeval y (B j) ≠ 0)
    (h_ne : aeval y h ≠ 0) :
    logHeight y ≤ ack 8 (g + 1) * boundaryPrimeSum y B e +
      ack 8 (g + finrank ℚ F + 1) * (1 + Real.log |(discr F : ℝ)|) :=
  relativeHeightLE_of_hyperbolicModulo (G := fun g ↦ ack 8 (g + 1)) (fun _ ↦ le_rfl) (by omega)
    (fun P hP ↦ (equations P hP).imp_right (·.mem_smallPolys)) h_homogeneous y_ne on_variety h_ne
    (fun j ↦ (forms j).imp_right (·.mem_smallPolys)) off_boundary hyperbolic

open PolynomialCode in
/-- **The height bound on a hyperbolic variety is computable.** There is a computable function `C`
with this property. Let the code `w`, with all its variables read as one variable, give an
irreducible polynomial over `ℚ` with a complex root `θ`. Let the lists of codes `G` and `H` give
cones in `ℂ^N` over `ℤ[θ]`, that is, closed subsets `X` and `Z` of `ℙ^(N-1)`, which may be reducible
or empty. Let `X(ℂ)` be Kobayashi hyperbolic modulo `Z(ℂ)`. Then over each number field `F` with a
root `t` of `w` in place of `θ`, the points of `X` off `Z` have height at most
`C (N, w, G, [F : ℚ]) (1 + log |D_F|)`. It is not claimed that hyperbolicity can be decided. -/
theorem lang_hyperbolic_computable :
    ∃ C : ℕ × PolynomialCode × List PolynomialCode × ℕ → ℕ, Computable C ∧
      ∀ (N : ℕ) (w : PolynomialCode) (G H : List PolynomialCode) (θ : ℂ),
        Irreducible (w.val fun _ ↦ (Polynomial.X : Polynomial ℚ)) → w.val (fun _ ↦ θ) = 0 →
        (∀ c : ℂ, ∀ Y ∈ zeroSet θ N G, c • Y ∈ zeroSet θ N G) →
        (∀ c : ℂ, ∀ Y ∈ zeroSet θ N H, c • Y ∈ zeroSet θ N H) →
        IsHyperbolicModulo (zeroSet θ N G \ {0}) (zeroSet θ N H) →
        ∀ (F : Type) [Field F] [NumberField F] (t : F), w.val (fun _ ↦ t) = 0 →
          ∀ y ∈ zeroSet t N G \ zeroSet t N H,
            logHeight y ≤ C (N, w, G, finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) :=
  ⟨_, computable_ack_encode, fun _ _ _ _ _ irreducible root cone_G cone_H hyperbolic _ _ _ _ ht _
    hy ↦ logHeight_le_of_mem_zeroSet irreducible root cone_G cone_H hyperbolic ht hy.1 hy.2⟩

end Theorems
