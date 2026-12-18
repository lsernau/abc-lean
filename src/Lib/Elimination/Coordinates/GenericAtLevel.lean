import Lib.Elimination.Specialization.Partner
import Lib.Projective.Variety
import Lib.Elimination.Polynomial.Support
import Lib.Elimination.Specialization.Evaluation
import Lib.Elimination.Coordinates.Small

/-!
# Points at which all functions of bounded size are defined

This file constructs points that are generic for all polynomials of bounded degree and height. The
*small* functions of *level* `s` on a function field `K / k` are the roots of polynomials of size
`σ s`, a fast growing bound, over finitely many constants and the transcendence basis (the
*parameters*) of the coordinates `X`. A point `z`, a specialization from `K` to a field `F`, is
*generic up to level* `t` if all functions of level `t` are defined at it; `IsGenericAtLevel` says
this of coordinates `X` of level `s`, in the uses far below `t`. So in `X.IsGenericAtLevel σ s t z`
the level `s` is that of the variety and `t` that of the point. Such hypotheses are named `tame`, as
are those of the underlying `IsGenericUpTo`, which takes the size `σ t`. The short lemmas at the
end of the file, from `IsGenericAtLevel.mem_domain` on, show best what the notion gives. The scale
always has `σ r ≤ σ.dim (r + 1)` (`σ.Absorbs id`).

As inverses of small functions are small, small functions and their values at such a point satisfy
the same relations of bounded size (`IsGenericAtLevel.sameSmallRelations`). If `k` has
characteristic zero, a tuple with small equations spreads out to such a point
(`exists_isGenericAtLevel_liesOver`). So every tuple in an extension of `k` is such a point of some
variety of bounded size (`exists_isGenericAtLevel_comp_eq`), and height bounds can be proved in a
function field. In characteristic zero the small roots over a finite set of bounded cardinality are
such a point over `ℚ` (`exists_isGenericAtLevel_smallPolyRoots`).

Reference: Weil, Foundations of Algebraic Geometry, 1946.
-/

/-- A field that is a `ℚ`-algebra has characteristic zero, and its algebra structure is the standard
one. This applies to the function fields over `k = ℚ` obtained below. -/
theorem Algebra.exists_charZero_eq_toRatAlgebra (K : Type*) [Field K] [algebra : Algebra ℚ K] :
    ∃ _ : CharZero K, algebra = DivisionRing.toRatAlgebra :=
  ⟨charZero_of_charZero ℚ K, Subsingleton.elim _ _⟩

namespace FunctionField.AffineModel

open Set Size MvPolynomial

variable {K F : Type} [Field K] [Field F] {ν : Type} [Finite ν] {σ : GrowthScale} {s t r r' : ℕ}
  {z : Specialization K F} {f g : K} {Y : Set K}
  {k : Type} [Field k] {𝔠 : Finset k} [Algebra k K] {X : AffineModel k K ν 𝔠}

variable (X σ s t z) in
/-- The coordinates `X` have level `s`, and the point `z` is generic up to level `t`: all functions
of level `t` are defined at `z`. The gap between `s` and `t` leaves room for quotients, derivatives
and determinants of functions of level `s`. Nonzero small functions then have nonzero values, so the
point lies off every hypersurface of bounded size that does not contain the variety, and imitates a
generic point. An example for `ℚ(t)` is evaluation at a number that is no root of a nonzero integer
polynomial of bounded size. -/
structure IsGenericAtLevel : Prop extends X.IsSmallModel σ s where
  /-- The scale grows so fast that `σ r ≤ σ.dim (r + 1)` for all `r`. -/
  absorbs : σ.Absorbs id
  /-- The functions of level `t` are defined at `z`. -/
  generic : z.IsGenericUpTo (σ t) (algebraMap k K '' 𝔠 ∪ range X.parameters)

section

open FunctionField.Specialization IntermediateField

variable [CharZero k] (hσ : σ.Absorbs id)
include hσ

section Spreading

variable {E : Type} [Field E] [Algebra F E] {z : Specialization k F} {p : ν → E}

/-- **Restriction of the field of values.** The values of algebraic functions of bounded degree and
height at a sufficiently general point lie in the field of the point. *Size* bounds the degree and
logarithmic height of integer equations. Let `k` have characteristic zero. Let the coordinates `X`
of `K / k` solve equations of size `σ s` over their parameters and constants, with at most `σ.dim s`
coordinates and constants in all. Let `B` contain the constants, and let `s ≤ t`. Let the
specialization `z` of `k` be defined on the solutions of equations of size `σ (t + 120)` over `B`,
and its extension `π` to `K` on those over `B` and the parameters. Let `π` send `X` to a point `p`
of a field `E` embedded by `φ`. Then some extension of `z` with values in `E` sends `X` to `p`, is
defined on the solutions of equations of size `σ t`, and agrees with `π`. The `120` steps pay for
writing a function as a quotient of bounded size. -/
theorem IsSmallModel.exists_restrict (hX : X.IsSmallModel σ s) {B : Set k} (hB : ↑𝔠 ⊆ B)
    (tame : z.IsGenericUpTo (σ (t + 120)) B) {M : Type} [Field M] [Algebra F M]
    {π : Specialization K M} (above : π.LiesOver z)
    (generic : π.IsGenericUpTo (σ (t + 120)) (algebraMap k K '' B ∪ range X.parameters))
    {φ : E →ₐ[F] M} (value : π ∘ X.x = φ ∘ p) (le : s ≤ t := by omega) :
    ∃ z' : Specialization K E, z'.LiesOver z ∧ z' ∘ X.x = p ∧
      z'.IsGenericUpTo (σ t) (algebraMap k K '' B ∪ range X.parameters) ∧
        ∀ a ∈ z'.domain, φ (z' a) = π a := by
  -- Let `z'` be `π` on the functions with a value in `E`. All claims follow once the functions in
  -- question have their values in `E`. For constants this holds as `π` lies above `z`.
  have := Fintype.ofFinite ν
  obtain ⟨z', agree : ∀ a ∈ z'.domain, φ (z' a) = π a,
      mem_domain : ∀ a ∈ π.domain, π a ∈ range φ → a ∈ z'.domain⟩ := π.exists_map_eq φ.toRingHom
  have restrict {a b} (mem : a ∈ π.domain) (eq : π a = φ b) : a ∈ z'.domain ∧ z' a = b :=
    have mem' : a ∈ z'.domain := mem_domain a mem ⟨b, eq.symm⟩
    ⟨mem', φ.injective ((agree a mem').trans eq)⟩
  have liesOver : z'.LiesOver z := fun a ha ↦ restrict (above a ha).1 (by simp [(above a ha).2])
  -- The coordinates are among the small roots `S` over the parameters, and have the values `φ ∘ p`.
  let P := algebraMap k K '' B ∪ range X.parameters
  let S := smallPolyRoots (σ t) P
  have x_mem (i) : X.x i ∈ S :=
    smallPolyRoots_mono (σ.mono le) (union_subset_union_left _ (image_mono hB)) (hX.x_mem i)
  have defined : S ⊆ π.domain := generic.mono (by small) le_rfl
  have point : z' ∘ X.x = p :=
    funext fun i ↦ (restrict (defined (x_mem i)) (congrFun value i)).2
  refine ⟨z', liesOver, point, fun a (ha : a ∈ S) ↦ mem_domain a (defined ha) ?_, agree⟩
  -- A member `a` of `S` is rational in the coordinates, and forms with them a family of level
  -- `t + 1`. So its value is rational in theirs at points that are generic for `100` more levels.
  have family : IsSmallFamily σ (t + 1) B (insert a (range X.x)) :=
    .of_algebraicIndependent X.basis.1 (by small [hX.card_fin_le]) (toFinite _)
      (by small [hX.card_le]) (by small)
  have on_B : z.IsGenericUpTo (σ (t + 101)) B := tame.mono (by small) le_rfl
  have on_x : π.IsGenericUpTo (σ (t + 101)) (algebraMap k K '' B ∪ range X.x) :=
    generic.of_subset_smallPolyRoots (r := t) hσ (by small)
  have rational : π a ∈ adjoin F (π '' range X.x) :=
    above.map_mem_adjoin hσ family on_B on_x (X.adjoin_x.ge trivial)
  have field : adjoin F (π '' range X.x) ≤ φ.fieldRange := by
    simp [← range_comp, value, range_subset_iff]
  exact field rational

/-- **Spreading out.** Let `z` be a specialization from a field `k` of characteristic zero to `F`.
A point `p : ν → E` over an extension `E` of `F` is the value, at an extension of `z`, of the
generic point of a variety over `k`.

The scale `σ` gives bounds `σ r` for the *size* (degree and logarithmic height) of integer
equations, and `s ≤ t` are two levels of it. The finite set `𝔠 ⊆ k` holds the constants allowed in
equations, and `z(𝔠) ⊆ E` their values. The map `T` picks `n` entries of `p`. Suppose that `z` is
defined on the roots of size `σ (t + 121)` over `𝔠` (`tame`), that there are at most `σ.dim s`
entries and constants (`few`), that each entry is a root of size `σ s` over `z(𝔠)` and `p ∘ T`
(`root`), and that `p ∘ T` has no relation of size `σ (t + 120)` over `z(𝔠)` (`free`).

Then there are a function field `K / k`, coordinates `X` and a specialization `z'` from `K` to `E`
such that (1) `X` has level `s` and `z'` is generic up to level `t`, (2) `z'` extends `z`, (3) `z'`
maps `X` to `p`, and (4) the dimension is `n`, with the transcendence basis indexed by `T`.
Bringing the values into `E` costs `120` levels (`IsSmallModel.exists_restrict`), and giving values
to the transcendence basis costs one more. -/
theorem exists_isGenericAtLevel_liesOver (tame : z.IsGenericUpTo (σ (t + 121)) 𝔠)
    (few : Nat.card ν + 𝔠.card ≤ σ.dim s) {n : ℕ} {T : Fin n → ν}
    (root : ∀ i, p i ∈ smallPolyRoots (σ s) (algebraMap F E '' (z '' 𝔠) ∪ range (p ∘ T)))
    (free : ¬ HasSmallRelation (σ (t + 120)) (algebraMap F E '' (z '' 𝔠)) (p ∘ T))
    (le : s ≤ t := by omega) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
      (X : AffineModel k K ν 𝔠) (z' : Specialization K E),
      X.IsGenericAtLevel σ s t z' ∧
      z'.LiesOver z ∧
      z' ∘ X.x = p ∧
      ∃ dim : X.n = n, X.basisIndex = T ∘ Fin.cast dim := by
  -- Send indeterminates to `p ∘ T`, lift the other entries of `p` to roots over them, and take
  -- the field of these lifts. For this read `p` as a point `q` of the algebraic closure `M` of `E`.
  let M := AlgebraicClosure E
  let φ := IsScalarTower.toAlgHom F E M
  let q := φ ∘ p
  let A := algebraMap F M '' (z '' 𝔠)
  replace root (i) : q i ∈ smallPolyRoots (σ s) (A ∪ range (q ∘ T)) := by
    simpa only [image_union, image_image φ.toRingHom, ← range_comp] using!
      (map_mem_smallPolyRoots_iff φ.toRingHom.injective).2 (root i)
  replace free : ¬ HasSmallRelation (σ (t + 120)) A (q ∘ T) := by
    rwa [← hasSmallRelation_map_iff φ.toRingHom.injective, image_image φ.toRingHom] at free
  -- An extension `π` of `z` sends indeterminates `u` to `q ∘ T`.
  obtain ⟨Ω, _, _, _, u, hu : AlgebraicIndependent k u⟩ :=
    exists_isAlgClosed_algebraicIndependent (Fin n) k
  let P := algebraMap k Ω '' 𝔠 ∪ range u
  obtain ⟨π, above : π.LiesOver z, value : π ∘ u = q ∘ T,
      generic : π.IsGenericUpTo (σ (t + 120)) P⟩ :=
    tame.exists_liesOver_of_not_hasSmallRelation hu free
  -- The equations of `q` lift along `π`, so `q` lifts to a point `w`. From now on `u` is `w ∘ T`.
  have image : π '' P = A ∪ range (q ∘ T) := by
    rw [image_union, above.image tame.subset, ← range_comp, value]
  obtain ⟨w, rfl : w ∘ T = u, point : π ∘ w = q, w_mem : ∀ i, w i ∈ smallPolyRoots (σ s) P⟩ :=
    generic.exists_point_comp_eq subset_union_right value (by rwa [image])
  -- The `w` are small coordinates `X` of the field `K` that they generate.
  let K := adjoin k (range w)
  let x (i) : K := ⟨w i, subset_adjoin k _ ⟨i, rfl⟩⟩
  let P' := algebraMap k K '' 𝔠 ∪ range (x ∘ T)
  have parameters : algebraMap K Ω '' P' = P := image_union_range
  have x_mem (i) : x i ∈ smallPolyRoots (σ s) P' :=
    (map_mem_smallPolyRoots_iff (algebraMap K Ω).injective).1 (parameters ▸ w_mem i)
  have top : adjoin k (range x) = ⊤ := adjoin_range_coord_eq_top k w
  have basis : IsTranscendenceBasis k (x ∘ T) :=
    isTranscendenceBasis_of_mem_smallPolyRoots (.of_comp K.val hu) top (range_subset_iff.2 x_mem)
  let X : AffineModel k K ν 𝔠 := ⟨n, x, T, top, basis⟩
  have hX : X.IsSmallModel σ s := ⟨few, x_mem⟩
  -- Restrict `π` to `K`, and then to the functions with a value in `E`, which costs `120` levels.
  let π' := π.comp (ofRingHom (algebraMap K Ω))
  have above' : π'.LiesOver z := fun a ha ↦ ⟨⟨trivial, (above a ha).1⟩, (above a ha).2⟩
  have generic' : π'.IsGenericUpTo (σ (t + 120)) P' :=
    (isGenericUpTo_ofRingHom _).comp (generic.mono le_rfl parameters.le)
  obtain ⟨z', liesOver : z'.LiesOver z, value' : z' ∘ X.x = p,
      defined : z'.IsGenericUpTo (σ t) P', -⟩ :=
    hX.exists_restrict hσ subset_rfl (tame.mono (by small) le_rfl) above' generic' point
  exact ⟨K, _, _, X, z', ⟨hX, hσ, defined⟩, liesOver, value', rfl, rfl⟩

/-- **Every tuple spreads out.** Let `k` have characteristic zero and let `σ` grow fast (`hσ`). Let
`z` be a specialization from `k` to `F` and `p` a tuple in an extension of `F`. Let `σ.dim s` bound
the number of entries of `p` plus the number of constants `𝔠`. *Level* `t` means: root of an
equation of degree and height at most `σ t`. For any margin `c` there are `t` between `s` and
`s + (c + 120) * Nat.card ν`, coordinates `X` of level `t` over `k` and an extension of `z` that
maps `X` to `p` and is defined at all functions of level `t + c`. Here `z` must be defined at the
roots over `𝔠` for `c + 121` levels beyond the largest possible `t`. The numbers `120` and `121` are
the costs of `exists_isGenericAtLevel_liesOver`. -/
theorem exists_isGenericAtLevel_liesOver_comp_eq (few : Nat.card ν + 𝔠.card ≤ σ.dim s) (c : ℕ)
    (tame : z.IsGenericUpTo (σ (s + (c + 120) * Nat.card ν + c + 121)) 𝔠) (p : ν → E) :
    ∃ t ∈ Icc s (s + (c + 120) * Nat.card ν), ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
      (X : AffineModel k K ν 𝔠) (z' : Specialization K E),
      X.IsGenericAtLevel σ t (t + c) z' ∧ z' ∘ X.x = p ∧ z'.LiesOver z := by
  -- Take entries `p ∘ T` without small relations over the values `A` of the constants, over which
  -- all entries are small roots, and spread `p` out with these parameters.
  let A := algebraMap F E '' (z '' 𝔠)
  obtain ⟨t, level : t ∈ Icc s (s + (c + 120) * Nat.card ν), d, T, -,
      root : ∀ i, p i ∈ smallPolyRoots (σ t) (A ∪ range (p ∘ T)),
      free : ¬ HasSmallRelation (σ (t + (c + 120))) A (p ∘ T)⟩ :=
    exists_comp_not_hasSmallRelation σ.mono (σ.one_le s) (fun _ ↦ A) p (c + 120)
  have base : z.IsGenericUpTo (σ (t + c + 121)) 𝔠 := tame.mono (σ.mono (by grind)) le_rfl
  obtain ⟨K, _, _, X, z', generic, above, value, -⟩ := exists_isGenericAtLevel_liesOver hσ base
    (σ.le_dim_of_level_le few level.1) root (by rwa [add_assoc])
  exact ⟨t, level, K, _, _, X, z', generic, value, above⟩

end Spreading

variable [Algebra k F] {y : ν → F}

/-- **Spreading out over the ground field**: the case of `exists_isGenericAtLevel_liesOver` in which
the constants `𝔠 ⊆ k` keep their values. Let `y : ν → F` be a tuple in an extension `F` of `k`, let
`T` pick `n` of its entries, and let `s ≤ t` be levels of the scale `σ` of size bounds. Suppose that
there are at most `σ.dim s` entries and constants (`few`), that each entry is a root of size `σ s`
over `𝔠` and `y ∘ T` (`root`), and that `y ∘ T` has no relation of size `σ (t + 120)` over `𝔠`
(`free`); the `120` levels are the cost of bringing the values into `F`.

Then there are a function field `K / k`, coordinates `X` and a specialization `z` from `K` to `F`
such that (1) `X` has level `s` and `z` is generic up to level `t`, (2) `z` is a `k`-algebra
homomorphism on its domain, (3) `z` maps `X` to `y`, and (4) the dimension is `n`, with the
transcendence basis indexed by `T`. -/
theorem exists_isGenericAtLevel_isAlgHomOn (few : Nat.card ν + 𝔠.card ≤ σ.dim s)
    {n : ℕ} {T : Fin n → ν}
    (root : ∀ i, y i ∈ smallPolyRoots (σ s) (algebraMap k F '' 𝔠 ∪ range (y ∘ T)))
    (free : ¬ HasSmallRelation (σ (t + 120)) (algebraMap k F '' 𝔠) (y ∘ T))
    (le : s ≤ t := by omega) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
      (X : AffineModel k K ν 𝔠) (z : Specialization K F),
      X.IsGenericAtLevel σ s t z ∧
      IsAlgHomOn k z z.domain ∧
      z ∘ X.x = y ∧
      ∃ dim : X.n = n, X.basisIndex = T ∘ Fin.cast dim := by
  simpa only [liesOver_id_iff] using
    exists_isGenericAtLevel_liesOver hσ (isGenericUpTo_ofRingHom (.id k)) few (p := y) (T := T)
      (by simpa using root) (by simpa using free) le

/-- Functions of bounded degree and height can be evaluated at any point `y` of the variety that
lies off all hypersurfaces of bounded size. Let `k` have characteristic zero, let the coordinates
`X` have level `s` (equations of size at most `σ s`), and let `y` satisfy all their relations over
`k`. Let the entries of `y` at the transcendence basis satisfy no nonzero polynomial of size
`σ (t + 120)` over the chosen constants, where `t ≥ s`. Then some specialization `z`, a `k`-algebra
homomorphism on its domain, maps the coordinates to `y` and is defined on all functions of level
`t`. The `120` levels are the cost of bringing the values into `F`. -/
theorem IsSmallModel.exists_isGenericAtLevel (hX : X.IsSmallModel σ s)
    (hy : SpecializesOver k X.x y)
    (free : ¬ HasSmallRelation (σ (t + 120)) (algebraMap k F '' 𝔠) (y ∘ X.basisIndex))
    (le : s ≤ t := by omega) :
    ∃ z, X.IsGenericAtLevel σ s t z ∧ z ∘ X.x = y ∧ IsAlgHomOn k z z.domain := by
  -- A place `π` over `k` that induces the point is finite on small roots.
  let φ := IsScalarTower.toAlgHom k F (AlgebraicClosure F)
  rw [← hasSmallRelation_map_iff φ.toRingHom.injective, image_image] at free
  obtain ⟨π, value : π.toSpecialization ∘ X.x = φ ∘ y,
      tame : π.toSpecialization.IsGenericUpTo (σ (t + 120)) _⟩ :=
    (hy.trans (.algHom_comp y φ)).exists_isGenericUpTo free
  -- Restrict it to the functions whose values lie in `F`.
  obtain ⟨z, liesOver, point : z ∘ X.x = y, generic, -⟩ := hX.exists_restrict hσ subset_rfl
    (subset_univ _) (liesOver_id_iff.2 π.isAlgHomOn) tame value
  exact ⟨z, ⟨hX, hσ, generic⟩, point, liesOver_id_iff.1 liesOver⟩

variable (k) in
/-- **Every tuple is a nearly generic point of a variety of bounded size.** Let `k` have
characteristic zero, and let `y` be a tuple of at most `σ.dim s` elements of `F`. For any margin `c`
there are a level `t` between `s` and `s + (c + 120) * Nat.card ν`, a function field `K / k` with
coordinates `X` and a specialization `z` over `k` that maps `X` to `y`. The coordinates have
equations of size `σ t` over their transcendence basis, and all functions of level `t + c` are
defined at `z`. The number `120` is the cost of `exists_isGenericAtLevel_liesOver`. -/
theorem exists_isGenericAtLevel_comp_eq (card : Nat.card ν ≤ σ.dim s) (c : ℕ) (y : ν → F) :
    ∃ t ∈ Icc s (s + (c + 120) * Nat.card ν), ∃ (K : Type) (_ : Field K) (_ : Algebra k K)
      (X : AffineModel k K ν) (z : Specialization K F), X.IsGenericAtLevel σ t (t + c) z ∧
        z ∘ X.x = y ∧ IsAlgHomOn k z z.domain := by
  -- Spread `y` out over the identity of `k`, without constants.
  simpa only [liesOver_id_iff] using
    exists_isGenericAtLevel_liesOver_comp_eq hσ (𝔠 := ∅) card c (isGenericUpTo_ofRingHom (.id k)) y

end

/-- **A generic point with further coordinates is a generic point of a variety above the given
one.** Let `z` be a point of the variety with coordinates `X` (indexed by `ν`) and function field
`K / k` of characteristic zero, and let `p : μ → F` be any tuple in its field of values.

*Level* `s` means an equation of degree and logarithmic height at most `σ s` over the transcendence
basis and the chosen constants `𝔠 ⊆ k`, and a point is *generic* up to a level if all functions of
that level are defined at it. Let `c` be any margin. Each entry of `p` may raise the level by
`c + 120`, so the largest possible level is `s' = s + (c + 120) * Nat.card μ`. Let `X` have level
`s` and `z` be generic up to level `s' + c + 121` (`tame`); the numbers `120` and `121` are the
costs of `exists_isGenericAtLevel_liesOver`. Let the bound `σ.dim s` for numbers of variables cover
`p`, `X` and `𝔠` (`few`).

Then there are a level `t` between `s` and `s'`, a function field `L ⊇ K`, coordinates `W` of
`L / k` indexed by `μ ⊕ ν` and a point `z'` such that (1) `W` has level `t` and `z'` is generic up
to level `t + c`, (2) `z'` extends `z`, (3) the new coordinates have the value `p`, and (4) the
other coordinates are those of `X`. -/
theorem IsGenericAtLevel.exists_liesOver_comp_eq [CharZero k] {μ : Type} [Finite μ] {c : ℕ}
    (tame : X.IsGenericAtLevel σ s (s + (c + 120) * Nat.card μ + c + 121) z)
    (few : Nat.card (μ ⊕ ν) + 𝔠.card ≤ σ.dim s) (p : μ → F) :
    ∃ t ∈ Icc s (s + (c + 120) * Nat.card μ),
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra K L) (_ : IsScalarTower k K L)
      (W : AffineModel k L (μ ⊕ ν) 𝔠) (z' : Specialization L F),
      W.IsGenericAtLevel σ t (t + c) z' ∧
      z'.LiesOver z ∧
      z' ∘ W.x ∘ .inl = p ∧
      W.x ∘ .inr = algebraMap K L ∘ X.x := by
  -- Spread `p` out over `K`, with the constants and parameters `𝔟` of `X` as constants.
  classical
  have := Algebra.charZero_of_charZero k K
  let 𝔟 := 𝔠.image (algebraMap k K) ∪ Finset.univ.image X.parameters
  have coe_𝔟 : ↑𝔟 = algebraMap k K '' 𝔠 ∪ range X.parameters := by
    rw [Finset.coe_union, Finset.coe_image, Fintype.coe_image_univ]
  have few_𝔟 : Nat.card μ + 𝔟.card ≤ σ.dim s := by
    grw [Finset.card_union_le, Finset.card_image_le, Finset.card_image_le, Finset.card_fin,
      X.n_le_card, ← few, Nat.card_sum, add_assoc, add_comm 𝔠.card]
  obtain ⟨t, level, L, _, _, Y, z', fibre : Y.IsGenericAtLevel σ t (t + c) z', value, above⟩ :=
    exists_isGenericAtLevel_liesOver_comp_eq tame.absorbs few_𝔟 c (coe_𝔟 ▸ tame.generic) p
  -- The coordinates of this fibre `Y` and of `X` together are coordinates `W` of `L / k`.
  algebraize [(algebraMap K L).comp (algebraMap k K)]
  let W : AffineModel k L (μ ⊕ ν) 𝔠 :=
    { n := Y.n + X.n
      x := Sum.elim Y.x (algebraMap K L ∘ X.x)
      basisIndex := Sum.map Y.basisIndex X.basisIndex ∘ finSumFinEquiv.symm
      adjoin_x := by
        rw [Sum.elim_range, union_comm, range_comp]
        exact IntermediateField.adjoin_image_union_eq_top X.adjoin_x Y.adjoin_x
      basis := by
        rw [← Function.comp_assoc, Sum.elim_comp_map]
        exact (X.basis.sumElim_comp Y.basis).comp_equiv _ }
  -- The constants and parameters of `W` are those of `Y`, so both have the same small functions.
  have same : algebraMap k L '' 𝔠 ∪ range W.parameters =
      algebraMap K L '' 𝔟 ∪ range Y.parameters := by
    simp [W, coe_𝔟, parameters, ← Function.comp_assoc, Sum.elim_comp_map, image_union, image_image,
      range_comp, union_assoc, union_comm (Y.x '' _), ← IsScalarTower.algebraMap_apply]
  have x_mem : ∀ i, W.x i ∈ Y.smallFunctions σ t := Sum.rec fibre.x_mem fun i ↦
    image_smallPolyRoots_subset ⟨_, coe_𝔟 ▸ (tame.1.mono level.1).x_mem i, rfl⟩
  have model : W.IsSmallModel σ t :=
    ⟨σ.le_dim_of_level_le few level.1, by rwa [smallFunctions, same]⟩
  exact ⟨t, level, L, _, _, _, ‹_›, W, z', ⟨model, tame.absorbs, same ▸ fibre.generic⟩,
    above, value,
    rfl⟩

open FunctionField.Specialization in
/-- **The small roots over a finite set are a nearly generic point over `ℚ`.** *Size* bounds the
degree and logarithmic height of integer equations. *Level* `t` means size `σ t`, for a scale with
`σ r ≤ σ.dim (r + 1)` (`hσ`). Let `B` be a set of at most `σ.dim s` elements of a field `F` of
characteristic zero, and let `c` be any margin.

Then there are a level `t`, a function field `K / ℚ`, coordinates `X` indexed by the roots of size
`σ s` over `B`, and a specialization `z` from `K` to `F` such that (1) `X` has level `t` and `z` is
defined on all functions of level `t + c`, (2) the value of the coordinate with index `a` is the
root `a` itself, (3) the values of the transcendence basis lie in `B`, and (4) `z` is a
homomorphism over `ℚ` on its domain. Passing from `B` to the roots costs `10` levels, and each
member of `B` may raise `t` by `c + 130`: the margin, these `10` levels and the cost `120` of
`exists_isGenericAtLevel_isAlgHomOn`. -/
theorem exists_isGenericAtLevel_smallPolyRoots [CharZero F] (hσ : σ.Absorbs id) {B : Set F}
    [Finite B] (card : B.ncard ≤ σ.dim s) (c : ℕ) :
    ∃ t ∈ Icc (s + 10) (s + 10 + (c + 130) * B.ncard),
    ∃ (K : Type) (_ : Field K) (_ : CharZero K)
      (X : AffineModel ℚ K (smallPolyRoots (σ s) B)) (z : Specialization K F),
      X.IsGenericAtLevel σ t (t + c) z ∧
      z ∘ X.x = (↑) ∧
      (∀ i, z (X.x (X.basisIndex i)) ∈ B) ∧
      IsAlgHomOn ℚ z z.domain := by
  -- Take members `T₀` of `B` without small relations, over which all members are small roots.
  obtain ⟨r, ⟨le_r : s ≤ r, r_le : r ≤ s + (c + 130) * B.ncard⟩, d, T₀, -, root_B, free⟩ :=
    exists_comp_not_hasSmallRelation σ.mono (σ.one_le s) (fun _ ↦ ∅) ((↑) : B → F) (c + 130) B.ncard
  set R := smallPolyRoots (σ s) B
  let T (i) : R := ⟨T₀ i, mem_smallPolyRoots_of_mem (T₀ i).2⟩
  -- The roots `R` over `B` are roots over these roots, which costs ten levels, and they are few.
  let t := r + 10
  have root (a : R) : ↑a ∈ smallPolyRoots (σ t) (∅ ∪ range ((↑) ∘ T) : Set F) :=
    mem_smallPolyRoots_trans (toFinite B) (by small) a.2 fun b hb ↦ root_B ⟨b, hb⟩
  have free_T : ¬ HasSmallRelation (σ (t + c + 120)) (∅ : Set F) ((↑) ∘ T) :=
    (by omega : r + (c + 130) = t + c + 120) ▸ free
  have count : R.ncard ≤ σ (s + 6) :=
    (ncard_le_of_subset_smallPolyRoots hσ (toFinite B) card subset_rfl).2
  have few : Nat.card R ≤ σ.dim t :=
    σ.le_dim_of_level_le (hσ.le_dim_succ_of_le_size count) (by omega)
  -- So the roots spread out over `ℚ`, with the transcendence basis indexed by `T`.
  obtain ⟨K, _, _, X, z, generic, hom, value, rfl, basis : X.basisIndex = T⟩ :=
    exists_isGenericAtLevel_isAlgHomOn (k := ℚ) (𝔠 := ∅) (t := t + c) hσ few
      (by simpa using root) (by simpa using free_T)
  obtain ⟨_, rfl⟩ := Algebra.exists_charZero_eq_toRatAlgebra K
  refine ⟨t, ⟨by omega, by omega⟩, K, _, _, X, z, generic, value, fun i ↦ ?_, hom⟩
  rw [basis]
  exact mem_of_eq_of_mem (congrFun value _) (T₀ i).2

/-- Let `σ` grow fast (`hσ`) and let the coordinates `X` have level `s`. A polynomial of size `σ s`
in them and in roots of size `σ s` over the constants `𝔠` has level `s + 20`. -/
theorem IsSmallModel.aeval_mem_smallFunctions (hX : X.IsSmallModel σ s) (hσ : σ.Absorbs id)
    {P : MvPolynomial ν k}
    (hP : P ∈ smallPolysOver (σ s) (smallPolyRoots (σ s) 𝔠) ν) :
    aeval X.x P ∈ X.smallFunctions σ (s + 20) :=
  aeval_mem_smallPolyRoots hσ hP image_smallPolyRoots_subset hX.x_mem

/-- **Membership in a constructible set is the same at all general points.** Let the coordinates `X`
have level `s`, and let `A` be constructible of size `σ s` over the roots of that size over `𝔠`.
Let `φ` and `ψ` be the evaluations at two points, defined on a ring `R` that contains all functions
of level `s + 30`, among them the coordinates `x` and the inverses of small polynomials in them. If
the coordinates of the first point lie in `A`, so do those of the second. -/
theorem IsSmallModel.comp_mem {Ω : Type} [Field Ω] [Algebra k Ω] {A : Set (ν → Ω)}
    (hX : X.IsSmallModel σ s) (hσ : σ.Absorbs id)
    (hA : IsConstructibleOfSize (σ s) (algebraMap k Ω '' smallPolyRoots (σ s) 𝔠) A)
    {R : Subalgebra k K} (φ ψ : R →ₐ[k] Ω) (defined : X.smallFunctions σ (s + 30) ⊆ R)
    {x : ν → R} (hx : R.val ∘ x = X.x) : φ ∘ x ∈ A → ψ ∘ x ∈ A := by
  -- A small polynomial in the constants and `x` is zero or a unit. So both points have the same
  -- small equations.
  let U := algebraMap k R '' smallPolyRoots (σ s) 𝔠 ∪ range x
  have small : R.val '' U ⊆ X.smallFunctions σ s := by
    rw [image_union, image_image, ← range_comp, hx]
    exact union_subset image_smallPolyRoots_subset (range_subset_iff.2 hX.x_mem)
  have unit : ∀ a ∈ smallPolyValues (σ s) U, a ≠ 0 → IsUnit a :=
    R.toSubring.isUnit_of_smallPolyRoots_subset
      fun a ha ↦ defined (mem_smallPolyRoots_of_subset_smallPolyRoots hσ ha small)
  have alike : SameSmallRelations (σ s) ((fun a ↦ (φ a, ψ a)) '' U) :=
    sameSmallRelations_image_of_isUnit φ.toRingHom ψ.toRingHom unit
  -- Membership in `A` depends only on these equations.
  exact hA _ _ (by simpa [U, image_union, image_image, graphOn, ← range_comp'] using! alike)

namespace IsGenericAtLevel

variable (h : X.IsGenericAtLevel σ s t z)
include h

/-- The level of the coordinates may be raised. -/
theorem mono (le : s ≤ r) : X.IsGenericAtLevel σ r t z :=
  ⟨h.toIsSmallModel.mono le, h.absorbs, h.generic⟩

/-- At a point generic up to level `t`, every function of level at most `t` is defined. -/
theorem mem_domain (hf : f ∈ X.smallFunctions σ r) (hr : r ≤ t := by omega) : f ∈ z.domain :=
  h.generic (smallFunctions_mono hr hf)

/-- At a point generic up to level `t`, a nonzero function of level at most `t - 100` has a
nonzero value. -/
theorem map_ne_zero (hf : f ∈ X.smallFunctions σ r) (ne : f ≠ 0)
    (hr : r + 100 ≤ t := by omega) : z f ≠ 0 :=
  z.map_ne_zero (h.mem_domain hf) (h.mem_domain (inv_mem_smallPolyRoots hf)) ne

/-- Evaluation at a point generic up to level `t` respects products of small functions. -/
theorem map_mul (hf : f ∈ X.smallFunctions σ r) (hg : g ∈ X.smallFunctions σ r')
    (hr : max r r' ≤ t := by omega) : z (f * g) = z f * z g :=
  z.map_mul (h.mem_domain hf) (h.mem_domain hg)

/-- Evaluation at a point generic up to level `t` respects all powers of a small function. -/
theorem map_pow (hf : f ∈ X.smallFunctions σ r) (n : ℕ) (hr : r ≤ t := by omega) :
    z (f ^ n) = z f ^ n :=
  z.map_pow (h.mem_domain hf) n

/-- Evaluation at a point generic up to level `t` respects the inverse of a small function. -/
theorem map_inv (hf : f ∈ X.smallFunctions σ r) (hr : r + 100 ≤ t := by omega) : z f⁻¹ = (z f)⁻¹ :=
  z.map_inv (h.mem_domain hf) (h.mem_domain (inv_mem_smallPolyRoots hf))

/-- Evaluation at a point generic up to level `t` respects quotients of small functions. -/
theorem map_div (hf : f ∈ X.smallFunctions σ r) (hg : g ∈ X.smallFunctions σ r')
    (hr : max r r' + 100 ≤ t := by omega) : z (f / g) = z f / z g :=
  z.map_div (h.mem_domain hf) (h.mem_domain hg) (h.mem_domain (inv_mem_smallPolyRoots hg))

/-- A point generic up to level `t` is generic up to size `σ r` on every set of functions of level
`r'`, for `r, r' ≤ t - 100`: it is defined on the roots of that size over them. -/
theorem isGenericUpTo (hY : Y ⊆ X.smallFunctions σ r')
    (hr : max r r' + 100 ≤ t := by omega) : z.IsGenericUpTo (σ r) Y :=
  h.generic.of_subset_smallPolyRoots h.absorbs hY

/-- At a point generic up to level `t`, the functions of level `r'` and their values are zeros of
the same integer polynomials of size `σ r`, for `r, r' ≤ t - 200`. -/
theorem sameSmallRelations (hr : max r r' + 200 ≤ t := by omega) :
    SameSmallRelations (σ r) (graphOn z (X.smallFunctions σ r')) :=
  (h.isGenericUpTo (r := r + 1) subset_rfl).sameSmallRelations

/-- A function of level `r'` is a root of size `σ r` over a set `Y` of such functions if and only if
its value at a point generic up to level `t` is such a root over the values of `Y`, for
`r, r' ≤ t - 200`. -/
theorem map_mem_smallPolyRoots_iff (hY : Y ⊆ X.smallFunctions σ r') (hf : f ∈ X.smallFunctions σ r')
    (hr : max r r' + 200 ≤ t := by omega) :
    z f ∈ smallPolyRoots (σ r) (z '' Y) ↔ f ∈ smallPolyRoots (σ r) Y :=
  have generic : z.IsGenericUpTo (σ (r + 1)) (X.smallFunctions σ r') := h.isGenericUpTo subset_rfl
  ⟨(generic.mem_smallPolyRoots_of_map_mem_smallPolyRoots (insert_subset hf hY) ·),
    ((generic.mono le_rfl hY).val_mem_smallPolyRoots ·)⟩

/-- Two functions of level at most `t - 200` with the same value at a point generic up to level `t`
are equal. -/
theorem eq_of_map_eq (hf : f ∈ X.smallFunctions σ r) (hg : g ∈ X.smallFunctions σ r')
    (eq : z f = z g) (hr : max r r' + 200 ≤ t := by omega) : f = g :=
  h.generic.injOn (s := max r r') (by omega) (by small) (by small) eq

/-- A coordinate with the value `1` at a point generic up to level `t ≥ s + 200` is the constant
`1`: the variety lies in the same affine chart as the point. -/
theorem x_eq_one {i} (one : z (X.x i) = 1) (hs : s + 200 ≤ t := by omega) : X.x i = 1 :=
  h.eq_of_map_eq (h.x_mem i) (one_mem_smallPolyRoots (s := s)) (by simpa using one)

/-- **The small equations of a generic point hold on the variety.** Let the point `z`, generic up to
level `t ≥ s + 200`, be a `k`-algebra homomorphism on its domain. Let `P` be a polynomial of size
`σ s` over the roots of size `σ s` over the constants `𝔠`. If `P` vanishes at the coordinates of
the point, then it vanishes at `X`. -/
theorem aeval_eq_zero [Algebra k F] (hom : IsAlgHomOn k z z.domain) {P : MvPolynomial ν k}
    (hP : P ∈ smallPolysOver (σ s) (smallPolyRoots (σ s) 𝔠) ν) (zero : aeval (z ∘ X.x) P = 0)
    (hs : s + 200 ≤ t := by omega) : aeval X.x P = 0 :=
  -- The point is generic on the coefficients and the coordinates, which have level `s`.
  have level : algebraMap k K '' smallPolyRoots (σ s) 𝔠 ∪ range X.x ⊆ X.smallFunctions σ s :=
    union_subset image_smallPolyRoots_subset (range_subset_iff.2 h.x_mem)
  (h.isGenericUpTo (r := s + 1) level).aeval_eq_zero hom hP zero

/-- **Algebraic dependence passes to the values.** Let the function `f` and the members of `Y` have
level `r`, where `s ≤ r ≤ t - 200`. If `f` is algebraic over the field `k(Y)`, then its value is a
root of size `σ (r + 17)` over the values of the constants and of `Y`. -/
theorem map_mem_smallPolyRoots_of_isAlgebraic (hY : Y ⊆ X.smallFunctions σ r)
    (hf : f ∈ X.smallFunctions σ r) (algebraic : IsAlgebraic (IntermediateField.adjoin k Y) f)
    (hr : s ≤ r ∧ r + 200 ≤ t := by omega) :
    z f ∈ smallPolyRoots (σ (r + 17)) (z '' (algebraMap k K '' 𝔠 ∪ Y)) := by
  -- The function is a small root over the constants and `Y`, on which the point is generic.
  let B := algebraMap k K '' 𝔠 ∪ Y
  have root : f ∈ smallPolyRoots (σ (r + 17)) B :=
    (h.isSmallFamily h.absorbs subset_rfl hr.1).mem_smallPolyRoots_of_isAlgebraic hY hf algebraic
  have generic : z.IsGenericUpTo (σ (r + 18)) B :=
    h.isGenericUpTo (union_subset (fun _ ↦ mem_smallPolyRoots_of_mem ∘ .inl) hY)
  exact generic.val_mem_smallPolyRoots root

open IntermediateField in
/-- **Functions whose values have no small relation are independent.** Let the members of `Y` and
the functions `u` have level `s`, and let the point be generic up to level `t ≥ s + 200`. If the
values of `u` satisfy no nonzero equation of size `σ (s + 17)` over the values of the constants and
of `Y`, then `u` is algebraically independent over the field `k(Y)`. -/
theorem algebraicIndependent_adjoin (hY : Y ⊆ X.smallFunctions σ s) {κ : Type} {u : κ → K}
    (hu : ∀ i, u i ∈ X.smallFunctions σ s)
    (free : ¬ HasSmallRelation (σ (s + 17)) (z '' (algebraMap k K '' 𝔠 ∪ Y)) (z ∘ u))
    (hs : s + 200 ≤ t := by omega) : AlgebraicIndependent (adjoin k Y) u := by
  -- Otherwise some `u i` is algebraic over `Y` and a set `J` of the others.
  refine algebraicIndependent_of_finite_type' Subtype.val_injective
    fun J _ _ i (other : i ∉ J) algebraic ↦ free ?_
  have over_k : IsAlgebraic (adjoin k (Y ∪ u '' J)) (u i) :=
    adjoin_adjoin_left k Y _ ▸ isAlgebraic_adjoin_iff.2 algebraic
  -- So its value is a small root over the values of these and the constants.
  have members : Y ∪ u '' J ⊆ X.smallFunctions σ s := by grind
  have value_root :
      z (u i) ∈ smallPolyRoots (σ (s + 17)) (z '' (algebraMap k K '' 𝔠 ∪ (Y ∪ u '' J))) :=
    h.map_mem_smallPolyRoots_of_isAlgebraic members (hu i) over_k
  exact .of_mem_smallPolyRoots (i := i) (smallPolyRoots_mono le_rfl (by grind) value_root)

end IsGenericAtLevel

end FunctionField.AffineModel

open Set Size in
/-- A nearly generic specialization `f` extends to new variables `u`, with values in an
algebraically closed field `E` of characteristic zero; the proof sends the `u` to integers. Write
`R(g, A)` for the roots of equations over `A` of size (degree and `log₂` of `ℓ¹`-norm) at most `g`.
Let `σ` grow fast (`hσ`), let `f` be defined on `R(σ (s + 21), A)`, and `#A + #u ≤ σ s`. Then some
specialization (1) extends `f`, (2) is defined on `R(σ s, A ∪ u)`, and (3) maps `R(σ s, Y ∪ u)` into
`R(σ (s + 40), f Y)` for all `Y ⊆ R(σ s, A)`: the equations of the values do not involve `u`. -/
theorem FunctionField.Specialization.IsGenericUpTo.exists_liesOver_map_mem_smallPolyRoots
    {L F Ω κ : Type} (E : Type) [Field L] [Field F]
    [Field Ω] [Field E] [IsAlgClosed E] [CharZero E] [Algebra L Ω] [Algebra F E] [Fintype κ]
    {σ : GrowthScale} {s : ℕ} {f : Specialization L F} {A : Set L} [Finite A]
    (tame : f.IsGenericUpTo (σ (s + 21)) A) (hσ : σ.Absorbs id)
    (few : A.ncard + Fintype.card κ ≤ σ s) {u : κ → Ω}
    (hu : AlgebraicIndependent L u) :
    ∃ π : Specialization Ω E, π.LiesOver f ∧
      π.IsGenericUpTo (σ s) (algebraMap L Ω '' A ∪ range u) ∧
      ∀ Y ⊆ smallPolyRoots (σ s) A, ∀ g ∈ smallPolyRoots (σ s) (algebraMap L Ω '' Y ∪ range u),
        π g ∈ smallPolyRoots (σ (s + 40)) (algebraMap F E '' (f '' Y)) := by
  -- Choose integers `c` without small relations over the values of `A`. This costs ten levels.
  have card : (algebraMap F E '' (f '' A)).ncard + Fintype.card κ ≤ σ (s + 20) := by
    grw [image_image, ncard_image_le, few]
    small
  obtain ⟨c, c_le : ∀ q, c q ≤ σ (s + 30), free⟩ :=
    exists_not_hasSmallRelation_natCast hσ (toFinite _) card
  -- So `f` has an extension `π` with `π u = c`, generic on `A` and `u`.
  let withU (Y : Set L) := algebraMap L Ω '' Y ∪ range u
  obtain ⟨π, above, value : π ∘ u = (↑) ∘ c, tame_A : π.IsGenericUpTo (σ (s + 20)) (withU A)⟩ :=
    tame.exists_liesOver_of_not_hasSmallRelation hu free
  refine ⟨π, above, tame_A.mono (by small) le_rfl,
    fun Y hY g (hg : g ∈ smallPolyRoots (σ s) (withU Y)) ↦ ?_⟩
  -- The value of `g` is a small root over the values of `Y` and `u`.
  have subset : withU Y ⊆ smallPolyRoots (σ s) (withU A) := image_union_subset_smallPolyRoots hY
  have root : π g ∈ smallPolyRoots (σ s) (π '' withU Y) :=
    (tame_A.of_subset_smallPolyRoots (s := s + 1) hσ subset).val_mem_smallPolyRoots hg
  -- These are small polynomials in the values of `Y`, since the values of `u` are small integers.
  have values : π '' withU Y ⊆ smallPolyValues (σ (s + 38)) (algebraMap F E '' (f '' Y)) := by
    rw [image_union, above.image fun a ha ↦ tame (by small [hY ha]), ← range_comp, value]
    exact union_subset (fun _ ↦ mem_smallPolyValues_of_mem)
      (range_subset_iff.2 fun q ↦ natCast_mem_smallPolyValues (by small))
  exact mem_smallPolyRoots_of_subset_smallPolyValues
    (mem_smallPolyRoots_of_le root (by omega)) values
