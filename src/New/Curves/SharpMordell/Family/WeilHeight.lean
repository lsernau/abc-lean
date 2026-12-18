import New.Curves.SharpMordell.Family.Limit
import New.Curves.SharpMordell.Family.CotangentLine
import New.Curves.SharpMordell.Pair.Disc

/-!
# The disc height is a Weil height of `ψ`

The sharp Mordell inequality is proved for the disc height; this file shows that this height is, up
to `O(1)`, an ordinary Weil height of the cotangent line `ψ`. A *pair* (`Pair`) is a curve of genus
`g` over a number field with a rational point `x` (the centre) and a reduced divisor of degree `n`
off `x`; let `2 < 2 g + n`. Its disc height (`Pair.DiscLe`) averages, over all places, minus the
logarithm of the size of the largest disc about `x` that misses the divisor; at an infinite place
this is only a picture, and `Pair.Disc` has the exact form. A *Weil family* `Φ`
(`WeilFamily`) is a family of nodal curves with an étale divisor `Z`, `ω(Z)` relatively ample, and
linear systems `s`, `r` that differ by `ω(Z) ^ Φ.k`. The fibre of `ω(Z)` at `x` is `ψ`, so a pair
that becomes a fibre has the Weil height `(h(s(x)) - h(r(x))) / Φ.k`, with `h` the absolute height.

Main result (`exists_weilHeight_le_and_discLe`): the two heights differ by a bound in terms of `Φ`,
`g` and `n`. The disc height is given by *radii*, the numbers `ν` that rescale a Weierstrass form to
an integral one (`Pair.Disc`). If the heights of fibres `E m` differed by more than `2 log m!`, take
their limit over an ultrapower (`Family.Limit`). There the least radius has
`|ν| ^ Φ.k max |r j| = max |s i|` (`Family.CotangentLine`), so almost all `E m` obey the bound after
all (`Family.Gauge`). A pair with a height is such a fibre over `ℚ̄` (`Family.Descent`).
-/

open SmoothCurve
open CategoryTheory AlgebraicGeometry Filter NumberField PointedCurve Ultrafilter.Ultraproduct

namespace SharpMordell

/-- **Łoś's theorem for images.** Let `s` be a linear system, a tuple of rational functions. If the
classes (`classOf`) of the sequences `a i` are homogeneous coordinates of the image under `s` of the
limit of the points `p l` along an ultrafilter (`limitPoint`), then for almost all `l` their terms
are homogeneous coordinates of the image of `p l`. -/
theorem eventually_isImage {X : Scheme.{0}} [IsIntegral X] [IsNoetherian X] {E ι : Type} [Field E]
    {𝒰 : Ultrafilter ι} {p : ι → (Spec (.of E) ⟶ X)} {m : ℕ} {s : Fin m → X.functionField}
    {a : Fin m → ι → E} (ha : IsImage (limitPoint 𝒰 p) s (𝒰.classOf ∘ a)) :
    ∀ᶠ l in 𝒰, IsImage (p l) s (a · l) := by
  -- The coordinates are the values of the `u * s i` for a frame `u` at the limit. It is a frame at
  -- almost all terms, and the values there are the terms of the values.
  obtain ⟨u, frame, value⟩ := isImage_iff.1 ha
  have terms (i) : ∀ᶠ l in 𝒰, a i l = evalAt (p l) (u * s i) :=
    classOf_eq_iff.1 ((congrFun value i).trans (evalAt_limitPoint _))
  filter_upwards [(limitPoint_mem_iff (V := ⟨_, isOpen_setOf_isFrame⟩)).1 frame,
    eventually_all.2 terms] with l frame terms using isImage_iff.2 ⟨u, frame, funext terms⟩

/-! ### The comparison

`Φ.IsHeight P w` says that over some number field the pair `P` becomes a fibre of
`Φ`, on which `Z` cuts out the points of its divisor, and that `w` is the Weil height of its
centre. The b-divisor `ψ` of the folder `PointedCurve`, the logarithm of the least radius, measures
the same cotangent line as the Weil height here. -/

variable (Φ : WeilFamily) {g n : ℕ} (stable : 2 < 2 * g + n)
include stable

open scoped Nat in
/-- **The Weil height is the height of the Weierstrass equations, up to a constant `c`.** Let `E` be
a pointed fibre (`PointedFibre`) of genus `g` with `n` marks over the algebraic closure `ℚ̄`
of `ℚ`, and let `H` be the Weil height of its centre (`weilHeight`). A *normal form* is a normalised
system of Weierstrass equations for a uniformiser `t` at the centre, with coordinates `z`, and a
*radius* at a place is a number `ν` such that `ν t` has integral equations and values at the marks.
The bound `RadiiHeightLE z h` says that there is a radius `ν` at each place such that `log |ν|`
is at most `h` on average. For some normal form of `E` this holds with `h = H + c`, and it holds
only if `H - c ≤ h`. -/
theorem exists_forall_radiiHeightLE_weilHeight : ∃ c : ℝ, ∀ E : PointedFibre Φ.toPointedFamily ℚ̄ n,
    Curve.genus ℚ̄ E.C.field = g → ∃ (t : _) (z : WeierstrassCoord g n → ℚ̄),
      E.pointed.IsNormalForm t z ∧
        weilHeight Φ (E.image E.x) - c ∈ lowerBounds {h | RadiiHeightLE z h} ∧
          RadiiHeightLE z (weilHeight Φ (E.image E.x) + c) := by
  -- Otherwise for each `m` some fibre `E m` violates the bound `c = 2 log m!`. Their limit is `D`.
  by_contra! unbounded
  choose E genus_eq bad using fun m : ℕ ↦ unbounded (2 * Real.log m !)
  obtain ⟨D, centre, marks⟩ := PointedFibre.exists_limit (hyperfilter ℕ) E
  -- If `D` is a line, so is some `E m`. Then `g = 0`, so there are at least three marks.
  let γ := Curve.genus ((hyperfilter ℕ).Product fun _ ↦ ℚ̄) D.C.field
  have two_le : 2 ≤ 2 * γ + n := by
    by_contra! lt
    obtain ⟨m, line⟩ := (centre.genus_eq_zero (by omega)).exists
    have : g = 0 := (genus_eq m).symm.trans line
    omega
  -- It has a normal form whose terms `z m` are normal forms of the `E m`. So its genus is `g`.
  have curve : D.pointed.IsOfGenus γ := ⟨rfl, two_le, weightMultiple_ne_zero _⟩
  obtain ⟨t, β, coordinate⟩ := D.exists_isCoordinate
  obtain ⟨x, normal⟩ := curve.exists_isNormalForm coordinate.ord_eq
  obtain ⟨z, rfl⟩ := (classOf_surjective _).comp_left x
  have terms := D.eventually_isNormalForm centre marks normal
  obtain rfl : g = γ :=
    have ⟨m, _, term⟩ := terms.exists
    (genus_eq m).symm.trans term.genus_eq
  -- The images of the centre of `D` are a gauge. Let `a m`, `b m` be their terms.
  obtain ⟨a, b, ha, hb, gauge⟩ := coordinate.exists_isGauge normal
  obtain ⟨a, rfl⟩ := (classOf_surjective _).comp_left a
  obtain ⟨b, rfl⟩ := (classOf_surjective _).comp_left b
  rw [show D.image D.x = _ from centre] at ha hb
  -- These are images of the centres of the `E m`, so the bound holds for almost all `E m`.
  replace ha := eventually_isImage ha
  replace hb := eventually_isImage hb
  have bound :=
    gauge.eventually_radiiHeightLE Φ.pos.ne' (ha.mono fun _ ↦ (·.1)) (hb.mono fun _ ↦ (·.1))
  obtain ⟨m, ⟨_, normal⟩, ha, hb, compare⟩ := (terms.and (ha.and (hb.and bound))).exists
  obtain ⟨lower, upper⟩ := compare _ (weilHeight_eq ha hb)
  exact bad m _ _ normal lower upper

/-- **The Weil height is the disc height up to a bounded amount.** For a Weil family and
`2 < 2 g + n` there is a constant `c` such that each pair of genus `g` with `n` marks and a
Weil height `w` in the family has `w - c ≤ h` whenever its disc height is at most `h`, and has disc
height at most `w + c`. The disc height (`Pair.DiscLe`) averages over all places minus the
logarithm of the size of the largest disc about the point that misses the divisor; at an infinite
place this is only a picture. -/
theorem exists_weilHeight_le_and_discLe : ∃ c : ℝ, ∀ {F : Type} [Field F]
    [NumberField F] {P : Pair F} {w}, P.C.genus = g → P.degree = n → Φ.IsHeight P w →
      w - c ∈ lowerBounds {h | P.DiscLe h} ∧ P.DiscLe (w + c) := by
  obtain ⟨c, compare⟩ := exists_forall_radiiHeightLE_weilHeight Φ stable
  obtain ⟨c₀, radiiLE⟩ := exists_forall_radiiHeightLE_of_discLe ℚ̄ g n
  refine ⟨c + max c₀ (discLoss g), fun {F _ _ P w} hg hn weil ↦ ?_⟩
  -- Over `ℚ̄` the pair splits and is a fibre `D`, whose centre has the height `w`.
  obtain ⟨_, ⟨τ⟩⟩ := hn ▸ exists_split_algebraicClosure P
  obtain ⟨t, i, fibre, marks, rfl⟩ := exists_eq_weilHeight_of_isHeight τ weil
  let D : PointedFibre Φ.toPointedFamily ℚ̄ n :=
    ⟨⟨τ.C, t, i, fibre⟩, τ.x, τ.y, marks, τ.ne, τ.injective⟩
  -- So `w` and the radii bound each other. The radii and the disc height do too.
  obtain ⟨u, z, normal : τ.pointed.IsNormalForm u z, lower, upper⟩ :=
    compare D (τ.change.genus_eq.trans hg)
  set w := weilHeight Φ (τ.x.1 ≫ i)
  refine ⟨fun h disc ↦ ?_, ?_⟩
  · have le : w - c ≤ h + c₀ := lower (radiiLE normal disc)
    linarith [le_max_left c₀ (discLoss g)]
  · have radii : RadiiHeightLE z (w + (c + max c₀ (discLoss g)) - discLoss g) :=
      upper.mono (show w + c ≤ _ by linarith [le_max_right c₀ (discLoss g)])
    simpa using τ.discLe normal radii

end SharpMordell
