import Lib.Arithmetic.BinaryValues
import Lib.Convex.PlaneSector

/-!
# Sections of a binary polynomial in a sector

This file defines the alternative in the main theorem (`hasLandauBound_image` in `Main`): if
`f ∈ ℚ[x, y]` has degree at least three, it takes `O(N / √(log N))` values in `[-N, N]` at the
integer points of a sector `S` (`IsPlaneSector`), unless it has a section in `S`. A *section*
(`IsSection`) is a polynomial path `q ∈ ℚ[T]²` with `f(q(T)) = T` that passes through infinitely
many integer points of `S`. For example `x + y²` has the section `(T, 0)` and takes every integer
value; `x² + y²` has none, and the count of its values (Landau) explains the rate. Integer points
recur periodically on a path, so one is enough if the path ends in `S`
(`exists_isSection_of_eventually`).

The descent in `Main` replaces coordinates `(u, v)` by `(v - c(u), u)` until a path on which `f` is
linear is easy to find. To make it end in `S`, we also ask that on it `u = o(v)`, and that `u`, `v`
have for large `T` the signs they have at given integer points of `S` (`IsLinearPathWithSigns`).
This passes back through a step (`IsLinearPathWithSigns.of_sub_aeval`): for `c = u²`, if `|u| → ∞`
and `v - u² = o(u)` then `v ∼ u²`, so `u = o(v)` and `v > 0`, on the path as at the points. For
linear `u`, `v` it fixes the sign of every linear form, so the path ends in `S`
(`IsLinearPathWithSigns.eventually_mem`).
-/

open MvPolynomial Asymptotics Bornology Filter Set SignType
open scoped Polynomial

namespace BinaryValues

/-! ### Polynomial paths -/

variable {f : Poly} {S : Set (ℝ × ℝ)} {q : Fin 2 → ℚ[X]} {z : ℤ × ℤ} {t : ℚ}

variable (q t) in
/-- The point `q(t) = (q₀(t), q₁(t))` of the real plane, for a polynomial path `q ∈ ℚ[T]²` and a
rational time `t`. -/
noncomputable def pathPoint : ℝ × ℝ := (((q 0).eval t : ℚ), ((q 1).eval t : ℚ))

/-- An integer point is the point `q(t)` of the path if and only if its coordinates are the
`qᵢ(t)`. -/
theorem toReal_eq_pathPoint_iff :
    toReal z = pathPoint q t ↔ ![(z.1 : ℚ), z.2] = fun i ↦ (q i).eval t := by
  simp [toReal, pathPoint, _root_.funext_iff]
  norm_cast

/-- The polynomial `g(q(T))` takes at `T = t` the value of `g` at the point `q(t)`. -/
theorem eval_aeval_path (g : Poly) : (g.aeval q).eval t = eval (fun i ↦ (q i).eval t) g :=
  comp_aeval_apply q (Polynomial.aeval t) g

/-- At an integer point `q(t)` of the path the value of `g` is that of `g(q(T))` at `T = t`. -/
theorem value_eq_eval (eq : toReal z = pathPoint q t) (g : Poly) :
    value g z = (g.aeval q).eval t := by
  rw [eval_aeval_path, ← toReal_eq_pathPoint_iff.1 eq, value]

/-- Integer points recur periodically on a polynomial path `q`. If `q(g(z₀))` is an integer point,
for a polynomial `g` and an integer point `z₀`, then so is `q(g(z))` for all `z` in a residue class
of `z₀`. -/
theorem exists_period_pathPoint_value {g : Poly} {z₀ : ℤ × ℤ}
    (start : pathPoint q (value g z₀) ∈ range toReal) :
    ∃ M > (0 : ℤ), ∀ w, pathPoint q (value g (z₀ + M • w)) ∈ range toReal := by
  -- Modulo one the coordinates `qᵢ(g)` have a common period `M`.
  obtain ⟨M, M_pos, periodic⟩ : ∃ M > (0 : ℤ), ∀ i z w, ∃ n : ℤ,
      (q i).eval (value g (z + M • w)) = (q i).eval (value g z) + n := by
    simpa only [value_aeval] using exists_value_add_smul_eq_value_add_intCast fun i ↦ (q i).aeval g
  choose n period using (periodic · z₀)
  obtain ⟨z, start⟩ := start
  refine ⟨M, M_pos, fun w ↦ ⟨z + (n 0 w, n 1 w), ?_⟩⟩
  rw [pathPoint, period, period]
  simpa [toReal, pathPoint] using start

/-- A polynomial path that is at an integer point at the time `t` is so at all times `t + M j` of an
arithmetic progression. -/
theorem exists_period_pathPoint (start : pathPoint q t ∈ range toReal) :
    ∃ M > (0 : ℚ), ∀ j : ℤ, pathPoint q (t + M * j) ∈ range toReal := by
  obtain ⟨M, M_pos, points⟩ :=
    exists_period_pathPoint_value (g := C t + X 0) (z₀ := 0) (by simpa [value] using start)
  exact ⟨M, mod_cast M_pos, fun j ↦ by simpa [value] using points (j, 0)⟩

/-- A polynomial path that meets a sector at arbitrarily late times lies in it at all late times. -/
theorem eventually_pathPoint_mem (hS : IsPlaneSector S)
    (mem : ∃ᶠ t in atTop, pathPoint q t ∈ S) : ∀ᶠ t in atTop, pathPoint q t ∈ S := by
  -- On the path a linear form is a real polynomial `r`, which ends with a constant sign.
  refine hS.eventually_mem_of_frequently (l := atTop.map (pathPoint q)) mem fun a b ↦ ?_
  let r := a • (q 0).map (algebraMap ℚ ℝ) + b • (q 1).map (algebraMap ℚ ℝ)
  have form (t) : a * (pathPoint q t).1 + b * (pathPoint q t).2 = r.eval (algebraMap ℚ ℝ t) := by
    simp only [r, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_map_apply]
    rfl
  refine .of_tendsto (x := sign r.leadingCoeff) (tendsto_pure.2 ?_)
  simp only [eventually_map, form]
  exact r.eventually_sign_eval_atTop.ratCast_atTop

/-! ### Sections -/

variable (f S q) in
/-- A *section* of `f` in `S`: a polynomial path `q ∈ ℚ[T]²` with `f(q(T)) = T` that passes through
infinitely many integer points of `S`. For `f = x + y ^ 2` the path `(T, 0)` is one in the plane. At
the integer points of a section `f` takes all values in an arithmetic progression. -/
structure IsSection : Prop where
  /-- The polynomial `f` restricts to the parameter: `f(q(T)) = T`. -/
  map_eq : f.aeval q = .X
  /-- At infinitely many times the path is at an integer point of `S`. These points are distinct, as
  `f` takes each to its time. -/
  frequently_mem : ∃ᶠ t in cofinite, pathPoint q t ∈ S ∩ range toReal

/-- At an integer point of a section the parameter is the value of `f`. -/
theorem IsSection.value_eq (h : IsSection f S q) (eq : toReal z = pathPoint q t) :
    value f z = t := by
  rw [value_eq_eval eq, h.map_eq, Polynomial.eval_X]

/-- If `f` has degree one along a polynomial path that passes through an integer point and lies in
`S` at all late times, then `f` has a section in `S`. -/
theorem exists_isSection_of_eventually (start : pathPoint q t ∈ range toReal)
    (linear : (f.aeval q).natDegree = 1) (mem : ∀ᶠ t in atTop, pathPoint q t ∈ S) :
    ∃ q', IsSection f S q' := by
  -- The integer points recur, so infinitely many of them lie in `S`.
  obtain ⟨M, M_pos, points⟩ := exists_period_pathPoint start
  have times : Tendsto (fun j : ℤ ↦ t + M * j) atTop atTop :=
    tendsto_atTop_add_const_left _ t (tendsto_intCast_atTop_atTop.const_mul_atTop M_pos)
  have recur : ∃ᶠ t in atTop, pathPoint q t ∈ range toReal := times.frequently (.of_forall points)
  have many : ∃ᶠ t in cofinite, pathPoint q t ∈ S ∩ range toReal :=
    (mem.and_frequently recur).filter_mono atTop_le_cofinite
  -- Take the value of `f` as the parameter: if `f(q(T)) = β T + α`, substitute the inverse
  -- `r = (T - α) / β` for `T`.
  obtain ⟨β, hβ, α, eq : .C β * .X + .C α = f.aeval q⟩ := Polynomial.natDegree_eq_one.1 linear
  let r : ℚ[X] := β⁻¹ • (.X - .C α)
  let q' (i) := (q i).comp r
  have map_eq : f.aeval q' = .X := calc
    _ = (f.aeval q).comp r := by simp [q', Polynomial.comp_eq_aeval, ← comp_aeval_apply]
    _ = .C β * r + .C α := by simp [← eq]
    _ = .X := by simp [r, Polynomial.C_mul', hβ]
  -- The new path is at the time `β t + α` where the old one is at the time `t`.
  have back (t : ℚ) : pathPoint q' (β * t + α) = pathPoint q t := by
    simp [pathPoint, q', r, hβ]
  have inj : (β * · + α).Injective := fun _ _ ↦ by simp [hβ]
  exact ⟨q', map_eq, inj.tendsto_cofinite.frequently (by simpa only [back] using many)⟩

/-! ### Paths with the signs of a filter -/

variable {u v : Poly} {l : Filter (ℤ × ℤ)}

/-- A polynomial path `q ∈ ℚ[T]²` through an integer point along which `f` has degree one in
`T`, `u = o(v)` as `T → +∞`, and for large `T` the polynomials `u`, `v` have the signs that they
have at almost all integer points for the filter `l`. In the descent on the degree `u`, `v` are the
current coordinates. The path may be curved. For `u = x`, `v = y` and a filter on the open first
quadrant, the line `(1, T)` is one for `f = y + x ^ 2`, and the parabola `(T, T ^ 2)` is one for
`f = x`. -/
structure IsLinearPathWithSigns (f u v : Poly) (l : Filter (ℤ × ℤ)) (q : Fin 2 → ℚ[X]) :
    Prop where
  /-- The path is at an integer point at time one. -/
  mem_range : pathPoint q 1 ∈ range toReal
  /-- Along the path `f` has degree one. -/
  linear : (f.aeval q).natDegree = 1
  /-- Along the path `u = o(v)`. -/
  natDegree_lt : (u.aeval q).natDegree < (v.aeval q).natDegree
  /-- At almost all points `u` has the sign that it has far out on the path. -/
  sign_left : ∀ᶠ z in l, sign (value u z) = sign (u.aeval q).leadingCoeff
  /-- At almost all points `v` has the sign that it has far out on the path. -/
  sign_right : ∀ᶠ z in l, sign (value v z) = sign (v.aeval q).leadingCoeff

namespace IsLinearPathWithSigns

/-- Undoing the change of coordinates `(u, v) ↦ (v - c(u), u)`. Let `|u| → ∞` and `v ∼ c(u)` along
the filter, with `deg c ≥ 2`. A path for the coordinates `v - c(u)`, `u` is one for `u`, `v`: on it
`u = o(v)`, and for large `T` the signs of `u` and `v` are those along the filter. -/
theorem of_sub_aeval {c : ℚ[X]} (h : IsLinearPathWithSigns f (v - c.aeval u) u l q)
    (hc : 2 ≤ c.natDegree) (large : (value (1 : Poly) ·) =o[l] value u)
    (near : value (v - c.aeval u) =o[l] value v) : IsLinearPathWithSigns f u v l q := by
  -- Both at the points and along the path, `v` is asymptotic to `c(u)`, so to its leading term
  -- `a u ^ n`.
  let a := c.leadingCoeff
  let n := c.natDegree
  have far : Tendsto (value u) l (cobounded ℚ) :=
    tendsto_norm_atTop_iff_cobounded.1 (by simpa [value] using large)
  have at_points :=
    calc value v
      _ ~[l] value (c.aeval u) := .symm (by simpa [IsEquivalent, value] using! near.neg_left)
      _ = c.eval ∘ value u := funext (value_aeval u c)
      _ ~[l] fun z ↦ a * value u z ^ n := c.isEquivalent_cobounded_leading_monomial.comp_tendsto far
  -- Along the path `v = (v - c(u)) + c(u)`, and the last term has the higher degree.
  let U := u.aeval q
  have along : v.aeval q = (v - c.aeval u).aeval q + c.comp U := by
    simp [U, Polynomial.comp_eq_aeval, Polynomial.aeval_algHom_apply]
  have U_lt : U.natDegree < (c.comp U).natDegree :=
    Polynomial.natDegree_comp (p := c) ▸ lt_mul_of_one_lt_left h.natDegree_lt.pos hc
  have rest_lt := h.natDegree_lt.trans U_lt
  have leading : (v.aeval q).leadingCoeff = a * U.leadingCoeff ^ n := by
    rw [along, Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree rest_lt),
      Polynomial.leadingCoeff_comp h.natDegree_lt.ne_zero]
  refine { h with natDegree_lt := ?_, sign_left := h.sign_right, sign_right := ?_ }
  · rwa [along, Polynomial.natDegree_add_eq_right_of_natDegree_lt rest_lt]
  · filter_upwards [at_points.eventually_sign_eq, h.sign_right] with z sign_v sign_u
    calc sign (value v z) = sign (a * value u z ^ n) := sign_v
      _ = sign (a * U.leadingCoeff ^ n) := by simp only [sign_mul, sign_pow, sign_u, U]
      _ = _ := by rw [leading]

/-- Let `u`, `v` be linear coordinates of the plane with `u = o(v)` along a filter `l` of integer
points. Let `q` be a polynomial path on which `u = o(v)` too, and `u`, `v` have for large `T` the
signs that they have along `l` (`IsLinearPathWithSigns`; the rest of it is not used). Then `q` ends
in every sector that the points of `l` meet frequently. -/
theorem eventually_mem (h : IsLinearPathWithSigns f u v l q)
    (hS : IsPlaneSector S) (span : ∀ i, X i ∈ Submodule.span ℚ {u, v})
    (small : value u =o[l] value v) (mem : ∃ᶠ z in l, toReal z ∈ S) :
    ∀ᶠ t in atTop, pathPoint q t ∈ S := by
  -- Join the integer points and the end of the path to one filter `L` on the rational points.
  -- Along it `u = o(v)`, and `u`, `v` have constant signs.
  let L : Filter (Fin 2 → ℚ) :=
    l.map (fun z ↦ ![(z.1 : ℚ), z.2]) ⊔ atTop.map fun t i ↦ (q i).eval t
  have small_L : (fun p ↦ (eval p u : ℝ)) =o[L] fun p ↦ (eval p v : ℝ) := by
    have on_path : (u.aeval q).eval =o[atTop] (v.aeval q).eval :=
      Polynomial.isLittleO_atTop_of_degree_lt _ _ (Polynomial.degree_lt_degree h.natDegree_lt)
    have rational : (eval · u) =o[L] (eval · v) := by
      simp only [L, isLittleO_sup, isLittleO_map, Function.comp_def, ← eval_aeval_path]
      exact ⟨small, on_path⟩
    exact .of_norm_norm rational.norm_norm
  have sign_L {g : Poly} (same : ∀ᶠ z in l, sign (value g z) = sign (g.aeval q).leadingCoeff) :
      L.EventuallyConst fun p : Fin 2 → ℚ ↦ sign (eval p g : ℝ) := by
    refine .of_tendsto (x := sign (g.aeval q).leadingCoeff) (tendsto_pure.2 ?_)
    simp only [Rat.sign_cast, L, eventually_sup, eventually_map, ← eval_aeval_path]
    exact ⟨same, (g.aeval q).eventually_sign_eval_atTop⟩
  -- So every linear form, being some `α u + β v`, has a constant sign along `L`.
  have constant (a b : ℝ) : L.EventuallyConst fun p ↦ sign (a * p 0 + b * p 1) := by
    obtain ⟨α, β, eq⟩ : ∃ α β : ℝ, ∀ p : Fin 2 → ℚ,
        a * p 0 + b * p 1 = α * eval p u + β * eval p v := by
      choose r s eq using fun i ↦ Submodule.mem_span_pair.1 (span i)
      refine ⟨a * r 0 + b * r 1, a * s 0 + b * s 1, fun p ↦ ?_⟩
      -- Evaluate `X i = r i • u + s i • v` at `p`.
      simp [← eval_X (f := p), ← eq]
      ring
    simp only [eq]
    exact small_L.eventuallyConst_sign (sign_L h.sign_left) (sign_L h.sign_right) α β
  -- The points lie in the sector, and hence so does the end of the path.
  have meets : ∃ᶠ x in L.map fun p ↦ ((p 0 : ℝ), (p 1 : ℝ)), x ∈ S := by
    refine frequently_map.2 (.filter_mono ?_ le_sup_left)
    simpa [toReal] using mem
  exact (hS.eventually_mem_of_frequently meets constant).2

end IsLinearPathWithSigns

end BinaryValues
