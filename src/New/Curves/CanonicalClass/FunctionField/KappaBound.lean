import Lib.Analysis.TensorPowerTrick
import Lib.CurveFamily.Ample
import Lib.CurveFamily.Mumford.Formula
import Lib.Growth.Scale
import New.Curves.CanonicalClass.FunctionField.ReductionModP
import New.Curves.CanonicalClass.FunctionField.FrobeniusLift
import New.Curves.CanonicalClass.ChangeOfField

/-!
# The canonical class inequality over function fields, by reduction modulo a prime

This is the main file of `FunctionField`: a bound of Bogomolov–Miyaoka–Yau type over function
fields, for `NumberField.KappaBound` to transfer. A number field has no `d/dt`, so the bound
needs local terms formed from any vectors that span `db/dt`. Let `C` be a curve of genus `g ≥ 2`
over `Ω = ℂ(t)^alg`, with function field `F` and a map to the line whose finite branch values lie
among distinct `b i`. Let `dₙ` be the degree of `H⁰(ωⁿ)` and `κ = d₂ - d₁` (`kappaDegree`,
`Lib.CurveFamily.HodgeBundle`); this is `ω²` of a stable model, divided by the degree of its base
over the `t`-line. Let the `u a` be *log tangent vectors*, vectors of velocities of the `b i`. At
each place they have *local Kodaira–Spencer bounds*, or *local bounds*, with real *terms*
(`LocalKodairaSpencerBound`, in `LogTangent`).

Main result (`degreeGE_localTerm`, the last theorem): if `db/dt` lies in the span of the
`u a`, then `κ` is at most the sum over the places of the terms of any local bounds. Idea: by
Mumford's formula `dₙ ≈ κ n² / 2`, and this passes, as a lower bound, to the reductions modulo
large primes `p`. There two classes in `H¹(ω^(-p))` pair `H⁰(ωᵃ)` with `H⁰(ωᶜ)`, `a + c = p + 1`.
Three determinants of these pairings have a total degree of about `(2 a² + c²) κ / 2 ≥ p² κ / 3` or
more, and at each place the sum of their logarithms is at most about `p² / 3` times the term
(`FunctionField.PairingDegrees`).

First come known bounds, by the same reduction: `slope_inequality`, `lambdaDegree_nonneg`, and
bounds by `κ` for the nodes (`exists_isGlobalDepthBound_degreeLE`) and the moduli
(`height_le_mul_kappaDegree`).
-/

open Cartier GeometricField Filter Real Curve Set Size NormedLattice

variable {F : Type} [Field F] [Algebra Ω F] [IsFunctionField Ω F]

namespace Curve

open CanonicalClass

variable {x : F} (hx : Transcendental Ω x) (hg : 2 ≤ genus Ω F)
include hx hg

/-! ### The slope inequality, the nodes and the moduli

These bounds concern any function field `F` of genus `g ≥ 2` over `Ω`, with a nonconstant function
`x` as a coordinate for forms; covers serve only in the proofs.

The places of `Ω` are its nontrivial absolute values that are trivial on `ℂ`, so each positive
power of a place is a place. A sum over the places is replaced by a *degree*: `φ` has degree at
most `a` (`DegreeLE`) if for each `b > a` some `c ≠ 0` has `φ ≤ log |c| + b log⁺ |t|` everywhere,
and at least `a` (`DegreeGE`) if `-φ` has degree at most `-a`
(`Lib.Valuation.AbsoluteValue.Degree`). For
example `log⁺ |c|` has the height of `c` as its degree. If `φ ≤ ψ`, a lower bound for the degree of
`φ` is at most each upper bound for that of `ψ`. The word *slope* in the slope inequality is
unrelated to the slopes of log tangent vectors. -/

/-- **The slope inequality** (Xiao 1987; Cornalba–Harris 1988). Let `F` be a function field of genus
`g ≥ 2` over `Ω = ℂ(t)^alg`, the generic fibre of a family of curves, and `x` any nonconstant
function, used as a coordinate for forms. The degree `λ` of the Hodge bundle and `κ = d₂ - d₁`, the
self-intersection of the relative dualising sheaf, satisfy `4 (g - 1) λ ≤ g κ`. The result is known;
here it is reduced to characteristic `p` (`mul_hodgeDegree_add_le`). -/
theorem slope_inequality :
    4 * (genus Ω F - 1) * lambdaDegree x ≤ genus Ω F * kappaDegree x := by
  -- Present the curve as a cover `C` and reduce modulo primes. The bound in finite weight holds
  -- modulo `p`, so in the limit over `Ω`.
  obtain ⟨_, C, rfl⟩ := exists_branchedCover_x_eq hg hx
  let g := genus Ω F
  obtain ⟨_, -, -, _, -, d', limit, copies⟩ := C.exists_eventually_isCopy finite_empty 0
  let d := hodgeDegree ℂ C.x
  have weight (a : ℕ) (ha : 2 ≤ a) :
      g * d a + (2 * a - 1) * a * (g - 1) ^ 2 * d 1 ≤ d (3 + a * g) := by
    refine le_of_tendsto_of_tendsto (((limit a).const_mul _).add ((limit 1).const_mul _))
      (limit _) ?_
    filter_upwards [copies] with p ⟨K, _, _, _, C', degrees, _⟩
    rw [← degrees]
    simpa only [C'.genus_eq] using mul_hodgeDegree_add_le p C'.transcendental C'.two_le_genus ha
  -- Insert Mumford's formula and compare the terms in `a²`.
  set l := lambdaDegree C.x
  set κ := kappaDegree C.x
  have mumford (n : ℕ) (hn : 1 ≤ n) : d n = l + n * (n - 1) / 2 * κ := by
    simpa only [Nat.cast_choose_two] using hodgeDegree_eq hx hg hn
  have quadratic (a : ℕ) (ha : 2 ≤ a) :
      (g - 1) * (4 * (g - 1) * l) * a ^ 2 ≤ (g - 1) * (g * κ) * a ^ 2 +
        (2 * (g - 1) ^ 2 * l + 6 * g * κ) * a + (6 * κ - 2 * (g - 1) * l) := by
    have le := weight a ha
    rw [mumford a (by omega), mumford 1 le_rfl, mumford _ (by omega)] at le
    push_cast at le
    linear_combination 2 * le
  have leading := le_of_eventually_mul_sq_le _ _ (eventually_atTop.2 ⟨2, quadratic⟩)
  exact le_of_mul_le_mul_left leading (sub_pos.2 (mod_cast hg))

/-- **The Hodge bundle has nonnegative degree** (Arakelov, Fujita) in genus at least two. -/
theorem lambdaDegree_nonneg : 0 ≤ lambdaDegree x := by
  -- The thickness `δ` of the nodes is nonnegative, so `κ ≤ 12 λ` by Noether's formula.
  obtain ⟨δ, thickness, noether⟩ := noether_formula hx hg
  have κ_le : kappaDegree x ≤ 12 * lambdaDegree x := by
    simpa using noether.upper.nonneg fun v _ ↦ thickness.nonneg v
  -- Insert this in the slope inequality.
  have multiple : 0 ≤ (8 * genus Ω F + 4) * lambdaDegree x := by
    linear_combination slope_inequality hx hg + (genus Ω F : ℝ) * κ_le
  exact nonneg_of_mul_nonneg_right multiple (by positivity)

/-- **The nodes are bounded by `κ`.** In genus `g ≥ 2`, some function `δ` of the places is a
*global depth bound* (`IsGlobalDepthBound`), and `(g - 1) δ / (2 g + 1)` has degree at most `κ`. The
first means that on some stable model at `v`, twice the sum of the depths of places above distinct
points is at most `δ v`. The `δ` constructed is the total thickness `∑ -log |c|` of the nodes
`X Y = c`, the term in Noether's formula; it is not the rank-one error `δ` of the local bounds. -/
theorem exists_isGlobalDepthBound_degreeLE : ∃ δ, IsGlobalDepthBound F δ ∧ (places ℂ).DegreeLE
    (fun v ↦ (genus Ω F - 1) / (2 * genus Ω F + 1) * δ v) (kappaDegree x) := by
  -- The degree of `δ` is `12 λ - κ`, and the slope inequality bounds `12 (g - 1) λ` by `3 g κ`.
  obtain ⟨δ, thickness, noether⟩ := noether_formula hx hg
  have two_le : (2 : ℝ) ≤ genus Ω F := mod_cast hg
  refine ⟨δ, thickness,
    (noether.upper.const_mul _ (div_nonneg (by linarith) (by positivity))).trans_le ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
  linear_combination 3 * slope_inequality hx hg

/-- **The canonical class bounds the moduli** (Arakelov). Let `c ∈ Ω` be an invariant of the curve,
like `j`: in any basis it is a root of a polynomial over the coefficients of the plane projections
of the tricanonical curve, of degree and height bounded by `𝒮 s` (`moduliOfSize`). Here `𝒮` is the
fast growing sequence `Size.𝒮`. If `𝒮 s` also bounds the genus, then `h(c) ≤ 𝒮 (s + 20) κ`, where
the height `h(c)` is the number of poles of `c` divided by the degree of the base over the
`t`-line. The offset `20` pays for a factor that is a polynomial in the genus and `𝒮 s`. -/
theorem height_le_mul_kappaDegree {s : ℕ} (genus_le : genus Ω F ≤ 𝒮 s) {c : Ω}
    (hc : c ∈ moduliOfSize Ω x (𝒮 s)) : height c ≤ 𝒮 (s + 20) * kappaDegree x := by
  -- The equations of the projections are relations between forms of weight `3 d`, where `d` is `12`
  -- times the genus; so `h(c)` is bounded by the Hodge degree in that weight. Present the curve as
  -- a cover `C`, and reduce `c` along with it. The bound holds modulo `p`, so in the limit.
  obtain ⟨_, C, rfl⟩ := exists_branchedCover_x_eq hg hx
  let d := 12 * genus Ω F
  obtain ⟨_, subset, -, _, le, d', limit, copies⟩ :=
    C.exists_eventually_isCopy (finite_singleton c) s
  have le_degree : height c ≤ (𝒮 s * (2 * (d + 1) ^ 4 + 2) : ℕ) * hodgeDegree ℂ C.x (3 * d) := by
    -- For almost all `p` the reduction of `c` is a modulus of a Freiman copy `C'`.
    refine le_of_tendsto_of_tendsto (tendsto_height c) ((limit _).const_mul _) ?_
    filter_upwards [copies] with p ⟨K, _, _, _, C', degrees, copy⟩
    have modulus : red p c ∈ moduliOfSize (Ω (ConstantsMod p)) C'.x (𝒮 s) :=
      copy.mem_moduliOfSize ⟨c, subset rfl, rfl⟩ hc (𝒮.mono le)
    rw [← degrees]
    exact height_le_mul_hodgeDegree C'.transcendental p C'.two_le_genus (by rw [C'.genus_eq])
      modulus
  -- The slope inequality gives `0 ≤ λ ≤ κ`. By Mumford's formula the degree is
  -- `λ + (3 d choose 2) κ`.
  have nonneg : 0 ≤ lambdaDegree C.x := lambdaDegree_nonneg hx hg
  have le_κ : lambdaDegree C.x ≤ kappaDegree C.x := by
    nlinarith [slope_inequality hx hg, (Nat.ofNat_le_cast (α := ℝ)).2 hg]
  have κ_nonneg : 0 ≤ kappaDegree C.x := nonneg.trans le_κ
  have mumford : hodgeDegree ℂ C.x (3 * d) ≤ (1 + (3 * d) ^ 2) * kappaDegree C.x :=
    calc _ = lambdaDegree C.x + (3 * d).choose 2 * kappaDegree C.x :=
          hodgeDegree_eq hx hg (by omega)
      _ ≤ kappaDegree C.x + ((3 * d) ^ 2 : ℕ) * kappaDegree C.x := by grw [le_κ, Nat.choose_le_pow]
      _ = _ := by simp [add_mul]
  -- The two factors are polynomials in the genus and `𝒮 s`.
  have factors : (𝒮 s * (2 * (d + 1) ^ 4 + 2) : ℕ) * (1 + (3 * d : ℝ) ^ 2) ≤ 𝒮 (s + 20) := by
    unfold d
    small
  grw [le_degree, mumford, ← mul_assoc, factors]

/-! ### The growth of the Hodge degrees -/

/-- If `N < κ`, then `N < 2 dₗ / (l + 2)²` in some weight `l ≥ 2`, as the Hodge degree `dₗ` grows
like `κ l² / 2` by Mumford's formula. This number is carried to characteristic `p`, where it stands
for `ω²` (`canonical_class_inequality_charP`). -/
theorem exists_lt_mul_hodgeDegree {N : ℝ} (lt : N < kappaDegree x) :
    ∃ l : ℕ, 2 ≤ l ∧ N < 2 / (l + 2) ^ 2 * hodgeDegree ℂ x l := by
  -- Otherwise `κ l² ≤ N l² + (κ + 4 N) l + (4 N - 2 λ)` for all `l ≥ 2`, so `κ ≤ N`.
  by_contra! le
  refine lt.not_ge
    (le_of_eventually_mul_sq_le (kappaDegree x + 4 * N) (4 * N - 2 * lambdaDegree x) ?_)
  filter_upwards [eventually_ge_atTop 2] with l hl
  replace le : 2 * hodgeDegree ℂ x l ≤ (l + 2) ^ 2 * N := by simpa [field] using le l hl
  rw [hodgeDegree_eq hx hg (by omega), Nat.cast_choose_two] at le
  linarith

end Curve

namespace CanonicalClass.BranchedCover

variable {ι : Type} [Fintype ι] {m g : ℕ} {C : BranchedCover Ω F m g} {u : ι → Fin (m + 2) → Ω}

/-! ### The canonical class inequality -/

/-- **The canonical class inequality with nodes.** Let `db/dt` lie in the span of log tangent
vectors `u a` at the numbers `b`. At each place take the infimum of the terms of all local bounds
(`localTerm`). This function of the places has degree at least `κ = ω²`. So if a function of
degree at most `e` is at each place at least the term of some local bound, then `κ ≤ e`. The terms
include `(2 g - 2) (3 δ + β)` if `exp δ ≥ 1` bounds the distance of the matrix
`(u a i - u a j) / (b i - b j)` from rank one and `exp β ≥ 1` the Kodaira–Spencer classes of the
`u a`. If the classes come from values at nodes `X Y = c`, one may lower `β` by `r` and add
`3 r² / (-log |c|)` for each node, provided `r ≤ β` and `r ≤ -log |c|`.

For example, let a semistable family have `s` singular fibres over a base of genus `q`. Take the one
vector `u = db / α`, for a differential `α ≠ 0` on the base with at most simple poles below these
fibres; then `δ = 0`. Let `π` be a local parameter of the base. The class of `d/dπ` at a smooth
fibre and that of `π d/dπ` at a singular one are integral. So `β = -n log |π|` serves, where `α` is
`πⁿ` times a unit times `dπ` or `dπ / π`. The `n` add up to `2 q - 2 + s`, and the theorem gives the
classical `ω² ≤ (2 g - 2) (2 q - 2 + s)`. -/
theorem degreeGE_localTerm (velocity : derivation ℂ gen ∘ C.b ∈ Submodule.span Ω (range u)) :
    (places ℂ).DegreeGE (C.localTerm u ·.abs) (kappaDegree C.x) := by
  -- By Mumford's formula it suffices to reach the degree `2 dₗ / (l + 2)²` in a large weight `l`.
  intro b lt
  obtain ⟨l, hl, lt⟩ := exists_lt_mul_hodgeDegree C.transcendental C.two_le_genus (neg_lt.1 lt)
  suffices weight : (places ℂ).DegreeGE (C.localTerm u ·.abs)
      (2 / (l + 2) ^ 2 * hodgeDegree ℂ C.x l) from weight b (neg_lt.1 lt)
  -- Reduce the cover and the `u a` modulo almost all primes `p`. A set `T` that holds the `u a i`
  -- and the constants of the cover is small at a level `s`. Places `v`, `w` that agree on a finite
  -- set `S` give small expressions in `T` and in its reduction the same absolute values.
  obtain ⟨T, subset, T_finite, s, -, d', limit,
      copies : ∀ᶠ p in primeUltrafilter, C.HasCopyMod T s p (d' p)⟩ :=
    C.exists_eventually_isCopy (finite_range u.uncurry) 0
  obtain ⟨S, S_finite, close : ∀ᶠ p in primeUltrafilter, ∀ v w, Place.Agree S v w →
      ∀ ε > 0, IsClose (s + 1300) ε (graphOn (red p) T) v.abs w.abs⟩ :=
    exists_eventually_isClose T_finite (s + 1300)
  -- It suffices to find modulo almost all `p` a function `ψ` of the same degree that exceeds the
  -- term of each local bound `B` by at most `E B.r / p`.
  let E (r : ℝ) := 𝒮 (s + 30) + 54 * g * r
  suffices modulo : ∀ᶠ p in primeUltrafilter, ∃ ψ,
      (places _).DegreeGE ψ (2 / (l + 2) ^ 2 * d' p l) ∧ ∀ v w, Place.Agree (p := p) S v w →
        ∀ B : C.LocalKodairaSpencerBound u v.abs, ψ w ≤ B.term + E B.r / p.1 by
    -- Choose such functions `ψ p`. A number `c` above the local term exceeds some term, and for
    -- large `p` the gap pays for the error. So the local term bounds the `ψ p` in the limit.
    obtain ⟨ψ, hψ⟩ := skolem.1 modulo
    have ψ_le (v c) (above : C.localTerm u v.abs < c) :
        ∀ᶠ p in primeUltrafilter, ∀ w, Place.Agree S v w → ψ p w ≤ c := by
      have : Nonempty (C.LocalKodairaSpencerBound u v.abs) :=
        nonempty_localKodairaSpencerBound v.isNonarchimedean (v.abs_natCast C.tame.out)
      obtain ⟨B, above : B.term < c⟩ := exists_lt_of_ciInf_lt above
      have gap : ∀ᶠ p : ℕ in atTop, E B.r / p ≤ c - B.term :=
        (tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const (sub_pos.2 above)
      filter_upwards [hψ, tendsto_coe_primeUltrafilter_atTop.eventually gap] with p hψ gap w agree
      linarith [hψ.2 v w agree B]
    -- Hence the degrees descend.
    exact degreeGE_of_eventually S_finite (fun _ ↦ iInf_nonneg LocalKodairaSpencerBound.term_nonneg)
      ((limit l).const_mul _) (hψ.mono fun _ ↦ And.left) ψ_le
  -- For almost every `p` there is a copy `C'` of `C` modulo `p`, and a lift `y` of Frobenius
  -- becomes logarithmic at each place after a move along the reductions `u' a`.
  filter_upwards [copies, close, eventually_exists_isLogFrobeniusLift velocity,
    tendsto_coe_primeUltrafilter_atTop.eventually_ge_atTop (90 * (g + l) * (l + 2))]
    with p ⟨K, _, _, _, C', degrees, copy⟩ close lifts hp
  -- The constants are paired with their reductions.
  have b_eq : C'.b = red p ∘ C.b := funext fun i ↦ (mem_graphOn.1 (copy.b_mem i)).2.symm
  let u' (a) := red p ∘ u a
  obtain ⟨y, logarithmic⟩ : ∃ y, ∀ w : GeometricField.Place (ConstantsMod p), ∃ z : ι → Ω _,
      IsLogFrobeniusLift w p C'.b (y + ∑ a, z a • u' a ^ p.1) := by rwa [b_eq]
  -- So a function `ψ` of this degree lies nearly below the terms of the local bounds of `C'`.
  obtain ⟨ψ, degree, ψ_le : ∀ (w : GeometricField.Place _)
      (B : C'.LocalKodairaSpencerBound u' w.abs), ψ w ≤ B.term + 54 * g * B.r / p.1⟩ :=
    canonical_class_inequality_charP hl hp logarithmic
  refine ⟨ψ, by rwa [← degrees], fun v w agree B ↦ ?_⟩
  -- Places that agree are `1 / p`-close, so a local bound `B` of `C` gives one, `B'`, of `C'` that
  -- is nearly as good.
  have near : C.IsCloseFreimanCopy C' s (s + 1300) (1 / p.1) (graphOn (red p) T) v.abs w.abs :=
    { copy, close v w agree _ (by simpa using p.2.pos) with }
  obtain ⟨M, stable⟩ := C'.exists_isStable w.isNonarchimedean (w.abs_natCast C'.tame.out)
  obtain ⟨B', r_le : B'.r ≤ B.r, term_le : B'.term ≤ B.term + 𝒮 (s + 30) * (1 / p.1)⟩ :=
    near.exists_localKodairaSpencerBound (u' := u')
      (fun a i ↦ ⟨u a i, subset ⟨(a, i), rfl⟩, rfl⟩) stable B
  calc ψ w ≤ B'.term + 54 * g * B'.r / p.1 := ψ_le w B'
    _ ≤ B.term + 𝒮 (s + 30) * (1 / p.1) + 54 * g * B.r / p.1 := by grw [term_le, r_le]
    _ = B.term + E B.r / p.1 := by ring

end CanonicalClass.BranchedCover

