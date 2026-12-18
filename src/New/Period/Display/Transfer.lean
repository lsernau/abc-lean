import Lib.Chevalley.Torus.Rational
import Lib.Padic.SchwarzLemma
import Lib.Valuation.Polynomial.Symmetric
import New.Period.Display.IsogenyClass
import New.Period.IntegralModel.Norm

/-!
# Transfer of vanishing along an isogeny modulo `p`

This file proves a `p`-adic Schwarz lemma for two points of a Shimura variety with isogenous
reductions: a form with zeros of high order at Hecke translates of one is small at the other.

Fix a place of `ℂ` above a large split prime `p` of good reduction. A matrix `g` has *denominator*
`q` if `q g` and `q g⁻¹` are integral. Let `y`, `y'` be points of the hermitian domain with
isogenous reductions, whose crystals, two lattices in one isocrystal, differ by a matrix of
denominator `p ^ N`, and whose level structures away from `p` agree at the lowest level. Put
`q = p ^ (N + 2)`. A *symmetry* is a Hecke map times a deck transformation. The *neighbours* of
a point are its images under the symmetries of denominator `q` that agree with the isogeny away from
`p`; they include Galois conjugates.

Main result (`transfersVanishing`): a `p`-integral form `F` of any level and degree `i` in the
projective coordinates that vanishes to order `q (i + a)` at all neighbours of `y'` has
`|F(y)| ≤ |p| ^ a |y| ^ i`. Here `a` is any natural number and `|y|` the largest size of a
coordinate. The symmetric functions of the conjugates of a form under inertia are functions on a
chart. The isogeny carries a small `p`-adic ball near `y` to points near `y'`, where the transported
form is tiny by the Schwarz lemma; so `F` is small at `y` by the three circles theorem. The folder
`ToralLift` uses the result. `DeRhamPrime.Defs` has the reading order of the folder `Display`.
-/

open Matrix MvPowerSeries MinusculeChevalleyLattice

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n m : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical] {p : ℕ}
  [Fact p.Prime] {v : PadicPlace p} [T.GoodReduction v] {e : T.DeRhamPrime v m}
  {N j : ℕ} {ψ φ : T.Symmetry}
  {y y' : D.domain} {ξ : T.Point ℂ}

/-- From a bound at `p` to a bound at all primes: if a symmetry has denominator `p ^ j` at `p` and
its prime-to-`p` part has denominator `F`, then its adelic matrix has denominator `p ^ j F`. -/
theorem Symmetry.hasDenominator_adelicMatrix
    (bounded : (φ.component p).IsIntegralUpToPow p j ℤ_[p]) {F} (pos : 0 < F)
    (away : FiniteAdele.HasDenominator F (φ.away p).1) :
    FiniteAdele.HasDenominator (p ^ j * F) φ.adelicMatrix := fun q _ ↦ by
  -- At `p` the entries have norm at most `p ^ j`. At the other primes `φ` is its prime-to-`p` part.
  rw [Matrix.GeneralLinearGroup.isIntegralUpToPow_padicInt_iff] at bounded
  obtain rfl | ne := eq_or_ne q p
  · have le : ‖((q ^ j : ℕ) : ℚ_[q])‖⁻¹ ≤ ‖((q ^ j * F : ℕ) : ℚ_[q])‖⁻¹ :=
      inv_anti₀ (by simp [NeZero.pos q, pos.ne']) (Padic.norm_natCast_le_of_dvd (dvd_mul_right ..))
    exact bounded.mono (by simpa using le)
  · exact FiniteAdele.localPart_away_of_ne ne ▸
      away.of_dvd (dvd_mul_left ..) (by positivity [NeZero.pos p]) q

/-- If `2 c ≤ N p`, the order of vanishing that makes a form of degree `i` divisible by `p ^ a`
across an isogeny of denominator `p ^ N` is at most `p ^ (N + 2) (i + a)`. In that order, on the
left, `(N + 1) p` comes from the three circles theorem, the multiples `c i` clear the denominator of
a translated form and pay for the change of norm, and the outer `p` comes from the Schwarz lemma. -/
private theorem neededOrder_le {c i a : ℕ} (c_le : c + c ≤ N * p) :
    p * ((N + 1) * p * a + c * i + c * i) ≤ p ^ (N + 2) * (i + a) :=
  have le_pow : N + 1 ≤ p ^ N := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
  calc _ = p * ((N + 1) * p * a + (c + c) * i) := by ring
    _ ≤ (N + 1) * p ^ 2 * (i + a) := by grw [c_le]; lia
    _ ≤ _ := by grw [le_pow, pow_add]

namespace DeRhamPrime

open AffineChart ConvergentDividedPowers NilpotentDividedPowers

/-! ### Estimates for integral forms of any level -/

namespace Chart

variable {c : e.Chart} {w x : c.ring →+* v.ring} {i a b : ℕ} {F : T.formRing}

/-- **Complex zeros give zeros of `p`-adic Taylor series.** Let the point `x` of the chart `c`, an
affine open set of the integral model, be evaluation at the translate of `y` by `ψ`
(`Point.IsAbove`). Let the functions `f q` on the chart come from forms `G q` of one degree. If a
combination of the `ψ (G q)` vanishes to order `a` at `y`, so does the same combination of the
Taylor series of the `f q` at `x`. -/
theorem taylor_mem_pow {α : Type} [Fintype α] {G : α → T.formRing} {f : α → c.ring} {k : α → v.ring}
    (above : ((Point.ofCone (y, 1)).translate ψ).IsAbove x)
    (hG : ∀ q, IsHomogeneous i (G q)) (eq : ∀ q, c.J.ξ (G q) = f q)
    (vanishes : ∑ q, (k q : ℂ) • formToHolomorphic (ψ • G q) ∈ D.vanishingIdeal y a) :
    ∑ q, k q • c.bundle.taylor x (f q) ∈ idealOfVars _ v.ring ^ a := by
  -- The tower is étale over the chart, so the Taylor expansion at `x` extends to a map `τ` on all
  -- functions that deforms evaluation `ℓ` at the translate.
  obtain ⟨ℓ, values⟩ := exists_isAbove_functions above
  have restricts : ℓ.comp (Subring.inclusion c.ring_le_functions) = v.ring.subtype.comp x :=
    (values.mono _).unique above
  have etale : (Subring.inclusion c.ring_le_functions).FormallyEtale :=
    c.formallyEtale_of_le e.isEtaleTower c.formallyEtale_functions
  obtain ⟨τ, extension, origin : constantCoeff.comp τ = ℓ⟩ :=
    etale.formallySmooth.exists_lift_of_isAdicComplete (π := constantCoeff) (fun a ↦ ⟨C a, rfl⟩)
      ((map v.ring.subtype).comp (c.bundle.taylor x)) ℓ
      (restricts.trans (RingHom.ext (by simp)))
  -- On forms `ℓ` is evaluation at the translate `ξ`, up to a scalar on the cone.
  let ξ := (Point.ofCone (y, 1)).translate ψ
  let function := c.J.ξ.toRingHom.codRestrict _ c.apply_mem_functions
  have scaled : IsScalarMultiple (ℓ.comp function) ξ.toRingHom :=
    c.J.isScalarMultiple_of_mem_evaluationGraph (AffineChart.coord_ne_zero above)
      fun F ↦ values (function F)
  -- So `τ`, moved back by `ψ`, is a formal deformation `t` of `y`, up to that scalar.
  let t := (τ.comp function).compSMul ψ⁻¹
  have back : ξ.toRingHom.compSMul ψ⁻¹ = evalForm (y, 1) :=
    RingHom.ext (by simp [ξ, Point.ofCone])
  have deforms : IsScalarMultiple (constantCoeff.comp t) (evalForm (y, 1)) := by
    rw [← back, ← RingHom.comp_assoc, ← RingHom.comp_assoc, origin]
    exact scaled.compSMul ψ⁻¹
  -- It takes `ψ (G q)` to the Taylor series of `f q`.
  have series (q) : t (ψ • G q) = (c.bundle.taylor x (f q)).map v.ring.subtype := by
    have function_eq : function (G q) = Subring.inclusion c.ring_le_functions (f q) :=
      Subtype.ext (eq q)
    simpa [t, function_eq] using congr($extension (f q))
  have order : ∑ q, (k q : ℂ) • t (ψ • G q) ∈ idealOfVars _ ℂ ^ a :=
    sum_smul_mem_pow v (fun q ↦ (hG q).smul ψ) vanishes deforms
  refine mem_idealOfVars_pow_iff.2 fun β low ↦ Subtype.ext ?_
  simpa [series] using! mem_idealOfVars_pow_iff.1 order β low

variable (mem : F ∈ T.allIntegralForms v) (hF : IsHomogeneous i F)
include mem hF

variable (c) in
/-- **An integral form of any level is measured by functions on the chart.** For a homogeneous `F`
that is integral at `v` there are functions `f j` with two properties (in the proof, the elementary
symmetric functions of the conjugates). If the conjugates of `F` under the inertia group vanish to
order `a` at a point `y` of the domain over `x`, then `f j` vanishes to order `a j` at `x`. And
`p ^ a` divides their values at a point `ξ` over `x` if and only if `p ^ (a j)` divides the value of
`f j` for each `j`. -/
theorem exists_isDivisibleAt_iff : ∃ f : ℕ → c.ring,
    (∀ {x : _ →+* v.ring} {y a}, (Point.ofCone (y, 1)).IsAbove x →
      (∀ κ ∈ T.inertiaGroup p, formToHolomorphic (κ • F) ∈ D.vanishingIdeal y a) →
        ∀ j, c.bundle.taylor x (f j) ∈ idealOfVars _ _ ^ (a * j)) ∧
    ∀ {x : _ →+* v.ring} {ξ : T.Point ℂ} {a}, ξ.IsAbove x →
      ((∀ κ ∈ T.inertiaGroup p, ξ.IsDivisibleAt p v.ring a i (κ • F)) ↔
        ∀ j, (p : v.ring) ^ (a * j) ∣ x (f j)) := by
  -- The conjugates form a finite set `s`, which the inertia group permutes.
  have finite : (MulAction.orbit (T.inertiaGroup p) F).Finite := (finite_orbit_deckGroup F).subset
    (Set.range_subset_iff.2 fun κ ↦ ⟨⟨κ, inertiaGroup_le_deckGroup κ.2⟩, rfl⟩)
  obtain ⟨s, coe_eq⟩ := finite.exists_finset_coe
  have all {P : T.formRing → Prop} : (∀ G ∈ s, P G) ↔ ∀ κ ∈ T.inertiaGroup p, P (κ • F) := by
    simp only [← Finset.mem_coe, coe_eq]
    exact Set.forall_mem_range.trans Subtype.forall
  have stable (κ) (hκ : κ ∈ T.inertiaGroup p) : ∀ G ∈ s, κ • G ∈ s := by
    simpa [← coe_eq] using! MulAction.mapsTo_smul_orbit (⟨κ, hκ⟩ : T.inertiaGroup p) F
  -- They are integral forms of degree `i`.
  have degree : ∀ G ∈ s, IsHomogeneous i G := all.2 fun κ _ ↦ hF.smul κ
  have conjugates : ∀ G ∈ s, G ∈ T.allIntegralForms v :=
    all.2 fun κ hκ ↦ smul_mem_allIntegralForms hκ.1 mem
  -- So their symmetric functions are homogeneous, integral and of level prime to `p`, and give
  -- functions `f j` on the chart.
  have homogeneous (j) : IsHomogeneous (i * j) (s.val.esymm j) :=
    Finset.map_esymm_mem_graded _ (.id _) degree j
  have integral (j) : s.val.esymm j ∈ T.allIntegralForms v := by
    rw [s.esymm_val]
    exact sum_mem fun _ ht ↦ prod_mem fun G hG ↦
      conjugates G ((Finset.mem_powersetCard.1 ht).1 hG)
  have invariant (j κ) (hκ : κ ∈ T.inertiaGroup p) : κ • s.val.esymm j = s.val.esymm j :=
    Finset.smul_esymm κ (stable κ hκ) j
  let f (j) : c.ring := ⟨c.J.ξ (s.val.esymm j), c.apply_mem_ring (integral j) (invariant j)⟩
  refine ⟨f, fun {x y a} above vanishes j ↦ ?_, fun {x ξ a} above ↦ ?_⟩
  · -- A product of `j` conjugates vanishes to order `a j`. Apply `taylor_mem_pow`, with no
    -- translation, to the family whose one member is the `j`-th symmetric function.
    have order : formToHolomorphic (s.val.esymm j) ∈ D.vanishingIdeal y (a * j) :=
      Finset.map_esymm_mem_graded (D.vanishingIdeal y) _ (all.2 vanishes) j
    simpa using taylor_mem_pow (ψ := 1) (k := fun _ : Unit ↦ 1) (f := fun _ ↦ f j)
      (above := by simpa using above) (hG := fun _ ↦ homogeneous j) (eq := fun _ ↦ rfl)
      (vanishes := by simpa using order)
  -- Let `w G = |G (ξ)|`. Numbers are at most `γ` if and only if their `j`-th symmetric function is
  -- at most `γ ^ j` for all `j`. The value of `f j` is this function divided by `|ξ| ^ (i j)`.
  let w := v.ring.valuation.comap ξ.toRingHom
  have size (j) : v.ring.valuation (x (f j)) = w (s.val.esymm j) / ξ.norm v.ring ^ (i * j) := by
    have value : x (f j) * ξ (T.coord (c.J 0)) ^ (i * j) = ξ (s.val.esymm j) :=
      c.J.mul_pow_eq (homogeneous j) (above (f j))
    simp [w, ← value, valuation_coord above, Point.norm_ne_zero]
  calc _ ↔ ∀ G ∈ s, w G ≤ v.ring.valuation p ^ a * ξ.norm v.ring ^ i := all.symm
    _ ↔ ∀ j : ℕ, w (s.val.esymm j) ≤ (v.ring.valuation p ^ a * ξ.norm v.ring ^ i) ^ j :=
        w.forall_le_iff_map_esymm_le
    _ ↔ ∀ j, v.ring.valuation (x (f j)) ≤ v.ring.valuation p ^ (a * j) := by
        simp only [size, div_le_iff₀ (pow_pos Point.norm_pos _), mul_pow, ← pow_mul]
    _ ↔ ∀ j, (p : v.ring) ^ (a * j) ∣ x (f j) := by simp [v.ring.dvd_iff_valuation_le]

variable (above : ξ.IsAbove x)
  (near : RingHom.EqModIdeal v.dividedPowerIdeal w x)
include above near

/-- **The Schwarz lemma** for integral forms of any level. Let `ξ` lie over a point `x` near `w`.
If the conjugates of `F` under inertia vanish to order `p a` at a point `y` over `w`, then `p ^ a`
divides `F` at `ξ` (`IsDivisibleAt`). -/
theorem isDivisibleAt_of_mem_vanishingIdeal (centre : (Point.ofCone (y, 1)).IsAbove w)
    (vanishes : ∀ κ ∈ T.inertiaGroup p, formToHolomorphic (κ • F) ∈ D.vanishingIdeal y (p * a)) :
    ξ.IsDivisibleAt p v.ring a i F := by
  -- Measure `F` by functions `f j` on the chart. They vanish to order `p a j` at `w`.
  obtain ⟨f, order, measures⟩ := c.exists_isDivisibleAt_iff mem hF
  have zero (j) : c.bundle.taylor w (f j) ∈ idealOfVars _ _ ^ (p * (a * j)) :=
    mul_assoc p a j ▸ order centre vanishes j
  -- The value at `x` is that of the Taylor series at a point `u` of the small polydisc about `w`.
  obtain ⟨u, -, u_X, rfl⟩ := c.bundle.exists_comp_taylor_eq (j := .id _) (x := w) near
  have dvd (j) : (p : v.ring) ^ (a * j) ∣ u (c.bundle.taylor w (f j)) :=
    pow_dvd_of_mem_pow (map_mem_pow u_X (zero j))
  -- So `p ^ a` divides all conjugates `κ • F` at `ξ`; take `κ = 1`.
  simpa using (measures above).2 dvd 1 (one_mem _)

/-- **The three circles theorem** for integral forms of any level. Let `ξ` lie over a point `x` near
`w`, that is, congruent to it modulo a `(p - 2)`-th root of `p`. Let `p ^ ((b + 1) p a)` divide the
conjugates of `F` under inertia on the smaller ball of the points congruent to `w` modulo
`p ^ (b + 1)`; one point of the tower over each is enough. Then `p ^ a` divides `F` at `ξ`. -/
theorem isDivisibleAt_of_ball
    (small : ∀ z, RingHom.EqModIdeal (.span {(p : v.ring) ^ (b + 1)}) w z → ∃ η : T.Point ℂ,
      η.IsAbove z ∧
        ∀ κ ∈ T.inertiaGroup p, η.IsDivisibleAt p v.ring ((b + 1) * p * a) i (κ • F)) :
    ξ.IsDivisibleAt p v.ring a i F := by
  -- Functions `f j` measure the form. Let `φ j` be their series about `w`, and let `u₀` give the
  -- coordinates of `x`.
  obtain ⟨f, -, measures⟩ := c.exists_isDivisibleAt_iff mem hF
  obtain ⟨u₀, u₀_C, u₀_X, rfl⟩ := c.bundle.exists_comp_taylor_eq (j := .id _) (x := w) near
  let φ j := c.bundle.taylor w (f j)
  -- A point with coordinates `u` divisible by `π` lies in the ball, so the series are small there.
  let π : v.ring := p ^ (b + 1)
  have inner (j) (u : _ →+* v.ring) (u_C : u.comp C = .id _) (u_X : ∀ l, π ∣ u (X l)) :
      π ^ (p * (a * j)) ∣ u (φ j) := by
    obtain ⟨η, value, divisible⟩ := small (u.comp (c.bundle.taylor w)) <|
      c.bundle.eqModIdeal_comp_taylor u_C fun l ↦ Ideal.mem_span_singleton.2 (u_X l)
    convert (measures value).1 divisible j using 1
    ring
  -- By three circles they are small at `x`.
  have π_mem : π ∈ v.dividedPowerIdeal := Ideal.pow_mem_of_mem _ (natCast_mem p _) _ b.succ_pos
  have outer (j) : u₀ (φ j) ∈ v.dividedPowerIdeal ^ (p * (a * j)) :=
    map_mem_pow_three_circles (NeZero.ne _) π_mem (inner j) u₀_C u₀_X
  simpa using (measures above).2 (fun j ↦ pow_dvd_of_mem_pow (outer j)) 1 (one_mem _)

end Chart

/-! ### Transfer along an isogeny -/

namespace FramedWittPoint.IsIsogenous

variable {t t' : e.FramedWittPoint} {g} (isogeny : t.IsIsogenous t' ψ g)
  (within : (t'.f⁻¹ * t.f).IsIntegralUpToPow p N v.Witt)
include isogeny within

/-- **The isogeny is defined on a whole ball.** Let `t`, `t'` be framed points over the Witt
vectors `W`; a *deformation* of `t` is a parallel transport of it (`IsParallelTransport`). Let `ψ`
be an isogeny from `t` to `t'` that lifts at the filtration `g` (`IsIsogenous`), let `w` be a
deformation of `t` whose Hodge filtration is `g` (`flag`), and let the lattice of each crystal
contain `p ^ N` times the other (`within`). Over each point `x` of the chart that is congruent to
the point `w.x` of `w` modulo `p ^ (N + 1)` lies a point `η` of the tower whose translate
`η ψ : F ↦ η (ψ F)` lies over the point of a deformation `z'` of `t'`. -/
theorem exists_translate_isAbove {w x} (centre : t.IsParallelTransport w)
    (flag : w.flag e.hodge = g) (deep : RingHom.EqModIdeal (.span {(p : v.ring) ^ (N + 1)}) w.x x) :
    ∃ (η : T.Point ℂ) (z' : _), η.IsAbove x ∧ t'.IsParallelTransport z' ∧
      (η.translate ψ).IsAbove z'.x := by
  -- Take the parallel transport of `w` to `x`. The isogeny lifts there, as `p ^ (N + 1)` lies in
  -- `p ^ N J`.
  have le : .span {(p : v.ring) ^ (N + 1)} ≤ .span {(p : v.ring) ^ N} * v.dividedPowerIdeal := by
    simpa [pow_succ] using Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (natCast_mem p _)
  obtain ⟨h, short⟩ : ∃ h, t.c.bundle.IsParallelTransport w ⟨x, h⟩ v.dividedPowerIdeal :=
    t.c.bundle.exists_isParallelTransport fun f ↦ Ideal.mul_le_right (le (deep f))
  have moved : t.IsParallelTransport ⟨x, h⟩ := centre.trans short
  obtain ⟨z', moved' : t'.IsParallelTransport z', link : t.c.IsHeckeTranslate t'.c ψ ⟨x, h⟩ z'⟩ :=
    (isogeny.of_eqModIdeal within centre flag moved fun f ↦
      le (deep f)).exists_isParallelTransport moved rfl
  obtain ⟨η, linkAt⟩ := link.specialise v.ring.subtype
  exact ⟨η, z', linkAt.source, moved', linkAt.target⟩

open FiniteAdele in
/-- **An isogeny transfers vanishing.** Let `y` and `y'` lie over deformations of `t` and `t'`, and
let the isogeny `ψ` have denominator `p ^ N` at `p` and the lowest level away from `p`. Let the
lattice of each of `t`, `t'` contain `p ^ N` times the other (`within`). An integral form with zeros
of high order at the neighbours of `y'`, its images under the symmetries of denominator
`q = p ^ (N + 2)` that equal `ψ` away from `p`, is small at `y` (`TransfersVanishing`). -/
theorem transfersVanishing (bounded : (ψ.component p).IsIntegralUpToPow p N ℤ_[p])
    (level : (ψ.away p).1 ∈ T.K) {u u'} (moved : t.IsParallelTransport u)
    (moved' : t'.IsParallelTransport u')
    (values : (Point.ofCone (y, 1)).IsAbove u.x) (values' : (Point.ofCone (y', 1)).IsAbove u'.x) :
    T.TransfersVanishing v (p ^ (N + 2)) (ψ.away p) y' y := by
  -- By three circles it is enough that the conjugates `ι F` are divisible by `p ^ a'` at points `η`
  -- over the ball of radius `|p| ^ (N + 1)` about a deformation `w` of `t` where `ψ` lifts.
  intro i a F mem hF vanishes
  obtain ⟨w, -, centre : t.IsParallelTransport w, -, flag, -⟩ := isogeny.lifts
  refine Chart.isDivisibleAt_of_ball mem hF values (centre.of_left moved).eqModIdeal
    (b := N) fun x deep ↦ ?_
  obtain ⟨η, z', source, image : t'.IsParallelTransport z', target⟩ :=
    isogeny.exists_translate_isAbove within centre flag deep
  refine ⟨η, source, fun ι hι ↦ ?_⟩
  set a' := (N + 1) * p * a
  show η.IsDivisibleAt p v.ring a' i (ι • F)
  -- Cross to `η ψ`. The multiple `H` of the translate by `p ^ (c i)` is integral, and the change
  -- of norm costs another `c i`.
  let c := 2 * n ^ 2 * N * T.weight
  let H := p ^ (c * i) * ψ⁻¹ • ι • F
  have inverse : (ψ⁻¹.component p).IsIntegralUpToPow p N ℤ_[p] := by simpa using bounded.inv
  have H_mem : H ∈ T.allIntegralForms v := e.isEtaleTower.pow_mul_smul_mem_allIntegralForms
    inverse (smul_mem_allIntegralForms hι.1 mem) (hF.smul ι)
  have hH : IsHomogeneous i H := ((hF.smul ι).smul _).natCast_pow_mul p _
  have place : η.IsIntegralOver v v.ring := isIntegralOver source v.valuation_natCast_lt_one
  suffices (η.translate ψ).IsDivisibleAt p v.ring (a' + c * i + c * i) i H from
    .of_pow_mul (by simpa [H] using e.isEtaleTower.isDivisibleAt_smul bounded place this)
  -- By the Schwarz lemma, which costs a factor `p` in the order, the conjugates `κ H` need only
  -- vanish at `y'`. They are multiples of the translates of `F` by `χ = ι⁻¹ ψ κ⁻¹`.
  refine Chart.isDivisibleAt_of_mem_vanishingIdeal H_mem hH target
    (moved'.of_left image).eqModIdeal values' fun κ hκ ↦ ?_
  let χ := ι⁻¹ * ψ * κ⁻¹
  have multiple : κ • H = p ^ (c * i) * χ⁻¹ • F := by simp [H, χ, mul_smul]
  -- Inertia is integral, and trivial away from `p`. So `χ y'` is a neighbour, where `F` vanishes.
  have denominator : HasDenominator (p ^ N * 1) ψ.adelicMatrix :=
    ψ.hasDenominator_adelicMatrix bounded one_pos
      (hasDenominator_of_mem_congruenceSubgroup level.2)
  have χ_den : HasDenominator (p ^ (N + 2)) χ.adelicMatrix :=
    ((denominator.mul_left_of_mem (inv_mem hι).1).mul_right_of_mem (inv_mem hκ).1).of_dvd
      (by simp [pow_add]) (NeZero.pos _)
  have χ_away : χ.away p = ψ.away p := by simp [χ, hι.2, hκ.2]
  have neighbour := vanishes χ χ_den (congr($χ_away.1).trans away_coe_primeToPHeckeGroup.symm)
  -- The order `q (i + a)` of this zero is at least the order `p (a' + c i + c i)` that we need,
  -- as `p` is large against the weight.
  have c_le : c + c ≤ N * p := by
    grw [← e.weight_lt.le]
    lia
  rw [multiple, map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (neededOrder_le c_le) neighbour)

end FramedWittPoint.IsIsogenous

/-- **Between lifts of isogenous points, vanishing at one gives divisibility at the other.** Let `y`
and `y'` lift isogenous points modulo `p`. Let the lattice of the first be the standard one, and let
that of the second have a basis `h` with `p ^ N h` and `p ^ N h⁻¹` integral. Let their level
structures be `1` and `a ≡ 1` modulo the level of the tower. Put `q = p ^ (N + 2)`, and call
*neighbours* the images of `y'` under the symmetries (Hecke maps times deck maps) that equal `a`
away from `p` and have denominator `q`. If a modular form of degree `i` that
is integral at `v` vanishes to order `q (i + k)` at all neighbours, then `p ^ k` divides its value
at `y`, taken in coordinates of norm one (`IsDivisibleAt`). -/
theorem PointModP.IsIsogenous.transfersVanishing {P Q : e.PointModP}
    (isogenous : P.IsIsogenous Q) (lattice : P.lattice = (1 : GL (Fin m) v.WittField))
    {h : GL (Fin m) v.WittField} (lattice' : Q.lattice = h)
    (within : h.IsIntegralUpToPow p N v.Witt) {a F F'}
    (close : P.HasLift (.ofCone (y, 1)) 1 F) (close' : Q.HasLift (.ofCone (y', 1)) a F')
    (level : a.1 ∈ T.K) :
    T.TransfersVanishing v (p ^ (N + 2)) a.1 y' y := by
  -- The points `y`, `y'` lie over deformations `u`, `u'` of representatives `t`, `t'`.
  obtain ⟨t, u, rfl, one : t.a = 1, moved : t.IsParallelTransport u, -, values⟩ := close
  obtain ⟨t', u', rfl, rfl : t'.a = a, moved' : t'.IsParallelTransport u', -, values'⟩ := close'
  -- Two bases of one lattice differ by an integral matrix. This applies to `t'.f` and `h`, and to
  -- `1` and `t.f`. So `t'.f⁻¹ t.f = (t'.f⁻¹ h) h⁻¹ (1⁻¹ t.f)` has the denominator `p ^ N`.
  have frames : (t'.f⁻¹ * t.f).IsIntegralUpToPow p N v.Witt := by
    simpa [mul_assoc] using ((v.isIntegralUpToPow_of_lattice_eq lattice').mul within.inv).mul
      (v.isIntegralUpToPow_of_lattice_eq lattice.symm)
  -- So some isogeny `ψ` from `t` to `t'` has the denominator `p ^ N` at `p`. Away from `p` it is
  -- `a = t'.a`, as it matches the level structures. Apply the transfer theorem for `ψ`.
  obtain ⟨ψ, _, isogeny, bounded : (ψ.component p).IsIntegralUpToPow p N ℤ_[p]⟩ :=
    FramedWittPoint.IsIsogenousNear.exists_isIntegralUpToPow isogenous frames
  have away : t'.a = ψ.away p := by simp [isogeny.a_eq, one]
  rw [away] at level ⊢
  exact isogeny.transfersVanishing frames bounded level moved moved' values values'

end DeRhamPrime

end HermitianDatum.CongruenceTower
