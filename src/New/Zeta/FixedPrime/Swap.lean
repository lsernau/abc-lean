import New.ModP.ParabolicBundle.HNFiltration.Perturbation
import Lib.Polynomial.ProjectiveLine.PrimeFieldPoint
import New.Zeta.FixedPrime.Central

/-!
# The swap at a fixed prime

This file proves the inequality through which Frobenius enters the term of a prime `p` in the
Castelnuovo–Severi inequality for primes. `A` is a CAT(0) cone of limits of filtrations over a
number field `F` (`FiltrationCone`), with inner product `⟪x, y⟫`, sum `∔` and reduction `x̄` at a
prime `𝔭` over `p`. The *sheets* `k` are ring maps `R → 𝓞 F`, such as conjugations, and the *digit
point* `ζ a V` of a random `V ∈ R` gives the digit `i` of `k V` the weight `a k i μ` at `μ > 0`
(glossary in `Central`). For `a₀ ≥ c₀ ≥ a₁ ≥ ⋯` put `x(V, U) = ζ a V ∔ ζ c U`; its *gaps* are the
`(k, μ)` with `a ≠ c`. Main result (`inner_red_coneAdd_le_swap`, used in `Orbits`): let `V`, `U` be
each uniform modulo `p ^ m` given the other, and let the weights lie on digits that stand for
this residue (`IsPeriodSum`). Let the gaps of `x` lie in one period `p ^ j (t, p t]`, and those of
a second point `x'` in one period `p ^ j' (t, p t]`. Moved to `(t, p t]` along the Frobenius orbits
`(k, μ) ↦ (φ k, μ / p)`, let those of `x'` lie on a ray `μ > β` of one sheet, and those of `x` off
it. Then `⟪x̄(V, U), x̄'(V, U)⟫ ≤ ⟪x̄(V, U), x̄'(U, V)⟫`. Idea: each side pairs fibres of two
families of subbundles on `ℙ¹` over `𝔽̄_p`, and their generic product lies between the two sides. A
gap at `μ` acts like a line subbundle given by a polynomial of degree `μ` that touches `w ∈ 𝔽_p` to
the order `μ` at `w`; this is a model only, exact for `s ^ μ` with `μ` a power of `p`. Pull-back by
Frobenius takes `μ` to `p μ`, so let all gaps lie in `(t, p t]`. Two such subbundles of one plane
agree to an order above `t` at `p` points, more than a degree `≤ p t` allows, so they are equal, and
this forces the same orbit (details below the notation).
-/

open NumberField Function Discrete CatZeroCone ModP Filter Topology Module LatticeBox
  MeasureTheory OnePoint ParabolicBundle LimitBundleFiltration
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {F R κ : Type} [Field F] [NumberField F] [CommRing R] [Fintype κ]
  {A : FiltrationCone F} {Φ : SplittingHoms F R κ}
  {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
  {a c a' c' : κ → DigitProfile} {m : ℕ}
  {V U : SampleSpace → R} {θ : DigitProfile} {t lo t' lo' τ : ℝ≥0}
  {Ω Ω' : LimitBundleFiltration A}

open SplittingHoms

local notation:max "ζ " a:max V:max => A.digitPoint a (Φ ∘ V)
local notation "red" => IsDedekindDomain.HeightOneSpectrum.red 𝔭
-- The curves `Ω` and `Ω'` of two narrow pencils, reduced at the prime.
local notation "Ω̄" => IsDedekindDomain.HeightOneSpectrum.redBundleFiltration 𝔭 Ω
local notation "Ω̄'" => IsDedekindDomain.HeightOneSpectrum.redBundleFiltration 𝔭 Ω'

/-! ### The picture

The letters `t`, `lo`, `τ`, `β` are values of `μ`; here `β` is not a pairing. A *period* is an
interval `(t, p t]`, and a *period sum* `θ` (`IsPeriodSum`) is the 0/1 weight made of `m` periods;
the reduced point `𝐳 W` of `ζ θ W` is that of the class of `W` modulo `p ^ m`, if this class is
uniform. A `NarrowPencil` has a *curve* `Ω`, a limit of filtrations of a trivial bundle on `ℙ¹` by
subbundles, with the fibre `x(V + s U, U)` at each integer `s`; its reduction `Ω̄` is the *reduced
curve*. Up to the last two theorems the swap is proved for `U` and `W = V + r U`, where the residues
of the images of `r ∈ R` single out one sheet. Simplest case, one sheet: if `a` is supported on the
digit `0` over `(t, β]` and `a'` over `(β, p t]`, then `⟪ζ̄ a U, ζ̄ a' U⟫ ≤ ⟪ζ̄ a U, ζ̄ a' W⟫`.

Take `c = c' = 0`. In `𝒪²` let the constant line through `e₁ + w e₂` stand for `V + w U`, and that
through `e₂` for `U`. A gap `(k, μ)` acts as a line subbundle spanned by `e₁ + f e₂`, with `f` a
polynomial of degree `μ` that touches each of these lines to the order `μ` at one point
(`IsLine`): the line of `V + w U`, `w ∈ 𝔽_p`, at `w`, that of `U` at `∞`, and that of `W` at
the residue of `k r`. The models are `f = s` and its pull-back `f = s ^ p`, where `s ^ p - w` is a
`p`-th power. So pull-back multiplies `μ` by `p` and takes the `p`-th root of the point: it sends
`(φ k, μ)` to `(k, p μ)` for a Frobenius permutation `φ` of the sheets (`IsFrobenius`). Pull both
curves back until all gaps lie in one period `(t, p t]`.
1. If the fibres at infinity share a line, it extends to subbundles `f`, `f'` of one plane. Then
   `1 / f - 1 / f'` vanishes to an order above `t` at the `p` points of `ℙ¹(𝔽_p)` other than `0`,
   and its only pole, at `0`, has order at most `p t`; so `f = f'`. This is
   `⟪x̄(U, W), x̄'(U, W)⟫ ≤ ⟪Ω̄, Ω̄'⟫`, a product at the generic point
   (`inner_red_coneAdd_le_inner_pullback`).
2. The line of `W` meets `f` at one point only, to the order `deg f`. So `f = f'` forces the same
   point and the same `μ`, that is, the same orbit. On different orbits `⟪Ω̄, Ω̄'⟫` is at most the
   product of the fibre `x̄(U, W)` of `Ω̄` at infinity with the fibre `x̄'(W, U)` of `Ω̄'` at that
   point; in the picture these are the lines of `U` and `W`, of product zero
   (`inner_pullback_le_inner_red_coneAdd`).

In the cone both counts are made with parabolic degrees (`parabolicDegree`: the sum of the contact
numbers `localParabolicDegree` with weights at marked points, minus the degree of the curve), by
perturbing one weight (`HNFiltration.Perturbation`). Multiples of `𝐳 W` play the weighted lines. A
weight on a tangent line that lies below the gaps may still be raised in the direction of the fibre
(`HasFullContactBeside`); this is done with `𝐳 U` at infinity in 1, and with `𝐳 W` in 2. `Fr j` is
the map `s ↦ s ^ p ^ j` of `ℙ¹`. -/

/-- The point of `ℙ¹(𝔽̄_p)` given by `w ∈ 𝔽_p` is the image of its least representative. -/
theorem primeFieldPoint_coe {p : ℕ} [Fact p.Prime] (w : ZMod p) :
    primeFieldPoint p w = (w.val : 𝔽̄_[p]) :=
  congrArg OnePoint.some (ZMod.natCast_val w).symm

namespace SplittingHoms.NarrowPencil

variable (g : Φ.NarrowPencil 𝔭 a c m V U θ t lo Ω) {j j' : ℕ} {u : 𝓞 F} {s : 𝔽̄_[𝔭.p]}

local notation "𝐳" W:max => red (ζ (fun _ => θ) W)
local notation "Fr" j:max => RationalMap.pow 𝔽̄_[𝔭.p] (𝔭.p ^ j)

section Central

/-! Let `θ` be the 0/1 weight of a residue modulo `p ^ m` (`IsPeriodSum`), let `W` be uniform modulo
`p ^ m` given `U`, and let the weights `e`, `e'` on `W` vanish where `θ` does. Inner products with
the reduction `𝐳 W` of `ζ θ W` are then known exactly, since it has an opposite point (`IsCentral`).
The two facts below serve the fibres of the reduced curves. -/

variable {W : SampleSpace → R} {e e' : κ → DigitProfile} (h : IsPeriodSum 𝔭.p m θ)
  (hW : UniformMod (𝔭.p ^ m) W U) (he : ∀ k, (e k).IsSupportedIn θ)
include h hW he

/-- The inner product of `𝐳 W` with the reduction of `ζ a U ∔ ζ e W` is the mass `∑ ∫ e dμ / μ`. -/
theorem _root_.FiltrationCone.IsPeriodSum.inner_red_eq_profileMass :
    ⟪red (ζ a U ∔ ζ e W), 𝐳 W⟫ = profileMass e := by
  simpa [profileInner_eq_profileMass he] using
    (h.isCentral 1).inner_red_coneAdd hW (.zero _) dependsOnVar_digitPoint_comp he

/-- The inner product with `𝐳 W` is additive on the reductions of `ζ a U ∔ ζ e W` and
`ζ a' U ∔ ζ e' W`. -/
theorem _root_.FiltrationCone.IsPeriodSum.splits_red (he' : ∀ k, (e' k).IsSupportedIn θ) :
    Splits (red (ζ a U ∔ ζ e W)) (red (ζ a' U ∔ ζ e' W)) (𝐳 W) := by
  -- The point `𝐳 W` has an opposite `red z'`, and the two split both points.
  obtain ⟨z', opposite, splits⟩ := (h.isCentral (X := A) (Φ := Φ) 1).exists_isOpposite hW
  rw [one_smul] at opposite splits
  have split {a e} (he : ∀ k, (e k).IsSupportedIn θ) :
      Splits (𝐳 W) (red z') (red (ζ a U ∔ ζ e W)) :=
    𝔭.splits_red opposite (splits dependsOnVar_digitPoint_comp he).1
  exact (split he).of_isOpposite opposite (split he')

end Central

include g

/-- The norm of the reduced curve is the `L²(dμ / μ)` norm of the weights `(a, c)`. -/
theorem norm_redJetCurve : ‖Ω̄‖ = profileNorm (Sum.elim a c) :=
  (𝔭.norm_redBundleFiltration _).trans g.norm_eq

/-! ### Tangent lines -/

variable {x : OnePoint (𝓞 F)} {W W' : SampleSpace → R} {ρ ρ' : κ → OnePoint (𝓞 F)}
  {b e : κ → DigitProfile}

variable (Φ 𝔭 m V U W ρ) in
/-- The random element `W` is a *line* for the pencil `V + s U`, *tangent* on the sheet
`k : R → 𝓞 F` at the point `ρ k`, an integer of `F` or `∞`. It stands for a constant line in the
picture above, which the subbundle of a gap `(k, μ)` touches at `ρ k` to the order `μ`. -/
structure IsLine : Prop where
  /-- The image `k W` is that of the member at `s = ρ k`, which is `k V + ρ k · k U`, or `k U` if
  `ρ k = ∞`. -/
  tangent (k o) : line (ρ k) (Φ.prod (V o, U o)) k = Φ (W o) k
  /-- The class of `W` modulo `p ^ m` is uniform. -/
  uniform : UniformMod (𝔭.p ^ m) W

/-- The element `V + r U` is a line, tangent on each sheet at the image of `r`. -/
theorem isLine_add_smul (r : R) : IsLine Φ 𝔭 m V U (V + r • U) (Φ r ·) :=
  ⟨by simp, (g.uniform.pair_add_smul r).fst⟩

/-- The element `U` is a line, tangent at infinity on all sheets. -/
theorem isLine_right : IsLine Φ 𝔭 m V U U fun _ => .infty := ⟨by simp, g.uniform.snd⟩

/-- Let `Ω` be the curve of the narrow pencil `g` of `(V, U)` with the weights `c ≤ a`, before
reduction. Let `W` be a line (`IsLine`), and let `e` vanish where the period sum `θ` does. Then the
inner product of `Ω` with the constant curve at the point `ζ e W` is at least `profileInner c e`,
the sum of `∫ c e dμ / μ` over the sheets and the digits. The points of tangency are arbitrary. -/
theorem profileInner_le_inner_jetCurve (h : IsLine Φ 𝔭 m V U W ρ)
    (he : ∀ k, (e k).IsSupportedIn θ) : profileInner c e ≤ ⟪Ω, const (ζ e W)⟫ := by
  -- It suffices to bound the product with the point `ξ` of the pair `Z = (V + v U, U)` over an
  -- integer `v`. On the sheet `k` the line `W` is `U` if `ρ k = ∞`, and
  -- `V + u U = (V + v U) + (u - v) U` if `ρ k = u`. So a linear map `T` takes `Z` to `W`.
  classical
  refine g.le_inner fun v => ?_
  let Z := taylorCoordsAt v ∘ Φ.prod ∘ pair V U
  let ξ := A.digitPoint (Sum.elim a c) Z
  let T : (κ ⊕ κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F := .pi fun k =>
    (ρ k).elim (.proj (.inr k)) fun u => .proj (.inl k) + (u - v) • .proj (.inr k)
  have image : T ∘ Z = Φ ∘ W := by
    ext o k : 2
    rw [comp_apply (f := Φ), ← h.tangent k o]
    cases eq : ρ k <;> simp [T, Z, eq, sub_mul]
  -- The point `ξ` absorbs `Z` in `(a, c)`: it determines the weighted digits
  -- (`AbsorbsTranslation`). The coordinate `k` of `T Z` involves only coordinates of weight `a k`
  -- or `c k`, at least `c k`; so `ξ` absorbs `T Z` in `c`.
  have graded : DependsOnHeavier T c (Sum.elim a c) := fun k => by
    cases eq : ρ k <;> simp +contextual [T, eq, Pi.single_apply, g.le _]
  have absorbs : A.AbsorbsTranslation c (Φ ∘ W) (A.reduce ξ) :=
    image ▸ (g.full v).absorbsTranslation.comp T graded
  -- Now apply the absorption bound.
  have full : A.HasFullNorm e (Φ ∘ W) := g.isPeriodSum.hasFullNorm he h.uniform
  have bound : profileInner e c ≤ ⟪ζ e W, ξ⟫ := full.profileInner_le_inner_digitPoint absorbs
  rwa [profileInner_comm, inner_comm]

section Tangent

/-! In this section `W` is a line, tangent at `ρ k` on the sheet `k` (`IsLine`). Put
`⟨c, e⟩ = ∑ ∫ c e dμ / μ` and `G b = ⟨a - c, b⟩` (`gapIntegral`). Write `con` for the local
parabolic degree of the reduced curve at the residue of `x`. -/

local notation "con" y:max => localParabolicDegree (OnePoint.map 𝔭.toResidue x) y Ω̄

variable (h : IsLine Φ 𝔭 m V U W ρ)
include h

/-- **Weights on a tangent line.** Let `Ω` be the curve of the narrow pencil `g` with the weights
`c ≤ a`, and let the line `W` be tangent at `ρ k` on the sheet `k` (`IsLine`). Let the weights `e`
vanish where the period sum `θ` does. Where `a ≠ c`, let the weights `b` vanish on the sheets with
`ρ k ≠ x` and be at most `min e μ`. Then for any point `y` the contact `con` (`localParabolicDegree`
at the residue of `x`) of the reduced curve with the reduction of `ζ e W ∔ y` is at least
`⟨c, e⟩ + ⟨a - c, b⟩ + ⟪Ω, const y⟫`, where `⟨c, e⟩ = ∑ ∫ c e dμ / μ` (`profileInner`). The middle
term (`gapIntegral`) is the count for a subbundle that touches a line of weight `e` to the order
`μ`, which gains `min e μ`. -/
theorem add_le_localParabolicDegree (he : ∀ k, (e k).IsSupportedIn θ)
    (gap : ∀ k i μ, a k i μ ≠ c k i μ → b k i μ ≠ 0 → ρ k = x ∧ b k i μ ≤ e k i μ ∧ b k i μ ≤ μ)
    (y : A) : profileInner c e + g.gapIntegral b + ⟪Ω, const y⟫ ≤ con (red (ζ e W ∔ y)) := by
  -- Split `e` into its parts `f` on and `d` off the set `S` of sheets where `W` is tangent at `x`.
  let S := {k | ρ k = x}
  let f := S.indicator e
  let d := Sᶜ.indicator e
  have split : f + d = e := Set.indicator_self_add_compl ..
  have on_f (k) : (f k).IsSupportedIn θ := (he k).of_le (by simp [← split])
  have on_d (k) : (d k).IsSupportedIn θ := (he k).of_le (by simp [← split])
  -- The weight `f` vanishes off the sheets in `S`, so `ζ f W` absorbs the first member at `x`.
  have full : A.HasFullNorm f (Φ ∘ W) := g.isPeriodSum.hasFullNorm on_f h.uniform
  have absorbs : A.AbsorbsTranslation f (line x ∘ Φ.prod ∘ pair V U) (A.reduce (ζ f W)) :=
    full.absorbsTranslation.of_forall_eq fun k ne =>
      have mem : ρ k = x := Set.mem_of_indicator_ne_zero ne
      ⟨k, rfl, funext (mem ▸ h.tangent k)⟩
  -- Hence it bounds the degree of the curve (`IsLocalDegreeCondition` at `x`), with a value that
  -- counts `b ≤ min f μ` on the gaps.
  have le (k i μ) (ne : a k i μ ≠ c k i μ) : b k i μ ≤ f k i μ ∧ b k i μ ≤ μ := by
    by_cases zero : b k i μ = 0
    · simp [zero, (g.pos_of_ne ne).le]
    · obtain ⟨mem : k ∈ S, le⟩ := gap k i μ ne zero
      simpa [f, mem] using le
  have test : IsLocalDegreeCondition (linearPolynomialCoords κ) (Sum.elim a c) (Φ.prod ∘ pair V U) x
      (profileInner c f + g.gapIntegral b) (ζ f W) :=
    g.isCondition_of_absorbsTranslation full.isCompactlySupported absorbs le (by simp)
  -- Before reduction the points `ζ d W` and `y` add their inner products with the curve. As the
  -- curve has good reduction, nothing is lost.
  let con₀ (z) := localParabolicDegree (x.map (algebraMap _ F)) z Ω
  have good := g.degree_le_degree_redBundleFiltration
  calc _ = profileInner c f + g.gapIntegral b + profileInner c d + ⟪Ω, const y⟫ := by
        rw [← split, profileInner_add_right g.compact_right, add_right_comm _ (profileInner c d)]
    _ ≤ con₀ (ζ f W) + ⟪Ω, const (ζ d W)⟫ + ⟪Ω, const y⟫ := by
        grw [g.le_of_le_degree_red good test, g.profileInner_le_inner_jetCurve h on_d]
    _ ≤ con₀ (ζ f W ∔ ζ d W ∔ y) := by
        grw [localParabolicDegree_add_inner_le, localParabolicDegree_add_inner_le]
    _ = con₀ (ζ e W ∔ y) := by rw [← g.isPeriodSum.digitPoint_add on_f on_d h.uniform, split]
    _ ≤ _ := g.localParabolicDegree_le_red good

/-- Let the line `W` be tangent at `ρ k` on the sheet `k`, and let `𝐳 W` be the reduction of
`ζ θ W`. Where `a ≠ c`, let `b` vanish if `ρ k ≠ x` and be at most `min τ μ`. Then the contact
`con (τ 𝐳 W)` of the reduced curve (`localParabolicDegree` at the residue of `x`) is at least
`τ ∑ ∫ c dμ / μ + ∑ ∫ (a - c) b dμ / μ`, with sums over the sheets and the digits. This is the case
`e = τ θ`, `y = 0` of `add_le_localParabolicDegree`. -/
theorem mul_add_le_localParabolicDegree
    (gap : ∀ k i μ, a k i μ ≠ c k i μ → b k i μ ≠ 0 → ρ k = x ∧ b k i μ ≤ τ ∧ b k i μ ≤ μ) :
    τ * profileMass c + g.gapIntegral b ≤ con (τ • 𝐳 W) := by
  let e := τ • fun _ : κ => θ
  calc _ = profileInner c e + g.gapIntegral b + ⟪Ω, const 0⟫ := by
        rw [profileInner_smul_right, profileInner_eq_profileMass g.isSupportedIn_right]
        simp [LimitBundleFiltration.const_zero]
    _ ≤ con (red (ζ e W ∔ 0)) :=
        g.add_le_localParabolicDegree h (g.isPeriodSum.isSupportedIn_of_le le_rfl) (y := 0)
          fun k i μ ne => by simpa [e, g.isSupportedIn k (g.ne_zero ne)] using gap k i μ ne
    _ = _ := by rw [coneAdd_zero, digitPoint_smul, 𝔭.red_smul]

/-! The aim is now the fibre at `x` and full contact there. Let `a k ≠ c k` only if `ρ k = x`. Let
`W'` be a second line such that `W` is uniform modulo `p ^ m` given `W'`. -/

variable (gap : ∀ k i μ, a k i μ ≠ c k i μ → ρ k = x)
  (h' : IsLine Φ 𝔭 m V U W' ρ') (hW : UniformMod (𝔭.p ^ m) W W')
include gap h' hW

/-- Let `W`, `W'` be lines, with `W` uniform modulo `p ^ m` given `W'`, and let `a k ≠ c k` only on
sheets `k` where `W` is tangent at `x`. Let `τ < lo`, where `a ≠ c` only at `μ ≥ lo`. Write `y` and
`𝐳 W` for the reductions of `ζ a W ∔ ζ c W'` and `ζ θ W`. Then for some `ε > 0` the contact
`con (ε y ∔ τ 𝐳 W)` of the reduced curve (`localParabolicDegree` at the residue of `x`) is at least
`⟪y, τ 𝐳 W⟫ + ε ‖Ω̄‖²`. This is full contact with `y` in place of the fibre: the case `τ = 0` shows
that `y` is the fibre (`fibre_redJetCurve`), and `hasFullContactBeside` follows. -/
theorem exists_mul_add_mul_le_localParabolicDegree (lt : τ < lo) : ∃ ε : ℝ≥0, 0 < ε ∧
    ⟪red (ζ a W ∔ ζ c W'), τ • 𝐳 W⟫ + ε * ‖Ω̄‖ ^ 2 ≤
      con (ε • red (ζ a W ∔ ζ c W') ∔ τ • 𝐳 W) := by
  -- Let `a ≤ M` and `M ε + τ < lo`; take `e = b = ε a + τ θ` and `y = ζ (ε c) W'` in
  -- `add_le_localParabolicDegree`.
  obtain ⟨M, le⟩ := exists_le_smul_one a
  obtain ⟨ε, pos, room : M * ε < lo - τ⟩ := exists_pos_mul_lt (tsub_pos_of_lt lt) M
  refine ⟨ε, pos, ?_⟩
  let e := ε • a + τ • fun _ => θ
  have scaled (k) : ((ε • a) k).IsSupportedIn θ := (g.isSupportedIn k).smul ε
  have under (k) : (e k).IsSupportedIn θ :=
    (scaled k).add (g.isPeriodSum.isSupportedIn_of_le le_rfl k)
  -- On the gaps `θ = 1` and `lo ≤ μ`, so the tangency counts all of `e`.
  have low (k i μ) (ne : a k i μ ≠ c k i μ) : e k i μ ≤ μ :=
    calc (e k i μ : ℝ) = a k i μ * ε + τ := by
          simp [e, g.isSupportedIn k (g.ne_zero ne), mul_comm]
      _ ≤ M * ε + τ := by
          gcongr
          simpa using le k i μ
      _ ≤ lo := mod_cast add_le_of_le_tsub_right_of_le lt.le room.le
      _ ≤ μ := (g.gap ne).1
  -- The second line gains its product with `c`.
  have second : profileInner c (ε • c) ≤ ⟪Ω, const (ζ (ε • c) W')⟫ :=
    g.profileInner_le_inner_jetCurve h' fun k => (g.isSupportedIn_right k).smul ε
  -- For the reduced point `y` the bound is `τ ∑ ∫ a dμ / μ + ε ∑ ∫ (a² + c²) dμ / μ`, which is
  -- `⟨a, e⟩ + ⟨c, ε c⟩`.
  set y := red (ζ a W ∔ ζ c W')
  have mass : ⟪y, 𝐳 W⟫ = profileMass a := by
    simp only [y, coneAdd_comm (ζ a W)]
    exact g.isPeriodSum.inner_red_eq_profileMass hW g.isSupportedIn
  have value : ⟪y, τ • 𝐳 W⟫ + ε * ‖Ω̄‖ ^ 2 = profileInner a e + profileInner c (ε • c) := by
    rw [CatZeroCone.inner_smul_right, mass, g.norm_redJetCurve]
    simp only [e, profileInner_add_right g.compact, profileInner_smul_right,
      profileInner_eq_profileMass g.isSupportedIn, profileNorm_sq]
    simp [mul_add, add_left_comm, add_assoc]
  -- The multiple of `θ` is central, so it may be added after reduction.
  have point : red (ζ e W ∔ ζ (ε • c) W') = ε • y ∔ τ • 𝐳 W :=
    calc _ = red (ζ (ε • c) W' ∔ ζ (ε • a) W) ∔ red (ζ (τ • fun _ => θ) W) := by
          rw [coneAdd_comm, (g.isPeriodSum.isCentral τ).red_coneAdd_add hW
            dependsOnVar_digitPoint_comp scaled]
      _ = _ := by simp only [y, digitPoint_smul, ← smul_coneAdd, 𝔭.red_smul, coneAdd_comm (ζ c W')]
  rw [value, ← point]
  calc profileInner a e + profileInner c (ε • c)
    _ = profileInner c e + g.gapIntegral e + profileInner c (ε • c) := by
        simp [IsPencilProfile.gapIntegral]
    _ ≤ profileInner c e + g.gapIntegral e + ⟪Ω, const (ζ (ε • c) W')⟫ := by grw [second]
    _ ≤ con (red (ζ e W ∔ ζ (ε • c) W')) :=
        g.add_le_localParabolicDegree h under
          (gap := fun k i μ ne _ => ⟨gap k i μ ne, le_rfl, low k i μ ne⟩) _

/-- Let `a k ≠ c k` only on sheets where the line `W` is tangent at `x` (`IsLine`), with `W`
uniform modulo `p ^ m` given the line `W'`. At the residue of `x` the fibre of the reduced curve is
the reduction of `ζ a W ∔ ζ c W'`. -/
theorem fibre_redJetCurve :
    Ω̄.fibre (x.map 𝔭.toResidue) = red (ζ a W ∔ ζ c W') := by
  -- The fibre `f` and the reduced point `y` are no longer than the curve.
  set y := red (ζ a W ∔ ζ c W')
  set f := Ω̄.fibre (x.map 𝔭.toResidue)
  have short : ‖y‖ ≤ ‖Ω̄‖ := by
    have full : A.HasFullNorm (Sum.elim a c) (Φ.prod ∘ pair W W') :=
      g.isPeriodSum.hasFullNorm
        (Sum.rec g.isSupportedIn g.isSupportedIn_right) (h'.uniform.prodMk hW .rfl).swap
    rw [g.norm_redJetCurve, 𝔭.norm_red, ← full.digitPoint_prod]
    exact A.norm_digitPoint_le g.isCompactlySupported
  -- The weight `ε y` gains `ε ‖Ω̄‖²`, so `y` pairs fully with the fibre.
  obtain ⟨ε, pos, gain⟩ := g.exists_mul_add_mul_le_localParabolicDegree h gap h' hW g.lt.pos
  have seen : ε * ‖Ω̄‖ ^ 2 ≤ ε * ⟪f, y⟫ := by
    simpa [CatZeroCone.inner_smul_right] using gain.trans (localParabolicDegree_le_inner_fibre ..)
  exact eq_of_norm_le_of_sq_le_inner (Ω̄.norm_fibre_le _) short (le_of_mul_le_mul_left seen pos)

/-- **Full contact beside a weight below the gaps.** Let `a k ≠ c k` only on sheets where the line
`W` is tangent at `x` (`IsLine`), with `W` uniform modulo `p ^ m` given `W'`. For `τ < lo`
some multiple `ε u`, `ε > 0`, of the fibre `u` at the residue of `x`, added to the weight `τ 𝐳 W`,
gives a local parabolic degree of at least `⟪u, τ 𝐳 W⟫ + ε ‖Ω̄‖²`, the most that Cauchy–Schwarz
allows. -/
theorem hasFullContactBeside (lt : τ < lo) :
    Ω̄.HasFullContactBeside (x.map 𝔭.toResidue) (τ • 𝐳 W) := by
  -- The fibre is the reduction of `ζ a W ∔ ζ c W'`.
  obtain ⟨ε, pos, gain⟩ := g.exists_mul_add_mul_le_localParabolicDegree h gap h' hW lt
  exact ⟨ε, pos, by rwa [g.fibre_redJetCurve h gap h' hW]⟩

end Tangent

/-! ### First half of the swap

Over the points of `ℙ¹(𝔽_p)` lie the elements `𝐋 w = V + w U` and `𝐋 ∞ = U`. Let `π` be the class
modulo `p ^ m`, and let `𝐨` be the substitute for minus the information point of `(π U, π V)`
(`oppositeInfo`; the information point `info` has the entropy as squared norm). The weights are the
multiples of `𝐰`, which is `p (𝐳 V ∔ red 𝐨)` at `0` and `𝐳 (𝐋 v)` at the `p` other points `v`. The
map `ν` places `ℙ¹(𝔽_p)` in `ℙ¹(𝔽̄_p)`. -/

open scoped Classical

local notation "𝐋" v:max => OnePoint.elim v U fun w : ZMod 𝔭.p => V + (ZMod.val w : R) • U
local notation "π" => coordMod Φ.basis (𝔭.p ^ m)
local notation "𝐨" => oppositeInfo A (pair (π ∘ U) (π ∘ V))
local notation "ν" => primeFieldPoint 𝔭.p
local notation "𝐰" => update (fun v : OnePoint (ZMod 𝔭.p) => 𝐳 (𝐋 v))
  (OnePoint.some 0) ((𝔭.p : ℝ≥0) • (𝐳 V ∔ red 𝐨))

/-- The element over a point `v` of `ℙ¹(𝔽_p)` is a line, tangent on all sheets at the least
representative of `v`. -/
theorem isLine_elim (v) : IsLine Φ 𝔭 m V U (𝐋 v) fun _ => v.map fun w => (w.val : 𝓞 F) :=
  v.rec g.isLine_right fun w => by simpa [-ZMod.natCast_val] using g.isLine_add_smul (w.val : R)

omit g in
/-- Let `v ≠ 0` be a point of `ℙ¹(𝔽_p)`, let `𝐋 v` be `V + v U`, or `U` if `v = ∞`, and let `π` be
the class modulo `p ^ m`. Then the random pairs `(π (𝐋 v), π V)` and `(π U, π V)` determine each
other: a bijection of the values takes the second to the first. -/
theorem exists_pair_eq_equiv_comp {v} (ne : v ≠ .some 0) :
    ∃ f : _ ≃ _, pair (π ∘ 𝐋 v) (π ∘ V) = f ∘ pair (π ∘ U) (π ∘ V) := by
  -- At infinity the pairs are equal; a finite `v ≠ 0` is a unit modulo `p ^ m`.
  induction v using OnePoint.rec with
  | infty => exact ⟨.refl _, rfl⟩
  | coe w =>
  have coprime : w.val.Coprime 𝔭.p :=
    (Nat.coprime_of_lt_prime (by simpa using ne) w.val_lt 𝔭.prime_p).symm
  let unit := ZMod.unitOfCoprime _ (coprime.pow_right m)
  have residue (o) : π (V o + (w.val : R) • U o) = π (V o) + unit • π (U o) := by
    rw [Nat.cast_smul_eq_nsmul, map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (𝔭.p ^ m))]
    rfl
  -- The bijection is `(x, y) ↦ (y + w x, y)`.
  exact ⟨.prodCongrLeft fun y => (MulAction.toPerm unit).trans (.addLeft y),
    funext fun o => Prod.ext (residue o) rfl⟩

/-- At the points of `ℙ¹(𝔽_p)`, placed in `ℙ¹(𝔽̄_p)` by `ν`, put the weights `τ 𝐰`. Here `𝐰 v` is
the reduced point `𝐳 (𝐋 v)` of the member `𝐋 v` of the pencil for `v ≠ 0`, and
`𝐰 0 = p (𝐳 V ∔ red 𝐨)` is `p` times a point opposite to each of these. For every `τ ≥ 0` the
Harder–Narasimhan filtration of these weights is zero: they are semistable of slope zero. -/
theorem hnFiltration_eq_zero : hnFiltration ν (τ • 𝐰 ·) = 0 := by
  -- For `v ≠ 0` the pairs `(π (𝐋 v), π V)` all have the opposite point `𝐨`. So `𝐳 V ∔ red 𝐨` is
  -- opposite to `𝐳 (𝐋 v)`.
  have opposite (v) (ne : v ≠ .some 0) : IsOpposite (𝐳 (𝐋 v)) (𝐳 V ∔ red 𝐨) := by
    obtain ⟨f, eq⟩ := exists_pair_eq_equiv_comp (Φ := Φ) (m := m) (V := V) (U := U) ne
    have joint : Uniform (pair (π ∘ 𝐋 v) (π ∘ V)) :=
      eq ▸ g.uniform.swap.uniform_pair.comp_equiv f
    have same : 𝐨 = oppositeInfo A (pair (π ∘ 𝐋 v) (π ∘ V)) := by
      simp only [eq, oppositeInfo, Setoid.ext_iff, Setoid.ker_def, comp_apply, f.apply_eq_iff_eq]
    -- The points `𝐳` are the reduced points of the classes modulo `p ^ m`.
    have left : 𝐳 (𝐋 v) = red (info A (π ∘ 𝐋 v)) :=
      g.isPeriodSum.red_digitPoint (g.isLine_elim v).uniform
    have right : 𝐳 V ∔ red 𝐨 = red (info A (π ∘ V) ∔ 𝐨) := by
      rw [g.isPeriodSum.red_digitPoint g.uniform.fst, same, 𝔭.red_info_coneAdd joint]
    rw [left, right, same]
    exact 𝔭.isOpposite_red_info joint
  -- The weights are balanced: the weight at `0` cancels `p` times any of the `p` other weights.
  let Others := {v : OnePoint (ZMod 𝔭.p) // v ≠ .some 0}
  have : Nonempty Others := ⟨.infty, nofun⟩
  have card : Fintype.card Others = 𝔭.p := by simp [Others, OnePoint.card_eq]
  have cancel (v : Others) : τ • 𝐰 (.some 0) ∔ (Fintype.card Others : ℝ≥0) • τ • 𝐰 v = 0 :=
    calc _ = (𝔭.p * τ : ℝ≥0) • (𝐳 V ∔ red 𝐨 ∔ 𝐳 (𝐋 v.1)) := by
          rw [card, update_self, update_of_ne v.2, smul_smul, smul_smul, mul_comm, ← smul_coneAdd]
      _ = 0 := by rw [(opposite _ v.2).symm, smul_zero]
  -- Listing the point `0` first keeps the filtration, and balanced weights give a constant one.
  rw [← hnFiltration_comp_of_eq_zero _ _ (Equiv.optionSubtypeNe (.some 0)).toEmbedding (by simp)]
  exact (hnFiltration_eq_const_of_balanced _ cancel).trans const_zero

/-- Let `g` be a narrow pencil, so that `a ≠ c` only at `μ` in `(t, p t]`. Put the weights `t 𝐰` on
`ℙ¹(𝔽_p)`: `t 𝐳 (𝐋 v)` at the `p` points `v ≠ 0`, and `p t (𝐳 V ∔ red 𝐨)` at `0`, as in
`hnFiltration_eq_zero`. Then the reduced curve `Ω̄` has parabolic degree at least zero. -/
theorem parabolicDegree_nonneg : 0 ≤ parabolicDegree ν (t • 𝐰 ·) Ω̄ := by
  -- The contact is at least `t profileMass a` at each of the `p` points `v ≠ 0`, and at least the
  -- degree minus `p t profileMass a` at `0`.
  let con (v y) := localParabolicDegree (ν v) y Ω̄
  -- Each `𝐋 v` is tangent on all sheets at the point `x` over `v`. The weight `t` lies below the
  -- gaps and gains the mass of `a`.
  have spoke (v) (ne : v ≠ .some 0) : t * profileMass a ≤ con v (t • 𝐰 v) := by
    let x := v.map fun w => (w.val : 𝓞 F)
    have node : ν v = x.map 𝔭.toResidue := by
      cases v with
      | infty => rfl
      | coe w => simp [x, primeFieldPoint_coe, -ZMod.natCast_val]
    have below {k i μ} (ne : a k i μ ≠ c k i μ) : t ≤ μ := (g.gap ne).1.trans' g.lt.le
    calc t * profileMass a = t * profileMass c + g.gapIntegral (t • 1) := by
          simp [g.gapIntegral_one, NNReal.smul_def, mul_sub]
      _ ≤ localParabolicDegree (x.map 𝔭.toResidue) (t • 𝐳 (𝐋 v)) Ω̄ :=
          g.mul_add_le_localParabolicDegree (g.isLine_elim v) fun k i μ ne _ =>
            ⟨rfl, by simp [below ne]⟩
      _ = _ := by rw [update_of_ne ne, ← node]
  -- At `0` the weight `T = p t` gains the degree, and `𝐨` costs the masses of `a` and `c`.
  let T : ℝ≥0 := 𝔭.p * t
  have gain : T * profileMass c + Ω̄.degree ≤ con (.some 0) (T • 𝐳 V) := by
    grw [(g.degreeLE_red _).degree_le]
    simpa [con, T, primeFieldPoint_coe] using g.add_le_localParabolicDegree_zero
  have cost : -(profileMass a + profileMass c) ≤ ⟪Ω̄, const (red 𝐨)⟫ :=
    g.neg_le_inner_redJetCurve _
  have hub : Ω̄.degree - T * profileMass a ≤ con (.some 0) (t • 𝐰 (.some 0)) :=
    calc _ = T * profileMass c + Ω̄.degree + T * -(profileMass a + profileMass c) := by ring
      _ ≤ con (.some 0) (T • 𝐳 V) + ⟪Ω̄, const (T • red 𝐨)⟫ := by
          grw [gain, cost, const_smul, CatZeroCone.inner_smul_right]
      _ ≤ con (.some 0) (T • 𝐳 V ∔ T • red 𝐨) := localParabolicDegree_add_inner_le ..
      _ = _ := by rw [update_self, smul_smul, mul_comm, smul_coneAdd]
  -- The `p` gains `t profileMass a` make up for the loss at `0`.
  have spokes : T * profileMass a ≤ ∑ v ∈ {.some 0}ᶜ, con v (t • 𝐰 v) := by
    grw [← Finset.card_nsmul_le_sum _ _ _ fun v mem => spoke v (by simpa using mem)]
    simp [T, Finset.card_compl, OnePoint.card_eq, mul_assoc]
  rw [parabolicDegree, Fintype.sum_eq_add_sum_compl (.some 0)]
  linarith [hub, spokes]

/-- Let `q = p ^ j`. For the weights `q t 𝐰` on `ℙ¹(𝔽_p)` the pull-back of the reduced curve by
`s ↦ s ^ q` has parabolic degree at least zero. So two curves can be compared at one weight. -/
theorem parabolicDegree_pullback_nonneg :
    0 ≤ parabolicDegree ν ((𝔭.p ^ j * t) • 𝐰 ·) (Ω̄.pullback (Fr j)) := by
  -- Pull-back fixes the points of `ℙ¹(𝔽_p)` and multiplies weights and parabolic degrees by `q`.
  let q : ℝ≥0 := 𝔭.p ^ j
  calc (0 : ℝ) ≤ q * parabolicDegree ν (t • 𝐰 ·) Ω̄ :=
        mul_nonneg q.2 g.parabolicDegree_nonneg
    _ ≤ parabolicDegree ν (q • t • 𝐰 ·) (Ω̄.pullback (Fr j)) :=
        g.hasFiniteDegree_red.mul_parabolicDegree_le_pullback_pow (map_pow_primeFieldPoint j)
    _ = _ := by simp only [q, mul_smul]

section Infinity

/-! Let `W` be a line such that `U` is uniform modulo `p ^ m` given `W`. -/

variable (h : IsLine Φ 𝔭 m V U W ρ) (hU : UniformMod (𝔭.p ^ m) U W)
include h hU

/-- At infinity the fibre of the pull-back by `s ↦ s ^ p ^ j` is the reduction of
`ζ a U ∔ ζ c W`. -/
theorem fibre_pullback_infty : (Ω̄.pullback (Fr j)).fibre .infty = red (ζ a U ∔ ζ c W) := by
  simpa [fibre_pullback, RationalMap.pow_apply] using
    g.fibre_redJetCurve (x := .infty) g.isLine_right (by simp) h hU

/-- At infinity the pull-back by `s ↦ s ^ p ^ j` has full contact (`HasFullContactBeside`) beside
the weight `p ^ j t 𝐳 U`, the value there of `p ^ j t 𝐰`. -/
theorem hasFullContactBeside_pullback :
    (Ω̄.pullback (Fr j)).HasFullContactBeside (ν .infty) ((𝔭.p ^ j * t) • 𝐰 .infty) := by
  -- The curve has full contact beside `t 𝐳 U`. Frobenius fixes `∞` and scales the weight.
  have full : Ω̄.HasFullContactBeside (ν .infty) (t • 𝐳 U) :=
    g.hasFullContactBeside (x := .infty) g.isLine_right (by simp) h hU g.lt
  simpa [mul_smul] using full.pullback_pow (s' := ν .infty) rfl

omit g in
/-- **First half of the swap.** Let `U` be uniform modulo `p ^ m` given the line `W`. Take two
`NarrowPencil`s of `(V, U)`, with `a ≠ c` only at `μ` in `p ^ j (t, p t]` and `a' ≠ c'` only in
`p ^ j' (t, p t]`. Pull the reduced curves back by `s ↦ s ^ p ^ j'` and `s ↦ s ^ p ^ j`, which
multiplies parameters by these powers and so moves both intervals to `p ^ (j + j') (t, p t]`. Then
the inner product of the reduced points of `(U, W)`, the fibres at infinity, is at most that
of the pull-backs. -/
theorem inner_red_coneAdd_le_inner_pullback (g : Φ.NarrowPencil 𝔭 a c m V U θ (𝔭.p ^ j * t) lo Ω)
    (g' : Φ.NarrowPencil 𝔭 a' c' m V U θ (𝔭.p ^ j' * t) lo' Ω') :
    ⟪red (ζ a U ∔ ζ c W), red (ζ a' U ∔ ζ c' W)⟫ ≤
      ⟪Ω̄.pullback (Fr j'), Ω̄'.pullback (Fr j)⟫ := by
  -- Both pull-backs are measured against the weights `T 𝐰`, `T = p ^ (j + j') t`, which cancel.
  set η := Ω̄.pullback (Fr j')
  set η' := Ω̄'.pullback (Fr j)
  let T : ℝ≥0 := 𝔭.p ^ j' * (𝔭.p ^ j * t)
  have eq : T = 𝔭.p ^ j * (𝔭.p ^ j' * t) := mul_left_comm ..
  -- They have full contact at `∞` and parabolic degree at least zero.
  have full : η.HasFullContactBeside (ν .infty) (T • 𝐰 .infty) :=
    g.hasFullContactBeside_pullback h hU
  have full' : η'.HasFullContactBeside (ν .infty) (T • 𝐰 .infty) :=
    eq ▸ g'.hasFullContactBeside_pullback h hU
  have tight : 0 ≤ parabolicDegree ν (T • 𝐰 ·) η := g.parabolicDegree_pullback_nonneg
  have tight' : 0 ≤ parabolicDegree ν (T • 𝐰 ·) η' := eq ▸ g'.parabolicDegree_pullback_nonneg
  calc _ = ⟪η.fibre .infty, η'.fibre .infty⟫ := by
        rw [g.fibre_pullback_infty h hU, g'.fibre_pullback_infty h hU]
    _ ≤ ⟪η, η'⟫ :=
        full.inner_fibre_le_inner (z := (T • 𝐰 ·)) full' g.hnFiltration_eq_zero
          (g.hasFiniteDegree_red.pullback _) (g'.hasFiniteDegree_red.pullback _) tight tight'

end Infinity

/-! ### Second half of the swap

Let `W` be a line that is tangent on each sheet `k` at an integer `ρ k` of `F`. -/

variable {ρ : κ → 𝓞 F} (h : IsLine Φ 𝔭 m V U W (ρ ·))
include h

/-- Weights on the line `W` that bound the orders of tangency make up for the degree of the reduced
curve. Let the points of tangency `v = ρ k` have distinct residues `ϱ v`, and put the weight
`τ v 𝐳 W` at `ϱ v`. Let `a k ≠ c k` only at parameters `μ ≤ τ (ρ k)`. Then the parabolic degree of
the reduced curve is at least `(∑ τ v) ∑ ∫ c dμ / μ`. -/
theorem sum_mul_le_parabolicDegree {τ : Set.range ρ → ℝ≥0} {ϱ : _ ↪ OnePoint _}
    (residue : ∀ v, ϱ v = 𝔭.toResidue v.1)
    (gap : ∀ k i μ, a k i μ ≠ c k i μ → μ ≤ τ (Set.rangeFactorization _ k)) :
    (∑ v, τ v) * profileMass c ≤ parabolicDegree ϱ (τ · • 𝐳 W) Ω̄ := by
  -- Split the weight `μ' = min (p t) μ` into parts `b v` for the sheets with `ρ k = v`.
  set f := Set.rangeFactorization ρ
  let μ' := DigitProfile.onAllDigits (.ramp (𝔭.p * t))
  let b (v k) := if f k = v then μ' else 0
  have total : ∑ v, b v = fun _ => μ' := funext (by simp [b])
  have gains (v) : τ v * profileMass c + g.gapIntegral (b v) ≤
      localParabolicDegree (ϱ v) (τ v • 𝐳 W) Ω̄ := by
    rw [residue]
    refine g.mul_add_le_localParabolicDegree (x := v.1) h fun k i μ ne ne' => ?_
    -- Where `b v ≠ 0` the line is tangent at `v`.
    obtain rfl : f k = v := by_contra fun off => ne' (by simp [b, off])
    have tangent : OnePoint.some (ρ k) = (f k).1 := rfl
    -- There `b v ≤ μ ≤ τ v`.
    have le : b (f k) k i μ ≤ μ := by simp [b, μ', Profile.ramp, (g.pos_of_ne ne).le]
    exact ⟨tangent, mod_cast le.trans (gap k i μ ne), le⟩
  -- The parts `G (b v)` add up to `G μ'`, which bounds the degree.
  calc _ = ∑ v, (τ v * profileMass c + g.gapIntegral (b v)) - g.gapWeight (𝔭.p * t) := by
        rw [Finset.sum_add_distrib, ← map_sum, total, add_sub_cancel_right]
        simp [Finset.sum_mul]
    _ ≤ ∑ v, localParabolicDegree (ϱ v) (τ v • 𝐳 W) Ω̄ - Ω̄.degree := by
        grw [gains, (g.degreeLE_red _).degree_le, g.degree_le_gapWeight]

/-- The bound `sum_mul_le_parabolicDegree` after pull-back by `s ↦ s ^ q`, `q = p ^ j`, with a
prescribed weight at one point `s`, where a second curve will be tangent to higher orders. Let
distinct points of tangency `ρ k` of the line `W` have distinct residues, and let `s ^ q` be the
residue of `ρ k₀`. For the `k` with `ρ k = ρ k₀`, let `a k ≠ c k` only at `μ ≤ τ`. Then there are
weights `T v 𝐳 W` at points `ϱ v`, among them `q τ` at `s`, for which the pull-back has parabolic
degree at least `∑ T v` times `profileMass c = ∑ ∫ c dμ / μ`. -/
theorem exists_sum_mul_le_parabolicDegree_pullback
    (apart : Set.InjOn 𝔭.toResidue (Set.range ρ)) {k₀}
    (root : s ^ 𝔭.p ^ j = 𝔭.toResidue (ρ k₀))
    (below : ∀ k i μ, a k i μ ≠ c k i μ → ρ k = ρ k₀ → μ ≤ τ) :
    ∃ (ϱ : Set.range ρ ↪ OnePoint _) (T : _ → ℝ≥0) (v₀ : _),
      ϱ v₀ = s ∧ T v₀ = 𝔭.p ^ j * τ ∧ (∑ v, T v) * profileMass c ≤
        parabolicDegree ϱ (T · • 𝐳 W) (Ω̄.pullback (Fr j)) := by
  -- At the residues of the points of tangency take the weight `τ` for `ρ k₀`, and else the weight
  -- `p t`, which lies above all gaps.
  let f := Set.rangeFactorization ρ
  let T (v) := if v = f k₀ then τ else 𝔭.p * t
  have heavy (k i μ) (ne : a k i μ ≠ c k i μ) : μ ≤ T (f k) := by
    by_cases same : f k = f k₀
    · simpa [T, same] using below k i μ ne congr($same)
    · simpa [T, same] using (g.gap ne).2
  let residue : Set.range ρ ↪ OnePoint _ :=
    ⟨fun v => .some (𝔭.toResidue v), OnePoint.coe_injective.comp apart.injective⟩
  -- Pull-back moves the weights to the `q`-th roots `ϱ v` and multiplies them by `q`.
  let q : ℝ≥0 := 𝔭.p ^ j
  let frob := iterateFrobeniusEquiv 𝔽̄_[𝔭.p] 𝔭.p j
  let ϱ : _ ↪ OnePoint _ := residue.trans frob.symm.toEmbedding.optionMap
  have roots (v) : (ϱ v).map (· ^ 𝔭.p ^ j) = residue v :=
    congrArg OnePoint.some (frob.apply_symm_apply _)
  have point : ϱ (f k₀) = s := congrArg OnePoint.some (frob.symm_apply_eq.2 root.symm)
  refine ⟨ϱ, (q * T ·), f k₀, point, by simp [T, q], ?_⟩
  calc _ = q * ((∑ v, T v) * profileMass c) := by simp [← Finset.mul_sum, mul_assoc]
    _ ≤ q * parabolicDegree residue (T · • 𝐳 W) Ω̄ := by
        grw [g.sum_mul_le_parabolicDegree h (ϱ := residue) (fun _ => rfl) heavy]
    _ ≤ parabolicDegree ϱ (q • T · • 𝐳 W) (Ω̄.pullback (Fr j)) :=
        g.hasFiniteDegree_red.mul_parabolicDegree_le_pullback_pow roots
    _ = _ := by simp only [mul_smul]

/-- **Second half of the swap.** Let one curve touch the line `W` to low orders at `s ∈ 𝔽̄_p` and a
second one to high orders. Then their product is at most that of their fibres at infinity and at
`s`. Precisely, let each of `U`, `W` be uniform modulo `p ^ m` given the other. Let distinct points
of tangency `ρ k` of `W` have distinct residues, and let `s ^ p ^ j` and `s ^ p ^ j'` be the
residues of `ρ k₀` and of `u`. For the `k` with `ρ k = ρ k₀`, let `a k ≠ c k` only at
`μ ≤ p ^ j' τ`. Let `a' k ≠ c' k` only for sheets `k` with `ρ k = u`, and at `μ ≥ lo' > p ^ j τ`. So
after pull-back `p ^ (j + j') τ` separates the orders at `s`. Then the inner product of the
pull-backs of `Ω̄` by `s ↦ s ^ p ^ j` and of `Ω̄'` by `s ↦ s ^ p ^ j'` is at most that of the
reductions of `ζ a U ∔ ζ c W` and `ζ a' W ∔ ζ c' U`. -/
theorem inner_pullback_le_inner_red_coneAdd (g' : Φ.NarrowPencil 𝔭 a' c' m V U θ t' lo' Ω')
    (hU : UniformMod (𝔭.p ^ m) U W) (hW : UniformMod (𝔭.p ^ m) W U)
    (apart : Set.InjOn 𝔭.toResidue (Set.range ρ)) {k₀}
    (root : s ^ 𝔭.p ^ j = 𝔭.toResidue (ρ k₀)) (root' : s ^ 𝔭.p ^ j' = 𝔭.toResidue u)
    (below : ∀ k i μ, a k i μ ≠ c k i μ → ρ k = ρ k₀ → μ ≤ 𝔭.p ^ j' * τ)
    (gap : ∀ k i μ, a' k i μ ≠ c' k i μ → ρ k = u) (above : 𝔭.p ^ j * τ < lo') :
    ⟪Ω̄.pullback (Fr j), Ω̄'.pullback (Fr j')⟫ ≤
      ⟪red (ζ a U ∔ ζ c W), red (ζ a' W ∔ ζ c' U)⟫ := by
  -- Multiples of `𝐳 W`, of weight `p ^ (j + j') τ` at `s`, make up for the degree of the pull-back
  -- `η`.
  set η := Ω̄.pullback (Fr j)
  set η' := Ω̄'.pullback (Fr j')
  obtain ⟨ϱ, T, v, point : ϱ v = s, weight : T v = 𝔭.p ^ j * (𝔭.p ^ j' * τ),
      tight : (∑ v, T v) * profileMass c ≤ parabolicDegree ϱ (T · • 𝐳 W) η⟩ :=
    g.exists_sum_mul_le_parabolicDegree_pullback h (τ := 𝔭.p ^ j' * τ) apart root below
  -- The gaps of `η'` lie on sheets where the line `W` is tangent at `u`, which pulls back to `s`.
  have tangent (k i μ) (ne : a' k i μ ≠ c' k i μ) : OnePoint.some (ρ k) = u :=
    congrArg _ (gap k i μ ne)
  have node : (ϱ v).map (· ^ 𝔭.p ^ j') = (OnePoint.some u).map 𝔭.toResidue :=
    point ▸ congrArg OnePoint.some root'
  -- At `s` the weight lies below these gaps, so `η'` has full contact beside it.
  have full : η'.HasFullContactBeside (ϱ v) (T v • 𝐳 W) := by
    rw [weight, mul_left_comm, mul_smul]
    exact (g'.hasFullContactBeside h tangent g.isLine_right hW above).pullback_pow node
  have value : η.fibre .infty = red (ζ a U ∔ ζ c W) := g.fibre_pullback_infty h hU
  have value' : η'.fibre (ϱ v) = red (ζ c' U ∔ ζ a' W) := by
    rw [fibre_pullback, RationalMap.pow_apply, node,
      g'.fibre_redJetCurve h tangent g.isLine_right hW, coneAdd_comm]
  -- The product with `𝐳 W` is the mass of the weights on `W`. It is additive on the two fibres, and
  -- this relation between three points does not depend on their order.
  have mass : ⟪η.fibre .infty, 𝐳 W⟫ = profileMass c :=
    value ▸ g.isPeriodSum.inner_red_eq_profileMass hW g.isSupportedIn_right
  have splits : Splits (η'.fibre (ϱ v)) (𝐳 W) (η.fibre .infty) := by
    rw [value, value']
    exact (g.isPeriodSum.splits_red hW g.isSupportedIn_right g'.isSupportedIn).rotate
  -- So the parabolic degree of `η` is the most possible, and the upper bound applies.
  rw [← mass] at tight
  calc ⟪η, η'⟫ ≤ ⟪η.fibre .infty, η'.fibre (ϱ v)⟫ :=
        full.inner_le_inner_fibre (g.hasFiniteDegree_red.pullback _) tight splits
    _ = _ := by rw [value, value', coneAdd_comm (ζ c' U)]

end SplittingHoms.NarrowPencil

/-- Let `θ` be a period sum of `m` periods that is one where `a ≠ 0`, let `V` be uniform modulo
`p ^ m` (given any `U`), and let `c ≤ a` differ only at `μ > t`. Replace `a` by `c` at `μ ≤ lo`
(`cutBelow`). As `lo` decreases to `t`, the reduced sums with a point `y` tend to the reduction of
`ζ a V ∔ y`. -/
theorem IsPeriodSum.tendsto_red_coneAdd_cutBelow (fills : IsPeriodSum 𝔭.p m θ) {y : A}
    (full : ∀ k, (a k).IsSupportedIn θ) (hV : UniformMod (𝔭.p ^ m) V U) (le : c ≤ a)
    (gap : ∀ k i μ, a k i μ ≠ c k i μ → t < μ) :
    Tendsto (fun lo => red (ζ (cutBelow a c lo) V ∔ y)) (𝓝[>] t) (𝓝 (red (ζ a V ∔ y))) :=
  ((by fun_prop : Continuous fun x => red (x ∔ y)).tendsto _).comp
    ((fills.hasFullNorm full hV).tendsto_digitPoint_cutBelow le gap)

/-- **Swap.** Let `θ` be a period sum of `m` periods (`fills`) that is one where `a ≠ 0` or
`a' ≠ 0`, and let each of `V`, `U` be uniform modulo `p ^ m` given the other. Write `x (V, U)` for
the reduction of `ζ a V ∔ ζ c U`, where `a₀ ≥ c₀ ≥ a₁ ≥ ⋯` (`interlaced`), and `x'` for that of the
interlaced `a'`, `c'`. Let `φ` be a Frobenius permutation of the sheets (`IsFrobenius`), put
`T(k, μ) = (φ k, μ / p)`, and let `t ≥ 0`. Let `T ^ j` carry the gaps of `x`, the `(k, μ)` with
`a ≠ c`, to the period `(t, p t]`, and let `T ^ j'` carry those of `x'` there. Let the images of the
gaps of `x'` lie on the ray `μ > β` of one sheet `k₀` (`above`) and those of `x` avoid this ray
(`below`), so that the gaps lie on different orbits of `T`. Then
`⟪x (V, U), x' (V, U)⟫ ≤ ⟪x (V, U), x' (U, V)⟫`: putting the larger weights `a`, `a'` on different
variables does not lower the product. -/
theorem SplittingHoms.IsFrobenius.inner_red_coneAdd_le_swap {φ} (hφ : Φ.IsFrobenius 𝔭 φ)
    (fills : IsPeriodSum 𝔭.p m θ) (under : ∀ k, (a k).IsSupportedIn θ)
    (under' : ∀ k, (a' k).IsSupportedIn θ)
    (hV : UniformMod (𝔭.p ^ m) V U) (hU : UniformMod (𝔭.p ^ m) U V) {j j' : ℕ}
    (interlaced : ∀ k, (a k).Interlaced (c k)) (interlaced' : ∀ k, (a' k).Interlaced (c' k))
    {k₀ : κ} {β : ℝ} (below : ∀ k i μ, a k i μ ≠ c k i μ →
      μ ∈ period 𝔭.p t j ∧ ((φ ^ j) k = k₀ → μ / 𝔭.p ^ j ≤ β))
    (above : ∀ k i μ, a' k i μ ≠ c' k i μ →
      μ ∈ period 𝔭.p t j' ∧ (φ ^ j') k = k₀ ∧ β < μ / 𝔭.p ^ j') :
    ⟪red (ζ a V ∔ ζ c U), red (ζ a' V ∔ ζ c' U)⟫ ≤
      ⟪red (ζ a V ∔ ζ c U), red (ζ a' U ∔ ζ c' V)⟫ := by
  -- Let `φ ^ (j + j')` take the sheet `k₁` to `k₀`, and let `r` single out the sheet `φ ^ j' k₁`.
  obtain ⟨k₁, rfl⟩ := (φ ^ (j + j')).surjective k₀
  obtain ⟨r, apart, alone⟩ := hφ.exists_injOn ((φ ^ j') k₁)
  -- On this sheet the gaps of `x` have `μ ≤ p ^ j τ`, where `τ = max t β`.
  let τ := max t β.toNNReal
  have low (k i μ) (ne : a k i μ ≠ c k i μ) (same : Φ r k = Φ r ((φ ^ j') k₁)) :
      μ ≤ 𝔭.p ^ j * τ := by
    have le := (below k i μ ne).2 (by simp [alone k same, pow_add])
    exact (div_le_iff₀' (cast_prime_pow_pos 𝔭.p j)).1 (by simp [τ, le])
  -- The gaps of `x'` lie on the sheet `φ ^ j k₁`, above `p ^ j' τ`.
  have high (k i μ) (ne : a' k i μ ≠ c' k i μ) : k = (φ ^ j) k₁ ∧ 𝔭.p ^ j' * τ < μ := by
    obtain ⟨mem, sheet, lt⟩ := above k i μ ne
    have pos := cast_prime_pow_pos 𝔭.p j'
    have start := (lt_div_iff₀' pos).2 mem.1
    exact ⟨by simpa [add_comm j, pow_add] using sheet,
      (lt_div_iff₀' pos).1 (by simp [τ, start, lt, t.2.trans_lt start])⟩
  -- The residues of `r` on these two sheets are Frobenius powers of its residue on `k₁`.
  have root (n : ℕ) :
      𝔭.toResidue (Φ r k₁) ^ 𝔭.p ^ n = 𝔭.toResidue (Φ r ((φ ^ n) k₁)) :=
    (hφ.toResidue_hom_pow n k₁ r).symm
  -- Write `U = X + r V`. Cut `a` and `a'` at points `lo > p ^ j t` and `lo' > p ^ j' τ`, so that
  -- both pencils of `(X, V)` are narrow, and let the points decrease to these bounds.
  obtain ⟨X, rfl⟩ : ∃ X, U = X + r • V := ⟨_, (sub_add_cancel U _).symm⟩
  have uniform : UniformMod (𝔭.p ^ m) (pair X V) := by
    simpa using (hU.prodMk hV .rfl).pair_add_smul (-r)
  set U := X + r • V
  let x (lo) := red (ζ (cutBelow a c lo) V ∔ ζ c U)
  let x' (lo') (T W) := red (ζ (cutBelow a' c' lo') T ∔ ζ c' W)
  -- For the cuts, the inner product of the two curves lies between the two sides.
  have cuts {lo lo'} (lt : 𝔭.p ^ j * t < lo) (lt' : 𝔭.p ^ j' * τ < lo') :
      ⟪x lo, x' lo' V U⟫ ≤ ⟪x lo, x' lo' U V⟫ := by
    obtain ⟨Ω, g⟩ : ∃ Ω, Φ.NarrowPencil 𝔭 (cutBelow a c lo) c m X V θ (𝔭.p ^ j * t) lo Ω :=
      fills.exists_narrowPencil A under uniform interlaced (fun k i μ ne => (below k i μ ne).1.2) lt
    obtain ⟨Ω', g'⟩ :
        ∃ Ω', Φ.NarrowPencil 𝔭 (cutBelow a' c' lo') c' m X V θ (𝔭.p ^ j' * t) lo' Ω' :=
      fills.exists_narrowPencil A under' uniform interlaced' (fun k i μ ne => (above k i μ ne).1.2)
        ((mul_le_mul_right (le_max_left t _) _).trans_lt lt')
    calc ⟪x lo, x' lo' V U⟫
      _ ≤ ⟪(𝔭.redBundleFiltration Ω).pullback (.pow _ (𝔭.p ^ j')),
        (𝔭.redBundleFiltration Ω').pullback (.pow _ (𝔭.p ^ j))⟫ :=
          g.inner_red_coneAdd_le_inner_pullback (g.isLine_add_smul r) hV g'
      _ ≤ ⟪x lo, x' lo' U V⟫ :=
          g.inner_pullback_le_inner_red_coneAdd (g.isLine_add_smul r) g' hV hU apart
            (root j') (root j) (above := lt')
            (gap := fun k i μ ne => by rw [(high k i μ (lt_and_ne_of_cutBelow_ne ne).2).1])
            (below := fun k i μ ne => low k i μ (lt_and_ne_of_cutBelow_ne ne).2)
  -- The points of the cuts converge, so the inequality passes to the limit.
  have limit : Tendsto x (𝓝[>] (𝔭.p ^ j * t)) (𝓝 (red (ζ a V ∔ ζ c U))) :=
    fills.tendsto_red_coneAdd_cutBelow under hV (fun k => (interlaced k).le)
      fun k i μ ne => (below k i μ ne).1.1
  have limit' {T W} (hT : UniformMod (𝔭.p ^ m) T W) :
      Tendsto (x' · T W) (𝓝[>] (𝔭.p ^ j' * τ)) (𝓝 (red (ζ a' T ∔ ζ c' W))) :=
    fills.tendsto_red_coneAdd_cutBelow under' hT (fun k => (interlaced' k).le)
      fun k i μ ne => (high k i μ ne).2
  refine le_of_tendsto_of_tendsto
    ((limit.comp tendsto_fst).coneInner ((limit' hV).comp tendsto_snd))
    ((limit.comp tendsto_fst).coneInner ((limit' hU).comp tendsto_snd)) ?_
  filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with ⟨lo, lo'⟩ ⟨lt, lt'⟩
  exact cuts lt lt'

end FiltrationCone

