import Lib.Padic.Period.PeriodFrame
import Lib.Chevalley.Witt.Lang

/-!
# Existence of period frames

This file solves `b φ(X) = X` for a Frobenius matrix `b`; the solution plays the role of a basis of
the `ℤ_p`-lattice of Fontaine and Laffaille.
Let `H` be a minuscule Chevalley lattice: a split semisimple Lie algebra
over `ℤ` with a minuscule cocharacter `μ`. Let the prime `p` exceed `15` and a bound that depends on
`H` (`IsLargeCharacteristic`). Let the ring `O` and the valuation rings `V i` be perfectoid and
absolutely integrally closed (`IsClosedPerfectoid`). Let Fontaine's ring `A_inf` of `O` be the
product of those of the `V i`, whose tilts have fraction fields `K i`. Let `φ` be its Frobenius, `ξ`
the generator of `ker θ`, and `π = [ε] - 1 = ξ τ`. A *display* is a matrix `b = u μ(p)` with `u`
invertible over `A_inf`. A *period frame* (`IsPeriodFrame`) for the Hodge filtration is a solution
`X` over `B_dR` such that `π X` and `π X⁻¹` have entries in the crystalline period ring `Cris`, and
`μ(ξ) X` has no pole and at `ξ = 0` preserves the class of `μ`.

A display that lies in the Chevalley group of `H` (the *identity component*) over each
`W(K i)[1 / p]` has a period frame, also after the filtration is moved by a translation
`exp (ad (τ ^ 7 z))` of the flag variety, with `z` a tangent vector over `A_inf`
(`IsDisplay.exists_isPeriodFrame`). Modulo a power of `π` it is a *Wach module* `a μ(φ(ξ))`, with
`a` over `A_inf` and no Galois action. For this, Lang's theorem gives a solution, which a geometric
series then corrects.
The result is used in `New.Period.Crystalline.PeriodPoint`.

Reference: Wach, Représentations cristallines de torsion, Compositio 108, 1997; Berger, Limites de
représentations cristallines, 2004, V.2.
-/

open Matrix GeneralLinearGroup ChevalleyLattice AInf
open WittVector (frobenius)

attribute [-simp] coe_units_inv

namespace MinusculeChevalleyLattice

variable {n d p : ℕ} [Fact p.Prime] {H : MinusculeChevalleyLattice n d}

local notation "𝛍" => cocharacter (toChevalleyLattice H) (MinusculeChevalleyLattice.μ H)
local notation "μₚ" => cocharacterAtPrime p (toChevalleyLattice H) (MinusculeChevalleyLattice.μ H)

variable {O : Type} [CommRing O] [IsClosedPerfectoid p O]
  {a : GL (Fin n) (AInf p O)} {b : GL (Fin n) (Rationalization (AInf p O))}

local notation "τ" => fontaineTau p O
local notation "ξ" => fontaineXi p O
local notation "ι" => algebraMap (AInf p O) (Cris p O)
local notation "φ" => Cris.frobenius p O
local notation "π" => Cris.fontainePi p O
local notation "𝔞" => DeRhamPlus.ofAInf p O
local notation "𝔠" => DeRhamPlus.ofCris p O
local notation "𝔡" => DeRham.ofCris p O
local notation "𝔢" => algebraMap (DeRhamPlus p O) (DeRham p O)
local notation "𝔮" => Ideal.Quotient.mk (Ideal.span {π ^ 3})
local notation "𝐃" => diagonal fun i ↦ ξ ^ Int.toNat (1 - H.degree H.μ i)

/-- Period frames persist under a small change of the Frobenius matrix. Let `p > 15`, and let `u`,
`u'` be invertible matrices over `Cris` with `u' ≡ u` modulo `π ^ 3`, where `π = [ε] - 1`; the map
`𝔮` is the reduction modulo `π ^ 3`. If the display `u μ(p)` has a period frame for the standard
lattice `Crisⁿ` and the Hodge filtration, then so does `u' μ(p)`. -/
theorem IsPeriodFrame.exists_of_map_eq [Fact (15 < p)] {u u' : GL _ (Cris p O)} {X}
    (hX : H.IsPeriodFrame (u.rationalize * μₚ) 1 1 X) (near : u'.map 𝔮 = u.map 𝔮) :
    ∃ X', H.IsPeriodFrame (u'.rationalize * μₚ) 1 1 X' := by
  -- Let `u' = g u` with `g = 1 + π ^ 3 E`, and `V = π X`, `U = π X⁻¹`. In the basis `X` the matrix
  -- of `g` is `G = 1 + π U E V`.
  obtain ⟨g, rfl⟩ := mul_right_surjective u u'
  replace near : g.map 𝔮 = 1 := by simpa using near
  obtain ⟨V, U, value, inverse, -⟩ := hX.isFrobeniusImage
  have multiple : g.1 - 1 ∈ (Ideal.span {π ^ 3}).matrix _ :=
    map_mk_eq_iff.1 (by simpa using congr(($near).1))
  choose E g_eq using fun i j ↦ Ideal.mem_span_singleton.1 (multiple i j)
  let G := 1 + π • (U * of E * V)
  have conj : (g.map 𝔡 * X).1 = X * G.map 𝔡 := by
    simp [G, eq_add_of_sub_eq' (Matrix.ext g_eq : _ = π ^ 3 • of E),
      Matrix.map_add, Matrix.map_smul',
      value, inverse, add_mul, mul_add, ← mul_assoc, smul_smul, pow_succ, -smul_of]
  -- Some `w` with `θ(w) = 1` has `G φ(w) = w`. So `g u μ(p) φ` fixes `X w`.
  obtain ⟨w, fixed : G * _ = _, one⟩ := Cris.exists_mul_map_frobenius_eq (U * of E * V)
  have moved : g.map 𝔡 * X * (w.map φ).map 𝔡 = X * w.map 𝔡 := Units.ext <| by
    rw [Units.val_mul, conj, mul_assoc]
    simpa [-map_map] using congr(($fixed).map 𝔡)
  replace one : (w.map 𝔠).map (DeRhamPlus.theta p O (Rationalization O)) = 1 :=
    congr(w.map $(DeRhamPlus.theta_comp_ofCris _)).trans (by simp [one])
  refine ⟨X * w.map 𝔡, ?_, ?_⟩
  · simpa only [mul_assoc] using! mul_mem hX.noPole ⟨w.map 𝔠, by simp [one], rfl⟩
  · nth_rw 2 [← moved]
    simpa [mul_assoc] using hX.isFrobeniusImage.mul (DeRham.isFrobeniusImage_ofCris w)

/-- If `j` takes `ξ` to a unit `c`, then it takes `a⁻¹ 𝐃` to `c (μ(c) a)⁻¹`, where the diagonal
matrix `𝐃 = ξ μ(ξ)⁻¹` has entries in `A_inf`. -/
theorem map_inv_mul_diagonal {B : Type} [CommRing B] (j : AInf p O →+* B) {c : Bˣ} (hc : c = j ξ) :
    (a⁻¹.1 * 𝐃).map j = c.1 • (𝛍 c * a.map j)⁻¹.1 := by
  simp [map_diagonal_pow j hc, ← map_inv, -diagonal_map]

variable {κ : Type} {V : κ → Type} [∀ i, CommRing (V i)] [∀ i, IsClosedPerfectoid p (V i)]
  [∀ i, IsDomain (V i)] [∀ i, ValuationRing (V i)] {f : ∀ i, O →+* V i}
  (good : H.IsLargeCharacteristic (AInf p O))
  (product : Function.Bijective (RingHom.pi fun i ↦ AInf.map p (f i)))
include good product

local notation "𝐣" i:max => WittVector.map (p := p)
  (RingHom.comp (algebraMap _ (FractionRing (PreTilt (V i) p))) (PreTilt.map p (f i)))

omit good product [∀ i, ValuationRing (V i)] in
/-- The element `τ` becomes a unit in `W(K i)`, where `K i` is the fraction field of the tilt of
`V i`. -/
theorem isUnit_map_tau (i) : IsUnit ((𝐣 i) τ) := WittVector.isUnit_of_coeff_zero_ne_zero _ <| by
  simpa using! constantCoeff_tau_ne_zero (associated_map_xi (f i))

omit product in
/-- A consequence of Lang's theorem over `W(K i)`, where `K i` is the fraction field of the tilt of
the absolutely integrally closed perfectoid valuation ring `V i`. Let `A_inf` have large
characteristic for `H`: the positive integers up to `H.characteristicBound` are units. Suppose that
`𝐣 i : A_inf → W(K i)` maps `a` into the identity component. Then some `Z` in the identity component
over `W(K i)` satisfies `φ(τ Z) = a⁻¹ 𝐃 τ Z`, where the diagonal matrix `𝐃 = ξ μ(ξ)⁻¹` has entries
in `A_inf`. As `φ(τ) = ξ τ`, this is the equation `φ(Z) = (μ(ξ) a)⁻¹ Z` with its denominators
cleared. -/
theorem exists_lang_at_point {i} (inner : a.map (𝐣 i) ∈ H.identityComponent _) :
    ∃ Z ∈ H.identityComponent _,
      ((𝐣 i) τ • Z.1).map frobenius = (a⁻¹.1 * 𝐃).map (𝐣 i) * (𝐣 i) τ • Z.1 := by
  -- As `τ` is a unit and `φ(τ) = ξ τ`, also `ξ` is a unit `c`.
  set j := 𝐣 i
  have image : frobenius (j τ) = j ξ * j τ := by simp [j, WittVector.frobenius_map]
  obtain ⟨c, hc⟩ : IsUnit (j ξ) :=
    isUnit_of_mul_isUnit_left (image.subst ((isUnit_map_tau i).map WittVector.frobenius))
  -- Solve `g μ(c) a = φ(g)`, and put `Z = g⁻¹`.
  have mem : 𝛍 c * a.map j ∈ H.identityComponent _ :=
    mul_mem cocharacter_mem_classStabilizer inner
  obtain ⟨g, ⟨hg, -⟩, eq : g * (𝛍 c * a.map j) = g.map frobenius⟩ :=
    (good.map j).exists_lang (ν := 0) mem (mem_gradedAut_perp_iff.2 ⟨mem.1, by simp [degree]⟩)
  have inverse : g⁻¹.1.map frobenius = (𝛍 c * a.map j)⁻¹.1 * g⁻¹.1 := congr(($eq)⁻¹.1).symm
  refine ⟨g⁻¹, inv_mem hg, ?_⟩
  rw [Matrix.map_smul' _ _ _ (map_mul _), image, inverse, map_inv_mul_diagonal j hc,
    smul_mul_smul_comm, hc]

omit good [∀ i, IsDomain (V i)] [∀ i, ValuationRing (V i)] in
/-- If `A_inf` is the product of the rings `A_inf(V i)`, then it embeds in the product of the
`W(K i)`. -/
theorem pi_map_injective : Function.Injective (RingHom.pi fun i ↦ 𝐣 i) := fun _ _ eq ↦ product.1 <|
  funext fun i ↦ WittVector.map_injective _ (IsFractionRing.injective ..) congr($eq i)

omit good in
/-- Let `A_inf` be the product of the rings `A_inf(V i)`, and `M` a square matrix over it. Each
family of solutions `c i` of `φ(Y) = M Y` over the rings `W(K i)` is the image of one solution over
`A_inf`. -/
theorem exists_map_frobenius_eq_mul {M : Matrix (Fin n) (Fin n) _} {c : ∀ _, Matrix _ _ _}
    (solves : ∀ i, (c i).map frobenius = M.map (𝐣 i) * c i) :
    ∃ Y : Matrix _ _ _, (∀ i, Y.map (𝐣 i) = c i) ∧ Y.map frobenius = M * Y := by
  -- The equation has integral coefficients, so `c i` has entries in `A_inf(V i)`. Glue these.
  let e i := WittVector.map (p := p) (algebraMap (PreTilt (V i) p) (FractionRing (PreTilt (V i) p)))
  have integral (i k l) : ∃ y, e i y = c i k l :=
    WittVector.mem_range_of_map_frobenius_eq (fun _ _ ↦ ⟨AInf.map p (f i) _, rfl⟩) (one_mem _)
      ((solves i).trans (mul_one _).symm) k l
  choose y hy using integral
  choose Y glue using fun k l ↦ product.2 (y · k l)
  have Y_eq (i) : (of Y).map (𝐣 i) = c i :=
    Matrix.ext fun k l ↦ congr(e i ($(glue k l) i)).trans (hy i k l)
  -- The equation holds in each factor.
  have factor (i) : ((of Y).map frobenius).map (𝐣 i) = (M * of Y).map (𝐣 i) :=
    calc _ = ((of Y).map (𝐣 i)).map frobenius := Matrix.ext (by simp [WittVector.frobenius_map])
      _ = _ := by rw [Matrix.map_mul, Y_eq, solves]
  exact ⟨_, Y_eq, map_injective (pi_map_injective product) (piRingEquiv.injective (funext factor))⟩

/-- A statement of the type of Lang's theorem over `A_inf[1 / τ]`. Let `O` and the valuation rings
`V i` satisfy `IsClosedPerfectoid`, and let `A_inf` be the product of the rings `A_inf(V i)` and
have large characteristic for `H`. Suppose that the matrix `a` over `A_inf` lies in the identity
component over each `W(K i)`. Then some automorphism `Z` of `H` over `B_dR⁺` preserves the conjugacy
class of `μ` and solves `φ(Z) = (μ(ξ) a)⁻¹ Z`. Here `τ Z` and `τ Z⁻¹` come from matrices over
`Cris`, which gives `φ(Z)` its meaning (`DeRham.IsFrobeniusImage`). The maps `𝔡` and `𝔢` go from
`Cris` and `B_dR⁺` to `B_dR`. -/
theorem exists_lang_over_aInf (inner : ∀ i, a.map (𝐣 i) ∈ H.identityComponent _) :
    ∃ Z ∈ H.conjClassStabilizer _, DeRham.IsFrobeniusImage (ι τ) (Z.map 𝔢)
      ((𝛍 (DeRham.xiUnit p O) * (a.map ι).map 𝔡)⁻¹ * Z.map 𝔢) := by
  -- There are solutions `z i` over the `W(K i)`. The `τ z i` glue to some `Y`.
  choose z hz equation using fun i ↦ exists_lang_at_point good (inner i)
  obtain ⟨Y, Y_eq, solves : Y.map frobenius = a⁻¹.1 * 𝐃 * Y⟩ :=
    exists_map_frobenius_eq_mul product equation
  -- The `z i` form a matrix `U = Y / τ` over the product of the `W(K i)`, which preserves the class
  -- of `μ`. So does `Z = Y / τ` over `B_dR⁺`.
  obtain ⟨U, rfl⟩ := (GeneralLinearGroup.piEquiv _).surjective z
  let w := RingHom.pi fun i ↦ 𝐣 i
  have glued : U ∈ H.conjClassStabilizer _ :=
    mem_conjClassStabilizer_pi (good.map w) (identityComponent_le_classStabilizer <| hz ·)
  have U_eq : Y.map w = w τ • U.1 := piRingEquiv.injective (funext Y_eq)
  obtain ⟨Z, hZ, value : Y.map 𝔞 = 𝔞 τ • Z.1⟩ := exists_map_eq_smul good (pi_map_injective product)
    (Pi.isUnit_iff.2 isUnit_map_tau) glued U_eq isUnit_ofAInf_tau
  -- In `B_dR` we have `Z = Y / τ`. Its inverse is its adjoint for the Killing form.
  let j := (𝔡).comp ι
  replace value : Y.map j = j τ • (Z.map 𝔢).1 :=
    Matrix.ext fun k l ↦ by simpa [j, DeRham.ofCris] using congr(𝔢 ($value k l))
  have inverse : ((H.killing _)⁻¹ * Yᵀ * H.killing _).map j = j τ • (Z.map 𝔢)⁻¹.1 := by
    have isometry := (H.map_mem_autGroup 𝔢 hZ.1).transpose_mul_killing_mul (Z.map 𝔢).isUnit
    simp [good.inv_eq_adjoint j isometry, transpose_map, value]
  -- The equation for `Y` reads `φ(Y) = φ(τ) M⁻¹ Z` with `M = μ(ξ) a`, because `φ(τ) = ξ τ`.
  let M := 𝛍 (DeRham.xiUnit p O) * a.map j
  have uniformiser : DeRham.xiUnit p O = j ξ := by simp [j, DeRham.ofCris]
  have image : (Y.map frobenius).map j = j (frobenius τ) • (M⁻¹ * Z.map 𝔢).1 :=
    calc _ = (a⁻¹.1 * 𝐃).map j * Y.map j := by rw [solves, Matrix.map_mul]
      _ = j ξ • M⁻¹.1 * j τ • (Z.map 𝔢).1 := by
        rw [map_inv_mul_diagonal j uniformiser, value, uniformiser]
      _ = _ := by simp [smul_smul, mul_comm]
  exact ⟨Z, hZ, .map _ ι, .map _ ι, value, inverse, by simpa [j, M, Function.comp_def] using image⟩

variable [Fact (15 < p)]

/-- Period frames for the Hodge filtration. Let `p > 15`, let `O` and the valuation rings `V i`
satisfy `IsClosedPerfectoid`, and let `A_inf` be the product of the rings `A_inf(V i)` and have
large characteristic for `H`. If the matrix `a` over `A_inf` lies in the identity component over
each `W(K i)`, then the Frobenius matrix `a μ(p)` has a period frame for the standard lattice and
the Hodge filtration. -/
theorem exists_isPeriodFrame_hodge (inner : ∀ i, a.map (𝐣 i) ∈ H.identityComponent _) :
    ∃ X, H.IsPeriodFrame ((a.map ι).rationalize * μₚ) 1 1 X := by
  -- Write `φ(ξ) = p ν`. Modulo `π ^ 3` the unit `ν` of `Cris` is some `r` in `A_inf`. In `B_dR` the
  -- elements `x = ξ` and `y = φ(ξ)` are units, and `u μ(p)` is the Wach module `a' μ(y)` with
  -- `a' = a μ(r)⁻¹`.
  obtain ⟨ν, ν_eq : φ (ι ξ) = p * ν, -, r, ν_near⟩ := Cris.exists_frobenius_xi_eq p O
  let a' := a * (𝛍 r)⁻¹
  let u := a'.map ι * 𝛍 ν
  let x := DeRham.xiUnit p O
  let y := ν.map (𝔡).toMonoidHom * (IsUnit.natCast p).unit
  have display : (u.rationalize * μₚ).map (𝔡).rationalize = (a'.map ι).map 𝔡 * 𝛍 y := by
    rw [map_mul, map_rationalize_rationalize, map_cocharacterAtPrime]
    simp [u, y, map_cocharacter, mul_assoc]
  have torus : DeRham.IsFrobeniusImage (ι ξ) (𝛍 x)⁻¹ (𝛍 y)⁻¹ := isFrobeniusImage_cocharacter
    (by simp [x, DeRham.ofCris]) (by simp [y, ν_eq, mul_comm, -Cris.frobenius_algebraMap])
  -- If `φ(Z) = (μ(x) a')⁻¹ Z`, then `X = μ(x)⁻¹ Z` has `φ(X) = (a' μ(y))⁻¹ X` and the denominator
  -- `ξ τ = π`.
  obtain ⟨Z, hZ, lang⟩ := exists_lang_over_aInf (a := a') good product fun i ↦ by
    simp [a', map_cocharacter, mul_mem, inner, cocharacter_mem_classStabilizer]
  have wach : H.IsPeriodFrame (u.rationalize * μₚ) 1 1 ((𝛍 x)⁻¹ * Z.map 𝔢) := by
    refine ⟨⟨Z, map_mem_classStabilizer _ hZ, by simp [x]⟩, ?_⟩
    simpa only [map_one, inv_one, one_mul, mul_one, display, _root_.mul_inv_rev, mul_assoc,
      Cris.fontainePi, map_mul ι] using torus.mul lang
  -- As `a ≡ u` modulo `π ^ 3`, the display `a μ(p)` has one too.
  have unit : (𝛍 ν).map 𝔮 = ((𝛍 r).map ι).map 𝔮 := by
    simp only [map_cocharacter]
    exact congrArg _ (Units.ext (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ν_near)))
  have near : (a.map ι).map 𝔮 = u.map 𝔮 := by simp [u, a', unit]
  exact wach.exists_of_map_eq near

/-- Existence of period frames. Let `p > 15`, let `O` and the valuation rings `V i` satisfy
`IsClosedPerfectoid`, and let `A_inf` be the product of the rings `A_inf(V i)` and have large
characteristic for `H`. Let `b` be a display over `A_inf` that lies in the identity component over
each `W(K i)[1 / p]`, where `K i` is the fraction field of the tilt of `V i`. For each tangent
vector `z` over `A_inf`, the display `b` has a period frame for the standard lattice and the image
of the Hodge filtration under the translation `exp (ad (τ ^ 7 z))` of the flag variety. The exponent
is `7` because `p π ^ 3` divides `φ(τ) ^ 7 = π ^ 7` in `Cris`. As `θ(τ) ^ (p - 1)` divides `p` and
`14 ≤ p - 1`, the element `θ(τ) ^ 7` divides `√p`; so the theorem can be applied to the filtrations
that are congruent to the Hodge filtration modulo `√p`. -/
theorem IsDisplay.exists_isPeriodFrame (hb : H.IsDisplay p (AInf p O) b)
    (inner : ∀ i, b.map (𝐣 i).rationalize ∈ H.identityComponent (FractionRing _))
    (z : Fin d → AInf p O) :
    ∃ X, H.IsPeriodFrame (b.map (ι).rationalize) 1
      ((H.translation (τ ^ 7 • z)).map ι).rationalize X := by
  -- Let `b = a μ(p)` and `k = exp (τ ^ 7 z)`. As `φ(τ) ^ 7 = p π ^ 3 c`, in the basis `k` the
  -- display is `u' μ(p) = k⁻¹ a exp (W) μ(p)`, with `W = π ^ 3 c φ(z)`.
  obtain ⟨a, rfl⟩ := hb
  set k := H.translation (τ ^ 7 • z)
  obtain ⟨c, hc : π ^ 7 = _⟩ := Cris.mul_pow_three_dvd (p := p) (O := O)
  let W := π ^ 3 • c • φ ∘ ι ∘ z
  have image : (k.map ι).map φ = H.translation ((p : Cris p O) • W) :=
    (map_translation good ((φ).comp ι)).trans <| congrArg _ <| funext fun i ↦ by
      simpa [W, mul_assoc, Cris.fontainePi] using congr($hc * φ (ι (z i)))
  let u' := (k⁻¹ * a).map ι * H.translation W
  have display : (a.rationalize * μₚ).map (ι).rationalize =
      (k.map ι).rationalize * (u'.rationalize * μₚ) * (((k.map ι).map φ).rationalize)⁻¹ := by
    simp [u', image, mul_assoc, ← cocharacterAtPrime_mul_translation (good.map ι)]
  -- The display `k⁻¹ a μ(p)` has a period frame, as `k` and `a` lie in the identity component over
  -- each `W(K i)`.
  replace inner (i) : a.map (𝐣 i) ∈ H.identityComponent _ :=
    (map_mul_cocharacterAtPrime_mem_identityComponent_iff good).1 (inner i)
  obtain ⟨X, hodge⟩ := exists_isPeriodFrame_hodge (a := k⁻¹ * a) good product fun i ↦ by
    simp [k, map_translation good, mul_mem, inner, translation_mem_classStabilizer]
  -- As `W ≡ 0` modulo `π ^ 3`, the display `u' μ(p)` has one too.
  have zero : 𝔮 ∘ W = 0 := funext (by simp [W, -map_pow])
  have near : u'.map 𝔮 = ((k⁻¹ * a).map ι).map 𝔮 := by
    simp [u', map_translation (good.map ι), zero]
  obtain ⟨X', frame : H.IsPeriodFrame (u'.rationalize * μₚ) 1 1 X'⟩ := hodge.exists_of_map_eq near
  -- Return to the given basis, which spans the same lattice.
  rw [display]
  exact ⟨_, by simpa using (frame.smul (k.map ι).rationalize).mul_rationalize (k.map ι)⁻¹⟩

end MinusculeChevalleyLattice
