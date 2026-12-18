import Lib.Padic.Ring.Frobenius
import Lib.Padic.Display.GrothendieckMessing

/-!
# Frobenius structures and the isocrystal of a point

This file attaches an isocrystal to each `p`-adic point of a flat bundle with Frobenius. The ring
`R`, with `p`-adic completion `R̂`, carries a Hodge chart: étale coordinates and a flat bundle of
Lie algebras with a Hodge filtration. A `FrobeniusStructure` is a lift `R → R̂` of Frobenius with a
flat isomorphism `Φ = U μ(p)` from the pulled back bundle to the bundle, where `U` is invertible
over `R̂` and `μ` is the Hodge cocharacter. With the filtration and the connection of the chart,
which satisfy Griffiths transversality, these are the data of a Fontaine–Laffaille module on `R̂` in
the sense of Faltings (`MF^∇`), with a Lie bracket. The weights are `-1`, `0`, `1`; a Tate twist
moves them to `0`, `1`, `2`, in the usual range `[0, p - 2]`.

A *framed point* `y` is a map from `R` to a `p`-adic ring `A` with a trivialisation of the fibre
over `F = A[1 / p]`. For a Frobenius lift `φ` of `A`, the image of `y` under Frobenius is *parallel*
(joined by parallel transport) to `b φ(y)` for a unique matrix `b`, the *isocrystal* of `y`. In a
basis adapted to the lattice and the Hodge filtration, `b` is a *display* `u μ(p)`, with `u`
invertible over `A` (`FrobeniusStructure.isDisplay_isocrystal`), and keeps the bracket
(`FrobeniusStructure.isocrystal_mem_autGroup`). Conversely, if `A / p` is reduced, being a display
determines the Hodge filtration modulo `p` (`FrobeniusStructure.isStandardIn_of_isDisplay`).
`Lib.Padic.Display.Extension` constructs Frobenius structures over `R̂`.

Reference: Bakker, Shankar, Tsimerman, Integral canonical models of exceptional Shimura varieties,
2024, §3.1.1, Def. 3.2 (after Faltings, Crystalline cohomology and p-adic Galois representations,
1989), Prop. 7.7.
-/

open Matrix hiding of

noncomputable section

variable {n dim : ℕ} {H : MinusculeChevalleyLattice n dim} {p : ℕ} [Fact p.Prime]
    {R A F B E : Type}
  [CommRing R] [CommRing A] [IsPadicRing p A] [CommRing B] [IsPadicRing p B]
  [CommRing F] [Algebra A F] [Algebra ℚ F] [IsRationalization A F]
  [CommRing E] [Algebra B E] [Algebra ℚ E] [IsRationalization B E]

namespace MinusculeChevalleyLattice.Chart

open ChevalleyLattice FlatChart

/-! ### The image of a point -/

variable {a : H.Chart p R}

variable (a) in
/-- A Frobenius structure on the bundle of the chart `a`, over a ring `S` with a map `f : R → S`: a
lift of Frobenius with a flat, strongly divisible isomorphism `Φ` of Lie algebras from the bundle
pulled back along the lift to that pulled back along `f`, as on a Fontaine–Laffaille module. Strong
divisibility means that `Φ` maps the lattice `∑ p ^ (-i) Fⁱ` onto the second bundle. The main case
is `S = R̂`. The model is the crystalline Frobenius of a family of `p`-divisible groups, on
endomorphisms. -/
structure FrobeniusStructure {S : Type} [CommRing S] (f : R →+* S) where
  /-- The lift of Frobenius `R → S` and its matrix `Φ` over `S ⊗ ℚ`. -/
  frob : Framed n R S
  /-- `Φ` keeps the brackets. -/
  bracket_eq : a.bracket frob = a.bracket ⟨f, 1⟩
  /-- Strong divisibility: `Φ = U μ(p)` with `U` invertible over `S`, so the vectors
  `Φ e_j / p ^ deg j` are a basis. -/
  isDisplay : H.IsDisplay p S frob.h
  /-- Modulo `p` the lift is the `p`-th power of `f`. -/
  dvd_sub_pow (r) : ↑p ∣ frob.x r - f r ^ p
  /-- `Φ` is flat: it respects the connections, so commutes with parallel transport. -/
  isHorizontal : a.IsHorizontal a.toFlatChart f frob

namespace FrobeniusStructure

variable (Fr : a.FrobeniusStructure (algebraMap R (PadicCompletion p R)))

/-- The image of a framed point under Frobenius: extend the point to `R̂` and compose it with the
lift of Frobenius, and multiply the frame by the value of `Φ` at the point. -/
def image (y : Framed n R A) : Framed n R A := y.h • Fr.frob.map (y.x.extendToCompletion p)

variable {Fr} {φ : A →+* A} {ψ : B →+* B} {y y' : Framed n R A} {b b' f g : GL (Fin n) F}

@[simp] theorem image_smul : Fr.image (g • y) = g • Fr.image y := mul_smul ..

@[simp] theorem map_image (π : A →+* B) : (Fr.image y).map π = Fr.image (y.map π) := by
  simp [image, RingHom.comp_extendToCompletion]

variable (Fr y) in
/-- Modulo `p` the image of a point under Frobenius is its `p`-th power. -/
theorem dvd_image_sub (r : R) : ↑p ∣ (Fr.image y).x r - y.x r ^ p := by
  simpa [image] using map_dvd (y.x.extendToCompletion p) (Fr.dvd_sub_pow r)

/-- If two points are parallel modulo an ideal `J` with nilpotent divided powers, their images under
Frobenius are parallel modulo `p`. -/
theorem isParallelTransport_image {J : Ideal A} [NilpotentDividedPowers p J]
    (h : a.IsParallelTransport y y' J) :
    a.IsParallelTransport (Fr.image y) (Fr.image y') := by
  -- Frobenius is horizontal, so the images are parallel modulo `J`.
  obtain ⟨ℓ, eq, moved⟩ :=
    Fr.isHorizontal.exists_isParallelTransport h y.x.extendToCompletion_comp_algebraMap
  obtain rfl : ℓ = y'.x.extendToCompletion p := PadicCompletion.ringHom_ext (by simp [eq])
  -- They are congruent modulo `p`, as `p`-th powers are.
  have powers (r) : ↑p ∣ y'.x r ^ p - y.x r ^ p := by
    have small : ↑p ∣ (y'.x r - y.x r) ^ p := Ideal.mem_span_singleton.1 <|
      ConvergentDividedPowers.pow_le_span (Ideal.pow_mem_pow (h.eqModIdeal r) p)
    simpa using (Fact.out : p.Prime).dvd_add_pow_sub_pow_of_dvd _ (y.x r) small (dvd_mul_right ..)
  have congr (r) : ↑p ∣ (Fr.image y').x r - (Fr.image y).x r := by
    simpa using ((Fr.dvd_image_sub y' r).add (powers r)).sub (Fr.dvd_image_sub y r)
  exact moved.of_sub_mem fun _ ↦ Ideal.mem_span_singleton.2 (congr _)

/-- **Parallel transport keeps the matrix of Frobenius.** Let `y` and `y'` be parallel modulo an
ideal with nilpotent divided powers, and let their images be parallel to `b φ(y)` and `b' φ(y')`,
for a ring endomorphism `φ`. Then `b' = b`. -/
theorem eq_of_isParallelTransport_image {J : Ideal A} [NilpotentDividedPowers p J]
    (h : a.IsParallelTransport y y' J) (hb : a.IsParallelTransport (Fr.image y) (b • y.map φ))
    (hb' : a.IsParallelTransport (Fr.image y') (b' • y'.map φ)) : b' = b := by
  -- Through the images `b φ(y)` is parallel to `b' φ(y')`, and by base change to `b φ(y')`.
  have through : a.IsParallelTransport (b • y.map φ) (b' • y'.map φ) :=
    hb.of_left ((isParallelTransport_image h).trans hb')
  have direct : a.IsParallelTransport (b • y.map φ) (b • y'.map φ) (J.map φ) :=
    (h.map_of_le J.le_comap_map).smul
  simpa using congr($(through.unique direct).h).symm

/-- A point and its image have the same bracket. -/
theorem bracket_image : a.bracket (Fr.image y) = a.bracket y := by
  have value := congr(($(Fr.bracket_eq)).map (y.x.extendToCompletion p).rationalize)
  rw [← bracket_map, ← bracket_map] at value
  simpa [image, bracket, mul_smul] using value

/-! ### The isocrystal of a point -/

variable (Fr φ y) in
/-- The isocrystal of a framed point `y`: the matrix `b` over `F` such that the image of `y` under
Frobenius is parallel to `b φ(y)`. It exists if `φ` is a Frobenius lift
(`isParallelTransport_isocrystal`). It is the matrix of Frobenius on the fibre at `y`, as on a
rational Dieudonné module. -/
def isocrystal : GL (Fin n) F := a.transport (Fr.image y) (y.map φ)

theorem isocrystal_eq (h : a.IsParallelTransport (Fr.image y) (b • y.map φ)) :
    Fr.isocrystal φ y = b :=
  h.transport_eq

variable (hφ : φ.IsFrobeniusLift p)
include hφ

/-- The image of `y` is parallel to `b φ(y)` for the isocrystal `b`. -/
theorem isParallelTransport_isocrystal (y : Framed n R A) :
    a.IsParallelTransport (Fr.image y) (Fr.isocrystal φ y • y.map φ) :=
  a.isParallelTransport_transport fun r ↦ by
    simpa [Ideal.mem_span_singleton] using (hφ (y.x r)).sub (Fr.dvd_image_sub y r)

/-- A change of frame by `g` replaces the isocrystal `b` by `g b φ(g)⁻¹`. -/
theorem isocrystal_smul : Fr.isocrystal φ (g • y) =
    g * Fr.isocrystal φ y * (g.map φ.rationalize)⁻¹ :=
  isocrystal_eq
    (by simpa [mul_smul] using (isParallelTransport_isocrystal (Fr := Fr) hφ y).smul (g := g))

section

variable {π : A →+* B} (comm : ψ.comp π = π.comp φ)
include comm

/-- If `π` intertwines the Frobenius lift `φ` with `ψ`, the image of `π(y)` is parallel to
`π(b) ψ(π(y))` for the isocrystal `b` of `y`. -/
theorem isParallelTransport_map_isocrystal : a.IsParallelTransport (Fr.image (y.map π))
    ((Fr.isocrystal φ y).map π.rationalize • (y.map π).map ψ) := by
  simpa [comm] using (isParallelTransport_isocrystal hφ y).map π

/-- The isocrystal commutes with a ring map `π` that intertwines the Frobenius lift `φ` with `ψ`. -/
theorem map_isocrystal : (Fr.isocrystal φ y).map π.rationalize = Fr.isocrystal ψ (y.map π) :=
  (isocrystal_eq (isParallelTransport_map_isocrystal hφ comm)).symm

/-- **Parallel transport intertwines isocrystals.** Let `π` intertwine the Frobenius lift `φ` with
`ψ`, and let `π(y)` be parallel to `g π(y')` modulo an ideal with nilpotent divided powers. Then
`g b' = b ψ(g)`. -/
theorem mul_map_isocrystal {J : Ideal B} [NilpotentDividedPowers p J] {g : GL (Fin n) E}
    (h : a.IsParallelTransport (y.map π) (g • y'.map π) J) :
    g * (Fr.isocrystal φ y').map π.rationalize =
      (Fr.isocrystal φ y).map π.rationalize * g.map ψ.rationalize := by
  -- Both `b` and `g b' ψ(g)⁻¹` are matrices of Frobenius at parallel points, so they agree.
  set b' := (Fr.isocrystal φ y').map π.rationalize
  have moved : a.IsParallelTransport (Fr.image (g • y'.map π))
      ((g * b' * (g.map ψ.rationalize)⁻¹) • (g • y'.map π).map ψ) := by
    simpa [mul_smul] using (isParallelTransport_map_isocrystal hφ comm).smul
  exact eq_mul_of_mul_inv_eq
    (eq_of_isParallelTransport_image h (isParallelTransport_map_isocrystal hφ comm) moved)

end

/-- Two framed points that are parallel modulo `p` have the same isocrystal. -/
theorem isocrystal_eq_of_isParallelTransport (h : a.IsParallelTransport y y') :
    Fr.isocrystal φ y' = Fr.isocrystal φ y :=
  eq_of_isParallelTransport_image h (isParallelTransport_isocrystal hφ y)
    (isParallelTransport_isocrystal hφ y')

/-- If `y` is standard in `f` and has the isocrystal `b`, its image is standard in `b φ(f)`. -/
theorem isStandardIn_image (h : a.IsStandardIn y f) :
    a.IsStandardIn (Fr.image y) (Fr.isocrystal φ y * f.map φ.rationalize) :=
  IsStandardIn.of_isParallelTransport ((h.map φ.span_natCast_le_comap).smul _)
    (isParallelTransport_isocrystal hφ y).symm

/-- **Frobenius keeps the bracket.** If `y` is standard in `f` and has the isocrystal `b`, then
`f⁻¹ b φ(f)` is an automorphism of `𝔤_F`. -/
theorem isocrystal_mem_autGroup (h : a.IsStandardIn y f) :
    f⁻¹ * Fr.isocrystal φ y * f.map φ.rationalize ∈ H.autGroup F := by
  -- The image of `y` is standard in `b φ(f)`, and has the bracket of `y`.
  rw [mul_assoc, (isStandardIn_image hφ h).inv_mul_mem_autGroup_iff, bracket_image, h.smul_table]

/-- **A criterion for displays.** Let `b` be the matrix of Frobenius at `y` (`isocrystal`). Let the
frame `f` identify `Aⁿ` with the lattice of the fibre, by the matrix `g` over `A`. Then
`f⁻¹ b φ(f)` is a display if and only if `p ^ d` divides the entries of `φ(g)` that lower the degree
by `d > 0`. -/
theorem isDisplay_iff {g : GL (Fin n) A} (eq : g.rationalize = y.h⁻¹ * f) :
    H.IsDisplay p A (f⁻¹ * Fr.isocrystal φ y * f.map φ.rationalize) ↔
      ∀ i j, H.degree H.μ i < H.degree H.μ j →
        (p : A) ^ (H.degree H.μ j - H.degree H.μ i).toNat ∣ φ (g.1 i j) := by
  -- In the basis `f` the image of `y` has a frame `g⁻¹ U μ(p)`, a display. So the frame of its
  -- transport `b φ(y)` is a display too.
  obtain ⟨U, U_eq⟩ := Fr.isDisplay
  have display : H.IsDisplay p A (f⁻¹ • Fr.isocrystal φ y • y.map φ).h :=
    isDisplay_of_isParallelTransport ((isParallelTransport_isocrystal hφ y).symm.smul (g := f⁻¹))
      ⟨g⁻¹ * U.map (y.x.extendToCompletion p), by simp [image, U_eq, eq, mul_assoc]⟩
  -- The matrix `f⁻¹ b φ(f)` is this frame times `φ(g)`.
  have factor : f⁻¹ * Fr.isocrystal φ y * f.map φ.rationalize =
      (f⁻¹ • Fr.isocrystal φ y • y.map φ).h * (g.map φ).rationalize := by
    simp [← g.map_rationalize_rationalize, eq, mul_assoc]
  rw [factor]
  exact display.mul_iff

/-- **The isocrystal is a display.** Let the frame `f` identify `𝔤_A` with the fibre at `y` and give
its Hodge filtration modulo `p` (`IsStandardIn`), and let `b` be the matrix of Frobenius at `y`.
Then `f⁻¹ b φ(f)` is a display: strong divisibility passes to the fibre. -/
theorem isDisplay_isocrystal (h : a.IsStandardIn y f) :
    H.IsDisplay p A (f⁻¹ * Fr.isocrystal φ y * f.map φ.rationalize) := by
  -- Transport `y` to a point `z` with the same isocrystal at which `f = z.h g` has `g` triangular.
  obtain ⟨z, moved, exact⟩ := h.exists_isParallelTransport
  obtain ⟨g, upper, eq⟩ := exact.mem
  rw [← isocrystal_eq_of_isParallelTransport hφ moved, isDisplay_iff hφ eq]
  intro i j lt
  simp [show g.1 i j = 0 from upper i j lt]

/-- **The crystal determines the Hodge filtration modulo `p`.** Let `A / p` be reduced, and let `y`
have the isocrystal `b` and the lattice `f 𝔤_A`, the image of the split Lie algebra. If `f⁻¹ b φ(f)`
is a display, then `y` is standard in the frame `f`: modulo `p` its Hodge filtration is the image
under `f` of the filtration of the cocharacter `μ`. The model: modulo `p`, the Hodge filtration of a
Dieudonné module is the kernel of Frobenius. -/
theorem isStandardIn_of_isDisplay [IsReduced (A ⧸ Ideal.span {(p : A)})]
    (lattice : a.IsStandardIn y f ⊤)
    (display : H.IsDisplay p A (f⁻¹ * Fr.isocrystal φ y * f.map φ.rationalize)) :
    a.IsStandardIn y f := by
  -- Let `g` be the isomorphism to the fibre. Then `φ(g)` is triangular modulo `p`.
  obtain ⟨g, -, eq⟩ := lattice.mem
  refine ⟨lattice.smul_table, g, fun i j lt ↦ ?_, eq⟩
  have twist : ↑p ∣ φ (g.1 i j) :=
    (dvd_pow_self _ (by omega)).trans ((isDisplay_iff hφ eq).1 display i j lt)
  -- Modulo `p` its entries are the `p`-th powers of those of `g`, and `A / p` is reduced.
  have power : ↑p ∣ g.1 i j ^ p := (dvd_sub_right twist).1 (hφ _)
  exact (Ideal.isRadical_iff_quotient_reduced _).2 ‹_› ⟨p, Ideal.mem_span_singleton.2 power⟩

end FrobeniusStructure

end MinusculeChevalleyLattice.Chart
