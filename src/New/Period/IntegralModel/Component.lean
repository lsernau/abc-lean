import New.Shimura.CanonicalTower.LevelDetection
import Lib.Hermitian.Datum.Faithful
import Lib.Lie.Root.SplitElement
import Lib.Polynomial.Norm.Growth
import Lib.NumberField.Discriminant.SmallField
import Lib.Optimal.PilaZannier.LargeOrbits
import Lib.Optimal.Complexity.Small
import New.Shimura.GaloisOrbit.SmallSlice
import Lib.Automorphic.BailyBorel.EtaleLocus
import Lib.Optimal.FormModel.Rigidity
import Lib.Automorphic.Tower.Canonical
import Lib.Padic.Place.Decomposition
import Lib.Hermitian.Automorphism.CocharacterConjugacy
import New.Period.IntegralModel.GoodPrimes.Small
import Lib.Hermitian.IntegralModel.GoodReduction
import Lib.Hermitian.IntegralModel.Point
import New.Period.AlgebraicPoint.InnerMarking

/-!
# Local components of symmetries of the tower

This file describes which `p`-adic matrices occur as components of symmetries of a Shimura tower.
`T` is the canonical tower of congruence covers for a Lie algebra `𝔤` over `ℤ`, over a lowest model
of level `M`. A *symmetry* is an automorphism of its ring of forms, with an adelic matrix whose
*component* at a prime `q` lies in `Aut(𝔤 ⊗ ℚ_q)`. It has the *lowest level* at `q` if that
component is integral and `1` modulo `M`; *deck maps* have it at all `q`. At a large prime `p` a
*frame* (`SplitFrame`) identifies `𝔤 ⊗ ℤ_p` with a split form, and the Hodge cocharacter of the base
point with a cocharacter `μ`. `G` is the stabiliser of the conjugacy class of `μ`
(`conjClassStabilizer`). A *split prime* (`SplitPrime`) has good reduction, a frame, and further
data that imitate a CM base point, among them a Hecke map for each cocharacter (`torusHecke`).
Main results, all known: in a frame symmetries have components in `G(ℚ_p)`
(`SplitFrame.localComponent_mem_conjClassStabilizer`), and at a split prime these fill `G(ℚ_p)` up
to integral elements that centralise `μ` (`SplitPrime.exists_inv_mul_localComponent_mem_levi`). The
tool is strong approximation for *elementary* automorphisms, the products of exponentials of
nilpotent elements. Detection of the level (`DetectsLevel`) shows that a component whose
commutators all have the lowest level is `1` (`component_eq_one_of_forall_commutator`). The files
on Frobenius and on displays use these results; the latter also in the form that the symmetries of
lowest level at a split prime `p` meet every
coset of `T.K` in the prime-to-`p` Hecke group (`SplitPrime.exists_mul_away_mem_K`).

The folder `IntegralModel` is read in the order `GoodPrimes.Small`, this file, `Different`, the rest
of `GoodPrimes` (main theorem in its `Main`), `EtaleTower`, `Frobenius`, `Norm`, `PrimeToPHecke`.
-/

open Filter Matrix MulAction

noncomputable section

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} [T.IsCanonical]
  {p : ℕ} [Fact p.Prime] {v : PadicPlace p} {ψ κ : T.Symmetry} {x : D.domain} {s : ℂˣ}
  {g : D.rationalGroup} {τ : ℂ ≃+* ℂ}

/-! ### Detection of the level -/

/-- Suppose that the `q`-adic matrix of the commutator `χ⁻¹ ψ⁻¹ χ ψ` is integral and `1` modulo `M`
for all symmetries `χ` that are trivial at the primes other than `q`. Then the `q`-adic matrix of
`ψ` is `1`, since such `χ` detect all factors `q ^ j` of the level. -/
theorem component_eq_one_of_forall_commutator (q : ℕ) [Fact q.Prime]
    (level : ∀ χ : T.Symmetry, χ.away q = 1 → χ⁻¹ * ψ⁻¹ * χ * ψ ∈ T.integralGroup q) :
    Symmetry.component q ψ = 1 := by
  -- Show that the component of `ψ⁻¹` is `1` modulo `M q ^ j` for all `j`, by `DetectsLevel`.
  rw [← inv_eq_one, ← map_inv]
  refine eq_one_of_forall_mem_padicCongruenceSubgroup (M := T.M) fun j ↦ ?_
  obtain ⟨N, -, detects⟩ : ∃ N, D.DetectsLevel (q ^ j) N :=
    ‹T.IsCanonical›.exists_detectsLevel (q ^ j) (NeZero.pos _)
  refine detects q T.M _ (ψ⁻¹.component_mem_autGroup q) fun g mem _ ↦ ?_
  let χ : T.Symmetry := .adelicHecke ⟨_, mem⟩
  have component : χ.component q = g := FiniteAdele.localPart_placeAt
  simpa only [map_mul, map_inv, inv_inv, component] using Subgroup.mem_comap.1
    (level χ (Symmetry.away_eq_one_iff.2 FiniteAdele.localPart_placeAt_of_ne))

/-! ### Components in a split frame -/

variable (v g) in
/-- Embed `ℚ_p` in `ℂ` by `v`. The component at `p` of the Hecke map of `g` becomes `g`. -/
theorem Symmetry.map_component_hecke :
    (component p (hecke T g)).map v.ofPadic = g.1.map (Rat.castHom ℂ) :=
  Units.ext (map_ratCast_map ..)

variable (v) in
/-- **Deck maps are inner.** Embed `ℚ_p` in `ℂ` by `v`. The component at `p` of a deck map becomes a
product of exponentials of nilpotent elements of `𝔤_ℂ`, since a deck map is a marking. -/
theorem map_component_mem_elementaryGroup (deck : κ ∈ T.deckGroup) :
    (κ.component p).map v.ofPadic ∈ D.elementaryGroup ⊤ := by
  obtain ⟨_, _, ⟨_, _⟩, marking, rfl⟩ := exists_marking_of_mem_deckGroup deck
  exact marking.actionAt_mem_elementaryGroup v

variable (v ψ) in
/-- Embed `ℚ_p` in `ℂ` by `v`. The component at `p` of a symmetry moves the Hodge cocharacter of the
base point to a conjugate under the elementary automorphisms of `𝔤_ℂ`. -/
theorem Symmetry.mulVec_hodgeCocharacter_mem_orbit :
    ((ψ.component p).map v.ofPadic).1 *ᵥ hodgeCocharacter D.base ∈
      orbit (D.elementaryGroup (R := ℂ) ⊤) (hodgeCocharacter D.base) := by
  -- It is a deck map `κ`, which is inner, times a Hecke map `g`, which preserves the domain.
  obtain ⟨κ, deck, g, rfl⟩ := ψ.exists_eq_deckGroup_mul_hecke
  have moves : (g.1.map (Rat.castHom ℂ)).1 *ᵥ hodgeCocharacter D.base =
      hodgeCocharacter (g.1 • D.base) := (comp_hodgeCocharacter_mulVec (.refl ℂ) ..).symm
  -- So `g` moves the cocharacter to a conjugate, and `κ` keeps the orbit.
  rw [map_mul, map_mul, Units.val_mul, ← mulVec_mulVec, map_component_hecke, moves]
  exact mem_orbit_of_mem_orbit (⟨_, map_component_mem_elementaryGroup v deck⟩ : D.elementaryGroup ⊤)
    (hodgeCocharacter_mem_orbit D.base_mem_domain (g.2.mapsTo D.base_mem_domain))

namespace SplitFrame

variable (e : T.SplitFrame v)

theorem localComponent_apply (ψ : T.Symmetry) : e.localComponent ψ =
    e.splitIso.rationalize * Symmetry.component p ψ * e.splitIso.rationalize⁻¹ := rfl

omit [T.IsCanonical] in
/-- The inverse of the frame commutes with the brackets. -/
theorem isHom_inv : e.IsHom D.toLieLattice e.splitIso.rationalize⁻¹.1 :=
  (e.isHom.map _).of_mul_eq_one e.splitIso.rationalize.mul_inv

variable (ψ) in
/-- **Symmetries stabilise the class of `μ`.** The `p`-adic matrix of a symmetry on the split form
lies in the stabiliser `G(ℚ_p)` of the conjugacy class of `μ`. -/
theorem localComponent_mem_conjClassStabilizer :
    e.localComponent ψ ∈ e.conjClassStabilizer ℚ_[p] := by
  -- The frame `E` takes the Hodge cocharacter to `μ` and intertwines the two complex matrices.
  let E := e.splitIso.rationalize.map v.ofPadic
  have intertwines :
      (e.localComponent ψ).map v.ofPadic * E = E * (Symmetry.component p ψ).map v.ofPadic := by
    simp [E, localComponent_apply]
  have aut : e.localComponent ψ ∈ e.autGroup ℚ_[p] :=
    ((e.isHom.map _).mul (ψ.component_mem_autGroup p)).mul e.isHom_inv
  refine e.isLargeCharacteristic_of_charZero.mem_classStabilizer_of_map
    v.ofPadic.injective (MinusculeChevalleyLattice.mem_conjClassStabilizer_iff.2 ⟨aut.map _, ?_⟩)
  rw [← e.mulVec_hodgeCocharacter, mulVec_mulVec, ← Units.val_mul, intertwines, Units.val_mul,
    ← mulVec_mulVec]
  exact ((e.isHom.map _).map _).mulVec_mem_orbit D.isKilling
    (ψ.mulVec_hodgeCocharacter_mem_orbit v) le_top

/-- **Strong approximation.** Each elementary automorphism of the split form over `ℚ_p` is the
`p`-adic matrix of a symmetry that is `1` at the other primes. -/
theorem exists_localComponent_eq {u : GL (Fin n) ℚ_[p]} (hu : u ∈ e.elementaryGroup ⊤) :
    ∃ χ : T.Symmetry, χ.away p = 1 ∧ e.localComponent χ = u := by
  -- In the basis of `𝔤` it is an elementary map `a`. Placed at `p`, this is a limit of rational
  -- maps.
  let E := e.splitIso.rationalize
  obtain ⟨a, ha, eq : (a * E⁻¹).1 = (E⁻¹ * u).1⟩ :=
    e.isHom_inv.exists_mem_elementaryGroup e.isKilling hu
  let χ : T.Symmetry := .adelicHecke
    ⟨_, T.isFaithful.strong_approximation (D.elementaryGroup_mono le_top ha)⟩
  have component : χ.component p = a := FiniteAdele.localPart_placeAt
  exact ⟨χ, Symmetry.away_eq_one_iff.2 FiniteAdele.localPart_placeAt_of_ne,
    by rw [localComponent_apply, component, mul_assoc, Units.ext eq, mul_inv_cancel_left]⟩

/-- Let `P` be the inverse of the frame matrix, embedded in `ℂ` by `v`, so that its columns are the
Chevalley basis of the split form. Let the rational automorphism `g` be `P diag(d) P⁻¹` with
`|d i| = |p| ^ ⟨i, ν⟩`, for the `p`-adic absolute value of `v` and the pairing (`degree`) of the
`i`-th weight with a cocharacter `ν`. Then in the frame the component of `g` at `p` is `ν(p)` times
an element of `G(ℤ_p)` in the Levi subgroup of `μ`. -/
theorem inv_mul_localComponent_hecke_mem {P : GL (Fin n) ℂ} {d : Fin n → ℂ} {ν}
    (frame : (e.splitIso.map (algebraMap ℤ_[p] ℚ_[p])).map v.ofPadic = P⁻¹)
    (eq : g.1.1.map (↑) = conjDiagonal P d)
    (size : ∀ i, v.abs (d i) = v.abs p ^ e.degree ν i) :
    (e.cocharacterAtPrime p ν)⁻¹ * e.localComponent (.hecke T g) ∈ e.padicIntegralLevi p := by
  -- In the frame the component `t` is a diagonal automorphism with the entries `d i`.
  set t := e.localComponent (.hecke T g)
  have diagonal : (t.map v.ofPadic).1 = diagonal d := by
    have rational : (Symmetry.component p (.hecke T g)).1.map v.ofPadic = conjDiagonal P d :=
      (map_ratCast_map ..).trans eq
    simp [t, localComponent_apply, frame, rational, conjDiagonal_apply, mul_assoc, -coe_units_inv]
  have entry (i j) : v.ofPadic (t.1 i j) = Matrix.diagonal d i j := congr($diagonal i j)
  have graded : t ∈ e.levi ℚ_[p] e.μ :=
      ⟨(e.localComponent_mem_conjClassStabilizer _).1, fun i j ne ↦ by
    have off : i ≠ j := fun same ↦ by simp [same] at ne
    simpa [off] using entry i j⟩
  -- So the quotient lies in the Levi subgroup, and its entries are units or zero.
  have levi : (e.cocharacterAtPrime p ν)⁻¹ * t ∈ e.levi ℚ_[p] e.μ :=
    mul_mem (inv_mem ChevalleyLattice.cocharacter_mem_gradedAut) graded
  refine ⟨e.isLargeCharacteristic.mem_padicIntegralGroup
    (e.gradedAut_le_classStabilizer levi) fun i j ↦ ?_, levi⟩
  rw [← v.abs_ofPadic]
  obtain rfl | off := eq_or_ne i j
  · simp [← map_inv, ChevalleyLattice.val_cocharacter, entry, size, zpow_ne_zero, NeZero.ne]
  · simp [← map_inv, ChevalleyLattice.val_cocharacter, entry, off]

end SplitFrame

/-! ### Components at a split prime -/

namespace SplitPrime

variable [r : T.GoodReduction v] (e : T.SplitPrime v)

/-- The `p`-adic matrix of `ψ` on the split form lies in `G(ℤ_p)` if and only if `ψ` has the lowest
level at `p`. -/
theorem localComponent_mem_padicIntegralGroup_iff :
    e.localComponent ψ ∈ e.padicIntegralGroup p ↔ ψ ∈ T.integralGroup p := by
  -- Both sides say that the component at `p` lies in `K = GL_n(ℤ_p)`, as does the frame. A matrix
  -- lies in `K` if and only if its entries and those of its inverse have norm at most `1`.
  let K := (PadicInt.subring p).generalLinear (Fin n)
  have frame : e.splitIso.rationalize ∈ K := Subring.map_subtype_mem_generalLinear e.splitIso
  calc _ ↔ e.localComponent ψ ∈ K :=
        ⟨fun h ↦ e.padicIntegralGroup_le_generalLinear h,
          fun h ↦ e.isLargeCharacteristic.mem_padicIntegralGroup
            (e.localComponent_mem_conjClassStabilizer ψ) h.1⟩
    _ ↔ ψ.component p ∈ K := by
        rw [e.localComponent_apply, mul_mem_cancel_right (inv_mem frame), mul_mem_cancel_left frame]
    _ ↔ ψ ∈ T.integralGroup p :=
        ⟨fun h ↦ ψ.mem_integralGroup_of_norm_le_one r.not_dvd_level h.1,
          fun h ↦ ⟨(matrixNorm_padicAbs_le_iff zero_le_one).1 h.1.le,
            (matrixNorm_padicAbs_le_iff zero_le_one).1 h.1.inv_le⟩⟩

/-- The symmetry `torusHecke ν` has the lowest level away from `p`. -/
theorem torusHecke_mem {ν : Fin e.rank → ℤ} : e.torusHecke ν ∈ T.integralAwayGroup p := by
  simpa using e.conj_mem ν 1 e.one_mem_test

/-- For every `a ∈ G(ℚ_p)` there is a symmetry `ψ` that is integral and `1`
modulo `M` at the primes other than `p`, whose `p`-adic matrix is `a b` with `b ∈ G(ℤ_p)` in the
Levi subgroup that centralises `μ`. -/
theorem exists_inv_mul_localComponent_mem_levi {a : GL (Fin n) ℚ_[p]}
    (ha : a ∈ e.conjClassStabilizer ℚ_[p]) :
    ∃ ψ ∈ T.integralAwayGroup p,
    a⁻¹ * e.localComponent ψ ∈ e.padicIntegralLevi p := by
  -- In `a = u ν(p) b` realise `u` as a component, and replace `ν(p)` by `torusHecke ν`.
  obtain ⟨u, hu, ν, b, hb, rfl⟩ := e.isLargeCharacteristic.exists_eq_mul_cocharacterAtPrime_mul ha
  obtain ⟨χ, away, rfl⟩ := e.exists_localComponent_eq hu
  refine ⟨χ * e.torusHecke ν,
    mul_mem (χ.mem_integralAwayGroup_of_away_eq_one away) e.torusHecke_mem, ?_⟩
  simpa [mul_assoc] using mul_mem (inv_mem hb) (e.inv_mul_localComponent_mem ν)

include e in
/-- Every element `a` of the prime-to-`p` Hecke group is moved into the lowest level `T.K` by the
component away from `p` of a symmetry that is integral at `p`. -/
theorem exists_mul_away_mem_K (a : T.primeToPHeckeGroup p) :
    ∃ χ ∈ T.integralGroup p, (a * χ.away p).1 ∈ T.K := by
  -- Let `a` come from `θ`. Approximation at `p` gives a `β`, integral away from `p`, with `θ⁻¹ β`
  -- integral at `p`.
  obtain ⟨θ : T.Symmetry, rfl : θ.away p = a⟩ := MonoidHom.rangeRestrict_surjective _ a
  obtain ⟨β, away : β ∈ T.integralAwayGroup p,
      close : (e.localComponent θ)⁻¹ * e.localComponent β ∈ e.padicIntegralGroup p, -⟩ :=
    e.exists_inv_mul_localComponent_mem_levi (e.localComponent_mem_conjClassStabilizer θ)
  have integral : θ⁻¹ * β ∈ T.integralGroup p :=
    e.localComponent_mem_padicIntegralGroup_iff.1 (by simpa using close)
  -- The product is the component of `β`.
  have level : (β.away p).1 ∈ T.K := away
  exact ⟨θ⁻¹ * β, integral, by simpa using level⟩

end SplitPrime

end HermitianDatum.CongruenceTower
