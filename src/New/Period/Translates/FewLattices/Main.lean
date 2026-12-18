import Lib.NumberField.Place.NormOne
import New.Period.Translates.FewLattices.CrudeSlice

/-!
# A matrix made from the torus is bounded in few lattices

This is the main theorem of the folder `Translates`, in step 16, *Large orbits*. The model is the
isogeny theorem: the Tate module of an elliptic curve without complex multiplication has few
Galois-stable lattices up to scaling (`Translates.Defs` treats this case). The folder `Denominator`
turns a large denominator of `U = [mt, mt]`, the derived Mumford–Tate algebra of a point `y`, into
many lattices in which the Galois conjugates of one matrix are nearly integral; here their number is
bounded. `L` (`ToralLift`) is a point fixed by a rational torus, in use isogenous to `y` modulo `p`
and *adapted* (`IsAdapted`) to an *envelope* `M ⊇ U` (`IsEnvelope`); `𝔢` is a simple ideal of `M_ℂ`.
The matrix `A` is made from the torus (`ToralMark`), like the projection onto the eigenvalues in
`j ℤ` of a cocharacter. Its entries lie in a totally real field `F = X.F`, in use the real subfield
of a CM field that splits the torus. So `A` is a block of a rational matrix on `𝔤 ⊗ F`, and lattices
are taken there, described by one map of `𝔤_ℂ` at each place `v` (`IsBoundedIn`).

Let `M` be an envelope, let the block `A` map the component `ς` to the first, where `ς⁻¹` keeps `𝔢`
(as `ς = 1` does), and let the number `c` have small degree and logarithmic height. Main result
(`ToralMark.hasFewLattices`): let the image `w A w⁻¹` of `A` under the isogeny `w = L.w` have *two
values* `1 ≠ c` on `𝔢` at all places off `p`, that is, fix a nonzero vector in each nonzero
`U`-submodule of `𝔢` while its Killing adjoint has the eigenvalue `c` in `𝔢` (`HasTwoValues`). Then,
for small data (`IsSmall`), the lattices of one denominator `d`, with `log d` small, in which its
Galois conjugates have a small denominator cut out few lattices in `𝔢` (`HasFewLattices`). The
sharper `hasFewLattices_or_not_hasTwoValues` needs two values only at enough small primes.

Each lattice is that of a shift, and two of many shifts differ by a slice isogeny `β` along an
algebra that nearly commutes with the conjugates. If `U` acted on `𝔢` through this algebra, two
values would fail; so `β` fixes `𝔢` (`CrudeSlice`). Hence, if all `exp (i e)` give such lattices, a
nilpotent `e ∈ 𝔢` has only small poles at places off `p`, measured against an `h` with `⁅h, e⁆ = e`
(`HasPoleAt`, `HasFewLattices.le_of_hasPoleAt`).
-/

open ConjAct Matrix Matrix.GeneralLinearGroup Submodule LieLattice AbsoluteValue
open FiniteAdele (localPart HasDenominator)
open PadicPlace (WithPrime)

noncomputable section

/-- If a subspace `V` of `ℂⁿ` does not lie in `W`, it has a vector outside `W`, of norm one at `v`,
that is fixed by all automorphisms of `ℂ` that map `V` into itself. -/
theorem PadicPlace.exists_supNorm_eq_one {n l : ℕ} [Fact l.Prime] (v : PadicPlace l)
    {V W : Submodule ℂ (Fin n → ℂ)} (not_le : ¬ V ≤ W) :
    ∃ e ∈ V, e ∉ W ∧ v.abs.supNorm e = 1 ∧ ∀ ψ : ℂ ≃+* ℂ, (∀ a ∈ V, ψ ∘ a ∈ V) → ψ ∘ e = e := by
  -- Take a vector of an integral echelon basis.
  obtain ⟨E, integral⟩ := v.ring.exists_echelonBasis_integral V
  obtain ⟨i, outside⟩ := not_forall.1 (mt E.le_iff.2 not_le)
  refine ⟨E.row i, E.mem i, outside, le_antisymm ?_ ?_, fun ψ keeps ↦ ?_⟩
  · exact (supNorm_le_iff zero_le_one).2 fun j ↦ v.mem_ring_iff.1 (integral i j)
  · simpa [E.row_pivot] using v.abs.le_supNorm (x := E.row i) (E.pivot i)
  · simpa [E.row_pivot, apply_ite ψ] using E.eq_sum _ (keeps _ (E.mem i))

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ τ : GrowthScale} {s : ℕ}
    {y : Fin n → ℝ}
  {X : D.WeilRestriction} {M : Submodule ℚ (Fin n → ℚ)} {k : IntermediateField ℚ ℂ}

namespace CongruenceTower

section

variable {l : ℕ} [Fact l.Prime] {w : T.K} {v : PadicPlace l}

variable {𝔷 : Submodule ℚ (Fin n → ℚ)} {ψ : ℂ ≃+* ℂ}

/-- If `ψ` carries the place `v'` to `v`, it carries norms at `v'` to norms at `v`. -/
theorem _root_.PadicPlace.Carries.matrixNorm_map {v' : PadicPlace l} (carries : v'.Carries k v ψ)
    (A : Matrix (Fin n) (Fin n) ℂ) : v.abs.matrixNorm (A.map ψ) = v'.abs.matrixNorm A := by
  simp [matrixNorm, supNorm, carries.abs_eq]

/-- So it keeps the denominator of an invertible matrix. -/
theorem _root_.PadicPlace.Carries.isBoundedWithInverse_map {v' : PadicPlace l}
    (carries : v'.Carries k v ψ) {b : ℕ} {g : GL (Fin n) ℂ}
    (bounded : v'.abs.IsBoundedWithInverse (v'.abs b)⁻¹ g) :
    v.abs.IsBoundedWithInverse (v.abs b)⁻¹ (g.map ψ.toRingHom) := by
  rw [v.abs_natCast, ← v'.abs_natCast]
  exact ⟨(carries.matrixNorm_map _).trans_le bounded.le,
    (carries.matrixNorm_map _).trans_le bounded.inv_le⟩

/-- If `|ψ z|` at `v` is `|z|` at `v'`, then `ψ` carries the action of an adelic matrix at `v'` to
that at `v`. -/
theorem _root_.PadicPlace.map_actionAt {v' : PadicPlace l} (abs_eq : ∀ z, v.abs (ψ z) = v'.abs z) :
    (v'.actionAt w).map ψ.toRingHom = v.actionAt w :=
  Units.ext <| Matrix.ext fun _ _ ↦ v.apply_ofPadic_of_isometry abs_eq _

/-- Let `ψ` carry `v'` to `v` over `F`. It takes the conjugate `w A w⁻¹` at `v'` of a toral matrix
`A` over `F` to that at `v`. -/
theorem _root_.HermitianDatum.IsToral.map_conj_actionAt {x F A} (toral : D.IsToral x F A)
    {v' : PadicPlace l} (carries : v'.Carries F v ψ) :
    (toConjAct (v'.actionAt w) • A).map ψ = toConjAct (v.actionAt w) • A := by
  simp only [← v.map_actionAt carries.abs_eq, units_smul_def, Matrix.map_mul,
    toral.map_eq ψ carries.fixes]
  rfl

/-- Let `ψ` carry `v'` to `v` over `k`. It takes the image `w h` at `v'` of a vector `h` with
coordinates in `k` to that at `v`. -/
theorem comp_actionAt_mulVec {v' : PadicPlace l} (carries : v'.Carries k v ψ) {h : Fin n → ℂ}
    (hh : ∀ i, h i ∈ k) :
    ψ.toRingHom ∘ ((v'.actionAt w).1 *ᵥ h) = (v.actionAt w).1 *ᵥ h := by
  have fixed : ψ.toRingHom ∘ h = h := funext fun i ↦ carries.fixes _ (hh i)
  rw [RingHom.comp_mulVec, fixed, ← v.map_actionAt carries.abs_eq]
  rfl

/-- So an isometry at `v` over the splitting field of `𝔷` preserves the eigenspaces of `ad (w h)`,
for a cocharacter `h` of `𝔷`. -/
theorem comp_mem_degrees_actionAt (carries : v.Carries (D.splittingField 𝔷) v ψ) {h}
    (hh : h ∈ D.cocharacters 𝔷.complexSpan) {S a} (mem : a ∈ D.degrees ((v.actionAt w).1 *ᵥ h) S) :
    ψ.toRingHom ∘ a ∈ D.degrees ((v.actionAt w).1 *ᵥ h) S :=
  comp_actionAt_mulVec carries (apply_mem_splittingField hh) ▸ (D.comp_mem_degrees_iff _).2 mem

end

/-- Let `u`, `w` and `u'` give the action on level structures (`Marking`) of three automorphisms of
`ℂ` with the product `1`. Then `u' w u` is an adelic limit of rational automorphisms of the
domain. -/
theorem Marking.mul_mem_adelicClosure [T.IsCanonical] {ψ φ x x' y' z z' u u' w}
    (marking : T.Marking ψ y y' u) (middle : T.Marking φ z z' w)
    (back : T.Marking (φ * ψ)⁻¹ x x' u') : (u' * w * u).1 ∈ D.adelicClosure := by
  -- They are the adelic matrices of symmetries `κ`, `κ₀`, `κ'` of the tower.
  obtain ⟨κ, -, acts, eq : κ.adelicMatrix = u.1, -⟩ := marking.exists_isMultiple
  obtain ⟨κ₀, -, acts₀, eq₀ : κ₀.adelicMatrix = w.1, -⟩ := middle.exists_isMultiple
  obtain ⟨κ', -, acts', eq' : κ'.adelicMatrix = u'.1, -⟩ := back.exists_isMultiple
  -- Their product is `ℂ`-linear, so it is the Hecke operator of some `g` in the adelic closure.
  have linear (a : algebraicClosure ℚ ℂ) : (κ' * (κ₀ * κ)) • a = a :=
    Subtype.ext (by simp [mul_smul, acts, acts₀, acts'])
  obtain ⟨g, hg⟩ := (κ' * (κ₀ * κ)).mem_range_adelicHecke linear
  have matrix : g.1 = (u' * w * u).1 := by
    simpa [eq, eq₀, eq', mul_assoc] using! congr(($hg).adelicMatrix)
  exact matrix ▸ g.2

/-- **Two lattices agree on what their isogeny fixes.** Let `β` be a slice isogeny between the
adelic maps `g` and `g'` of `𝔤 ⊗ F`, which act at the place `v` on the first copy of `𝔤_ℂ` by `a`
and `a'` (`HasBlock`). If `z` is the first component of a vector that `β` fixes, then `a z` and
`a' z` have the same norm. -/
theorem ToralLift.ToralMark.IsSliceIsogeny.supNorm_mulVec_eq {L : T.ToralLift y}
    {m : L.ToralMark X M} {r g g' β} (link : m.IsSliceIsogeny τ s k r g g' β) {l} [Fact l.Prime]
    {v : PadicPlace l} {a a' : GL _ ℂ} (block : X.HasBlock v.ofPadic 1 1 (localPart l g).1 a.1)
    (block' : X.HasBlock v.ofPadic 1 1 (localPart l g').1 a'.1) {z}
    (mem : z ∈ X.firstComponent (β.1 - 1).mulVecLin.ker) :
    v.abs.supNorm (a.1 *ᵥ z) = v.abs.supNorm (a'.1 *ᵥ z) := by
  -- The block `b` of `β` on the first copy fixes `z`.
  obtain ⟨ζ, fixed, eq : X.eval *ᵥ ζ = z⟩ := mem
  obtain ⟨b, -, first, -⟩ := X.exists_hasBlock_of_congr_one link.aut link.congr
  have row : X.eval * β.1.map ((↑) : ℚ → ℂ) = b.1 * X.eval := first
  have fixes : b.1 *ᵥ z = z := by
    rw [← eq, mulVec_mulVec, ← row, ← mulVec_mulVec, mem_piBaseChange_ker_sub_one_iff.1 fixed]
  -- As `g β g'⁻¹` is invertible over `ℤ_l`, its block is an isometry. It takes `a' z` to `a z`.
  have whole : X.HasBlock v.ofPadic 1 1 (localPart l g * toPadic l β * (localPart l g')⁻¹).1
      (a * b * a'⁻¹).1 := (block.mul first.ratCast).mul block'.inv
  have integral : (padicAbs l).IsBoundedWithInverse 1
      (localPart l g * toPadic l β * (localPart l g')⁻¹) := by simpa using link.integral l
  simpa only [Units.val_mul, ← mulVec_mulVec, inv_mulVec_mulVec, fixes] using
    (whole.isBoundedWithInverse integral).supNorm_mulVec_eq (x := a'.1 *ᵥ z)

/-! ### Lattices in `𝔤 ⊗ F`, described place by place

A lattice is described by a family `t` of maps of `𝔤_ℂ`, one for each finite place `w : WithPrime`,
that is, for each prime `w.l` and place `w.v` over it. -/

/-- The conjugate of the family `t` by an automorphism `ς` of `ℂ`. At the place `v = w.v` it is the
image under `ς`, entry by entry, of the map at the place `v ∘ ς`. If `t` is the action of an adelic
map of `𝔤 ⊗ F` on the copy of `𝔤_ℂ` for the inclusion `F ⊆ ℂ`, this is its action on the copy for
`ς|F` (`HasBlock.of_twist`). -/
abbrev conjMaps (t : WithPrime → GL (Fin n) ℂ) (ς : ℂ ≃+* ℂ) (w : WithPrime) : GL (Fin n) ℂ :=
  (t ⟨w.l, w.v.twist ς⟩).map ς.toRingHom

variable {q d B N : ℕ} {t : WithPrime → GL (Fin n) ℂ}

/-- Each positive integer is a denominator of the unit matrix. -/
theorem _root_.PadicPlace.isBoundedWithInverse_one {l} [Fact l.Prime]
    (v : PadicPlace l) (pos : 0 < d) :
    v.abs.IsBoundedWithInverse (v.abs d)⁻¹ (1 : GL (Fin n) ℂ) := by
  simpa [v.abs_natCast] using
    v.isBoundedWithInverse_map_ofPadic.2 (FiniteAdele.hasDenominator_one (n := n) pos l)

namespace ToralLift

variable {L : T.ToralLift y} {𝔢 : Submodule ℂ (Fin n → ℂ)}

variable (L) in
/-- The maps `μ ^ ν`, one for each place `w`, which describe the lattice `μ ^ (-ν) 𝔤_ℤ`. At `w`,
carry the grading `ν` from the lift to `y` by the isogeny (`L.transport w.v`); the map multiplies
the eigenspace of the adjoint of this image for the integer `j` by `μ ^ j`
(`gradingCocharacter`). -/
abbrev valueMaps (ν : Fin n → ℂ) (μ : ℂˣ) (w : WithPrime) : GL (Fin n) ℂ :=
  D.gradingCocharacter (L.transport w.v ν) μ

/-- Let the automorphism `a` of `𝔤_ℂ` have entries in `F` and commute with each automorphism that
fixes pointwise the stabiliser of the point of `L` (`IsToral`). Let `w = L.w` identify the level
structures at the point of `L` and at `y`, and let `u` lie in the Galois image of `y`. Then some
adelic map `G` of `𝔤 ⊗ F` acts at each place as `w a w⁻¹ u` (`HasBlock`), and its
lattice `G⁻¹ 𝔤_ℤ` is that of a rational automorphism. -/
theorem exists_hasBlock_conj [T.IsCanonical] {a} (aut : a ∈ D.autGroup ℂ)
    (toral : D.IsToral L.x X.F a.1) {ψ u} (marking : T.Marking ψ y y u) :
    ∃ G, X.datum.HasRationalLattice G ∧
      ∀ r : WithPrime, X.HasBlock r.v.ofPadic 1 1 (localPart r.l G).1
        (r.v.actionAt L.w * a * (r.v.actionAt L.w)⁻¹ * r.v.actionAt u).1 := by
  -- Let `u` mark `ψ` and `w` mark `χ`, and let `u'` mark `ψ⁻¹ χ` from the lift to a point `x'`.
  -- Then `u' w⁻¹ u` is a limit of rational maps.
  obtain ⟨χ, z, middle⟩ := L.exists_marking
  have fixes : (ψ⁻¹ * χ) T.ζ = T.ζ := by
    rw [RingAut.mul_apply, T.map_ζ_of_marking middle, T.map_ζ_of_marking (T.marking_symm marking)]
  obtain ⟨x', u', back : T.Marking (ψ⁻¹ * χ) L.x x' u'⟩ :=
    T.exists_marking _ fixes _ L.isTorusAt.mem
  let e (κ : T.K) := X.extendHom _ κ.1
  have mem : e (u' * L.w⁻¹ * u) ∈ X.datum.adelicClosure := X.extendHom_mem_adelicClosure
    (marking.mul_mem_adelicClosure (T.marking_symm middle) back)
  -- The map `a' = u' a u'⁻¹` is toral at `x'`, so it is the block of a rational automorphism `β`.
  obtain ⟨k, hk, toral', conj⟩ := toral.exists_isToral_conj back
  let a' := k * a * k⁻¹
  have hx' : x' ∈ D.domain := (T.mem_of_marking back).2
  obtain ⟨β, rational, block : X.HasBlock (Rat.castHom ℂ) 1 1 β.1 a'.1⟩ :=
    X.exists_mem_rationalGroup (mul_mem (mul_mem hk aut) (inv_mem hk)) toral'.mem hx'
      toral'.commute_ad_map
  -- Let `G` be the integral map `w u'⁻¹` times the limit `β u' w⁻¹ u` of rational maps.
  let G := e (L.w * u'⁻¹) * (toAdelic β * e (u' * L.w⁻¹ * u))
  have integral : X.datum.HasRationalLattice (e (L.w * u'⁻¹)) :=
    .of_hasDenominator (hasDenominator_extendHom _)
  have limit : toAdelic β * e (u' * L.w⁻¹ * u) ∈ X.datum.adelicClosure :=
    mul_mem (toAdelic_mem_adelicClosure rational) mem
  refine ⟨G, integral.mul_right limit, ?_⟩
  rintro ⟨l, v⟩
  -- Its three factors have the blocks `w u'⁻¹`, `a' = u' a u'⁻¹` and `u' w⁻¹ u`.
  let act (κ : T.K) := v.actionAt κ
  have outer (κ) : X.HasBlock v.ofPadic 1 1 (localPart l (e κ)).1 (act κ).1 :=
    X.hasBlock_extendHom κ
  have image : a'.1 = (act u' * a * (act u')⁻¹).1 := conj l v 1
  have inner : X.HasBlock v.ofPadic 1 1 (localPart l (toAdelic β)).1
      (act u' * a * (act u')⁻¹).1 := by
    rw [FiniteAdele.localPart_toAdelic, ← image]
    exact block.ratCast
  -- The product of these blocks is `w a w⁻¹ u`.
  have product : act L.w * a * (act L.w)⁻¹ * act u =
      act (L.w * u'⁻¹) * (act u' * a * (act u')⁻¹ * act (u' * L.w⁻¹ * u)) := by
    simp [act, mul_assoc]
  rw [product, map_mul (localPart l), map_mul (localPart l)]
  exact (outer _).mul (inner.mul (outer _))

/-! ### The count of lattices -/

variable (L k) in
/-- Let `A'` run over the Galois conjugates `(u w) A (u w)⁻¹` of the matrix `A` on `𝔤_ℂ`, for `u` in
the Galois image of `y` over `k`; here `w = L.w` identifies the level structures at the point of
`L` and at `y`. All `q t A' t'⁻¹` are integral at the place `v`. In use `A` is the map that a
rational matrix induces between two components `𝔤_ℂ` of `𝔤 ⊗ F` (a *block*), and `t`, `t'` are the
actions of an adelic automorphism `g` on them; so `q` is a denominator of the block in the lattice
of `g`. -/
def IsBoundedBlock {l : ℕ} [Fact l.Prime] (v : PadicPlace l) (q : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (t t' : GL (Fin n) ℂ) : Prop :=
  ∀ u ∈ T.galoisImage k y,
    v.abs.matrixNorm (t.1 * (toConjAct (v.actionAt (u * L.w)) • A) * t'⁻¹.1) ≤ (v.abs q)⁻¹

/-- The Galois image permutes the conjugates `A'`, so the bound holds for `t u` and `t' u`. -/
theorem IsBoundedBlock.mul_actionAt {l} [Fact l.Prime] {v : PadicPlace l} {A t t' u}
    (bounded : L.IsBoundedBlock k v q A t t') (hu : u ∈ T.galoisImage k y) :
    L.IsBoundedBlock k v q A (t * v.actionAt u) (t' * v.actionAt u) := fun u' hu' ↦ by
  simpa only [units_smul_def, ofConjAct_toConjAct, map_mul, _root_.mul_inv_rev, Units.val_mul,
    mul_assoc] using bounded _ (mul_mem hu hu')

/-- If `A` is toral over `F` (`IsToral`), an automorphism of `ℂ` over `F` carries the bound from
place to place. -/
theorem IsBoundedBlock.map {l} [Fact l.Prime] {v v' : PadicPlace l} {A t t' F ψ}
    (bounded : L.IsBoundedBlock k v' q A t t') (toral : D.IsToral L.x F A)
    (carries : v'.Carries F v ψ) :
    L.IsBoundedBlock k v q A (t.map ψ.toRingHom) (t'.map ψ.toRingHom) := fun u hu ↦ by
  rw [← toral.map_conj_actionAt carries]
  simpa only [← carries.matrixNorm_map, v.abs_natCast, v'.abs_natCast, Matrix.map_mul]
    using! bounded u hu

namespace ToralMark

variable (m : L.ToralMark X M)

variable (k d t) in
/-- The Galois conjugates of the matrix `A = m.A` are *bounded in the lattice* `Λ` that the maps `t`
describe. These maps are the action of an adelic automorphism `G` of `𝔤 ⊗ F` on the *first
component*, the copy of `𝔤_ℂ` for the inclusion `F ⊆ ℂ`, and `Λ = G⁻¹ 𝔤_ℤ` equals `a⁻¹ 𝔤_ℤ` for a
rational automorphism `a`; for `t = 1` it is `𝔤_ℤ`. The lattice has the denominator `d`, which may
be large, and `q` at the prime `p` of the lift. In a basis of it the conjugates have the denominator
`q`. For `F = ℚ` this says that `q A' Λ ⊆ Λ` for each conjugate `A'`. -/
structure IsBoundedIn : Prop where
  /-- Some `G` has the lattice of a rational automorphism and acts on the first component as `t`. -/
  exists_hasBlock : ∃ G, X.datum.HasRationalLattice G ∧
    ∀ w : WithPrime, X.HasBlock w.v.ofPadic 1 1 (localPart w.l G).1 (t w).1
  /-- The maps and their inverses have the denominator `d`. -/
  bounded : ∀ w : WithPrime, w.v.abs.IsBoundedWithInverse (w.v.abs d)⁻¹ (t w)
  /-- Over `p` they have the denominator `q`. -/
  bounded_prime : ∀ v : PadicPlace L.p, v.abs.IsBoundedWithInverse (v.abs m.q)⁻¹ (t ⟨L.p, v⟩)
  /-- Elsewhere they keep `M_ℂ`. -/
  commute : ∀ w : WithPrime, w.l ≠ L.p → Commute (t w).1 (D.proj M.complexSpan)
  /-- The bound at each place for `A`, a map from the component `ς` to the first. -/
  isBoundedBlock : ∀ w : WithPrime,
    L.IsBoundedBlock k w.v m.q m.A (t w) (conjMaps t m.ς w)

/-- The simplest marks. Let `ρ` be a grading: `ad ρ` is diagonalisable with integer eigenvalues. The
matrix `A` is the Killing projection onto the eigenspaces with eigenvalues in `j ℤ`, from the first
copy of `𝔤_ℂ` to itself. For `j = 0` it projects onto the centraliser of `ρ`; for `𝔰𝔩₂` with the
basis `e, h, f` and `ρ = h` this is the line of `h`. Such marks exist for the gradings in the torus
(`IsCommonDenominator.exists_marksDegrees`). -/
structure MarksDegrees (j : ℕ) (ρ : Fin n → ℂ) : Prop where
  /-- The map `ad ρ` is diagonalisable with integer eigenvalues. -/
  graded : D.IsGradingElement ρ
  /-- The matrix maps the first copy of `𝔤_ℂ` to itself. -/
  ς_eq : m.ς = 1
  A_eq : m.A = D.proj (D.multipleDegrees j ρ)
  /-- The Galois conjugates of the projection have the denominator `q` in the standard lattice. -/
  standard : ∀ k, m.IsBoundedIn k 1 1

variable (k d 𝔢 N) in
/-- Up to agreement on `𝔢`, there are at most `N` lattices of denominator `d` in which the Galois
conjugates of `A` are bounded. Precisely, among more than `N` of them, two give the same norm on `𝔢`
in the first component at each place. The model is the isogeny theorem, by which the Tate module of
an elliptic curve without complex multiplication has few Galois-stable lattices, up to scaling. -/
def HasFewLattices : Prop :=
  ∀ ⦃ι : Type⦄ [Fintype ι] (t : ι → WithPrime → GL (Fin n) ℂ), N < Fintype.card ι →
    (∀ i, m.IsBoundedIn k d (t i)) → ∃ i j, i ≠ j ∧ ∀ w : WithPrime, ∀ z ∈ 𝔢,
      w.v.abs.supNorm ((t i w).1 *ᵥ z) = w.v.abs.supNorm ((t j w).1 *ᵥ z)

section

variable {m}

/-- **A map that commutes with the conjugates keeps them bounded.** Let the Galois conjugates of `A`
be bounded in the standard lattice, and let `g` commute with them at the place `w`. Then they are
bounded in the lattice of `ψ(g)` at each place `v` to which some `ψ` over `F` carries `w`. -/
theorem IsBoundedIn.isBoundedBlock_map (standard : m.IsBoundedIn k d 1) {l} [Fact l.Prime]
    {w v : PadicPlace l} {g : GL (Fin n) ℂ}
    (commute : ∀ u ∈ T.galoisImage k y, Commute g.1 (toConjAct (w.actionAt (u * L.w)) • m.A))
    {ψ} (carries : w.Carries X.F v ψ) :
    L.IsBoundedBlock k v m.q m.A (g.map ψ.toRingHom) (g.map ψ.toRingHom) := by
  -- At `w` the map `g` cancels: `g A' g⁻¹ = A'` for each conjugate `A'`.
  have cancels : L.IsBoundedBlock k w m.q m.A g g := fun u hu ↦ by
    rw [(commute u hu).eq, Units.mul_inv_cancel_right]
    simpa using standard.isBoundedBlock ⟨l, w⟩ u hu
  -- As `A` has its entries in `F`, the map `ψ` carries the bound to `v`.
  exact cancels.map m.isToral carries

/-- **Galois conjugates of the lattice of `μ ^ ν` are lattices of rational maps.** Let `L` be
adapted to `M` (`IsAdapted`), `ν` a
grading in the torus and `μ` a number such that `μ ^ ν` is toral over `F` (`IsToral`). In use `μ`
lies on the unit circle and in a CM field that splits the torus, and `F` is its real subfield. Let
`μ ^ ν` and its inverse have the denominator `q d`, with `d` prime to `p`, and let `u` lie in the
Galois image. Then the maps `μ ^ ν u` describe a lattice in `𝔤 ⊗ F`. The Galois conjugates of the
matrix `m.A` are bounded in it (`IsBoundedIn`) if they are bounded at each place in the lattice of
`μ ^ ν` (`block`). -/
theorem isBoundedIn_valueMaps [T.IsCanonical] (adapted : L.IsAdapted M) {ν c}
    (ν_mem : ν ∈ L.𝔷.complexSpan) (graded : D.IsBoundedGrading c ν) {μ : ℂˣ}
    (toral : D.IsToral L.x X.F (D.gradingCocharacter ν μ).1) {u} (hu : u ∈ T.galoisImage k y)
    (not_dvd : ¬ L.p ∣ d)
    (bounded : ∀ w : WithPrime,
      w.v.abs.IsBoundedWithInverse (w.v.abs (m.q * d : ℕ))⁻¹ (L.valueMaps ν μ w))
    (block : ∀ w : WithPrime,
      L.IsBoundedBlock k w.v m.q m.A (L.valueMaps ν μ w) (conjMaps (L.valueMaps ν μ) m.ς w)) :
    m.IsBoundedIn k (m.q * d) fun w ↦ L.valueMaps ν μ w * w.v.actionAt u := by
  -- The map `a = μ ^ ν` is toral, so `exists_hasBlock_conj` applies to it.
  obtain ⟨ψ, -, marking : T.Marking ψ y y u⟩ := hu adapted.mem
  let t (w : WithPrime) := L.valueMaps ν μ w * w.v.actionAt u
  -- As `u` is integral, the maps `t w` have the denominator `q d`.
  have t_bounded (w : WithPrime) :
      w.v.abs.IsBoundedWithInverse (w.v.abs (m.q * d : ℕ))⁻¹ (t w) := by
    simpa only [mul_one] using! (bounded w).mul (isBoundedWithInverse_actionAt w.v u)
  -- The factor `u` permutes the Galois conjugates of `m.A`, and is the same in both components.
  have t_block (w : WithPrime) : L.IsBoundedBlock k w.v m.q m.A (t w) (conjMaps t m.ς w) := by
    have conj : conjMaps t m.ς w = conjMaps (L.valueMaps ν μ) m.ς w * w.v.actionAt u := by
      rw [← w.v.map_actionAt (v' := w.v.twist m.ς) fun _ ↦ rfl, ← map_mul]
    exact conj ▸ (block w).mul_actionAt hu
  refine { exists_hasBlock := ?_
           bounded := t_bounded
           bounded_prime v := ?_
           commute w ne := ?_
           isBoundedBlock := t_block }
  · -- The maps `t` have the form `w a w⁻¹ u`, as `w` conjugates `a` to a value of `w ν`.
    simpa only [D.conj_gradingCocharacter graded (actionAt_mem_autGroup _ _)] using
      exists_hasBlock_conj (gradingCocharacter_mem_autGroup graded) toral marking
  · -- Over `p` the number `d` is a unit.
    have unit : v.abs d = 1 := v.isPadic_abs.apply_natCast_eq_one_iff.2 not_dvd
    simpa [unit] using t_bounded ⟨L.p, v⟩
  -- Off `p` the image of `ν` and the Galois image keep `M_ℂ`, so commute with the projection `P`.
  let P := D.proj M.complexSpan
  have normal : L.transport w.v ν ∈ M.complexSpan.normalizer :=
    adapted.le_normalizer w.v ne (mem_map_of_mem ν_mem)
  have torus : Commute P (L.valueMaps ν μ w).1 :=
    (graded.actionAt w.v L.w).commute_gradingCocharacter (D.commute_ad_proj normal).symm
  have galois : Commute (w.v.actionAt u).1 P := D.commute_proj (actionAt_mem_autGroup w.v u)
    (actionAt_mulVec_mem_complexSpan adapted.isNormalisedSubalgebra hu)
  exact torus.symm.mul_left galois

/-- **A lattice that bounds `A` comes from a shift.** If the conjugates of `A` are bounded in the
lattice of `t`, some adelic map `G` of denominator `d > 0` acts as `t` and takes the
conjugates of the mark to matrices of denominator `q` (`IsShift`). -/
theorem IsBoundedIn.exists_isShift (bound : m.IsBoundedIn k d t) (pos : 0 < d) :
    ∃ G, HasDenominator d G ∧ m.IsShift k G ∧
      ∀ w : WithPrime, X.HasBlock w.v.ofPadic 1 1 (localPart w.l G).1 (t w).1 := by
  -- Take the map `G` that the lattice provides. All bounds on it are read on blocks.
  obtain ⟨G, mem, acts⟩ := bound.exists_hasBlock
  have den : HasDenominator d G := fun l _ ↦
    X.isBoundedWithInverse_of_forall_place pos (acts ⟨l, ·⟩) (bound.bounded ⟨l, ·⟩)
  have isBounded : (padicAbs L.p).IsBoundedWithInverse ‖(m.q : ℚ_[L.p])‖⁻¹ (localPart L.p G) :=
    X.isBoundedWithInverse_of_forall_place m.q_pos (acts ⟨_, ·⟩) bound.bounded_prime
  refine ⟨G, den, { mem, isBounded, norm_mark_le l _ := ?_, norm_proj_le l _ := ?_ }, acts⟩
  · -- The conjugate of the mark has the block `t A' t'⁻¹`, with `A'` the conjugate of `A` by `u w`
    -- and `t'` the block of `G` on the component `ς`.
    rintro _ ⟨u, hu, rfl⟩
    refine X.matrixNorm_le_of_forall_place m.q_pos fun v ↦
      ⟨_, m.ς, ?_, bound.isBoundedBlock ⟨l, v⟩ u hu⟩
    have second : X.HasBlock v.ofPadic m.ς m.ς (localPart l G).1 (conjMaps t m.ς ⟨l, v⟩).1 :=
      (acts ⟨l, v.twist m.ς⟩).of_twist
    exact ((acts ⟨l, v⟩).mul (m.hasBlock.ratCast.conj (u * L.w))).mul second.inv
  -- That of the projection `P ⊗ 1` onto `M ⊗ F` is `t P t⁻¹`.
  have cube : 0 < m.q ^ 3 := pow_pos m.q_pos 3
  let P := D.proj M.complexSpan
  refine X.matrixNorm_le_of_forall_place cube fun v ↦ ⟨(t ⟨l, v⟩).1 * P * (t ⟨l, v⟩)⁻¹.1, 1,
    ((acts ⟨l, v⟩).mul (X.hasBlock_extend_proj M).ratCast).mul (acts ⟨l, v⟩).inv, ?_⟩
  have P_le {b} (dvd : m.q ∣ b) (pos : 0 < b) : v.abs.matrixNorm P ≤ (v.abs b)⁻¹ :=
    (D.matrixNorm_proj_le M v).trans (v.inv_abs_le_of_dvd (m.den_dvd.trans dvd) pos)
  obtain rfl | ne := eq_or_ne l L.p
  · -- Over `p` each of the three factors has the denominator `q`.
    simpa only [pow_three', Nat.cast_mul, map_mul, mul_inv] using
      (bound.bounded_prime v).matrixNorm_conj_le (P_le dvd_rfl m.q_pos)
  · -- Elsewhere `t P t⁻¹ = P`.
    rw [(bound.commute ⟨l, v⟩ ne).eq, Units.mul_inv_cancel_right]
    exact P_le (dvd_pow_self _ three_ne_zero) cube

/-- **The two translates lemma for lattices**, the form of `exists_isSliceIsogeny` for lattices
described place by place. Let `τ s` bound the data (`IsSmall`) and `log₂ d`, let `y` normalise `M`,
and let `r ≥ s + 100`;
the numerals are those of that theorem. Let the conjugates of `A` be bounded in more than
`τ (r + 6000)` lattices, whose denominators `e i` divide `d`. Then the adelic maps `G`, `G'` of two
of them differ by a slice isogeny `β`, a rational map that matches their lattices and moves `y`
along an algebra that nearly commutes with the conjugates (`IsSliceIsogeny`). The two lattices give
one norm to the first component of each vector that `β` fixes. -/
theorem IsSmall.exists_isSliceIsogeny_of_isBoundedIn (h : m.IsSmall σ τ s k)
    (hM : D.IsNormalisedSubalgebra M y) {r} (le : s + 100 ≤ r) (hd : d ∈ Set.Ioc 0 (2 ^ τ s))
    {ι : Type} [Fintype ι] {e : ι → ℕ} (dvd : ∀ i, e i ∣ d) {t : ι → WithPrime → GL (Fin n) ℂ}
    (bounded : ∀ i, m.IsBoundedIn k (e i) (t i)) (many : τ (r + 6000) < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ ∃ G G' β, m.IsSliceIsogeny τ s k (τ r) G G' β ∧
      HasDenominator (e i) G ∧ HasDenominator (e j) G' ∧
      ∀ w : WithPrime, ∀ z ∈ X.firstComponent (β.1 - 1).mulVecLin.ker,
        w.v.abs.supNorm ((t i w).1 *ᵥ z) = w.v.abs.supNorm ((t j w).1 *ᵥ z) := by
  -- Each lattice comes from a shift `G i`, and two of the shifts differ by a slice isogeny.
  choose G den shift acts using fun i ↦
    (bounded i).exists_isShift (Nat.pos_of_dvd_of_pos (dvd i) hd.1)
  have common (i) : HasDenominator d (G i) := (den i).of_dvd (dvd i) hd.1
  obtain ⟨i, j, ne, β, link : m.IsSliceIsogeny τ s k (τ r) (G i) (G j) β⟩ :=
    h.exists_isSliceIsogeny hM le hd common shift many
  exact ⟨i, j, ne, G i, G j, β, link, den i, den j,
    fun w z ↦ link.supNorm_mulVec_eq (acts i w) (acts j w)⟩

variable (h : m.IsSmall σ τ s k) (tight : D.IsEnvelope y M) (hd : d ∈ Set.Ioc 0 (2 ^ τ s))
  (ideal : D.IsSimpleIdeal M.complexSpan 𝔢) (keeps : ∀ z ∈ 𝔢, m.ς.symm ∘ z ∈ 𝔢) {c : ℂ}
  (c_mem : c ∈ Size.smallPolyRoots (τ s) ∅)
include h tight hd ideal keeps c_mem

/-- **The conjugates of a matrix made from the torus are bounded in few lattices**, unless two
values fail at all split places over small primes. Let `M` be an envelope, and let `ς⁻¹` keep
the simple ideal `𝔢` of `M_ℂ`. Let the term `τ s` bound the data (`IsSmall`) and `log₂ d`, and let
`c` be a root of a nonzero integer polynomial of degree at most `τ s` and `ℓ¹`-norm at most
`2 ^ τ s` (`smallPolyRoots`). Let `r ≥ s + 100`, as the two
translates lemma asks; the numerals are generous counts of steps in the sequence `τ`. Then one of
two things holds.
* Up to agreement on `𝔢`, the Galois conjugates of `A` are bounded in at most `τ (r + 6000)`
  lattices of denominator `d`.
* There are at most `τ.dim t` numbers, `t = s + 3 * 10 ^ 9`, of degree and logarithmic height at
  most `τ t`, as follows (`AtSplitPlaces`). At each place over a prime `l ≤ τ r` at which `ℤ_l`
  contains them, the image `w A w⁻¹` under the isogeny `w = L.w` does not have the two
  values `1` and `c` on `𝔢` (`HasTwoValues`).

For large `r` such places exist, so two values at all places off `p` give few lattices,
with the bound `τ (s + 10 ^ 10)` (`hasFewLattices`). `DegreeDivisibility` uses the theorem in the
other direction. -/
theorem hasFewLattices_or_not_hasTwoValues {r} (le : s + 100 ≤ r) :
    m.HasFewLattices k d (τ (r + 6000)) 𝔢 ∨
      τ.AtSplitPlaces (s + 3 * 10 ^ 9) fun w ↦ w.l ≤ τ r → ¬ D.HasTwoValues
        (D.derivedMumfordTateAlgebra y).complexSpan 𝔢 c (toConjAct (w.v.actionAt L.w) • m.A) := by
  -- Let the second fail. By the two translates lemma, two lattices differ by a slice isogeny `β`.
  refine or_iff_not_imp_right.2 fun often ι _ t lt bounded ↦ ?_
  obtain ⟨i, j, ne, G, G', β, link : m.IsSliceIsogeny τ s k (τ r) G G' β, -, -, agree⟩ :=
    h.exists_isSliceIsogeny_of_isBoundedIn tight.isNormalisedSubalgebra le hd (fun _ ↦ dvd_rfl)
      bounded lt
  -- It fixes `𝔢`, so the two lattices give one norm on `𝔢`.
  have fixes : 𝔢.map X.incl.mulVecLin ≤ (β.1 - 1).mulVecLin.ker.complexSpan :=
    (link.map_le_ker_or_not_hasTwoValues h c_mem tight ideal keeps).resolve_right often
  have first : 𝔢 ≤ X.firstComponent (β.1 - 1).mulVecLin.ker :=
    fun z hz ↦ ⟨X.incl *ᵥ z, fixes (mem_map_of_mem hz), by simp⟩
  exact ⟨i, j, ne, fun w z hz ↦ agree w z (first hz)⟩

/-- **Two values at all places off `p` give few lattices.** With the data of
`hasFewLattices_or_not_hasTwoValues`, let the image `w A w⁻¹` of `A` have the two values `1` and `c`
on `𝔢` at all places off `p`. Then, up to agreement on `𝔢`, its Galois conjugates are bounded in at
most `τ (s + 10 ^ 10)` lattices of denominator `d`. -/
theorem hasFewLattices
    (values : ∀ w : WithPrime, w.l ≠ L.p → D.HasTwoValues
      (D.derivedMumfordTateAlgebra y).complexSpan 𝔢 c (toConjAct (w.v.actionAt L.w) • m.A)) :
    m.HasFewLattices k d (τ (s + 10 ^ 10)) 𝔢 := by
  -- The index `r` adds `20` to find a split place.
  obtain ⟨r, hr⟩ : ∃ r, s + 3 * 10 ^ 9 + 20 = r := exists_eq'
  obtain few | rare :=
    hasFewLattices_or_not_hasTwoValues h tight hd ideal keeps c_mem (r := r) (by omega)
  · have count : τ (r + 6000) ≤ τ (s + 10 ^ 10) := τ.mono (by omega)
    exact fun _ _ t lt ↦ few t (count.trans_lt lt)
  -- Else the two values fail at split places over primes `l ≤ τ r`, and one of them lies off `p`.
  obtain ⟨w, w_le, off : w.l ≠ L.p, fails⟩ := rare.exists_ne L.p
  exact absurd (values w off) (fails (hr ▸ w_le))

end

/-! ### Few lattices allow only small poles

From here on `w` is a place or a family of places, and `h` a vector with `⁅h, e⁆ = e`. -/

variable {m}

variable (m k B t 𝔢) in
/-- At the place `w` the part in `𝔢` of the nilpotent vector `e ∈ M_ℂ` has the denominator (*pole*)
`B`, up to the factor `c`, in the lattice of `t`, and the Galois conjugates of `A` are bounded in
the lattices of all `t exp (i e)`. About `B / c` of these differ on `𝔢`: the part of `h` tells them
apart, as `exp (i e)` takes `h` to `h - i e`. For `𝔰𝔩₂` with the root vectors `e₊`, `e₋` and the
coroot `H` take `e = e₊ / B`, `h = H / 2` and `t = 1`, or `e = e₋`, `h = -H / 2` and
`t = B ^ (H / 2)`. The place `w` is not to be confused with the adelic map `L.w`. -/
structure HasPoleAt (c : ℕ) (F' : IntermediateField ℚ ℂ) {l : ℕ} [Fact l.Prime] (w : PadicPlace l)
    (e h : Fin n → ℂ) : Prop where
  e_mem : e ∈ M.complexSpan
  lie_eq : ⁅h, e⁆ = e
  /-- The vector `e` is defined over the completion of the field `F'`. -/
  comp_eq : ∀ ψ, w.Carries F' w ψ → ψ ∘ e = e
  /-- In the standard lattice `B e` is integral at `w`. -/
  e_le : w.abs.supNorm e ≤ (w.abs B)⁻¹
  /-- The part of `e` in `𝔢` is not zero. -/
  ne_zero : D.proj 𝔢 *ᵥ e ≠ 0
  /-- In the lattice of `t` the part of `e` in `𝔢` is larger than that of `h` by `|c / B|`. -/
  ratio : w.abs c * w.abs.supNorm ((t ⟨l, w⟩).1 *ᵥ D.proj 𝔢 *ᵥ h) ≤
    w.abs B * w.abs.supNorm ((t ⟨l, w⟩).1 *ᵥ D.proj 𝔢 *ᵥ e)
  /-- The bound at the places `v` that are conjugate to `w` over `F'`. -/
  isBoundedBlock : ∀ (i : ℕ) v ψ, w.Carries F' v ψ →
    let g := (D.expAdUnit ((i : ℂ) • e)).map ψ.toRingHom
    L.IsBoundedBlock k v m.q m.A (t ⟨l, v⟩ * g) (conjMaps t m.ς ⟨l, v⟩ * g)

variable {c : ℕ} {F' : IntermediateField ℚ ℂ}

section

variable {l : ℕ} [Fact l.Prime] {w : PadicPlace l} {e h : Fin n → ℂ}
  (pole : m.HasPoleAt k B t 𝔢 c F' w e h)
include pole

/-- Let `e` have the pole `B` up to `c` in the lattice of `t`. If `t exp (a e) z` and
`t exp (b e) z` have the same norm for all `z ∈ 𝔢`, then `B` divides `(b - a) c` at `w`. -/
theorem HasPoleAt.abs_sub_mul_le (ideal : D.IsSimpleIdeal M.complexSpan 𝔢) {a b : ℂ}
    (agree : ∀ z ∈ 𝔢, w.abs.supNorm ((t ⟨l, w⟩ * D.expAdUnit (a • e)).1 *ᵥ z) =
      w.abs.supNorm ((t ⟨l, w⟩ * D.expAdUnit (b • e)).1 *ᵥ z)) :
    w.abs ((b - a) * c) ≤ w.abs B := by
  -- Let `x` and `z` be the parts of `e` and `h`. The map `exp (r e)` takes `z + b x` to
  -- `z + (b - r) x`.
  let g := (t ⟨l, w⟩).1
  let x := D.proj 𝔢 *ᵥ e
  let z := D.proj 𝔢 *ᵥ h
  have linear := D.orthogonalProj_ad_comm (ideal.normalizes pole.e_mem)
  have kills : ⁅e, x⁆ = 0 := by simp [x, ← linear]
  have lowers : ⁅e, z⁆ = -x := by simp [x, z, ← linear, ← lie_skew e h, pole.lie_eq, mulVec_neg]
  have image (r : ℂ) : (D.expAdUnit (r • e)).1 *ᵥ (z + b • x) = z + (b - r) • x := by
    rw [D.expAdUnit_mulVec_of_cube (.natCast_factorial_of_algebra ℂ _)
      (ad_pow_eq_zero (D.isNilpotent_ad_smul pole.lie_eq r)) (by simp [kills, lowers])]
    simp only [smul_lie, lie_add, lie_smul, lie_neg, kills, lowers, smul_zero, add_zero, neg_zero]
    module
  have eq : w.abs.supNorm (g *ᵥ z + (b - a) • g *ᵥ x) = w.abs.supNorm (g *ᵥ z) := by
    rw [← mulVec_smul, ← mulVec_add]
    simpa only [Units.val_mul, ← mulVec_mulVec, image, sub_self, zero_smul, add_zero] using
      agree (z + b • x) (add_mem (orthogonalProj_mem h) (smul_mem _ _ (orthogonalProj_mem e)))
  have clears : w.abs (b - a) * w.abs.supNorm (g *ᵥ x) ≤ w.abs.supNorm (g *ᵥ z) := by
    simpa only [add_sub_cancel_left, supNorm_smul] using
      supNorm_sub_le_max.trans (max_le eq.le le_rfl)
  have pos : 0 < w.abs.supNorm (g *ᵥ x) :=
    supNorm_pos ((smul_ne_zero_iff_ne (t ⟨l, w⟩)).2 pole.ne_zero)
  refine le_of_mul_le_mul_right ?_ pos
  calc _ = w.abs c * (w.abs (b - a) * w.abs.supNorm (g *ᵥ x)) := by
        rw [map_mul, mul_right_comm, mul_comm]
    _ ≤ w.abs c * w.abs.supNorm (g *ᵥ z) := by grw [clears]
    _ ≤ _ := pole.ratio

end

variable (lattice : m.IsBoundedIn k d t) {w : ∀ (l : ℕ) [Fact l.Prime], PadicPlace l}
include lattice

/-- **Moving a lattice at chosen places.** Start from a lattice `t` of denominator `d` that bounds
the Galois conjugates of the matrix `A` made from the torus (`IsBoundedIn`). Over each prime `l ≠ p`
in a finite set `S` choose a place `w l`, and a map `g l` of `𝔤_ℂ` that has the denominator `b > 0`
with its inverse. By strong approximation there is a lattice `t c` of denominator `d b` where `c` is
`g l` at `w l` for `l ∈ S`, and `1` at `w l` for the other `l`. It bounds the conjugates of `A` if
`t g` does so at the chosen places (`near`).
The places are those of a field `F'` that `ς` fixes, so that the two components that `A` joins are
moved alike. Each `g l` must keep `M` and come from an `l`-adic map of `𝔤 ⊗ F` that is `1` at the
other places (`IsExtensionByOne`). -/
theorem IsBoundedIn.exists_isBoundedIn_mul (fixes : ∀ z ∈ F', m.ς z = z)
    {S : Finset ℕ} (off : L.p ∉ S) {g : ℕ → GL (Fin n) ℂ}
    (extension : ∀ (l : ℕ) [Fact l.Prime], l ∈ S → ∃ G, X.IsExtensionByOne (w l) F' (g l) G)
    (commute : ∀ (l : ℕ) [Fact l.Prime], l ∈ S → Commute (g l).1 (D.proj M.complexSpan))
    {b : ℕ} (pos : 0 < b) (bounded : ∀ (l : ℕ) [Fact l.Prime], l ∈ S →
      (w l).abs.IsBoundedWithInverse ((w l).abs b)⁻¹ (g l))
    (near : ∀ (l : ℕ) [Fact l.Prime], l ∈ S → ∀ v ψ, (w l).Carries F' v ψ →
      let a := (g l).map ψ.toRingHom
      L.IsBoundedBlock k v m.q m.A (t ⟨l, v⟩ * a) (conjMaps t m.ς ⟨l, v⟩ * a)) :
    ∃ c : WithPrime → GL (Fin n) ℂ,
      (∀ (l : ℕ) [Fact l.Prime], c ⟨l, w l⟩ = if l ∈ S then g l else 1) ∧
      m.IsBoundedIn k (d * b) (t * c) := by
  -- Strong approximation joins the extensions `G l`, and `1` outside `S`, to a limit `a` of
  -- rational maps.
  have parts (l) [Fact l.Prime] : ∃ G ∈ X.datum.elementaryGroup ⊤,
      (l ∉ S → G = 1) ∧ (l ∈ S → X.IsExtensionByOne (w l) F' (g l) G) := by
    by_cases hl : l ∈ S
    · exact (extension l hl).imp fun G h ↦ ⟨h.mem, by simp [hl, h]⟩
    · simp [hl]
  choose G mem eq_one isExtension using parts
  obtain ⟨a, ha, part : ∀ (l : ℕ) [Fact l.Prime], localPart l a = G l⟩ :=
    (X.isFaithful T.isFaithful).exists_mem_adelicClosure_localPart_eq S mem eq_one
  -- At each place `G l` has one block `c` on the components over `F'`. It keeps `M_ℂ`, has the
  -- denominator `b` and keeps `A` bounded.
  have each (r : WithPrime) : ∃ c : GL (Fin n) ℂ,
      (∀ φ : ℂ ≃+* ℂ, (∀ z ∈ F', φ z = z) → X.HasBlock r.v.ofPadic φ φ (G r.l).1 c.1) ∧
      Commute c.1 (D.proj M.complexSpan) ∧ r.v.abs.IsBoundedWithInverse (r.v.abs b)⁻¹ c ∧
      L.IsBoundedBlock k r.v m.q m.A (t r * c) (conjMaps t m.ς r * c) := by
    obtain ⟨l, v⟩ := r
    by_cases chosen : l ∈ S ∧ ∃ ψ, (w l).Carries F' v ψ
    · -- Above a chosen place it is a conjugate of `g`, and the projection onto `M` is rational.
      obtain ⟨hl, ψ, carries⟩ := chosen
      have keeps : Commute ((g l).map ψ.toRingHom).1 (D.proj M.complexSpan) := by
        simpa [← D.map_proj, Function.comp_def] using! (commute l hl).map ψ.mapMatrix
      exact ⟨_, (isExtension l hl).near v ψ carries, keeps,
        carries.isBoundedWithInverse_map (bounded l hl), near l hl v ψ carries⟩
    · -- Elsewhere it is `1`.
      refine ⟨1, ?_, .one_left _, v.isBoundedWithInverse_one pos,
        by simpa using lattice.isBoundedBlock ⟨l, v⟩⟩
      by_cases hl : l ∈ S
      · exact (isExtension l hl).far v (not_and.1 chosen hl)
      · simp [eq_one l hl, WeilRestriction.HasBlock.one]
  choose c block keeps den mark using each
  have first (r : WithPrime) : X.HasBlock r.v.ofPadic 1 1 (G r.l).1 (c r).1 :=
    block r 1 fun _ _ ↦ rfl
  -- A matrix determines its blocks. So `c` is `g` at the chosen places and `1` outside `S`, and the
  -- component `ς` is multiplied by the same map as the first.
  have value (l) [Fact l.Prime] (hl : l ∈ S) : c ⟨l, w l⟩ = g l := by
    have given : X.HasBlock (w l).ofPadic 1 1 (G l).1 (g l).1 :=
      (isExtension l hl).near _ 1 ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩ 1 fun _ _ ↦ rfl
    exact (first ⟨l, w l⟩).unique given
  have outside (r : WithPrime) (hr : r.l ∉ S) : c r = 1 :=
    (first r).unique (by simp [eq_one _ hr, WeilRestriction.HasBlock.one])
  have conj (r : WithPrime) : c r = conjMaps c m.ς r :=
    (block r _ fixes).unique (first ⟨r.l, r.v.twist m.ς⟩).of_twist
  refine ⟨c, fun l _ ↦ ?_, ?_⟩
  · split_ifs with hl <;> simp [value, outside, hl]
  -- Multiply the adelic map `G₀` of `t` by `a`. Each condition on `t` passes to `t c`.
  obtain ⟨G₀, rational, acts⟩ := lattice.exists_hasBlock
  exact {
    exists_hasBlock := ⟨G₀ * a, rational.mul_right ha,
      fun r ↦ by simpa [part] using (acts r).mul (first r)⟩
    bounded r := by simpa [mul_comm] using (lattice.bounded r).mul (den r)
    bounded_prime v := by simpa [outside ⟨_, v⟩ off] using lattice.bounded_prime v
    commute r ne := (lattice.commute r ne).mul_left (keeps r)
    isBoundedBlock r := by simpa only [conjMaps, Pi.mul_apply, map_mul, ← conj] using mark r }

/-- **Few lattices allow only small poles off `p`.** Let `B` be prime to `p`, `M` semisimple and
`c > 0`.
Let the conjugates of `A` be bounded in the lattice of `t`. At a place over each prime of `B` let
some nilpotent vector `e` of `M_ℂ` have the denominator `B`, on the simple ideal `𝔢` up to `c`, with
the conjugates bounded in the lattices of all `t exp (i e)` (`HasPoleAt`). If, up to agreement on
`𝔢`, they are bounded in at most `N` lattices of denominator `d n! Bⁿ`, then `B ≤ N c`. The places
are those of a subfield `F'` of `F` that `ς` fixes. -/
theorem HasFewLattices.le_of_hasPoleAt (hM : D.IsSemisimpleSubalgebra M.complexSpan)
    (few : m.HasFewLattices k (d * (n.factorial * B ^ n)) N 𝔢)
    (ideal : D.IsSimpleIdeal M.complexSpan 𝔢) (not_dvd : ¬ L.p ∣ B) (pos : 0 < c)
    (le : F' ≤ X.F) (fixes : ∀ z ∈ F', m.ς z = z)
    (near : ∀ (l : ℕ) [Fact l.Prime], l ∣ B →
      ∃ (w : PadicPlace l) (e h : _), m.HasPoleAt k B t 𝔢 c F' w e h) :
    B ≤ N * c := by
  -- Over each prime `l` choose a place `w l`, and over those of `B` one at which `e l` has a pole.
  have B_pos : 0 < B := Nat.pos_of_ne_zero fun zero ↦ not_dvd (by simp [zero])
  have dvd_iff {l} [prime : Fact l.Prime] : l ∣ B ↔ l ∈ B.primeFactors := by
    simp [prime.out, B_pos.ne']
  simp only [dvd_iff] at near not_dvd
  have places (l) [Fact l.Prime] : ∃ w : PadicPlace l,
      l ∈ B.primeFactors → ∃ e h, m.HasPoleAt k B t 𝔢 c F' w e h := by
    by_cases hl : l ∈ B.primeFactors <;> simp [hl, near]
  choose w near using places
  choose! e h pole using near
  -- The maps `g i = exp (i e)` extend by one from the chosen places, with the denominator `n! Bⁿ`.
  let g (i l : ℕ) := D.expAdUnit ((i : ℂ) • e l)
  have extension (i l) [Fact l.Prime] (hl : l ∈ B.primeFactors) :
      ∃ G, X.IsExtensionByOne (w l) F' (g i l) G :=
    X.exists_isExtensionByOne_expAdUnit le (D.isNilpotent_ad_smul (pole l hl).lie_eq i)
      fun ψ carries ↦
        funext fun a ↦ by simpa using .inl (congrFun ((pole l hl).comp_eq ψ carries) a)
  have commute (i l) [Fact l.Prime] (hl : l ∈ B.primeFactors) :
      Commute (g i l).1 (D.proj M.complexSpan) :=
    D.commute_expAdUnit_proj (hM.ad_mem _ (smul_mem _ _ (pole l hl).e_mem))
  have bounded (i l) [Fact l.Prime] (hl : l ∈ B.primeFactors) :
      (w l).abs.IsBoundedWithInverse ((w l).abs (n.factorial * B ^ n : ℕ))⁻¹ (g i l) := by
    have e_le : (w l).abs.supNorm ((i : ℂ) • e l) ≤ ((w l).abs B)⁻¹ := by
      grw [supNorm_smul, (pole l hl).e_le, PadicPlace.abs_natCast_le_one (m := i), one_mul]
    exact D.isBoundedWithInverse_expAdUnit B_pos e_le
  -- Multiply `t` by families `g' i` that have these values at the chosen places.
  choose g' above bound using fun i ↦ lattice.exists_isBoundedIn_mul fixes not_dvd
    (extension i) (commute i) (by positivity) (bounded i)
    fun l _ hl ↦ (pole l hl).isBoundedBlock i
  -- Two lattices `i ≠ j` agree on `𝔢`, so `B` divides `(j - i) c`.
  obtain ⟨i, j, ne, agree : ∀ r : WithPrime, ∀ z ∈ 𝔢,
      r.v.abs.supNorm ((t r * g' i r).1 *ᵥ z) = r.v.abs.supNorm ((t r * g' j r).1 *ᵥ z)⟩ :=
    few (fun i : Set.Iic N ↦ t * g' i) (by simp) (bound ·)
  have dvd : (B : ℤ) ∣ (j - i) * c := PadicPlace.natCast_dvd_of_forall_abs_le fun l _ hl ↦ by
    refine ⟨w l, mod_cast (pole l (dvd_iff.1 hl)).abs_sub_mul_le (a := i) (b := j) ideal ?_⟩
    simpa only [above, dvd_iff.1 hl, ite_true] using! agree ⟨l, w l⟩
  have distance : (j - i : ℤ).natAbs ≤ N := by grind
  calc B ≤ ((j - i) * c : ℤ).natAbs :=
      Int.natAbs_le_of_dvd_ne_zero dvd (by simp [sub_eq_zero, Subtype.val_inj, ne.symm, pos.ne'])
    _ ≤ N * c := by grw [Int.natAbs_mul, distance, Int.natAbs_natCast]

end ToralMark

end ToralLift

end CongruenceTower

end HermitianDatum
