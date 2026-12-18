import Lib.Arithmetic.DivisorBound
import Lib.Lie.Norm.Grading
import New.Period.ToralLift.Basic
import New.Period.ToralLift.Pigeonhole
import New.Period.ToralLift.RationalLift

/-!
# Small lifts from one self-isogeny

This file bounds the lift: a point over `𝔽_p` has a lift with a torus of small denominator once the
torus of Frobenius splits at many small primes. For an ordinary elliptic curve with Frobenius `π`
these are primes that split in `ℚ(π)`. Let `y` reduce to the point `B` over `𝔽_p`, with Frobenius
`u` on level structures. A *toral lift* (`ToralLift`, in `Basic`) is a point fixed by a rational
torus and thought of as isogenous to `y` modulo `p`; `torusAt w` is its torus carried to `y` at a
place `w`, and its size bounds the denominators.
The *torus of* a matrix `g` is the space of the `z` with `ad z` a
polynomial in `g` (`polynomialsIn`). A rational matrix `A` confines the torus to its commutant.
`Main` takes `A = 0`, which asks for nothing, and `Denominator.Torus.Existence` a projection onto a
subalgebra.

The goal (`HasReductionAt.exists_toralLift`, put together in `Main` from
`exists_isSelfIsogeny_le_polynomialsIn` and `IsRationalForm.exists_toralLift_torusAt_eq`): let the
tower be quasi-split with bounded constants (`IsBoundedQuasiSplit`), and let `A` be a Hodge class at
`y` of norm at most that of the identity (`IsHodgeMatrix`) and of small denominator. At each split
place off `p` (`AtSplitPlaces`) let there be a cocharacter `ν` over `ℤ_l`, central among the vectors
that commute with `A` and `log u`, with `log u` in the torus of `ad ν` (`IsCentralGrading`).
Then some small lift has a torus that contains `log u` and
commutes with it and with `A`. Values of the `ν` are Hecke operators, and two of them give a
self-isogeny `g` of small denominator (`Pigeonhole`). At one of the two primes the torus of `g`
contains `ν`, and so `log u`. Lift an isogenous point at which `g` and a power of `u` become
rational maps `ε` and `δ` (`RationalLift`). At that prime `δ` is a polynomial in `ε`. This relation
is rational, so `log u` lies in the torus of `g` at all primes off `p`, and the relation also bounds
the isogeny to the lift. `Main` applies this to the cocharacters of any lift of the least size, and
finds that this size is small.
-/

open Matrix Submodule Algebra FiniteAdele
open scoped Matrix.Norms.Elementwise

/-! ### Notation

`T.K` is the group of integral adelic automorphisms of `𝔤` that are `1` modulo the level `T.M`, a
multiple of `4`. At a place `w` over `l`, `w.actionAt u` is the `l`-component of `u ∈ T.K` as a
complex matrix and `T.logAt w u ∈ 𝔤_ℂ` is its logarithm. `adelicClosure` is the closure of the
rational automorphisms, and `D.Frame ℚ_[l]` is the type of Chevalley bases of `𝔤 ⊗ ℚ_l`. *Small*
means at most `τ (s + c)`, where `τ s` bounds `p` and the data (`GrowthScale`); the numerals `c`
only say "polynomial in `τ s`". A property holds *at split places* (`AtSplitPlaces`) if it holds
wherever `ℤ_l` contains certain small algebraic numbers; many small primes have such a place
(`AtSplitPlaces.exists_many`). -/

namespace HermitianDatum.CongruenceTower

variable {n p l : ℕ} [Fact p.Prime] [Fact l.Prime] {D : HermitianDatum n} {T : D.CongruenceTower}
  [T.IsCanonical] {σ τ : GrowthScale} {s F : ℕ} {a η : T.primeToPHeckeGroup p}
  {w : PadicPlace l} {u : T.K} {ν : Fin n → ℂ} {A : Matrix (Fin n) (Fin n) ℚ}
  {S : Submodule ℂ (Fin n → ℂ)}

/-! ### Components at a place -/

/-- The prime-to-`p` Hecke group acts on `𝔤_ℂ` by automorphisms of the Lie algebra. -/
theorem actionAt_hecke_mem_autGroup : w.actionAt a ∈ D.autGroup ℂ :=
  ((coe_mem_autGroup a).map _).map _

/-- At a place off `p`, the component away from `p` of `u ∈ T.K` acts as `u` does. -/
theorem actionAt_eq_of_eq_away (ne : l ≠ p) (eq : a = FiniteAdele.away p u.1) :
    (w.actionAt a).1 = (w.actionAt u).1 :=
  congr(($((congrArg _ eq).trans (localPart_away_of_ne ne))).1.map w.ofPadic)

/-- If `a⁻¹ η a` is the prime-to-`p` part of a rational matrix `δ`, then `a δ = η a` at each place
away from `p`. -/
theorem semiconjBy_actionAt {δ : D.rationalGroup} (eq : (Symmetry.hecke T δ).away p = a⁻¹ * η * a)
    (ne : l ≠ p) : SemiconjBy (w.actionAt a).1 (δ.1.1.map (↑)) (w.actionAt η).1 := by
  have rational : (w.actionAt (a⁻¹ * η * a)).1 = δ.1.1.map (↑) := by
    rw [← eq]
    exact congrArg Units.val
      ((congrArg _ (localPart_away_of_ne ne)).trans (Symmetry.map_component_hecke w δ))
  simp [SemiconjBy, ← rational, mul_assoc]

/-! ### Values of cocharacters -/

variable (T u w ν A S) in
/-- A *central grading* at the place `w` over `l`: a cocharacter, defined over `ℤ_l`, that
generates a torus `S` through Frobenius. A *grading* is a vector `ν` with `ad ν` diagonalisable with
integer eigenvalues, its degrees.
Let `J` be the algebra of the vectors that commute with the rational matrix `A` and
with `log u`; for `A = 0` it is the centraliser of `log u`. We ask that `ν` be defined over `ℤ_l`,
fixed by `u` and central in `J`, and that the torus `S` of `ad ν` contain `log u`. For example, let
`A = 0`, and let the `l`-adic Tate module of an ordinary elliptic curve have a basis of eigenvectors
of Frobenius; take `ν = diag(1, -1)` in this basis. For the square of that curve, with
`𝔤 = 𝔰𝔩₂ × 𝔰𝔩₂` and `A` the projection onto the diagonal, `J` is the line of `(ν, ν)`, while the
centraliser of `log u` is a plane. -/
structure IsCentralGrading : Prop where
  /-- The degrees of `ν` lie in `[-8 ^ n, 8 ^ n]`. This is the bound with which
  `exists_isBoundedGrading` replaces a semisimple element by a grading. -/
  isBoundedGrading : D.IsBoundedGrading (8 ^ n) ν
  /-- It is defined over `ℤ_l`. -/
  mem_padicInt : ∀ i, ν i ∈ w.padicInt
  /-- `u` fixes it. -/
  fixes : (w.actionAt u).1 *ᵥ ν = ν
  /-- `S` consists of the `z` with `ad z` a polynomial in `ad ν`. -/
  polynomialsIn_eq : D.polynomialsIn (D.ad ℂ ν) = S
  logAt_mem : T.logAt w u ∈ S
  /-- It commutes with `A`. -/
  mem_commutant : ν ∈ D.commutant (A.map (↑))
  /-- It commutes with `J`. -/
  le_kerAd : D.commutant (A.map (↑)) ⊓ D.kerAd (T.logAt w u) ≤ D.kerAd ν

omit [T.IsCanonical] in
/-- **The Hecke operator of a central grading.** Let the tower satisfy `IsBoundedQuasiSplit σ τ s`.
At a split place over `l` (`AtSplitPlaces`) let `ν` be a central grading (`IsCentralGrading`). Then
the value `ν(c)` of its cocharacter at some `c` with `|c| < 1` is the `l`-component of an element
`a` of the closure of the rational automorphisms. This `a` is `1` at all other primes, commutes with
`A` and `u`, and has the denominator `l ^ e` with the bounded exponent `e = τ.dim (s + 80)`. It
imitates the Hecke operator `diag(l, 1)` at `l`. -/
theorem IsBoundedQuasiSplit.atSplitPlaces_exists_hecke_eq_gradingCocharacter
    (hT : T.IsBoundedQuasiSplit σ τ s) :
    τ.AtSplitPlaces (s + 401) fun w ↦ ∀ ν S, T.IsCentralGrading w.v u ν A S →
      ∃ a : D.adelicClosure, (∀ (q : ℕ) [Fact q.Prime], q ≠ w.l → localPart q a.1 = 1) ∧
        HasDenominator (w.l ^ τ.dim (s + 80)) a.1 ∧ a.1 ∈ centralizer A ∧ Commute a.1 u.1 ∧
          ∃ c : ℂˣ, w.v.abs c < 1 ∧ w.v.actionAt a = D.gradingCocharacter ν c := by
  refine (hT.atSplitPlaces_exists_map_eq_gradingCocharacter le_rfl).mono le_rfl ?_
  rintro ⟨l, w⟩ values ν S central
  obtain ⟨c, nonunit, ⟨t, elementary, value⟩, bounded⟩ :=
    values ν central.isBoundedGrading central.mem_padicInt
  -- Take the element that is `t = ν(c)` at `l` and `1` elsewhere.
  have denominator : HasDenominator (l ^ τ.dim (s + 80)) (placeAt l t) := by
    -- The bound at the place `w` is a bound over `ℚ_l`.
    rw [← value, w.isBoundedWithInverse_map_ofPadic, ← map_natCast w.ofPadic, w.abs_ofPadic]
      at bounded
    exact hasDenominator_placeAt (NeZero.pos _) bounded
  -- It commutes with each `X` whose `l`-component commutes with `ad ν`, as those of `A` and `u` do.
  have commute {X} (hX : Commute ((Matrix.map X (component l)).map w.ofPadic) (D.ad ℂ ν)) :
      Commute (placeAt l t).1 X := by
    have image : Commute ((X.map (component l)).map w.ofPadic) (t.map w.ofPadic).1 :=
      value ▸ central.isBoundedGrading.commute_gradingCocharacter hX
    have padic : Commute (X.map (component l)) t.1 :=
      .of_map (f := w.ofPadic.mapMatrix) (map_injective w.ofPadic.injective) image
    exact .symm (semiconjBy_placeAt padic)
  have with_A : Commute (A.map (↑)) (D.ad ℂ ν) :=
    (LieLattice.mem_commutant.1 central.mem_commutant).symm
  have with_u : Commute (w.actionAt u).1 (D.ad ℂ ν) :=
    (actionAt_mem_autGroup _ u ν).trans (by rw [central.fixes])
  -- It is a product of unipotent elements, so a limit of rational ones by strong approximation.
  exact ⟨⟨placeAt l t, T.isFaithful.strong_approximation elementary⟩, localPart_placeAt_of_ne,
    denominator, commute (by simpa [Function.comp_def] using! with_A), Units.ext (commute with_u),
    c, nonunit, by simpa [PadicPlace.actionAt] using value⟩

/-! ### Rational forms -/

namespace DeRhamPrime

variable {v : PadicPlace p} [T.GoodReduction v] {m : ℕ}
  {R : T.DeRhamPrime v m} {g : R.StructureGroup} {x y : D.domain}
  {E : Matrix (Fin m) (Fin n) ℂ} {δ : D.rationalGroup}

namespace StructureGroup.IsRationalForm

variable (form : g.IsRationalForm x a E δ)
  (neat : localPart 2 g.1.1 ∈ padicCongruenceSubgroup 2 (2 ^ 2))
include form neat

/-- Let `g` be conjugate to the rational automorphism `δ` away from `p` (`form`), and let its
`2`-component be `1` modulo `4` (`neat`). Let the complex matrix `G` be conjugate to `δ` under an
automorphism `c`, as the matrix of `g` at a place off `p` is. Then all positive powers of `G`
generate the same algebra as one `ad z`. -/
theorem exists_adjoin_pow_eq {c G} (hc : c ∈ D.autGroup ℂ)
    (conj : SemiconjBy c.1 (δ.1.1.map (↑)) G) :
    ∃ z, ∀ i > 0, adjoin ℂ {G ^ i} = adjoin ℂ {D.ad ℂ z} := by
  -- This holds for the matrix of `g` at a place over `2`, which `c' = c a⁻¹` conjugates to `G`.
  let w := PadicPlace.chosen 2
  obtain ⟨z, same : ∀ i > 0, adjoin ℂ {(w.actionAt g.1).1 ^ i} = adjoin ℂ {D.ad ℂ z}⟩ :=
    D.isKilling.exists_adjoin_pow_eq ((coe_mem_autGroup g.1).map _)
      (norm_sub_one_lt_one_div neat) w.ofPadic
  let c' := c * (w.actionAt a)⁻¹
  replace conj : SemiconjBy c'.1 (w.actionAt g.1).1 G :=
    conj.mul_left (semiconjBy_actionAt form.away_eq R.ne_two.symm).units_inv_symm_left
  have log : SemiconjBy c'.1 (D.ad ℂ z) (D.ad ℂ (c'.1 *ᵥ z)) :=
    mul_mem hc (inv_mem actionAt_hecke_mem_autGroup) z
  -- Two matrices are polynomials in each other if and only if their conjugates are.
  refine ⟨c'.1 *ᵥ z, fun i pos ↦ ?_⟩
  simpa [le_antisymm_iff, adjoin_le_iff, (conj.pow_right i).mem_adjoin_iff log,
    log.mem_adjoin_iff (conj.pow_right i)] using same i pos

/-- **From a rational form to a toral lift.** Let `g` be congruent to `1` modulo `4` at `2`
(`neat`), and let it act on level structures away from `p` as `a δ a⁻¹`, where the rational
automorphism `δ` fixes `x`. Let zeros of forms transfer from `x` to `y` with the matrix `a` and the
constant `b` (`TransfersVanishing`). Then `y` has a toral lift at `p` (`ToralLift`) whose torus at
each place off `p` is the torus of `g`. It is small if the data are. Let `F δ` and `F δ⁻¹` be
integral, let `τ s` bound `p`, `b`, `F` and the Killing discriminant (`DiscrLE`, which also bounds
the rank). Then the size of the lift is at most `τ (s + 105)`. -/
theorem exists_toralLift_torusAt_eq {b} (pos : 0 < b) (transfers : T.TransfersVanishing v b a x y) :
    ∃ L : T.ToralLift y, L.p = p ∧
      (∀ (l : ℕ) [Fact l.Prime] (w : PadicPlace l), l ≠ p →
        L.torusAt w = D.polynomialsIn (w.actionAt g.1).1) ∧
      ∀ {F : ℕ} {τ : GrowthScale} {s : ℕ}, D.IsHecke F δ → D.DiscrLE τ s →
        p ≤ τ s → b ≤ τ s → F ≤ τ s → L.size ≤ τ (s + 105) := by
  -- A neighbour `χ` is a deck transformation `ι`, with a marking `κ`, times a Hecke map `β`. So
  -- `a = κ β` away from `p`, and `β` has denominator `b`.
  obtain ⟨χ, χ_den, χ_eq⟩ := transfers.exists_neighbour
  obtain ⟨ι, deck, β, rfl⟩ := χ.exists_eq_deckGroup_mul_hecke
  obtain ⟨φ, z, κ, marking, ι_eq : ι.adelicMatrix = κ.1⟩ := exists_marking_of_mem_deckGroup deck
  have hβ : D.IsHecke b β := ⟨pos, β.2, by simpa using! χ_den.mul_left_of_mem (inv_mem deck)⟩
  have a_eq : a = (ι * .hecke T β).away p :=
    Subtype.ext (χ_eq.trans away_coe_primeToPHeckeGroup).symm
  -- The map `δ` fixes `x`, so it is a Hodge class there, and `δ' = β δ β⁻¹` is one at `β x`. Away
  -- from `p` it is `κ⁻¹ g κ`, as `δ = a⁻¹ g a`.
  let δ' := β * δ * β⁻¹
  have hodge : D.IsHodgeMatrix δ'.1.1 (β.1 • x.1) :=
    (IsRealAut.isHodgeMatrix δ.2 x.2 form.ratAct_eq).of_semiconjBy β.2 (β.1.mk_semiconjBy _)
  have δ'_eq : (Symmetry.hecke T δ').away p = (ι.away p)⁻¹ * g.1 * ι.away p := by
    simp [δ', form.away_eq, a_eq, mul_assoc]
  -- Take the lift `β x` with the level structure `κ` and the torus `𝔷` of `δ'`.
  -- Zeros transfer from `β x` with any multiple of `b * b` as constant.
  let 𝔷 := D.polynomialsIn δ'.1.1
  have span : 𝔷.complexSpan = D.polynomialsIn (δ'.1.1.map (↑)) := D.piBaseChange_polynomialsIn _
  let size := b * b * (p * D.cocharacterDen 𝔷)
  have size_pos : 0 < size := by positivity [NeZero.pos p, D.cocharacterDen_pos (𝔷 := 𝔷)]
  let L : T.ToralLift y :=
    { p, x := β.1 • x.1, w := κ, 𝔷, size, size_pos
      dvd_size := dvd_mul_left ..
      exists_marking := ⟨φ, _, marking⟩
      isTorusAt := hodge.isTorusAt_polynomialsIn
      polynomialsIn_le := span ▸ fun _ ↦ D.polynomialsIn_mono
      exists_transfersVanishing :=
        ⟨v, ‹_›, ‹_›, y.2, ι_eq ▸ transfers.ratAct hβ χ_eq (dvd_mul_right ..) size_pos⟩ }
  refine ⟨L, rfl, fun l _ w ne ↦ ?_, fun {F τ s} hecke discr p_le b_le F_le ↦ ?_⟩
  · -- Conjugation by `κ` maps polynomials in `δ'` onto polynomials in `g`.
    rw [ToralLift.torusAt, span,
      ← actionAt_eq_of_eq_away (a := ι.away p) ne (congrArg (away p) ι_eq)]
    exact D.map_polynomialsIn actionAt_hecke_mem_autGroup (semiconjBy_actionAt δ'_eq ne)
  -- By neatness `δ'` generates the algebra of some `ad z`, so the centraliser of `𝔷` is its
  -- commutant. This has a small denominator, as `δ'` is a small Hodge class.
  obtain ⟨z, adjoin_eq⟩ :
      ∃ z, ∀ i > 0, adjoin ℂ {δ'.1.1.map ((↑) : ℚ → ℂ) ^ i} = adjoin ℂ {D.ad ℂ z} :=
    form.exists_adjoin_pow_eq neat (D.map_mem_autGroup _ (rationalGroup_le_autGroup β.2))
      ((β.1.mk_semiconjBy _).map (Rat.castHom ℂ).mapMatrix)
  have centralizer_eq : 𝔷.centralizer = D.commutant δ'.1.1 :=
    centralizer_polynomialsIn (by simpa using adjoin_eq 1 one_pos)
  have hecke' : D.IsHecke (b * F * b) δ' := (hβ.mul hecke).mul hβ.inv
  have den_le : δ'.1.1.den ≤ τ (s + 2) :=
    (Nat.le_of_dvd hecke'.pos hecke'.den_dvd).trans (by small)
  have centralizer_le : D.den 𝔷.centralizer ≤ τ (s + 102) :=
    centralizer_eq ▸ hodge.den_commutant_le (discr.mono le_self_add) den_le
  have torus_le : D.cocharacterDen 𝔷 ≤ τ (s + 103) := by small [discr.natAbs_det_le]
  show b * b * (p * D.cocharacterDen 𝔷) ≤ τ (s + 105)
  small

end StructureGroup.IsRationalForm

namespace PrimeFieldPoint

variable {B : R.PrimeFieldPoint y u}

namespace RationalLift

variable (L : B.RationalLift g) (ne : l ≠ p)

include ne

/-- Let `f = L.f > 0` be the exponent for which the power `φ ^ f` of the descent datum has a
rational form at the lift `L`; away from `p` it acts as `u ^ f`. At a place `w` over `l ≠ p`, its
complex matrix and `ad (log u)` generate the same algebra over `ℂ`, that is, each is a polynomial in
the other. -/
theorem adjoin_frobenius_pow :
    adjoin ℂ {(w.actionAt (B.descentDatum ^ L.f).1).1} = adjoin ℂ {D.ad ℂ (T.logAt w u)} := by
  -- Let `U` be the matrix of `u` at `w`. Then `U ^ f` generates the same algebra as any of its
  -- powers, and one of these is a polynomial in `ad (log u)`. Conversely `ad (log u)` is a
  -- polynomial in every power of `U`.
  let U := (w.actionAt u).1
  have frobenius_eq : (w.actionAt (B.descentDatum ^ L.f).1).1 = U ^ L.f := by
    rw [Prod.pow_fst, map_pow, Units.val_pow_eq_pow_val, actionAt_eq_of_eq_away ne B.away_eq]
  obtain ⟨z, adjoin_eq⟩ : ∃ z, ∀ i > 0, adjoin ℂ {(U ^ L.f) ^ i} = adjoin ℂ {D.ad ℂ z} :=
    frobenius_eq ▸ L.frobeniusForm.exists_adjoin_pow_eq (localPart_two_mem (pow_mem B.mem_K L.f))
      actionAt_hecke_mem_autGroup (semiconjBy_actionAt L.frobeniusForm.away_eq ne)
  obtain ⟨i, pos, mem⟩ : ∃ i > 0, U ^ i ∈ adjoin ℂ {D.ad ℂ (T.logAt w u)} :=
    exists_actionAt_pow_mem_adjoin w u
  rw [frobenius_eq]
  apply le_antisymm
  · calc adjoin ℂ {U ^ L.f} = adjoin ℂ {D.ad ℂ z} := by simpa using adjoin_eq 1 one_pos
      _ = adjoin ℂ {(U ^ i) ^ L.f} := by rw [pow_right_comm, adjoin_eq i pos]
      _ ≤ adjoin ℂ {D.ad ℂ (T.logAt w u)} := adjoin_singleton_le (pow_mem mem _)
  · exact adjoin_singleton_le (ad_logAt_mem_adjoin_pow L.pos)

/-- At a place off `p`, `ad (log u)` is a polynomial in `g` if and only if the rational form `δ` of
`u ^ f` is a complex polynomial in the rational form `ε` of `g`. -/
theorem logAt_mem_iff : T.logAt w u ∈ D.polynomialsIn (w.actionAt g.1).1 ↔
    L.δ.1.1.map (↑) ∈ adjoin ℂ {L.ε.1.1.map ((↑) : ℚ → ℂ)} := by
  rw [← (semiconjBy_actionAt (w := w) L.frobeniusForm.away_eq ne).mem_adjoin_iff
    (semiconjBy_actionAt L.form.away_eq ne)]
  simpa [adjoin_le_iff] using congr($(L.adjoin_frobenius_pow (w := w) ne) ≤ _).symm

end RationalLift

/-!
### A small self-isogeny

From here on `τ s` bounds `p`, the tower satisfies the standing hypothesis `IsBoundedQuasiSplit` at
the index `s`, and `A` commutes with `ad y` and has a Hodge norm at most that of the identity
(`IsHodgeMatrix`).
-/

variable (hT : T.IsBoundedQuasiSplit σ τ s) (hp : p ≤ τ s) (hA : D.IsHodgeMatrix A y)

namespace IsSelfIsogeny

variable (self : B.IsSelfIsogeny g) (keeps : g.1.1 ∈ centralizer A) (ne : l ≠ p)
include self keeps ne

/-- Let the self-isogeny `g` commute with `A`, and let `u` be Frobenius on level structures. A
vector `z` for which `ad z` is a polynomial in `g`, at a place off `p`, commutes with `A` and with
`log u`. -/
theorem polynomialsIn_le_commutant_inf_kerAd :
    D.polynomialsIn (w.actionAt g.1).1 ≤ D.commutant (A.map (↑)) ⊓ D.kerAd (T.logAt w u) := by
  -- The matrix `G` of `g` commutes with `A` and with `u`, so with `log u`. Polynomials in `G` do
  -- the same.
  set G := (w.actionAt g.1).1
  have with_A : Commute (A.map (↑)) G := by
    simpa [Function.comp_def] using!
      ((keeps.map (component l).mapMatrix).map w.ofPadic.mapMatrix).symm
  have frobenius : Commute G (w.actionAt u).1 := by
    rw [← actionAt_eq_of_eq_away ne B.away_eq]
    exact ((self.commute.map (MonoidHom.fst ..)).map w.actionAt).units_val
  have log : T.logAt w u ∈ D.commutant G :=
    D.polynomialsIn_le_commutant frobenius (logAt_mem_polynomialsIn u)
  exact le_inf (D.polynomialsIn_le_commutant with_A)
    (D.isKilling.commutant_le_centralizer_polynomialsIn log)

/-- Let the self-isogeny `g` commute with `A`, and at a place `w` off `p` let it be `ν(c)`,
`|c| ≠ 1`, times an integral matrix with integral inverse, where `ν` is central
(`IsCentralGrading`). Then the torus `S` of `ad ν` lies in the torus of `g` at `w`. -/
theorem le_polynomialsIn (central : T.IsCentralGrading w u ν A S) {c : ℂˣ} (nonunit : w.abs c ≠ 1)
    (near : w.abs.IsBoundedWithInverse 1 ((D.gradingCocharacter ν c)⁻¹ * w.actionAt g.1)) :
    S ≤ D.polynomialsIn (w.actionAt g.1).1 := by
  -- At a lift `g` is rational, so its matrix `G` at `w` generates the algebra of some `ad z`.
  set G := (w.actionAt g.1).1
  obtain ⟨L⟩ := self.nonempty_rationalLift
  obtain ⟨z, powers⟩ : ∃ z, ∀ i > 0, adjoin ℂ {G ^ i} = adjoin ℂ {D.ad ℂ z} :=
    L.form.exists_adjoin_pow_eq self.neat actionAt_hecke_mem_autGroup
      (semiconjBy_actionAt L.form.away_eq ne)
  have same : adjoin ℂ {G} = adjoin ℂ {D.ad ℂ z} := by simpa using powers 1 one_pos
  -- The grading `ν` commutes with the torus of `G`, so with `G`.
  have kills : D.polynomialsIn G ≤ D.kerAd ν :=
    (self.polynomialsIn_le_commutant_inf_kerAd keeps ne).trans central.le_kerAd
  have commute : ν ∈ D.commutant G :=
    centralizer_polynomialsIn_le same (Submodule.mem_centralizer_iff'.2 kills)
  -- An eigenvalue of `G` in degree `k` has the size `|c| ^ k`, so determines `k`.
  have polynomial : D.ad ℂ ν ∈ adjoin ℂ {G} := central.isBoundedGrading.ad_mem_adjoin nonunit near
    (LieLattice.mem_commutant.1 commute).symm
  exact central.polynomialsIn_eq.ge.trans (D.polynomialsIn_mono polynomial)

end IsSelfIsogeny

variable (B) (den : A.den ≤ τ s)
include hT hp hA den

variable {S : PadicPlace.WithPrime → Submodule ℂ (Fin n → ℂ)}
  (gradings : τ.AtSplitPlaces s fun w ↦ w.l ≠ p → ∃ ν, T.IsCentralGrading w.v u ν A (S w))
include gradings

/-- **At some place `log u` lies in the torus of a small self-isogeny.** Let `τ s` bound the
denominator of `A`. At every split place `w` off `p` (`AtSplitPlaces`) let a central grading
generate `S w` (`IsCentralGrading`). Then at some place `w` off `p` the space `S w` contains `log u`
and lies in the torus of a self-isogeny `g` that commutes with `A` and has a denominator at most
`τ (s + 2030)`. In the proof `w` is a split place, and the denominator is a bounded power of two
primes of size at most `τ (s + 2020)`. -/
theorem exists_isSelfIsogeny_le_polynomialsIn :
    ∃ g, B.IsSelfIsogeny g ∧ g.1.1 ∈ centralizer A ∧
    (∃ F ∈ Set.Ioc 0 (τ (s + 2030)), HasDenominator F g.1.1) ∧ ∃ w, w.l ≠ p ∧
      T.logAt w.v u ∈ S w ∧ S w ≤ D.polynomialsIn (w.v.actionAt g.1).1 := by
  -- Each of many small primes gives a Hecke operator `a`: a value of its grading at this prime, and
  -- `1` elsewhere. Two of them give the self-isogeny `g = a κ a'⁻¹` with `κ` integral. At the prime
  -- of `a` it is `ν(c) κ`, and so it determines the grading there.
  -- At many small places `w i` off `2 p` there is a grading `ν i`, with a Hecke operator `a i`.
  let e := τ.dim (s + 80)
  have hecke := (hT.atSplitPlaces_exists_hecke_eq_gradingCocharacter (u := u) (A := A)).and_not_dvd
    (NeZero.pos (2 * p)) (by small)
  obtain ⟨I, card : τ (s + 2000) < I.card, places⟩ :=
    ((gradings.and hecke).mono (t := s + 2000) (by omega) fun _ ↦ id).exists_many
  choose w (w_eq : ∀ i, (w i).l = i) (w_le : ∀ i, (w i).l ≤ τ (s + 2020)) grading values
    (not_dvd : ∀ i, ¬ (w i).l ∣ 2 * p) using fun i : I ↦ places i i.2
  have ne (i) : (w i).l ≠ p := fun eq ↦ not_dvd i (eq.dvd.mul_left 2)
  choose ν (central : ∀ i, T.IsCentralGrading (w i).v u (ν i) A (S (w i)))
    using fun i ↦ grading i (ne i)
  choose a off (denominator : ∀ i, HasDenominator ((w i).l ^ e) (a i).1) keeps commute c nonunit
    (value : ∀ i, (w i).v.actionAt (a i) = D.gradingCocharacter (ν i) (c i))
    using fun i ↦ values i (ν i) _ (central i)
  have at_p (i) : localPart p (a i).1 = 1 := off i p (ne i).symm
  have two (i) : localPart 2 (a i).1 = 1 := off i 2 fun eq ↦ not_dvd i (eq.symm.dvd.mul_right p)
  -- By pigeonhole two of them give a self-isogeny `g` that commutes with `A`.
  obtain ⟨i, i', distinct : i ≠ i', g, self : B.IsSelfIsogeny g, kept : g.1.1 ∈ centralizer A,
      κ, g_eq : g.1.1 = (a i).1 * κ.1 * (a i').1⁻¹⟩ :=
    exists_isSelfIsogeny_mem_centralizer (v := v) hT hp hA den at_p keeps commute two
      (by simpa using card)
  -- The denominators multiply.
  have product : HasDenominator ((w i).l ^ e * (w i').l ^ e) g.1.1 :=
    g_eq ▸ ((denominator i).mul_right_of_mem κ.2.2).mul (denominator i').inv
  have small : (w i).l ^ e * (w i').l ^ e ≤ τ (s + 2030) := by small [w_le i, w_le i']
  -- At the prime of `a` the factor `a'` is trivial.
  have trivial : localPart (w i).l (a i').1 = 1 :=
    off i' _ (by rwa [w_eq, w_eq, Subtype.coe_ne_coe])
  have split : (w i).v.actionAt g.1 = D.gradingCocharacter (ν i) (c i) * (w i).v.actionAt κ := by
    simp [← value, PadicPlace.actionAt, g_eq, trivial]
  have near : (w i).v.abs.IsBoundedWithInverse 1
      ((D.gradingCocharacter (ν i) (c i))⁻¹ * (w i).v.actionAt g.1) := by
    simpa [split] using isBoundedWithInverse_actionAt (w i).v κ
  exact ⟨g, self, kept, ⟨_, ⟨NeZero.pos _, small⟩, product⟩, w i, ne i, (central i).logAt_mem,
    self.le_polynomialsIn kept (ne i) (central i) (nonunit i).ne near⟩

end PrimeFieldPoint

end DeRhamPrime

end HermitianDatum.CongruenceTower

