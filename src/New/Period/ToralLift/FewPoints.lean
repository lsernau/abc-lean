import Lib.Polynomial.Multivariate.TaylorMatrix
import New.Period.Display.Transfer
import New.Period.JetConditions.UpperBound

/-!
# Few translates over one point modulo `p`

This file bounds the number of Hecke translates of a point that are distinct modulo `p`; it is the
count behind the self-isogenies of `Pigeonhole`. `T` is a tower of congruence
quotients of a hermitian domain of dimension `dim`, like the modular curves `X(N)`, and `p` a large
split prime of good reduction (`DeRhamPrime`). A *Hecke element* is an adelic limit of rational
automorphisms of the Lie algebra `𝔤` that preserve the domain, and a *deck map* is an
automorphism of the tower over its
lowest level. The rational matrix `A` on `𝔤` is a *Hodge class* at the point `y` (`IsHodgeMatrix`):
it commutes with `ad y` and has bounded norm, like conjugation by an endomorphism of a CM curve.
Bounds are terms of fast-growing sequences `σ` and `τ` (`GrowthScale`). We assume that `𝔤` is
quasi-split at all primes and `σ s` bounds the constants of the tower (`IsBoundedQuasiSplit`), and
that `τ s` bounds the denominator of `A`. *Small* means at most `τ (s + c)`, roughly a fixed power
of `τ s`.

Main result (`Chart.exists_translatesTo_of_lt_card`): translate `y` by Hecke elements that commute
with `A`. Among more than a small number of translates in one chart whose étale coordinates `t` are
congruent to the same integers `z`, two differ modulo `p` by a deck map that commutes with `A`.

Idea: if `k` translates are inequivalent, `k` modular forms of one degree `d` separate them.
Their products with the monomials in `t - z` are `k d ^ dim` forms of degree `O(d)`, and modulo `p`
no nontrivial combination of them has a high order at all translates. But `small · d ^ dim` linear
conditions force this order. So `k` is small.
-/

open Matrix Matrix.GeneralLinearGroup Set IsLocalRing MvPowerSeries
open FiniteAdele (localPart ofRat)
open MvPolynomial (boxExponent)

noncomputable section

namespace FiniteAdele

variable {n p : ℕ} [Fact p.Prime] {a : GL (Fin n) FiniteAdele} {A : Matrix (Fin n) (Fin n) ℚ}

variable (A) in
/-- The group of the invertible matrices over the finite adeles that commute with the rational
matrix `A`. It singles out the Hecke elements and deck maps that preserve the Hodge class `A`. -/
def centralizer : Subgroup (GL (Fin n) FiniteAdele) where
  carrier := {a | Commute a.1 (A.map ofRat)}
  mul_mem' := Commute.mul_left
  one_mem' := Commute.one_left _
  inv_mem' := Commute.units_inv_left

/-- If `a` commutes with `A`, so does its prime-to-`p` part. -/
theorem away_mem_centralizer (ha : a ∈ centralizer A) : away p a ∈ centralizer A :=
  have placed : placeAt p (localPart p a) ∈ centralizer A :=
    Commute.symm (semiconjBy_placeAt (ha.symm.map (component p).mapMatrix))
  mul_mem ha (inv_mem placed)

/-- The centraliser of `A` is closed in the adelic general linear group. -/
theorem isClosed_centralizer : IsClosed (centralizer A : Set (GL (Fin n) FiniteAdele)) :=
  isClosed_eq (by fun_prop) (by fun_prop)

end FiniteAdele

/-- Let `M` be an invertible matrix of power series, and let the `e a` be distinct exponents of
degree below `N`. The products of the columns of `M` with the monomials `X ^ e a` are independent
modulo the series of order `N`. -/
theorem MvPowerSeries.eq_zero_of_sum_smul_mul_monomial_mem {σ R ι α : Type} [Finite σ] [CommRing R]
    [Fintype ι] [DecidableEq ι] [Fintype α] {M : Matrix ι ι (MvPowerSeries σ R)}
    (unit : IsUnit M.det) {e : α ↪ σ →₀ ℕ} {N : ℕ} (low : ∀ a, (e a).degree < N) {w : ι × α → R}
    (high : ∀ i, ∑ q, w q • (M i q.1 * monomial (e q.2) 1) ∈ idealOfVars σ R ^ N) : w = 0 := by
  -- The combination is `M P`, for polynomials `P j` of degree below `N`. These have order `N`.
  classical
  ext ⟨j, a⟩
  let P (j) := ∑ a, monomial (e a) (w (j, a))
  have product (i) : ∑ j, M i j * P j ∈ idealOfVars σ R ^ N := by
    simpa [P, Fintype.sum_prod_type, Finset.mul_sum, ← mul_smul_comm,
      ← map_smul] using high i
  have order : P j ∈ idealOfVars σ R ^ N := mem_of_sum_smul_mem unit product j
  simpa [P, coeff_monomial] using mem_idealOfVars_pow_iff.1 order _ (low a)

/-- The integral automorphisms of the domain that lie in a group `S` of Hecke elements, as in
`Γ = G(ℤ) ∩ S`. Forms fixed by `S` are modular forms for this group. -/
abbrev HermitianDatum.integralPart {n : ℕ} {D : HermitianDatum n} (S : Subgroup D.adelicClosure) :
    Subgroup D.aut :=
  S.comap (D.toAdelicClosure.comp autToRational)

namespace HermitianDatum.CongruenceTower

open FiniteAdele hiding congruenceSubgroup

variable {n : ℕ} {D : HermitianDatum n} {σ τ : GrowthScale} {s : ℕ} {ι : Type} [Fintype ι]
  {A : Matrix (Fin n) (Fin n) ℚ} {y : D.domain} {T : D.CongruenceTower} [T.IsCanonical]
  (hT : T.IsBoundedQuasiSplit σ τ s) (hA : D.IsHodgeMatrix A y) (den : A.den ≤ τ s)

/-!
### The number of conditions

Each translate of `y` is a point at which a conjugate of `A` is a Hodge class. These points have a
small *test set* (`exists_forcesVanishing_conjugates`): a finite set such that a form with zeros on
its orbit of an order proportional to its weight vanishes at all of them. A zero of order `m` at one
point is about `m ^ dim` linear conditions, so `small · m ^ dim` conditions force a zero of order
`m` at all translates.
-/

/-- The integral automorphisms that are `1` modulo `T.M` as Hecke elements form the arithmetic group
of the lowest model. -/
theorem integralPart_level : integralPart (D.adelicClosure.level T.M) = T.baseModel.Γ :=
  ‹T.IsCanonical›.group_eq ▸
    Subgroup.ext fun _ ↦ toRat_toAdelic_mem_congruenceSubgroup_iff

include hT den in
/-- Let `S` be a group of Hecke elements that are `1` modulo the level `T.M`, and let it contain all
such elements that commute with `A`. Let `Ξ` be the set of the points at which some rational
conjugate of `A` under `S` is a Hodge class. Then `Ξ` has a test set modulo the group `Γ` of
integral automorphisms in `S`: a finite set `𝒩` such that forms vanishing on `Γ 𝒩` to the order
`c (l + 1)`, for `l` their weight, vanish on `Ξ` (`ForcesVanishing`). Here `𝒩` has at most
`τ (s + 180)` points and `c = τ (s + 181)`. These come from the bounds of
`exists_forcesVanishing_isHodgeMatrix` at the index `s + 6`, where the discriminant of `𝔤` is small
(`discrLE`). -/
theorem IsBoundedQuasiSplit.exists_forcesVanishing_conjugates {S : Subgroup D.adelicClosure}
    (le : S ≤ D.adelicClosure.level T.M)
    (contains : ∀ x ∈ D.adelicClosure.level T.M, x.1 ∈ centralizer A → x ∈ S) :
    ∃ 𝒩 : Finset (Fin n → ℝ), 𝒩.card ≤ τ (s + 180) ∧ D.ForcesVanishing (τ (s + 181))
      (Zariski.orbit (integralPart S) 𝒩) {z | ∃ M : Matrix _ _ ℚ,
        (∃ x ∈ S, SemiconjBy x.1.1 (M.map ofRat) (A.map ofRat)) ∧ D.IsHodgeMatrix M z} := by
  -- The denominators of the conjugates divide that of `A`.
  let 𝒟 := {M : Matrix _ _ ℚ | ∃ x ∈ S, SemiconjBy x.1.1 (M.map ofRat) (A.map ofRat)}
  have den_le (M) : M ∈ 𝒟 → M.den ≤ τ (s + 6) := by
    rintro ⟨x, hx, conj⟩
    small [(conj.den_eq (le hx)).ge]
  -- If `γ` of level `T.M` conjugates one of them to another, it commutes with `A` up to `S` on both
  -- sides, so lies in `S`.
  have conj_mem : ∀ γ ∈ T.baseModel.Γ, ∀ M ∈ 𝒟, ∀ M' ∈ 𝒟,
      SemiconjBy γ.1.toRat.1 M M' → γ ∈ integralPart S := by
    rintro γ hγ M ⟨x, hx, conj⟩ M' ⟨x', hx', conj'⟩ moves
    let g' := D.toAdelicClosure (autToRational γ)
    have level : x' * g' * x⁻¹ ∈ D.adelicClosure.level T.M :=
      mul_mem (mul_mem (le hx') (integralPart_level.ge hγ)) (inv_mem (le hx))
    have commute : (x' * g' * x⁻¹).1 ∈ centralizer A :=
      (conj'.mul_left (moves.map ofRat.mapMatrix)).mul_left conj.units_inv_symm_left
    have mem : x' * g' * x⁻¹ ∈ S := contains _ level commute
    rwa [mul_mem_cancel_right (inv_mem hx), mul_mem_cancel_left hx'] at mem
  have index : T.baseModel.Γ.index ≤ τ (s + 1) :=
    hT.sizeLE_baseModel.index_le.trans (hT.size_le s)
  exact (exists_forcesVanishing_isHodgeMatrix hT.discrLE T.baseModel.Γ den_le conj_mem).imp
    fun _ ↦ .imp_left (·.trans (by small))

include hT hA den in
/-- **Few conditions force a zero of high order.** Let the tower satisfy
`IsBoundedQuasiSplit σ τ s`, and let `A` be a Hodge class at `y` of denominator at most `τ s`. Let
the forms `F q` of degree `m > 0` be fixed by the Hecke elements that are `1` modulo the level `T.M`
and commute with `A`. Let there be more than `τ (s + 1100) m ^ dim` of them. Then they have a
nontrivial combination whose translates by all Hecke elements that commute with `A` vanish to order
`m` at `y`. -/
theorem IsBoundedQuasiSplit.exists_sum_smul_mem_vanishingIdeal {F : ι → T.formRing} {m : ℕ}
    (pos : 0 < m) (hF : ∀ q, IsHomogeneous m (F q))
    (fixed : ∀ x ∈ D.adelicClosure.level T.M, x.1 ∈ centralizer A → x • F = F)
    (many : τ (s + 1100) * m ^ D.dim < Fintype.card ι) :
    ∃ c : ι → ℂ, c ≠ 0 ∧ ∀ a : D.adelicClosure, a.1 ∈ centralizer A →
      ∑ q, c q • formToHolomorphic (a • F q) ∈ D.vanishingIdeal y m := by
  -- Let `S` be the group of the Hecke elements of level `T.M` that fix the forms. As a
  -- neighbourhood of `1` it contains a level `N`, so its integral maps form an arithmetic group,
  -- for which the `F q` are forms.
  let S := D.adelicClosure.level T.M ⊓ MulAction.stabilizer D.adelicClosure F
  have near : ∀ᶠ x in nhds 1, x ∈ S := by
    filter_upwards [D.adelicClosure.hasBasis_nhds_one_level.mem_of_mem T.M.pos,
      Filter.eventually_all.2 fun q ↦ (isLocallyConstant_adelic_smul (F q)).eventually_eq 1]
      with x level fixes
    exact ⟨level, funext (by simpa using fixes)⟩
  obtain ⟨N, N_pos, deep : D.adelicClosure.level N ≤ S⟩ :=
    D.adelicClosure.hasBasis_nhds_one_level.eventually_iff.1 near
  have : (D.congruenceSubgroup N).FiniteIndex := D.finiteIndex_congruenceSubgroup N_pos
  have : (integralPart S).FiniteIndex := Subgroup.finiteIndex_of_le (H := D.congruenceSubgroup N)
    fun γ hγ ↦ deep (toRat_toAdelic_mem_congruenceSubgroup_iff.2 hγ)
  have forms (q) : formToHolomorphic (F q) ∈ D.formSpace (integralPart S) (T.weight * m) :=
    (hF q).formToHolomorphic_mem_formSpace fun γ mem ↦ by simpa using congrFun mem.2 q
  have le : integralPart S ≤ T.baseModel.Γ :=
    (Subgroup.comap_mono inf_le_left).trans_eq integralPart_level
  -- By the count on a test set, some combination `c` has a high order at all points at which a
  -- conjugate of `A` under `S` is a Hodge class.
  obtain ⟨𝒩, card_le, spread⟩ :=
    hT.exists_forcesVanishing_conjugates den (S := S) inf_le_left fun x level commute ↦
      ⟨level, fixed x level commute⟩
  have degree := hT.isSmall_baseModel.toIsEmbeddingOfSizeLE
  have dim_le := D.dim_le_rank.trans hT.sizeLE_dim.dim_le
  set Q := τ (s + 300) with hQ
  have large : 2 * (D.dim + 2) * T.weight ^ 2 ≤ Q := by
    small [degree.weight_le.trans (hT.size_le s)]
  have few := calc 𝒩.card * (m * Q ^ 2) ^ D.dim
    _ = 𝒩.card * (Q ^ 2) ^ D.dim * m ^ D.dim := by ring
    _ ≤ τ (s + 1100) * m ^ D.dim := Nat.mul_le_mul_right _ (by small)
  obtain ⟨c, ne, order⟩ := degree.exists_sum_smul_mem_vanishingIdeal le ⟨pos, le_rfl⟩
    (τ.strictMono (by omega)) large forms spread (few.trans_lt many)
  -- For a rational `β⁻¹ ≡ a` modulo `N`, the translate by `a` has at `y` the order of the
  -- combination at `β y`. This point commutes with `M = β A β⁻¹`, a conjugate of `A` under `S`.
  refine ⟨c, ne, fun a keeps ↦ ?_⟩
  obtain ⟨β, b, hb, eq⟩ := inv_surjective.exists.1 (exists_eq_toAdelicClosure_mul a N_pos)
  have close : a⁻¹ * D.toAdelicClosure β⁻¹ ∈ S := by simpa [eq] using deep hb
  have same (q) : β⁻¹ • F q = a • F q := by
    simpa [mul_smul, inv_smul_eq_iff, -map_inv] using congrFun close.2 q
  let M := β.1.1 * A * β⁻¹.1.1
  have conj : SemiconjBy β.1.1 A M := β.1.mk_semiconjBy A
  have under_S : SemiconjBy (a⁻¹ * D.toAdelicClosure β⁻¹).1.1 (M.map ofRat) (A.map ofRat) :=
    .mul_left (inv_mem keeps) (conj.units_inv_symm_left.map ofRat.mapMatrix)
  have hodge : D.IsHodgeMatrix M (β.1 • y.1) := hA.of_semiconjBy β.2 conj
  have at_image : ∑ q, c q • formToHolomorphic (F q) ∈ D.vanishingIdeal ⟨_, hodge.mem⟩ m :=
    order _ ⟨M, ⟨_, close, under_S⟩, hodge⟩
  -- The translate by `a` is the slash by `β` of the combination.
  simp only [← same, (hF _).formToHolomorphic_inv_smul, ← map_smul, ← map_sum]
  exact (IsRealAut.slashHom_mem_vanishingIdeal β.2).2 at_image

/-!
### Few points

A *chart* `c` is an affine open set of the integral model, with the ring of functions `c.ring` and
étale coordinates made from the projective coordinates of indices `c.J`. A point of it is a ring
homomorphism `x` out of `c.ring`, and `Point.IsAbove` says that `x` is evaluation at a given point
of the tower. `TranslatesTo κ x x'` says that the symmetry `κ` carries `x` to `x'`: a function takes
at `x'` the value that its image under `κ` takes at `x`. Here `m` is no longer a degree, but a rank
in `DeRhamPrime`.
-/

variable {p m : ℕ} [Fact p.Prime] {v : PadicPlace p} [T.GoodReduction v]
  {e : T.DeRhamPrime v m}

variable (T) in
/-- The automorphisms of the tower over its lowest level (deck maps) whose adelic
matrix commutes with `A`. On the quotient by this group the matrix `A` is part of the level
structure. -/
def deckCentralizer (A : Matrix (Fin n) (Fin n) ℚ) : Subgroup T.deckGroup :=
  (centralizer A).comap (Model.IsPrincipal.Symmetry.adelicMatrix.comp (Subgroup.subtype _))

/-- This group is compact. -/
theorem isCompact_deckCentralizer :
    IsCompact (T.deckCentralizer A : Set T.deckGroup) :=
  (isClosed_centralizer.preimage (continuous_adelicMatrix.comp continuous_subtype_val)).isCompact

namespace DeRhamPrime

namespace Chart

variable {c : e.Chart}

/-- **Invariant functions separate orbits.** Let the points `ζ i` of a chart lie in different orbits
of a compact group `H` of deck maps. Then there are functions `g j` of forms, fixed by `H`, such
that the matrix of their values at the `ζ i` has a nonzero determinant. -/
theorem exists_invariant_det_eval_ne_zero [DecidableEq ι] {k : Type} [Field k]
    {ζ : ι → c.ring →+* k} {H : Subgroup T.deckGroup} (compact : IsCompact (H : Set T.deckGroup))
    (apart : ∀ i i', i ≠ i' → ∀ κ ∈ H, ¬ TranslatesTo κ.1 (ζ i) (ζ i')) :
    ∃ g : ι → c.ring, (∀ j, (g j).1 ∈ c.J.ξ.toRingHom.range ∧ g j ∈ FixedPoints.subring _ H) ∧
      (of fun i j ↦ ζ i (g j)).det ≠ 0 := by
  -- Each point gives a character `z i` of the ring `S` of these functions. Points with the same
  -- character are conjugate under `H`.
  let S := c.J.ξ.toRingHom.range.comap c.ring.subtype ⊓ FixedPoints.subring c.ring H
  let z (i) : S →* k := (ζ i).comp S.subtype
  have distinct : Function.Injective z := by
    intro i i' same
    by_contra ne
    obtain ⟨κ, hκ, joins⟩ := exists_translatesTo_of_forall_eq (x := ζ i) (x' := ζ i') compact
      fun a polynomial fixed ↦ congr($same ⟨a, polynomial, Subtype.forall.2 fixed⟩).symm
    exact apart i i' ne κ hκ joins
  -- So the characters are independent (Dedekind), and some functions have a nonzero determinant.
  have independent : LinearIndependent k fun i ↦ (z i : S → k) :=
    (linearIndependent_monoidHom S k).comp _ distinct
  obtain ⟨g, det_ne : (of fun i j ↦ z i (g j)).det ≠ 0⟩ :=
    linearIndependent_iff_exists_det_ne_zero.1 independent
  exact ⟨fun j ↦ g j, fun j ↦ (g j).2, det_ne⟩

variable {a : ι → D.adelicClosure} (keeps : ∀ i, (a i).1 ∈ centralizer A)
include hT hA den keeps

omit [Fintype ι] in
/-- **Many invariant functions have a combination of high order.** Let the tower satisfy
`IsBoundedQuasiSplit σ τ s`, and let `A` be a Hodge class at `y` of denominator at most `τ s`. Let
the points `x i` of a chart be the translates of `y` by Hecke elements that commute with `A`. Take
more than `τ (s + 1100) N ^ dim` functions `f q` on the chart that come from forms of degree `N > 0`
and are fixed by the deck maps that commute with `A` (`deckCentralizer`). Then a
combination of them with coefficients in the valuation ring of `v`, one of which is `1`, has at each
`x i` a Taylor series of order at least `N`. -/
theorem exists_sum_smul_taylor_mem_pow {x : ι → c.ring →+* v.ring}
    (values : ∀ i, ((Point.ofCone (y, 1)).translate (.adelicHecke (a i))).IsAbove (x i))
    {κ : Type} [Fintype κ] {f : κ → c.ring} {N : ℕ} (pos : 0 < N)
    (forms : ∀ q, ∃ F, IsHomogeneous N F ∧ c.J.ξ F = f q)
    (mem : ∀ q, f q ∈ FixedPoints.subring _ (T.deckCentralizer A))
    (many : τ (s + 1100) * N ^ D.dim < Fintype.card κ) : ∃ w : κ → v.ring, (∃ q, w q = 1) ∧
      ∀ i, ∑ q, w q • c.bundle.taylor (x i) (f q) ∈ idealOfVars _ v.ring ^ N := by
  -- The forms `F q` are invariant, so the translates of a combination `w` vanish at `y`.
  choose F hF value using forms
  have fixed (η) (level : η ∈ D.adelicClosure.level T.M) (commute : η.1 ∈ centralizer A) :
      η • F = F := by
    have deck : .adelicHecke η ∈ T.deckGroup := level
    refine funext fun q ↦ c.J.eq_of_ξ_eq ((hF q).adelic_smul η) (hF q) ?_
    -- A form is determined by its value at the generic point, which the deck map fixes.
    calc c.J.ξ (η • F q) = (.adelicHecke η : T.Symmetry) • c.J.ξ (F q) :=
          (c.J.smul_ξ deck _).symm
      _ = c.J.ξ (F q) := value q ▸ Subtype.ext_iff.1 (mem q ⟨⟨_, deck⟩, commute⟩)
  obtain ⟨w, w_ne, order⟩ : ∃ w : κ → ℂ, w ≠ 0 ∧ ∀ η : D.adelicClosure, η.1 ∈ centralizer A →
      ∑ q, w q • formToHolomorphic (η • F q) ∈ D.vanishingIdeal y N :=
    hT.exists_sum_smul_mem_vanishingIdeal hA den pos hF fixed many
  -- Divide it by its largest coefficient `w q₀`.
  obtain ⟨q₀, largest_ne : w q₀ ≠ 0, largest⟩ :=
    exists_ne_zero_forall_map_le v.ring.valuation w_ne
  have integral (q) : w q / w q₀ ∈ v.ring := v.ring.div_mem_of_valuation_le (largest q)
  have vanishes (i) :
      ∑ q, (w q / w q₀) • formToHolomorphic (a i • F q) ∈ D.vanishingIdeal y N := by
    simpa only [div_eq_inv_mul, mul_smul, ← Finset.smul_sum] using
      Submodule.smul_of_tower_mem _ (w q₀)⁻¹ (order _ (keeps i))
  -- The order of the translate by `a i` at `y` is the order of the Taylor series at `x i`.
  exact ⟨fun q ↦ ⟨w q / w q₀, integral q⟩, ⟨q₀, Subtype.ext (div_self largest_ne)⟩,
    fun i ↦ taylor_mem_pow (values i) hF value (vanishes i)⟩

/-- **Few orbits in one fibre.** Let the tower satisfy `IsBoundedQuasiSplit σ τ s`, and let `A` be a
Hodge class at `y` of denominator at most `τ s`. Let the integral points `x i` of one chart be
translates of `y` by Hecke elements that commute with `A`, and let its étale coordinate `t k` be
congruent to the integer `z k` at each `x i`. If there are more than `τ (s + 1150)` points, then for
some `i ≠ i'` a deck map that commutes with `A` (`deckCentralizer`) carries the reduction of `x i`
to that of `x i'`. -/
theorem exists_translatesTo_of_lt_card {c' : ι → e.Chart} (same : ∀ i, c' i = c)
    {x : ∀ i, (c' i).ring →+* v.ring}
    (values : ∀ i, ((Point.ofCone (y, 1)).translate (.adelicHecke (a i))).IsAbove (x i))
    {z : Fin D.dim → ℕ} (residues : ∀ i k, residue v.ring (x i ((c' i).coord k)) = z k)
    (many : τ (s + 1150) < Fintype.card ι) : ∃ i i', i ≠ i' ∧ ∃ κ ∈ T.deckCentralizer A,
      TranslatesTo κ.1 ((residue _).comp (x i)) ((residue _).comp (x i')) := by
  -- Otherwise invariant functions `g j` separate them. They come from forms `G j` of one degree
  -- `d`.
  classical
  obtain rfl : c' = fun _ ↦ c := funext same
  beta_reduce at x values residues ⊢
  by_contra! apart
  obtain ⟨g, hg, det_ne⟩ := exists_invariant_det_eval_ne_zero isCompact_deckCentralizer apart
  obtain ⟨d, pos, forms⟩ := ((Filter.eventually_gt_atTop 0).and
    (Filter.eventually_all.2 fun j ↦ c.eventually_exists_isHomogeneous (hg j).1)).exists
  choose G hG value using forms
  -- Multiply them by the monomials in the `t - z` with exponents below `d`. The products are
  -- invariant, they come from forms of degree `N`, and they are many.
  let N := D.dim * d + d
  let f (q : ι × (Fin D.dim → Fin d)) := g q.1 * ∏ k, (c.coord k - z k) ^ (q.2 k : ℕ)
  have forms (q) : ∃ F, IsHomogeneous N F ∧ c.J.ξ F = f q := by
    let θ := T.coord ∘ c.J
    let u (k : Fin D.dim) := θ k.succ - z k * θ 0
    have hu (k) : IsHomogeneous 1 (u k) := sub_mem (isHomogeneous_coord _) <| by
      simpa using! (isHomogeneous_coord (c.J 0)).natCast_pow_mul (z k) 1
    -- Powers of the first coordinate bring each factor to the degree `d`.
    have padded : IsHomogeneous (D.dim * d) (∏ k, u k ^ (q.2 k : ℕ) * θ 0 ^ (d - q.2 k)) := by
      simpa using! SetLike.prod_mem_graded _ _ _ (F := .univ) fun k _ ↦
        ((hu k).pow (q.2 k)).mul (isHomogeneous_coord_pow (c.J 0) (d - q.2 k))
    exact ⟨_, padded.mul (hG q.1), by
      simp [f, u, θ, value, c.J.ξ_coord, AffineChart.coord, mul_comm]⟩
  have mem (q) : f q ∈ FixedPoints.subring _ (T.deckCentralizer A) :=
    mul_mem (hg _).2 <| prod_mem fun k _ ↦ pow_mem
      (sub_mem (fun κ ↦ Subtype.ext (c.J.smul_chartRing κ.1.2 _)) (natCast_mem _ _)) _
  have count : τ (s + 1100) * N ^ D.dim < Fintype.card (ι × (Fin D.dim → Fin d)) :=
    calc τ (s + 1100) * N ^ D.dim
      _ = τ (s + 1100) * (D.dim + 1) ^ D.dim * d ^ D.dim := by
        rw [mul_assoc, ← mul_pow, add_one_mul]
      _ ≤ τ (s + 1150) * d ^ D.dim :=
        Nat.mul_le_mul_right _ (by small [D.dim_le_rank.trans hT.sizeLE_dim.dim_le])
      _ < Fintype.card ι * d ^ D.dim := by gcongr
      _ = Fintype.card (ι × (Fin D.dim → Fin d)) := by simp
  let exponent : (Fin D.dim → Fin d) ↪ _ := boxExponent
  have low (α) : (exponent α).degree < N := by
    simpa [exponent, Finsupp.degree_eq_sum] using
      (Finset.sum_le_card_nsmul _ _ d fun k _ ↦ (α k).2.le).trans_lt (by simpa [N])
  -- So a combination `w` has order `N` at all points, also modulo `p`. Let `ρ i` reduce the Taylor
  -- series at `x i`.
  obtain ⟨w, ⟨q₀, one⟩, order⟩ :=
    exists_sum_smul_taylor_mem_pow hT hA den keeps values (by positivity) forms mem count
  let ρ (i) := (MvPowerSeries.map (residue v.ring)).comp (c.bundle.taylor (x i))
  have reduced (i) : ∑ q, residue v.ring (w q) • ρ i (f q) ∈ idealOfVars _ _ ^ N := by
    simpa [ρ, smul_eq_C_mul] using map_mem_pow (w := map (residue v.ring)) (by simp) (order i)
  -- But modulo `p` the `t - z` expand to the variables at all points.
  have expand (i q) : ρ i (f q) = ρ i (g q.1) * monomial (exponent q.2) 1 := by
    have shifted (k) : ρ i (c.coord k - z k) = X k := by
      have taylor : c.bundle.taylor (x i) (c.coord k) = C (x i (c.coord k)) + X k :=
        c.bundle.taylor_coord ..
      simpa [residues, sub_eq_iff_eq_add'] using! congr(map (residue _) $taylor)
    simp only [f, map_mul, map_prod, map_pow, shifted]
    simp [exponent, monomial_eq']
  -- The matrix of the series of the `g j` is invertible. So the combination is trivial modulo `p`.
  have unit : IsUnit (of fun i j ↦ ρ i (g j)).det := by
    simpa [isUnit_iff_constantCoeff, RingHom.map_det, ρ, Matrix.map] using det_ne
  simp only [expand] at reduced
  simpa [one] using congrFun (eq_zero_of_sum_smul_mul_monomial_mem unit low reduced) q₀

end Chart

end DeRhamPrime

end HermitianDatum.CongruenceTower
