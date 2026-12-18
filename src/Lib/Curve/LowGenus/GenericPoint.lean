import Lib.Curve.Divisor.RiemannRoch
import Lib.Curve.Extension.BaseChange
import Lib.Field.PointSpecialization

/-!
# Points of a curve of genus at most one over its own function field

This file shows that a curve of genus at most one has infinitely many rational points over a
function field `k'` that contains its own function field `K`. Here `k` has characteristic zero and
is algebraically closed in `K`. The points over `k'` are the places of degree one, the rational
places, of the constant field extension `E = K·k'`. One of them is the generic point `P`, at which
each function of `K` takes itself as its value.

If there are only finitely many rational places, then every divisor of degree zero has a principal
multiple (`exists_div_eq_nsmul_of_genus_le_one`). So some `f` has a zero at `P`, and its other zeros
and poles are defined over `k`. Differentiate with respect to the constants `k'`: only `P` moves, so
the logarithmic derivative of `f` has a single simple pole. Then `E` is the function field of the
line, which has infinitely many rational places (`IsConstantExtension.infinite_setOf_deg_eq_one`).
The consequence `exists_specializesOver_and_ne` is used in
`New.Corollaries.RationalValues.NoBijection`.
-/

open Module WithZero Finsupp FunctionField

namespace Curve

variable {k K : Type} [Field k] [Field K] [Algebra k K]

variable [IsFunctionField k K] {u : K}

open IntermediateField in
/-- A curve with a function `u` of degree one is a line. So over an infinite field it has infinitely
many rational places. -/
theorem infinite_setOf_deg_eq_one_of_finrank_eq_one [Infinite k] (one : finrank k⟮u⟯ K = 1) :
    {Q : Place k K | Q.deg = 1}.Infinite := by
  -- The function `u` takes each value `c` at a rational place, as `u - c` has one zero.
  refine .of_image (fun Q ↦ Q.value u) (Set.infinite_univ.mono fun c _ ↦ ?_)
  have nonconstant : Transcendental k u := mt finrank_adjoin_eq_zero (by omega)
  obtain ⟨Q, hQ, zeros : (div k (u - algebraMap k K c))⁺ = single Q 1⟩ :=
    Divisor.exists_eq_single_of_deg_eq_one (posPart_nonneg _)
      ((deg_posPart_div_sub_algebraMap u c).trans (mod_cast one))
  exact ⟨Q, hQ, fibre.value_eq (by simp [fibre_eq nonconstant, zeros])⟩

/-- Let `k` be perfect. On a curve of genus at most one with a rational place, and only finitely
many, every divisor of degree zero has a positive multiple that is principal. -/
theorem exists_div_eq_nsmul_of_genus_le_one [PerfectField k] (hg : genus k K ≤ 1)
    (finite : {Q : Place k K | Q.deg = 1}.Finite) {P : Place k K} (hP : P.deg = 1)
    {A : Divisor k K} (hA : A.deg = 0) : ∃ n : ℕ, ∃ f ≠ 0, div k f = (n + 1) • A := by
  -- By Riemann's inequality `P + m A` is linearly equivalent to a rational place `Q m`.
  have := P.isIntegrallyClosedIn_of_deg_eq_one hP
  have place (m : ℕ) :
      ∃ f ≠ 0, ∃ Q : Place k K, Q.deg = 1 ∧ div k f + (single P 1 + m • A) = single Q 1 := by
    set D : Divisor k K := single P 1 + m • A
    have degree : D.deg = 1 := by simp [D, hP, hA]
    obtain ⟨f, mem, ne⟩ := D.exists_mem_sections_ne_zero (by omega)
    exact ⟨f, ne, Divisor.exists_eq_single_of_deg_eq_one
      ((Divisor.mem_sections_iff_div_add_nonneg ne).1 mem) (by simpa)⟩
  -- Two of these places agree.
  choose f ne Q hQ eq using place
  obtain ⟨m, m', lt, same⟩ := finite.exists_lt_map_eq_of_forall_mem hQ
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt lt
  refine ⟨n, f m * (f (m + n + 1))⁻¹, by simp [ne], ?_⟩
  rw [div_mul (ne _) (inv_ne_zero (ne _)), div_inv]
  linear_combination (norm := module) eq m - eq (m + n + 1) + congr(single $same (1 : ℤ))

/-! ### The generic point -/

namespace IsConstantExtension

variable {k' E : Type} [Field k'] [Field E] [Algebra k k'] [Algebra k' E] [Algebra K E]
  [CharZero k] [CharZero k'] [IsFunctionField k' E] (h : IsConstantExtension k K k' E)
include h

local notation "τ" => algebraMap K E

/-- Let `τ` be the inclusion of `K` in `E = K·k'`, and let `ι` embed `K` in the constants `k'`. For
some nonconstant `u ∈ K` the function `τ u - ι u` has a simple zero at a rational place `P` of `E`.
The proof takes for `P` the generic point of the curve. -/
theorem exists_deg_eq_one_and_ord_sub_eq_one (ι : K →ₐ[k] k') : ∃ (P : Place k' E) (u : K),
    P.deg = 1 ∧ Transcendental k u ∧ P.ord (τ u - algebraMap k' E (ι u)) = 1 := by
  -- By Chevalley's theorem each `τ f` has the value `ι f` at some place `P`. So `P` lies over a
  -- rational point of the ring `k' ⊗ K`.
  obtain ⟨P, value : ∀ f, P ∈ fibre k' (τ f) (ι f)⟩ :=
    h.exists_place_of_algHom (AlgHom.id k K).injective ι
  -- The field `K` has a coordinate `u`, so the point is smooth: its local ring is the ring of `P`.
  obtain ⟨_, _, _⟩ := h.exists_isScalarTower
  obtain ⟨u, δ, one, tangent⟩ :=
    exists_isTangentField_of_formallySmooth k (K := k) (L := K) (B := K) (by simp)
  have nonconstant : Transcendental k u := transcendental_of_diff_ne_zero tangent.ne_zero
  have smooth := (tangent.baseChange h).coe_localAt_adjoin (b := u)
    (fibre.valuation_le_one <| value ·) (by simp [one])
  have degree : P.deg = 1 := P.deg_eq_one_iff.2 fun f hf ↦
    have ⟨c, same⟩ := P.exists_common_value value (smooth.ge hf)
    ⟨c, same P value⟩
  have simple : P.ord (τ u - algebraMap k' E (ι u)) = 1 :=
    (tangent.baseChange h).ord_sub_eq_one value (by simp [one])
  exact ⟨P, u, degree, nonconstant, simple⟩

/-- A `K`-derivation of `E = K·k'` that extends a derivation of the constants `k'` maps the ring of
every place into itself. -/
theorem mapsTo_ring {d : Derivation k k' k'} {a : Derivation K E E} (ha : a.Extends d)
    (Q : Place k' E) : Set.MapsTo a Q.ring Q.ring := by
  -- The ring of `Q` contains that of a place `R` of `K`. A coordinate `t` at `R` is one at `Q`,
  -- and `a t = 0`.
  obtain ⟨R, le⟩ := exists_place_ring_le_valuationSubring _ (h.isOver_comap Q)
  obtain ⟨_, _, _⟩ := h.exists_isScalarTower
  obtain ⟨t, δ, one : δ t = 1, tangent⟩ := R.exists_isTangentField
  exact (tangent.baseChange h).mapsTo_ring (b := t) (le ·.2) (by simp [one]) a
    (fun c ↦ by simp [ha c, Q.algebraMap_mem_ring]) (by simp)

variable [IsFunctionField k k']

/-- Let `u - v` be a uniformiser at the place `P` of `E = K·k'`, where `u ∈ K`, and `v ∈ k'` is
transcendental over `k`. Let `f ∈ E` have a zero or a pole at `P`. At each place `Q ≠ P` let `f`
have the same valuation as some `b ∈ K`, which may depend on `Q`. Then some `g ∈ E` has a simple
pole at `P` and no other pole. If `P` is rational, such a `g` has degree one, so `E = k'(g)`. -/
theorem exists_simple_pole_of_ord_ne_zero {P : Place k' E} {v : k'}
    (hv : Transcendental k v) (simple : P.ord (τ u - algebraMap k' E v) = 1) {f : E}
    (ne : P.ord f ≠ 0) (others : ∀ Q ≠ P, ∃ b : K, Q.1 f = Q.1 (τ b)) :
    ∃ g, P.1 g = exp 1 ∧ g ∈ P.affineRing := by
  -- Let `a = d/dv` be the derivation that fixes `K`. The function is `a f / f`.
  have symm : IsConstantExtension k k' K E := h.symm
  have := Algebra.charZero_of_charZero k K
  have := symm.isFunctionField
  let a := derivation K (algebraMap k' E v)
  have lifts : a.Extends (derivation k v) := symm.derivation_map hv.diff_ne_zero
  refine ⟨a f / f, ?_, fun Q other ↦ ?_⟩
  · -- At `P` it is close to `m a z / z = -m / z`, for `z = u - v` and the order `m` of `f`.
    set z := τ u - algebraMap k' E v
    set m := P.ord f
    have moves : a z = -1 := by simp [z, lifts v, derivation_self hv.diff_ne_zero]
    have close : P.1 (a f / f - m * (a z / z)) ≤ 1 :=
      P.valuation_apply_div_sub_le_one (h.mapsTo_ring lifts P) simple f
    have unit : P.1 (m : E) = 1 := by
      simpa using Valuation.IsTrivialOn.eq_one (v := P.1) (m : k') (mod_cast ne)
    have pole : P.1 (m * (a z / z)) = exp 1 := by
      simp [unit, moves, P.valuation_eq_exp_neg_one_of_ord_eq_one simple]
    rw [← pole]
    exact P.1.map_eq_of_sub_lt (close.trans_lt (by simp [pole, ← exp_zero]))
  · -- Elsewhere it is close to `a b / b = 0`.
    obtain ⟨b, eq⟩ := others Q other
    simpa using Q.valuation_logDeriv_sub_le_one (h.mapsTo_ring lifts Q) (mt (by simp [·]) ne) eq

/-- If `K` has genus at most one and embeds in the function field `k'`, then `E = K·k'` has
infinitely many rational places. -/
theorem infinite_setOf_deg_eq_one (hg : genus k K ≤ 1) (ι : K →ₐ[k] k') :
    {Q : Place k' E | Q.deg = 1}.Infinite := fun finite ↦ by
  -- Otherwise a multiple of `(deg D) P - D` is principal, where `P` is the generic point and `D`
  -- the divisor of poles of `u`. So `E` is the field of the line.
  obtain ⟨P, u, hP, hu, simple⟩ := h.exists_deg_eq_one_and_ord_sub_eq_one ι
  let D := poles k' (τ u)
  have nonzero : D.deg ≠ 0 := (deg_poles_pos (h.transcendental hu)).ne'
  obtain ⟨n, f, ne, div_eq⟩ := exists_div_eq_nsmul_of_genus_le_one (h.genus_eq.trans_le hg)
    finite hP (A := single P D.deg - D) (by simp [hP])
  -- The function `f` has a zero at `P`, and elsewhere the size of `u ^ (n + 1)` or of `1`.
  have regular : 0 ≤ P.ord (τ u) := P.valuation_le_one_iff.1 <|
    fibre.valuation_le_one (P.valuation_lt_one_of_ord_pos (one_pos.trans_eq simple.symm))
  have zero : P.ord f ≠ 0 := by
    rw [← div_apply, div_eq]
    simp [D, poles_apply, regular, nonzero, Nat.cast_add_one_ne_zero]
  have others (Q) (other : Q ≠ P) : ∃ b : K, Q.1 f = Q.1 (τ b) := by
    have size : Q.1 f = max (Q.1 (τ u)) 1 ^ (n + 1) := by
      simp [Q.valuation_eq_exp_neg_ord ne, ← div_apply, div_eq, D, other, ← exp_poles, ← exp_nsmul]
    obtain pole | regular := max_choice (Q.1 (τ u)) 1
    · exact ⟨u ^ (n + 1), by simp [size, pole]⟩
    · exact ⟨1, by simp [size, regular]⟩
  obtain ⟨g, pole, only⟩ := h.exists_simple_pole_of_ord_ne_zero
    ((isAlgebraic_algHom_iff ι ι.injective).not.2 hu) simple zero others
  exact infinite_setOf_deg_eq_one_of_finrank_eq_one (P.finrank_adjoin_eq hP only pole) finite

end IsConstantExtension

/-- **A curve of genus at most one has a point other than the generic one over its own function
field.** Let `K / k` have genus at most one, and let `ι` embed `K` in a function field `k' / k`. Let
`x i` be finitely many functions in `K`, and let `j` be an index with `x j` nonconstant. Then there
are `y i ∈ k'` that satisfy every polynomial equation over `k` that the `x i` satisfy
(`SpecializesOver`), and such that `y j ≠ ι (x j)`. -/
theorem exists_specializesOver_and_ne [CharZero k] [IsIntegrallyClosedIn k K] {k' : Type} [Field k']
    [Algebra k k'] [IsFunctionField k k'] (hg : genus k K ≤ 1) (ι : K →ₐ[k] k') {σ : Type*}
    [Finite σ] {x : σ → K} {j : σ} (hx : Transcendental k (x j)) :
    ∃ y : σ → k', SpecializesOver k x y ∧ y j ≠ ι (x j) := by
  -- Take the values of the `x i` at a rational place `Q` of `K·k'` where these functions are
  -- regular and `x j` does not have the value `ι (x j)`.
  have := Algebra.charZero_of_charZero k k'
  obtain ⟨E, _, _, _, _, h⟩ := exists_isConstantExtension k K k'
  obtain ⟨_, _, _⟩ := h.exists_isScalarTower
  let φ := IsScalarTower.toAlgHom k K E
  have general : ∀ᶠ Q : Place k' E in Filter.cofinite,
      (∀ i, Q.1 (φ (x i)) ≤ 1) ∧ Q ∉ fibre k' (φ (x j)) (ι (x j)) :=
    (Filter.eventually_all.2 fun i ↦ eventually_valuation_le_one k' _).and
      (finite_fibre (h.transcendental hx) _).compl_mem_cofinite
  obtain ⟨Q, hQ, finite, off⟩ :=
    ((h.infinite_setOf_deg_eq_one hg ι).frequently_cofinite.and_eventually general).exists
  have value (i) := Q.mem_fibre_value hQ (finite i)
  exact ⟨_, .trans (.algHom_comp x φ) ((Q.specializesOver_of_mem_fibre value).restrictScalars k),
    fun eq ↦ off (eq ▸ value j)⟩

end Curve
