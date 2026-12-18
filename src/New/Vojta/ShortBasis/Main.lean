import New.Vojta.Foliation.Main
import New.Vojta.ShortBasis.MovingCoefficients

/-!
# Short tangent vectors span the vectors tangent to the relations

This is the main file of the folder: the short basis theorem (Span, step 10 of the overview). The
short tangent theorem bounds only the total length of some independent vectors, so one may be long
if another has very negative length; here each vector is short, as `Derivations.Main` needs. Let `k`
be a number field, `x ∈ k^ι` of heights at most `J` (the theorem allows a bounded multiple
`𝓈 s * J`), and `T_g(x)` the vectors tangent to the integer polynomials of size `g` (degree `≤ g`,
`ℓ¹`-norm `≤ 2 ^ g`) that vanish at `x`. A vector `u` is short of length `ℓ` (`IsShort`) if `u / x`
is, at each prime `π`, integral up to an integral multiple of `ord x / π`, and at most `exp ℓ` at
infinity. Main result (`relationTangentSpace_le_span_isShort`): given `g`, `#ι` and `a > 0` there is
`E` such that `T_E(x)` lies in the span of the vectors of `T_g(x)` of length `J / a`, once `J` is
large against `E` and the degree and discriminant of `k`. Example: let `x = (t, 1 - t)`, `g ≥ 2`,
and `t` a root of no nonzero integer polynomial of size `2 E`. Then `T_E(x) = k (1, -1)`, and a
short `u = (λ, -λ) ≠ 0` bounds the height of `(λ / t : λ / (t - 1))`, about `h(t)`, by the log
radical plus `J / a`, as in Mason's proof.

Some coordinates of `x` imitate a transcendence basis over the numbers of height `o(J)` (a *generic
point*, see below); the image `V` of `dlog x` is the generic tangent space. At first read `𝓈 s`,
`slowest _`, levels and the room as "bounded", `a J` as `O(J)` and `J / a` as `o(J)`. The bounds are
`a ≪ slowest a = 2 ^ 2 ^ (a ^ 2 + a) ≪ E ≤ J` for a term `a = 𝓈 s` of a growth scale. Put
`η = J / 𝓈 s'`, a smaller share of `J`, with `s' > s` and `3 η ≤ J / a`. A form on `T_g(x) / x` of
*height* (mean log operator norm, `IsFormOfHeightLE`) at most `-2 η` vanishes on `V` by induction on
foliations (`le_ker_of_isFormOfHeightLE`), then on `T_E(x) / x` (`MovingCoefficients`, which has the
glossary). By adelic transference (`AdelicNorm.mem_span_isShort`) a vector killed by all such forms
is a combination of vectors of length `3 η`. Read `Foliation`, `MovingCoefficients`, then this file.
Used in `Derivations.Main` and `GeneralType.BigPairs.LogTensorBound`.
-/

open NumberField Real Module LogTangent Size Growth Foliation Set
open GrowthScale (slowest slowest_apply)

namespace Vojta

variable {k ι : Type} [Field k] [NumberField k] [Fintype ι] {x : ι → k}
  {𝓈 : GrowthScale} {s g E : ℕ} {J : ℝ}

/-! ### A generic point among the coordinates

These notions are defined in `Foliation.GenericPoint`. A `DegreeHeightScale` `Λ` is a ladder of
*levels*; level `i` allows polynomials of size `slowest i` and constants of height at most
`Λ.heightThreshold i`, far below `Λ.J`, and `Λ.top` lies above all levels in use. A generic point
`P` has coordinates `P.t` without a relation of level `P.room * P.level`. Its *room* `P.room` bounds
the number of variables and of algebraic operations allowed. `P.IsSmallAlgebraic a x` says that each
`x l` is a root, over `P.t` and the constants of level `P.level`, of a nonzero polynomial of size
`slowest (P.level + 100 a)`.
`P.IsSmallAlgebraicFamily a x` adds that there are at most `a` numbers, of height at most `a J`. -/

/-- A large bound `J` for heights leaves room for many levels of constants below it. Let `E` be at
least three exponentials of `𝓈 (s + 2)`, and `J` at least `E` times the error term
`degreeDiscrError k E` of the field. Then there is a ladder of bounds for the heights of constants
(`DegreeHeightScale`) with this `J` and the top `T = 𝓈 s`, and its polynomial sizes stay below `E`:
`2 ^ slowest T ≤ E`. -/
theorem exists_degreeHeightScale
    (hE : tower 3 (𝓈 (s + 2)) ≤ E) (hJ : E * degreeDiscrError k E ≤ J) :
    ∃ Λ : DegreeHeightScale k, Λ.J = J ∧ Λ.top = 𝓈 s ∧ 2 ^ slowest Λ.top ≤ E := by
  let D := slowest (𝓈 s)
  have exponent_le : (𝓈 s + 1) * 𝓈 s ≤ 𝓈 (s + 2) := by small
  have le_E : 2 ^ D ≤ E := by
    simpa only [D, slowest_apply] using! (tower_mono (k := 3) le_rfl exponent_le).trans hE
  have le_J := calc (2 ^ D : ℕ) * degreeDiscrError k D
    _ ≤ E * degreeDiscrError k E :=
      mul_degreeDiscrError_mono le_E (D.lt_two_pow_self.le.trans le_E)
    _ ≤ J := hJ
  exact ⟨{ top := 𝓈 s, J, le_J }, rfl, rfl, le_E⟩

/-- **A point is algebraic over few generic coordinates among its own.** Let `x` have at most `𝓈 s`
coordinates, and let the tangent space to its integer relations of size `g ≤ slowest (𝓈 s)` have
dimension at most `N ≤ 𝓈.dim s`. Let the ladder `Λ` have the top `𝓈 (s + 15)`. Then at most `N`
coordinates of `x` play the part of a transcendence basis: they form a generic point `P` of room
`𝓈 (s + 10)`, and all `x l` are roots of small polynomials over them (`IsSmallAlgebraic`). -/
theorem exists_genericPoint {Λ : DegreeHeightScale k} {N : ℕ} (card : Fintype.card ι ≤ 𝓈 s)
    (hg : g ≤ slowest (𝓈 s)) (rank : finrank k (relationTangentSpace g x) ≤ N)
    (hN : N ≤ 𝓈.dim s) (top_eq : Λ.top = 𝓈 (s + 15)) :
    ∃ (U : Type) (_ : Fintype U) (P : Λ.GenericPoint U), range P.t ⊆ range x ∧
      Fintype.card U ≤ N ∧ P.room = 𝓈 (s + 10) ∧ P.IsSmallAlgebraic 0 x := by
  -- The tangent space is too small for `N + 1` free coordinates, so these have a relation.
  have few : finrank k (relationTangentSpace (slowest (𝓈 s)) x) ≤ N :=
    (Submodule.finrank_mono (relationTangentSpace_anti hg le_rfl)).trans rank
  have dependent (p : Option (Fin N) ↪ ι) : HasSmallRelation (slowest (𝓈 s + 13)) ∅ (x ∘ p) :=
    hasSmallRelation_of_finrank_lt (by small) (by simpa [Nat.lt_succ_iff])
  -- Adjoin some of them to the empty tuple, which is generic.
  let empty : Λ.GenericPoint Empty :=
    { t := Empty.elim, room := 𝓈 (s + 12), level := 𝓈 (s + 13)
      le_room := by simpa using by small
      le_level := by small
      le_top := top_eq ▸ by small
      free := not_hasSmallRelation_of_isEmpty _ }
  have le_room : N + 20 ≤ 𝓈 (s + 10) := by small
  have room : 𝓈 (s + 10) ^ (N + 2) ≤ 𝓈 (s + 12) := by small
  have le_level : 𝓈 s + 13 ≤ 𝓈 (s + 13) := by small
  obtain ⟨d, T, P, d_le, P_eq : P.t = Sum.elim Empty.elim (x ∘ T), room_eq, -, small⟩ :=
    empty.adjoin x (by simpa) room fun p ↦ (dependent p).mono (slowest.mono le_level) le_rfl
  exact ⟨_, _, P, by simp [P_eq, range_subset_iff], by simpa, room_eq, small⟩

/-! ### Short vectors span -/

/-- **Forms of very negative height vanish on `T_E(x)`.** Let the at most `a = 𝓈 s` coordinates of
`x`, of height at most `a J`, `J = Λ.J`, be roots of small polynomials over some of them
(`family`, `among`), which form a generic point `P` with room for the induction on foliations
(`hA`). Let `g ≤ slowest a`, and let the log operator norms of the form `θ` on
`T_g(x) / x` have mean at most `-ℓ < -J / a`. Then `θ` vanishes on `T_E(x) / x` for
`E = 2 ^ slowest Λ.top`. This is what transference asks for in the short basis theorem. -/
theorem logTangentSpace_le_ker_of_genericPoint [WittVanishing.HasSmallInterpolants k]
    {Λ : DegreeHeightScale k}
    {U : Type} [Fintype U] {P : Λ.GenericPoint U} (family : P.IsSmallAlgebraicFamily (𝓈 s) x)
    (among : range P.t ⊆ range x)
    (hA : 𝓈 (s + 151 * (Fintype.card U + 1)) ≤ P.room) (hg : g ≤ slowest (𝓈 s))
    {ℓ : ℝ} (hℓ : Λ.J / 𝓈 s < ℓ) {θ}
    (short : (logTangentNorm x).IsFormOfHeightLE (logTangentSpace g x) (-ℓ) θ) :
    logTangentSpace (2 ^ slowest Λ.top) x ≤ θ.ker := by
  -- Work at the level `i`, three times that of `P`. It is far above `a` and far below the top.
  let i := 3 * P.level
  have lt_room : 𝓈 s < P.room := (𝓈.strictMono (by omega)).trans_le hA
  have room_le : 600 * P.room ≤ i := by grind [P.le_level]
  have below_free : i + 13 ≤ P.room * P.level := by grind [P.mul_level_le, P.le_room]
  have le_top : 5 * i ≤ Λ.top := by grind [P.mul_level_le, P.le_top]
  have card := family.card_le
  have short_i : (logTangentNorm x).IsFormOfHeightLE (logTangentSpace (slowest i) x) (-ℓ) θ :=
    short.mono (logTangentSpace_anti (by small) le_rfl)
  -- The vectors tangent to the relations over the constants of level `i` give the image of
  -- `dlog x`. Constants only shrink the tangent space, so the form is short there, and it vanishes
  -- by induction on foliations.
  have image : (P.dlog x).range = logTangentSpace (slowest i) x (Λ.constants i) :=
    P.range_dlog_eq family.isSmallAlgebraic.mono (by omega) le_rfl below_free
  have image_le : (P.dlog x).range ≤ logTangentSpace (slowest i) x :=
    image.trans_le (logTangentSpace_anti le_rfl (empty_subset _))
  have kills : (P.dlog x).range ≤ θ.ker :=
    family.le_ker_of_isFormOfHeightLE among hA hℓ (short_i.mono image_le)
  -- Now move the constants of level `i`. This loses less than the form gains.
  have loss : Λ.J / slowest i < ℓ := (Λ.J_div_le (by small)).trans_lt hℓ
  exact logTangentSpace_le_ker_of_isShortForm
    (card := by omega) le_top family.mono.height_le loss short_i
    (image ▸ kills)

/-- **Short basis theorem.** A vector tangent to the integer relations of `x` of size `E` is a
linear combination of short vectors of length `J / a` that are tangent to those of size `g`; so
short vectors contain a basis of a space between `T_E(x)` and `T_g(x)`. Here `x` has at most
`a = 𝓈 s` coordinates, of height at most `a J`. Further `dim T_g(x) ≤ N`,
`g ≤ slowest a = 2 ^ 2 ^ (a ^ 2 + a)`, `E` is at least three exponentials of `𝓈 (s + 300 (N + 1))`,
and `J` is at least `E` times the error term `degreeDiscrError k E` of the field. For the form in
the head take any `𝓈`, an index `s` with `𝓈 s` above `g`, `#ι` and the `a` given there, `N = #ι` and
the least `E`. The number `300` is ample for the `151` terms of `𝓈` that each rank of a foliation
may use; ranks are at most `N`. The class `WittVanishing.HasSmallInterpolants k`, which holds for
every number field, is the arithmetic input of the Witt vanishing theorem behind the short tangent
theorem. -/
theorem relationTangentSpace_le_span_isShort [WittVanishing.HasSmallInterpolants k] {N : ℕ}
    (rank : finrank k (relationTangentSpace g x) ≤ N)
    (card : Fintype.card ι ≤ 𝓈 s) (height_le : ∀ l, absLogHeight₁ (x l) ≤ 𝓈 s * J)
    (hg : g ≤ slowest (𝓈 s)) (hE : tower 3 (𝓈 (s + 300 * (N + 1))) ≤ E)
    (hJ : E * degreeDiscrError k E ≤ J) :
    relationTangentSpace E x ≤ .span k {u ∈ relationTangentSpace g x | IsShort x (J / 𝓈 s) u} := by
  -- Take a height scale `Λ` with sizes below `E`. The point `x` is small algebraic at a generic
  -- point `P` made of at most `N` of its coordinates. The index `n` leaves `P` room for the
  -- `151 (N + 1)` terms of `𝓈` above `s + 9` that the foliations use.
  obtain ⟨n, hn⟩ : ∃ n, n = s + 9 + 151 * (N + 1) := exists_eq
  have le_n : 𝓈 s ≤ 𝓈 n := 𝓈.mono (by omega)
  obtain ⟨Λ, rfl, top_eq : Λ.top = 𝓈 (n + 15), le_E : 2 ^ slowest Λ.top ≤ E⟩ :=
    exists_degreeHeightScale (s := n + 15) ((tower_mono le_rfl (𝓈.mono (by omega))).trans hE) hJ
  obtain ⟨U, _, P, among, card_U : Fintype.card U ≤ N, room_eq : P.room = 𝓈 (n + 10),
      small : P.IsSmallAlgebraic 0 x⟩ :=
    exists_genericPoint (card.trans le_n) (hg.trans (slowest.mono le_n)) rank
      (𝓈.le_dim_of_le_add_two (by omega : N ≤ n + 2)) top_eq
  have room : 𝓈 (s + 9 + 151 * (Fintype.card U + 1)) ≤ P.room := room_eq ▸ 𝓈.mono (by omega)
  have family : P.IsSmallAlgebraicFamily (𝓈 (s + 9)) x :=
    .mono { card_le := card, isSmallAlgebraic := small.mono, height_le }
  -- The error `η`, nine terms higher, exceeds the loss in transference, and `3 η ≤ J / a`.
  set η := Λ.J / 𝓈 (s + 9)
  have error : (Fintype.card (ι ⊕ ι × ι) + 1) * logDegreeRootDiscr k ≤ η :=
    mod_cast P.mul_logDegreeRootDiscr_le_J_div room_eq.ge
      (by small : (Fintype.card (ι ⊕ ι × ι) + 1) * 𝓈 (s + 9) ≤ 2 ^ 𝓈 (n + 10))
  have length : 3 * η ≤ Λ.J / 𝓈 s := Λ.mul_J_div_le (by small : (3 : ℝ) * 𝓈 s ≤ 𝓈 (s + 9))
  -- All forms of height `-2 η` on `T_g(x) / x` vanish at `u / x`. Transference then gives the
  -- length `2 η` plus its loss, at most `3 η`.
  refine (relationTangentSpace_anti le_E le_rfl).trans fun u hu ↦ ?_
  have killed (θ) (short : (logTangentNorm x).IsFormOfHeightLE (logTangentSpace g x) (-(2 * η)) θ) :
      θ (x⁻¹ * u) = 0 :=
    logTangentSpace_le_ker_of_genericPoint family among room
      (by small : g ≤ slowest (𝓈 (s + 9))) (lt_two_mul_self Λ.J_div_pos) short
      (Submodule.mem_map_of_mem hu)
  have tangent : u ∈ relationTangentSpace g x :=
    relationTangentSpace_anti (top_eq ▸ by small : g ≤ 2 ^ slowest Λ.top) le_rfl hu
  have gap : (Fintype.card (ι ⊕ ι × ι) + 1) * logDegreeRootDiscr k ≤ -(2 * η) + Λ.J / 𝓈 s := by
    linarith
  simp only [IsShort, div_eq_inv_mul _ x]
  exact (logTangentNorm x).mem_span_isShort (.mulLeft k x⁻¹) tangent killed gap

end Vojta
