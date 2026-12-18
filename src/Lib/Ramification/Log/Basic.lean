import Lib.Field.Automorphism.Galois
import Lib.LinearAlgebra.AlternatingTrace
import Lib.Valuation.Inertia.Field

/-!
# Traces of differential forms

This file proves that the trace of a differential form is no larger than the form, for a valuation
that need not be discrete. A group `G` acts on a valued field `L`, preserves its integers and
commutes with a family `d` of `n` derivations. On the fixed field `d` raises no value
(`IsLogBase`). The form `du₁ ∧ … ∧ duₙ` is represented by the Jacobian `det (dᵢ uⱼ)`.

Let `L` be algebraic over the fixed field. The sum of `u₀ du₁ ∧ … ∧ duₙ` over the conjugates of `u`
is at most `|u₀ ⋯ uₙ|` (`IsLogBase.valuation_sum_orbit_le`). Indeed, in a suitable basis of
monomials the matrices of multiplication by the `uⱼ` are fixed by `G` and, with weights on the
basis, no larger than the `uⱼ`. So neither are their derivatives, and the sum is an alternating sum
of traces of products of these (`Lib.LinearAlgebra.AlternatingTrace`). In characteristic zero this
gives an inequality for normalised traces (`IsLogBase.valuation_index_mul_det_mul_mean_le`), which
bounds the different in `Lib.Ramification.Log.Different`. The file opens with the number of
conjugates of an element and their mean.

Reference: Zannier, A note on traces of differential forms, 1999; Kunz, Kähler Differentials, 1986,
ch. 16; cf. Lipman, Residues and Traces of Differential Forms via Hochschild Homology, 1987.
-/

open Derivation Matrix Module MulAction

variable {G L X ι : Type*} [Group G] [Field L] [MulSemiringAction G L]

namespace MulAction

/-! ### The number of conjugates -/

section

variable [MulAction G X] {x y : X} {p j k : ℕ}

/-- If the orbit of `x` lies in a set of fewer than `k` elements, then `k` does not divide the index
of its stabiliser. -/
theorem not_dvd_index_stabilizer {A : Set X} (mem : ∀ g : G, g • x ∈ A)
    (few : A.encard < k) : ¬ k ∣ (stabilizer G x).index := by
  have lt : (orbit G x).encard < k :=
    (Set.encard_le_encard (Set.range_subset_iff.2 mem)).trans_lt few
  have finite := Set.finite_of_encard_le_coe lt.le
  rw [index_stabilizer]
  exact Nat.not_dvd_of_pos_of_lt ((Set.ncard_pos finite).2 (nonempty_orbit x))
    (mod_cast finite.cast_ncard_eq.trans_lt lt)

/-- **The tower law for orbits.** The number of conjugates of `y` divides the number of its
conjugates under a subgroup `H` times the index of `H`. An infinite number counts as `0`, and the
claim is then empty. -/
theorem index_stabilizer_dvd_mul (H : Subgroup G) (y : X) :
    (stabilizer G y).index ∣ (stabilizer H y).index * H.index :=
  (Subgroup.index_dvd_of_le inf_le_left).trans Subgroup.index_inf.dvd

/-- The tower law for orbits, at a prime `p`. If `p ^ (j + 1)` does not divide the number of
conjugates of `x`, and `p ^ k` does not divide the number of conjugates of `y` under the stabiliser
of `x`, then `p ^ (j + k)` does not divide the number of conjugates of `y`. -/
theorem not_pow_dvd_index_stabilizer (hp : p.Prime)
    (first : ¬ p ^ (j + 1) ∣ (stabilizer G x).index)
    (second : ¬ p ^ k ∣ (stabilizer (stabilizer G x) y).index) :
    ¬ p ^ (j + k) ∣ (stabilizer G y).index := by
  refine mt (dvd_trans · (index_stabilizer_dvd_mul (stabilizer G x) y)) ?_
  rw [← emultiplicity_lt_iff_not_dvd] at first second ⊢
  rw [hp.emultiplicity_mul, add_comm, Nat.cast_add]
  exact ENat.add_lt_add_of_le_of_lt first.ne_top (Order.le_of_lt_add_one first) second

end

/-! ### The mean of the conjugates -/

variable [Algebra.IsIntegral (FixedPoints.subfield G L) L]

variable (G) in
/-- If `L` is algebraic over the fixed field, each element has finitely many conjugates. -/
theorem finite_orbit_of_isIntegral (y : L) : (orbit G y).Finite :=
  (Algebra.IsAlgebraic.isAlgebraic (R := FixedPoints.subfield G L) y).finite_orbit G

instance (H : Subgroup G) : Algebra.IsIntegral (FixedPoints.subfield H L) L :=
  Algebra.IsInvariant.isIntegral_of_finite_orbit H fun a ↦
    (finite_orbit_of_isIntegral G a).subset (orbit_subgroup_subset H a)

variable [CharZero L] {c y : L}

variable (G L) in
/-- The *mean* of an element: the average of its conjugates under `G`, that is, its normalised trace
to the fixed field. Here `L` has characteristic zero and is algebraic over the fixed field. -/
noncomputable def mean : L →ₗ[FixedPoints.subfield G L] L :=
  Algebra.linearMap _ L ∘ₗ Algebra.normalizedTrace _ L

/-- An element fixed by `G` is its own mean. -/
theorem mean_eq_self (fixed : c ∈ FixedPoints.subfield G L) : mean G L c = c :=
  congr(Subtype.val $(Algebra.normalizedTrace_algebraMap_apply_eq_self
    (FixedPoints.subfield G L) L ⟨c, fixed⟩))

/-- The mean is linear over the fixed field. -/
theorem mean_mul (fixed : c ∈ FixedPoints.subfield G L) (a : L) :
    mean G L (c * a) = c * mean G L a :=
  (mean G L).map_smul ⟨c, fixed⟩ a

/-- The group fixes the mean. -/
theorem smul_mean (g : G) (a : L) : g • mean G L a = mean G L a :=
  (Algebra.normalizedTrace (FixedPoints.subfield G L) L a).2 g

/-- Conjugate elements have the same mean. -/
theorem mean_smul (g : G) (a : L) : mean G L (g • a) = mean G L a :=
  congr(Subtype.val $(Algebra.normalizedTrace_map (FixedPoints.subfield G L) L
    (MulSemiringAction.toAlgHom _ L g) a))

/-- The sum of an equivariant function `F` over the finite orbit of `y` is the size of the orbit
times the mean of `F y`. -/
theorem sum_eq_index_mul_mean {Y : Type*} [MulAction G Y] {F : Y → L}
    (equivariant : ∀ (g : G) z, F (g • z) = g • F z) (y : Y) [Fintype (orbit G y)] :
    ∑ z : orbit G y, F z = (stabilizer G y).index * mean G L (F y) := by
  have fixed : ∑ z : orbit G y, F z ∈ FixedPoints.subfield G L := fun g ↦ by
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (toPerm g) _ _ fun z ↦ (equivariant g z).symm
  have constant (z : orbit G y) : mean G L (F z) = mean G L (F y) := by
    obtain ⟨_, g, rfl⟩ := z
    rw [equivariant, mean_smul]
  rw [← mean_eq_self fixed, map_sum, index_stabilizer]
  simp [constant]

/-- An additive map that has the value `c` at all conjugates of `y` has this value at their mean. -/
theorem map_mean (f : L →+ L) (constant : ∀ g : G, f (g • y) = c) : f (mean G L y) = c := by
  have := (finite_orbit_of_isIntegral G y).fintype
  have := (nonempty_orbit (M := G) y).to_subtype
  -- Apply `f` to the sum of the conjugates, which is their number `m` times the mean.
  let m := Fintype.card (orbit G y)
  have sum : ∑ z : orbit G y, z.1 = m • mean G L y := by
    simpa [m, index_stabilizer] using sum_eq_index_mul_mean (G := G) (F := id) (fun _ _ ↦ rfl) y
  have image : m • f (mean G L y) = m • c := by
    rw [← map_nsmul, ← sum, map_sum]
    exact Finset.sum_eq_card_nsmul (by simpa [mem_orbit_iff])
  exact nsmul_right_injective Fintype.card_ne_zero image

/-- The mean of the mean over a subgroup is the mean. -/
theorem mean_mean (H : Subgroup G) (y : L) : mean G L (mean H L y) = mean G L y :=
  map_mean (mean G L).toAddMonoidHom fun g : H ↦ mean_smul g.1 y

/-- Let the additive map `β` carry the action of `H` to that of `G`: `g β = β (φ g)`, with `φ` onto.
Then it carries means over `H` to means over `G`. -/
theorem map_mean_eq_mean_map {H : Type*} [Group H] [MulSemiringAction H L]
    [Algebra.IsIntegral (FixedPoints.subfield H L) L] (β : L →+ L) {φ : G → H}
    (onto : φ.Surjective) (conj : ∀ g z, g • β z = β (φ g • z)) (y : L) :
    β (mean H L y) = mean G L (β y) := by
  -- The map `z ↦ mean (β z)` is constant on the conjugates of `y`, so has the same value at their
  -- mean `m`. This value is `β m`, which `G` fixes.
  calc _ = mean G L (β (mean H L y)) := (mean_eq_self fun g ↦ by rw [conj, smul_mean]).symm
    _ = _ := map_mean ((mean G L).toAddMonoidHom.comp β)
        (onto.forall.2 (by simp [← conj, mean_smul]))

/-- The mean over a normal subgroup commutes with the group. -/
theorem smul_mean_of_normal {H : Subgroup G} [H.Normal] (g : G) (y : L) :
    g • mean H L y = mean H L (g • y) :=
  map_mean_eq_mean_map (DistribSMul.toAddMonoidHom L g) (MulAut.conjNormal g⁻¹).surjective
    (by simp [Subgroup.smul_def, mul_smul]) y

end MulAction

/-! ### Bases of monomials -/

/-- In a basis of functions on a `G`-set that commute with `G`, every such function has coordinates
in the fixed field. -/
theorem Module.Basis.repr_mem_fixedPoints [Fintype ι] [MulAction G X] (b : Basis ι L (X → L))
    (hb : ∀ k (g : G) x, b k (g • x) = g • b k x) {f : X → L}
    (hf : ∀ (g : G) x, f (g • x) = g • f x) (k) : b.repr f k ∈ FixedPoints.subfield G L := by
  -- Applying `g` to the expansion of `f` gives another one.
  intro g
  have expansion : ∑ k, (g • b.repr f k) • b k = f :=
    funext <| (MulAction.surjective g).forall.2 fun x ↦
      calc _ = g • (∑ k, b.repr f k • b k) x := by simp [hb, Finset.smul_sum, -sum_repr]
        _ = f (g • x) := by rw [sum_repr, hf]
  simpa only [repr_sum_self] using congr(b.repr $expansion k)

namespace ValuationSubring

variable {O : ValuationSubring L}

open Submodule in
/-- Let a set `M` span a vector space over `L` and generate a finite module over the valuation ring
`O`. Then `M` contains a basis, indexed like a given one, in which all of `M` has integral
coordinates. -/
theorem exists_basis_repr_mem {V : Type*} [AddCommGroup V] [Module L V] (e : Basis ι L V)
    {M : Set V} (spans : span L M = ⊤) (fg : (span O M).FG) :
    ∃ b : Basis ι L V, (∀ k, b k ∈ M) ∧ ∀ f ∈ M, ∀ k, b.repr f k ∈ O := by
  -- The finite module `N` has no torsion, so is flat, and free. By Nakayama's lemma it has a basis
  -- `c` in `M`.
  let N := span O M
  have : Module.Finite O N := .of_fg fg
  have : IsTorsionFree O V := .trans L
  have : Flat O N :=
    Flat.flat_iff_torsion_eq_bot_of_isBezout.2 (isTorsionFree_iff_torsion_eq_bot.1 inferInstance)
  have : Free O N := free_of_flat_of_isLocalRing
  have := finitePresentation_of_projective O N
  have spans_N : span O (Set.range (Set.inclusion subset_span : M → N)) = ⊤ :=
    Set.range_inclusion _ ▸ span_span_coe_preimage
  obtain ⟨_, a, c, hc : ∀ k, c k = Set.inclusion subset_span (a k)⟩ :=
    exists_basis_of_span_of_flat (R := O) (M := N) _ spans_N
  -- As `N` is a full lattice, `c` is also a basis over `L`.
  have : N.IsFullLattice L := { IsLattice.of_fg L fg with span_eq_top := by simpa [N] }
  let b := c.extendOfIsFullLattice L
  have generates : span O (Set.range b) = N := by
    rw [funext (c.extendOfIsFullLattice_apply L)]
    exact (span_range_subtype_eq_top_iff N fun k ↦ (c k).2).1 c.span_eq
  refine ⟨b.reindex (b.indexEquiv e), by simp [b, hc], fun f hf k ↦ ?_⟩
  simpa using (b.mem_span_iff_repr_mem O f).1 (generates.ge (subset_span hf)) _

/-- Let finitely many functions `w j : X → O` separate the points of a finite set `X`. Then the
space of functions `X → L` has a basis of monomials in the `w j` in which all such monomials have
integral coordinates. -/
theorem exists_basis_monomial_repr_mem [Finite X] [Finite ι] {w : ι → X → L}
    (mem : ∀ j x, w j x ∈ O) (separates : (flip w).Injective) :
    ∃ b : Basis X L (X → L), (∀ k, b k ∈ Submonoid.closure (Set.range w)) ∧
      ∀ f ∈ Submonoid.closure (Set.range w), ∀ k, b.repr f k ∈ O := by
  -- The points are distinct characters of the monoid `M` of monomials. So by Dedekind's lemma they
  -- are independent on `M`, that is, `M` spans.
  set M := Submonoid.closure (Set.range w)
  let χ (x : X) : M →* L := (Pi.evalMonoidHom _ x).comp M.subtype
  have distinct : χ.Injective := fun x y eq ↦
    separates (funext fun j ↦ congr($eq ⟨w j, Submonoid.subset_closure ⟨j, rfl⟩⟩))
  have spans : Submodule.span L (Set.range M.subtype) = ⊤ :=
    span_flip_eq_top_iff_linearIndependent.2 ((linearIndependent_monoidHom M L).comp χ distinct)
  -- The `w j` are integral over `O`, so `M` generates a finite module.
  have integral (j : ι) : IsIntegral O (w j) :=
    (Algebra.IsIntegral.isIntegral (R := O) fun x ↦ (⟨w j x, mem j x⟩ : O)).map
      ((Algebra.ofId O L).compLeft X)
  refine exists_basis_repr_mem (Pi.basisFun L X) (M := M) (by simpa using spans) ?_
  rw [← Algebra.adjoin_eq_span]
  exact fg_adjoin_of_finite (Set.finite_range w) (Set.forall_mem_range.2 integral)

/-- If a group preserves `O` and `a` has finitely many conjugates `g • a`, then `g • a / a` lies in
`O`: no conjugate is larger than `a`. -/
theorem smul_div_mem (stable : IsInvariantSubring G O.toSubring) {a : L}
    (finite : (orbit G a).Finite) (g : G) : g • a / a ∈ O := by
  -- Divide by a conjugate `k • a` of largest value, and apply `k⁻¹`.
  obtain ⟨_, ⟨k, rfl⟩, largest⟩ := Set.exists_max_image _ O.valuation finite (nonempty_orbit a)
  have mem : (k * g) • a / k • a ∈ O := O.div_mem_of_valuation_le (largest _ (mem_orbit a _))
  simpa [smul_div₀', mul_smul] using! stable.smul_mem k⁻¹ mem

open scoped Classical in
/-- Let `G` preserve `O`, let `L` be algebraic over the fixed field, and let `z` be a finite tuple
of elements. In a suitable basis of the functions on the orbit of `z`, multiplication by the `j`-th
coordinate has a matrix over the fixed field whose entry at `(l, k)` has value at most
`|zⱼ| r k / r l`, for some nonzero values `r k` (the *weights*). -/
theorem exists_basis_leftMulMatrix_mem_fixedPoints_and_le [Fintype ι]
    [Algebra.IsIntegral (FixedPoints.subfield G L) L] (stable : IsInvariantSubring G O.toSubring)
    (z : ι → L) [Fintype (orbit G z)] :
    ∃ (b : Basis (orbit G z) L (orbit G z → L)) (r : orbit G z → O.ValueGroupˣ), ∀ j l k,
      Algebra.leftMulMatrix b (·.1 j) l k ∈ FixedPoints.subfield G L ∧
        O.valuation (Algebra.leftMulMatrix b (·.1 j) l k) ≤ O.valuation (z j) * r k / r l := by
  -- The functions `wⱼ = xⱼ / zⱼ` take values in `O`, and `xⱼ = zⱼ wⱼ`: if `zⱼ = 0`, then its
  -- conjugates `xⱼ` are zero. Take a basis `b` of monomials in the `wⱼ`.
  let w (j) (x : orbit G z) := x.1 j / z j
  have mem (j) (x) : w j x ∈ O := by
    obtain ⟨_, g, rfl⟩ := x
    exact smul_div_mem stable (finite_orbit_of_isIntegral G (z j)) g
  have coordinate (j) : (·.1 j) = z j • w j := funext fun ⟨_, g, eq⟩ ↦
    (mul_div_cancel_of_imp' fun zero : z j = 0 ↦ by simp [← eq, zero]).symm
  have separates : (flip w).Injective := fun x y eq ↦ Subtype.ext <| funext fun j ↦ by
    simp [congrFun (coordinate j), show w j x = w j y from congrFun eq j]
  obtain ⟨b, monomial, integral⟩ := exists_basis_monomial_repr_mem mem separates
  -- Multiplying by the same monomials `e` in `z` gives monomials in `x`, which commute with `G`.
  -- The weights are the values of the `e k`, which are not zero because the `b k` are not.
  choose α hα using fun k ↦ Submonoid.mem_closure_range_iff_of_fintype.1 (monomial k)
  have ne (k) : ∏ j, z j ^ α k j ≠ 0 := fun zero ↦
    b.ne_zero k (funext (by simp [hα, w, div_pow, zero]))
  let e (k) : Lˣ := .mk0 _ (ne k)
  have scaled (k x) : b.unitsSMul e k x = ∏ j, x.1 j ^ α k j := by
    simp [Basis.unitsSMul_apply, hα, e, w, div_pow, mul_div_cancel₀, ne]
  refine ⟨b.unitsSMul e, fun k ↦ (e k).map O.valuation, fun j l k ↦ ⟨?_, ?_⟩⟩
  · rw [Algebra.leftMulMatrix_eq_repr_mul]
    apply Basis.repr_mem_fixedPoints <;> simp [scaled, Finset.smul_prod']
  -- Up to the scalings, the entry is a coordinate of the monomial `wⱼ b k`.
  have entry : Algebra.leftMulMatrix (b.unitsSMul e) (·.1 j) l k =
      z j * e k / e l * b.repr (w j * b k) l := by
    simp [Algebra.leftMulMatrix_eq_repr_mul, coordinate, Basis.unitsSMul_apply,
      Units.smul_def, field]
  have small : b.repr (w j * b k) l ∈ O :=
    integral _ (Submonoid.mul_mem _ (Submonoid.subset_closure ⟨j, rfl⟩) (monomial k)) l
  show _ ≤ O.valuation _ * O.valuation (e k) / O.valuation (e l)
  grw [entry, map_mul, O.valuation_le_one ⟨_, small⟩, mul_one, map_div₀, map_mul]

/-! ### The trace inequality -/

variable {R : Type*} [CommRing R] [Algebra R L]

/-- The fixed field of `G` is a base on which the derivations `d` are logarithmic, `|d a| ≤ |a|`,
and on `L` the group `G` preserves `O` and commutes with `d`. The model
is the algebraic closure of `ℚ(t)` with an extension of the Gauss valuation, its inertia group over
`ℚ(t)` and the partial derivatives in `t`. -/
structure IsLogBase (O : ValuationSubring L) (d : ι → Derivation R L L) (G : Type*) [Group G]
    [MulSemiringAction G L] : Prop extends IsInvariantSubring G O.toSubring where
  /-- The derivations commute with the group. -/
  apply_smul (g : G) (a : L) (i : ι) : d i (g • a) = g • d i a
  /-- The derivations raise no value on the fixed field. -/
  apply_le {a : L} (fixed : a ∈ FixedPoints.subfield G L) (i : ι) :
    O.valuation (d i a) ≤ O.valuation a

variable {n : ℕ} {d : Fin n → Derivation R L L} {a : L} {u : Fin n → L}

namespace IsLogBase

variable (h : O.IsLogBase d G)
include h

/-- The group commutes with the Jacobian. -/
theorem smul_det (g : G) : g • (jacobian d u).det = (jacobian d (g • u)).det :=
  ((MulSemiringAction.toRingHom G L g).map_det _).trans <| congrArg det <|
    Matrix.ext fun i j ↦ (h.apply_smul g (u i) j).symm

/-- The derivations preserve the fixed field of each subgroup. -/
theorem apply_mem {S : Subgroup G} (ha : a ∈ FixedPoints.subfield S L) (i) :
    d i a ∈ FixedPoints.subfield S L :=
  fun g ↦ (h.apply_smul g a i).symm.trans congr(d i $(ha g))

/-- Any family of the derivations is logarithmic. -/
theorem comp {κ : Type*} (f : κ → Fin n) : O.IsLogBase (d ∘ f) G :=
  ⟨h.toIsInvariantSubring, fun g a i ↦ h.apply_smul g a (f i), fun fixed i ↦ h.apply_le fixed (f i)⟩

variable [Algebra.IsIntegral (FixedPoints.subfield G L) L]

open scoped Classical in
/-- **The trace of a differential form is no larger than the form.** Let `L` be algebraic over the
fixed field of `G`, on which the derivations `d` raise no value (`IsLogBase`). The sum over the
conjugates `x` of `z = (z₀, …, zₙ)` of `x₀ det (dᵢ xⱼ)`, for `1 ≤ j ≤ n`, represents the trace of
`z₀ dz₁ ∧ … ∧ dzₙ`. Its valuation is at most that of `z₀ ⋯ zₙ`. -/
theorem valuation_sum_orbit_le (z : Fin (n + 1) → L) [Fintype (orbit G z)] :
    O.valuation (∑ x : orbit G z, x.1 0 * (jacobian d (Fin.tail x.1)).det) ≤
      O.valuation (∏ j, z j) := by
  -- In a suitable basis the matrices `M j` of multiplication by the coordinates are fixed by `G`,
  -- and no larger than the `zⱼ` for some weights `r`. So neither are their derivatives.
  obtain ⟨b, r, entries⟩ :=
    exists_basis_leftMulMatrix_mem_fixedPoints_and_le h.toIsInvariantSubring z
  choose fixed small using entries
  let M (j) := Algebra.leftMulMatrix b (·.1 j)
  have derivative (i j l k) : O.valuation (d i (M j l k)) ≤ O.valuation (z j) * r k / r l :=
    (h.apply_le (fixed j l k) i).trans (small j l k)
  -- The sum is an alternating sum of traces of products of these matrices.
  have alternating : ∑ x : orbit G z, x.1 0 * (jacobian d (Fin.tail x.1)).det =
      ∑ σ : Equiv.Perm (Fin n),
        σ.sign • (M 0 * (List.ofFn fun i ↦ (M (σ i).succ).map (d i)).prod).trace :=
    (b.sum_sign_smul_trace_leftMulMatrix d (·.1 0) fun j x ↦ x.1 j.succ).symm
  rw [alternating]
  refine O.valuation.map_sum_le fun σ _ ↦ ?_
  calc _ = O.valuation (M 0 * (List.ofFn fun i ↦ (M (σ i).succ).map (d i)).prod).trace := by
        obtain sign | sign := Int.units_eq_one_or σ.sign <;> simp [sign]
    _ ≤ O.valuation (z 0) * ∏ i, O.valuation (z (σ i).succ) :=
        O.valuation.map_trace_mul_prod_le (small 0) fun i ↦ derivative i _
    _ = _ := by rw [map_prod, Fin.prod_univ_succ, Equiv.prod_comp σ fun i ↦ O.valuation (z i.succ)]

open Finset in
/-- **The trace inequality for forms of degree one.** Let `L` be algebraic over the fixed field of
`G`, let `|d a| ≤ |a|` on that field (the exact conditions are `IsLogBase`), and let `G` permute a
finite set of pairs `(z₀, z₁)` with `|z₀ z₁| ≤ c`. Then `|∑ z₀ dᵢ z₁| ≤ c`. -/
theorem valuation_sum_mul_apply_le {Z : Finset (Fin 2 → L)}
    (stable : ∀ g : G, ∀ z ∈ Z, g • z ∈ Z) {c} (le : ∀ z ∈ Z, O.valuation (z 0 * z 1) ≤ c) (i) :
    O.valuation (∑ z ∈ Z, z 0 * d i (z 1)) ≤ c := by
  -- It suffices to bound the sum over the orbit of each pair `z`.
  classical
  rw [← sum_fiberwise_of_maps_to fun _ ↦ mem_image_of_mem (orbit G ·)]
  refine O.valuation.map_sum_le (forall_mem_image.2 fun z hz ↦ .trans ?_ (le z hz))
  have mem_iff (y) : y ∈ {y ∈ Z | orbit G y = orbit G z} ↔ y ∈ orbit G z := by
    simpa [orbit_eq_iff] using fun ⟨g, eq⟩ ↦ eq ▸ stable g z hz
  have := Fintype.ofFinset _ mem_iff
  -- For the single derivation `dᵢ` the Jacobian of `z₁` is `dᵢ z₁`.
  rw [sum_subtype _ mem_iff]
  simpa [Fin.tail] using (h.comp ![i]).valuation_sum_orbit_le z

/-- **The trace inequality.** Let `L` have characteristic zero and be algebraic over the fixed field
of `G`, let a subgroup `S` fix `a` and `u₁, …, uₙ`, and let `J` be the Jacobian of `u`. Then
`|[G : S] J mean(a)| ≤ |a u₁ ⋯ uₙ|`. If `S` has finite index and is the whole group that fixes its
fixed field, then `[G : S] mean(a)` is the trace of `a` from that field to the fixed field of `G`.
An infinite index counts as `0`, and the bound is then trivial. -/
theorem valuation_index_mul_det_mul_mean_le [CharZero L] {S : Subgroup G}
    (ha : a ∈ FixedPoints.subfield S L) (hu : ∀ i, u i ∈ FixedPoints.subfield S L) :
    O.valuation (S.index * (jacobian d u).det * mean G L a) ≤
      O.valuation a * ∏ i, O.valuation (u i) := by
  -- Sum `x₀ dx₁ ∧ … ∧ dxₙ` over the conjugates `x` of `z = (a / J, u)`, where it is `a`.
  classical
  set J := (jacobian d u).det
  obtain zero | ne := eq_or_ne J 0
  · simp [zero]
  let F (x : Fin (n + 1) → L) : L := x 0 * (jacobian d (Fin.tail x)).det
  let z : Fin (n + 1) → L := Fin.cons (a / J) u
  have finite : (orbit G z).Finite := finite_orbit_pi fun j ↦ finite_orbit_of_isIntegral G (z j)
  have := finite.fintype
  have equivariant (g : G) (x) : F (g • x) = g • F x := by
    rw [smul_mul', h.smul_det]
    rfl
  have sum : ∑ x : orbit G z, F x = (stabilizer G z).index * mean G L a := by
    rw [sum_eq_index_mul_mean equivariant, show F z = a from div_mul_cancel₀ a ne]
  -- The number of conjugates divides the index of `S`.
  have fixed : J ∈ FixedPoints.subfield S L := det_mem_of_forall_mem fun i ↦ h.apply_mem (hu i)
  have dvd : (stabilizer G z).index ∣ S.index := Subgroup.index_dvd_of_le fun g hg ↦
    funext (Fin.cases (div_mem ha fixed ⟨g, hg⟩) (hu · ⟨g, hg⟩))
  calc _ ≤ O.valuation (∑ x : orbit G z, F x) * O.valuation J := by
        grw [sum, mul_right_comm, map_mul, map_mul, map_mul, O.valuation.map_natCast_le_of_dvd dvd]
    _ ≤ O.valuation (∏ j, z j) * O.valuation J := mul_le_mul_left (h.valuation_sum_orbit_le z) _
    _ = _ := by simp [z, Fin.prod_univ_succ, mul_right_comm _ _ (O.valuation J), ne]

end IsLogBase

end ValuationSubring
