import Lib.Curve.Reduction.Basic
import Lib.Valuation.ZariskiRiemann.Compact
import Lib.Curve.Divisor.Basic
import Lib.Valuation.AbsoluteValue.Real
import Lib.Valuation.Congruence
import Lib.Valuation.Gauss.ValuationRing
import Lib.CommAlg.Etale.Coordinates
import Lib.CommAlg.Etale.UnramifiedNormal
import Lib.Polynomial.Derivative.Jacobian

/-!
# Gauss points of a function field

This file studies the valuations that represent the components of the special fibre of a curve. Let
`L / K` be a function field of one variable, with `K` algebraically closed, and `W` a valuation ring
of `K`. A valuation ring of `L` is over `W` (`LiesOver`) if it meets `K` in `W`. It is a constant
reduction, or Gauss point, if moreover its residue field is transcendental over that of `W`. It is a
Gauss point of `f` (`ConstantReduction.IsGauss`) if the residue `V.red f` of `f` is transcendental,
that is, if it extends the Gauss valuation of `K(f)`.

The main result is the fundamental inequality: the residue degrees of the Gauss points of `f` add up
to at most `[L : K(f)]` (`sum_le_finrank`), since independent residues lift to independent
functions. So the residue field of a Gauss point is a function field. Its value group is that of `W`
(`ConstantReduction.norm`). Two other kinds of valuation rings over `W` describe closed points of
the special fibre: the composite of a Gauss point with a place of its residue field (`Branch`), and
that of a place of `L` with `W` (`Place.compositeRing`). `StableReduction.Defs` defines models from
these.

Reference: Green, Roquette, An introduction to Deuring's theory of constant reductions, 2021, §§1–2;
Deuring, Reduktion algebraischer Funktionenkörper nach Primdivisoren des Konstantenkörpers, 1942.
-/

open IsLocalRing Module IntermediateField Polynomial FunctionField

noncomputable section

namespace Curve

variable {K : Type*} [Field K] (W : ValuationSubring K) {L : Type*} [Field L] [Algebra K L]

/-! ### Definitions -/

variable {W} in
/-- `V` is a Gauss point of `f`: the residue of `f` at `V` is transcendental over the residue field
of `W`. Equivalently, `V` extends the Gauss valuation of `K(f)`, for which the absolute value of a
polynomial in `f` is the largest absolute value of a coefficient. The Gauss points of `f` are the
components of the special fibre of the normalisation of `ℙ¹_W` along `f`. -/
def ConstantReduction.IsGauss (V : ConstantReduction W L) (f : L) : Prop :=
  Transcendental (ResidueField W) (V.red f)

variable {W} in
/-- The genus of the residue field of a Gauss point, as a function field over the residue field of
`W`. -/
abbrev ConstantReduction.genus (V : ConstantReduction W L) : ℕ :=
  Curve.genus (ResidueField W) V.Residue

variable (L) in
/-- A branch: a Gauss point together with a place of its residue field. It is a point of the
normalisation of a component of a special fibre; two branches pass through a node. -/
abbrev Branch : Type _ := Σ V : ConstantReduction W L, Place (ResidueField W) V.Residue

variable {W} in
/-- The valuation ring of a branch: the functions that are integral at its Gauss point and whose
reduction is regular at its place. It is the composite of the two. -/
def Branch.ring (b : Branch W L) : ValuationSubring L := b.1.ring.place.composite b.2.ring

variable {W} in
/-- The order of vanishing, at the place of the branch `b`, of the reduction of `f` at its Gauss
point. -/
def Branch.ord (b : Branch W L) (f : L) : ℤ := b.2.ord (b.1.red f)

variable {W} in
/-- The valuation, at the place of a branch, of the reduction of a function. It is `exp (-n)` if the
reduction has order `n`, and `0` if the reduction is zero. -/
abbrev Branch.redValuation (b : Branch W L) (h : L) : WithZero (Multiplicative ℤ) :=
  b.2.1 (b.1.red h)

variable {W} in
/-- The value of the reduction of `f` at the place of the branch `b`, in the residue field of `W`.
It is meant for functions `f` in the valuation ring of the branch. -/
def Branch.value (b : Branch W L) (f : L) : ResidueField W := b.2.value (b.1.red f)

/-- The composite of the place `Q` with `W`: the valuation ring of the functions that are regular at
`Q` and whose value there lies in `W`. Its centre on a model is the specialisation of `Q`. -/
def Place.compositeRing [IsAlgClosed K] [IsFunctionField K L] (Q : Place K L) :
    ValuationSubring L :=
  Q.ring.place.composite (W.comap (IsAlgClosed.lift : Q.ResidueField →ₐ[K] K).toRingHom)

/-! ### Valuation rings over `W` -/

variable {W} {f x : L} {U : ValuationSubring L}

/-- A function congruent to an element of `W` modulo the maximal ideal of a valuation ring over `W`
lies in that ring. -/
theorem _root_.ValuationSubring.LiesOver.mem_of_valuation_sub_lt_one (hU : U.LiesOver W) {a : W}
    (h : U.valuation (f - algebraMap W L a) < 1) : f ∈ U := by
  simpa using add_mem (U.mem_of_valuation_le_one _ h.le) (hU.algebraMap_mem a)

/-! ### Functions with transcendental residue -/

namespace ConstantReduction

variable {V : ConstantReduction W L}

theorem IsGauss.isUnitIn (hf : V.IsGauss f) : IsUnitIn V.ring f :=
  red_ne_zero_iff.1 hf.ne_zero

theorem IsGauss.mem_ring (hf : V.IsGauss f) : f ∈ V.ring := hf.isUnitIn.mem

/-- The function `f` has transcendental residue at `V` if and only if `V` extends the Gauss
valuation of `K(f)`. -/
theorem isGauss_iff_isGaussFamily :
    V.IsGauss f ↔ V.ring.valuation.IsGaussFamily K fun _ : Unit ↦ f := by
  by_cases hf : f ∈ V.ring
  · -- This is the residue criterion for one function.
    lift f to V.ring using hf
    have constants : (V.ring.valuation.comap (algebraMap K L)).valuationSubring = W :=
      SetLike.ext fun c ↦ by simp [ValuationSubring.valuation_le_one_iff, V.algebraMap_mem_iff]
    rw [Valuation.isGaussFamily_iff_algIndependent_residue constants
      V.ring.valuationSubring_valuation, algebraicIndependent_unique_type_iff, IsGauss,
      V.red_of_mem f.2]
  · -- Both sides fail, as each implies `f ∈ V`.
    exact iff_of_false (mt IsGauss.mem_ring hf)
      fun gauss ↦ hf (V.ring.mem_of_valuation_le_one f (gauss.le_one ()))

theorem IsGauss.isGaussFamily (hf : V.IsGauss f) :
    V.ring.valuation.IsGaussFamily K fun _ : Unit ↦ f :=
  isGauss_iff_isGaussFamily.1 hf

/-- Every constant reduction is a Gauss point of some function. -/
theorem exists_isGauss (V : ConstantReduction W L) : ∃ z, V.IsGauss z :=
  V.exists_isGaussFamily.imp fun _ ↦ isGauss_iff_isGaussFamily.2

/-- A function whose reduction is separating is integral at `V`, as `V` is a Gauss point of it. -/
theorem _root_.Curve.IsSeparating.mem_ring (hf : IsSeparating (ResidueField W) (V.red f)) :
    f ∈ V.ring :=
  IsGauss.mem_ring hf.transcendental

theorem IsGauss.transcendental (hf : V.IsGauss f) : Transcendental K f :=
  hf.isGaussFamily.algebraicIndependent.transcendental ()

theorem isGauss_inv : V.IsGauss f⁻¹ ↔ V.IsGauss f := by
  simp only [IsGauss, red_inv, Transcendental, IsAlgebraic.inv_iff]

theorem red_sub_algebraMap (hf : f ∈ V.ring) (a : W) :
    V.red (f - algebraMap W L a) = V.red f - algebraMap _ V.Residue (residue W a) := by
  rw [V.red.map_sub hf (V.liesOver.algebraMap_mem a), red_algebraMap]

theorem IsGauss.sub_algebraMap (hf : V.IsGauss f) (a : W) : V.IsGauss (f - algebraMap W L a) := by
  rw [IsGauss, red_sub_algebraMap hf.mem_ring]
  exact fun algebraic ↦ hf (by simpa using algebraic.add (isAlgebraic_algebraMap (residue W a)))

/-- At a Gauss point of `f` the residues of the integral members of `K(f)` are rational functions in
the residue of `f`. -/
theorem IsGauss.red_mem_adjoin (hf : V.IsGauss f) (hx : x ∈ K⟮f⟯) (mem : x ∈ V.ring) :
    V.red x ∈ (ResidueField W)⟮V.red f⟯ := by
  -- The integral functions with such a residue form a ring `B`, closed under inverses of units.
  set N := (ResidueField W)⟮V.red f⟯
  let B : Subring L := V.red.comap N.toSubring
  refine And.right <| hf.isGaussFamily.mem_of_mem_adjoin (B := B)
    (fun _ ↦ ⟨hf.mem_ring, mem_adjoin_simple_self (ResidueField W) _⟩)
    (fun c hc ↦ ?constants) (fun b hb unit ↦ ?inverses) (by simpa) (by simpa)
  case constants =>
    lift c to W using V.liesOver.le (by simpa using hc)
    exact ⟨V.liesOver.algebraMap_mem c, V.red_algebraMap c ▸ N.algebraMap_mem _⟩
  case inverses =>
    exact ⟨(V.ring.valuation_eq_one_iff_isUnitIn.1 unit).inv_mem, V.red_inv ▸ N.inv_mem hb.2⟩

end ConstantReduction

/-! ### The fundamental inequality -/

variable (W) in
/-- For transcendental `f` there is a valuation ring `O` of `K(f)`, the ring of the Gauss valuation:
a polynomial in `f` lies in `O` only if its coefficients lie in `W`, and the extensions of `O` to
`L` are the Gauss points of `f`. -/
theorem exists_liesOver_iff (hf : Transcendental K f) : ∃ O : ValuationSubring K⟮f⟯,
    (∀ p : K[X], aeval (AdjoinSimple.gen K f) p ∈ O → p ∈ lifts (algebraMap W K)) ∧
      ∀ U, U.LiesOver O ↔ ∃ V : ConstantReduction W L, V.IsGauss f ∧ V.ring = U := by
  obtain ⟨O, above, gauss⟩ := W.exists_isGaussFamily (T := fun _ : Unit ↦ AdjoinSimple.gen K f)
    (algebraicIndependent_unique_type_iff.2 (mt isAlgebraic_iff.1 hf))
  refine ⟨O, fun p mem ↦ ?_, fun U ↦ ⟨?_, ?_⟩⟩
  · exact (lifts_iff_coeff_lifts p).2 fun n ↦ ⟨⟨_, above.le (gauss.coeff_mem mem n)⟩, rfl⟩
  · -- An extension of `O` lies over `W` and induces the Gauss valuation.
    rintro rfl
    replace gauss : U.valuation.IsGaussFamily K fun _ : Unit ↦ f :=
      U.isGaussFamily_comap_iff.1 gauss
    exact ⟨⟨U, above, f, gauss⟩, ConstantReduction.isGauss_iff_isGaussFamily.2 gauss, rfl⟩
  · -- The Gauss valuation is determined by its restriction to the constants.
    rintro ⟨V, hV, rfl⟩
    let O' := V.ring.comap (algebraMap K⟮f⟯ L)
    have agree (x) : O'.valuation x ≤ 1 ↔ O.valuation x ≤ 1 :=
      (V.ring.isGaussFamily_comap_iff.2 hV.isGaussFamily).le_one_iff_of_mem_adjoin gauss
        (by simp [ValuationSubring.valuation_le_one_iff, V.algebraMap_mem_iff, ← above])
        (by simp [adjoin_gen_eq_top])
    simpa only [ValuationSubring.valuation_le_one_iff, ← SetLike.ext_iff] using! agree

section Inequality

variable [IsFunctionField K L] {S : Finset (ConstantReduction W L)}
  (hf : Transcendental K f) (gauss : ∀ V ∈ S, V.IsGauss f)
include hf gauss

/-- **Approximation.** Given finitely many Gauss points of `f` and a residue at each of them, there
is a function that is integral at all of them and has these residues. -/
theorem exists_forall_red_eq (y : ∀ V : ConstantReduction W L, V.Residue) :
    ∃ x, ∀ V ∈ S, x ∈ V.ring ∧ V.red x = y V := by
  -- The Gauss points are distinct extensions of the Gauss valuation ring `O` of `K(f)`, so the
  -- Chinese remainder theorem in the integral closure of `O` applies.
  have := finiteDimensional_adjoin hf
  obtain ⟨O, -, extension⟩ := exists_liesOver_iff W hf
  have above (V : S) : V.1.ring.LiesOver O := (extension _).2 ⟨V, gauss V V.2, rfl⟩
  have distinct : Function.Injective fun V : S ↦ V.1.ring :=
    fun _ _ eq ↦ Subtype.ext (ConstantReduction.ext eq)
  choose z hz using fun V ↦ residue_surjective (y V)
  obtain ⟨x, close⟩ := O.exists_forall_valuation_sub_lt_one distinct above (z ·)
  refine ⟨x, fun V hV ↦ ?_⟩
  have mem : x.1 ∈ V.ring := O.integralClosure_subset (above ⟨V, hV⟩) x.2
  rw [V.red_of_mem mem, ← hz, ValuationSubring.residue_eq_iff_valuation_sub_lt_one]
  exact ⟨mem, close ⟨V, hV⟩⟩

/-- **The fundamental inequality.** At each of finitely many Gauss points `V` of `f`, let the
residue field have degree at least `n V` over the field generated by the residue of `f` over the
residue field of `W`. Then the `n V` add up to at most `[L : K(f)]`. -/
theorem sum_le_finrank {n : ConstantReduction W L → ℕ}
    (hn : ∀ V ∈ S, n V ≤ Module.rank (ResidueField W)⟮V.red f⟯ V.Residue) :
    ∑ V ∈ S, n V ≤ finrank K⟮f⟯ L := by
  -- Take `n V` independent residues `r V j`. Lift each to a function that vanishes at the other
  -- Gauss points.
  classical
  have := finiteDimensional_adjoin hf
  choose! r hr using fun V hV ↦ le_rank_iff.1 (hn V hV)
  choose e he using fun p : Σ V : S, Fin (n V) ↦
    exists_forall_red_eq hf gauss (Pi.single p.1 (r p.1 p.2))
  suffices LinearIndependent K⟮f⟯ e by simpa [S.sum_attach] using this.fintype_card_le_finrank
  -- Divide a relation by its largest coefficient for the Gauss valuation.
  obtain ⟨O, -, extension⟩ := exists_liesOver_iff W hf
  refine Fintype.linearIndependent_iff.2 fun c relation ↦ funext_iff.1 (by_contra fun ne ↦ ?_)
  obtain ⟨⟨s, i⟩, c_ne, largest⟩ := exists_ne_zero_forall_map_le O.valuation ne
  let V := s.1
  have above : V.ring.LiesOver O := (extension _).2 ⟨V, gauss V s.2, rfl⟩
  let a (p) : K⟮f⟯ := c p / c ⟨s, i⟩
  have mem (p) : (a p : L) ∈ V.ring := above.ge (O.div_mem_of_valuation_le (largest p))
  have scaled : ∑ p, a p * e p = 0 := by
    simpa [a, div_mul_eq_mul_div, ← Finset.sum_div, c_ne] using! relation
  -- It reduces to a relation among the `r V j`, with one coefficient equal to `1`.
  let b (p) : (ResidueField W)⟮V.red f⟯ := ⟨_, (gauss V s.2).red_mem_adjoin (a p).2 (mem p)⟩
  have reduced : ∑ j, b ⟨s, j⟩ • r V j = 0 :=
    calc _ = ∑ p, V.red (a p) * V.red (e p) := by
          rw [Fintype.sum_sigma, Fintype.sum_eq_single s fun t ne ↦ by simp [V, he, ne]]
          simp [V, he, b, IntermediateField.smul_def]
      _ = 0 := by rw [← V.isAlgHomOn_red.map_sum_mul mem (he · V s.2 |>.1), scaled, V.red.map_zero]
  simpa [b, a, c_ne, Subtype.ext_iff] using Fintype.linearIndependent_iff.1 (hr V s.2) _ reduced i

end Inequality

/-! ### The residue field and the norm of a constant reduction -/

namespace ConstantReduction

variable (V : ConstantReduction W L)

variable [IsFunctionField K L] [IsAlgClosed K]

/-- The residue field of a Gauss point is a function field of one variable over the residue field of
`W`. -/
instance isFunctionField_residue : IsFunctionField (ResidueField W) V.Residue := by
  obtain ⟨z, hz⟩ := V.exists_isGauss
  have degree : Module.rank (ResidueField W)⟮V.red z⟯ V.Residue ≤ finrank K⟮z⟯ L :=
    rank_le fun s hs ↦ by
      simpa using sum_le_finrank (S := {V}) (n := fun _ ↦ s.card) hz.transcendental (by simpa)
        (by simpa using hs.cardinal_le_rank)
  have := Module.rank_lt_aleph0_iff.1 (degree.trans_lt Cardinal.natCast_lt_aleph0)
  exact .of_finiteDimensional hz

/-- At a Gauss point every function has the valuation of some constant. So the value group of a
Gauss point is that of `W`. -/
theorem exists_valuation_eq (x : L) :
    ∃ a : K, V.ring.valuation x = V.ring.valuation (algebraMap K L a) := by
  obtain ⟨z, hz⟩ := V.exists_isGauss
  have basis := hz.transcendental.isTranscendenceBasis Unit (IsFunctionField.trdeg_eq K L)
  exact hz.isGaussFamily.exists_map_eq_map_algebraMap basis x

/-- The value group of `W` is that of the Gauss point `V`: it embeds, and every value at `V` is that
of a constant. -/
def valueGroupEquiv : W.ValueGroup ≃*o V.ring.ValueGroup :=
  have mono := V.liesOver.isEquiv.valueGroupHom_strictMono
  have onto : Function.Surjective V.liesOver.isEquiv.valueGroupHom :=
    V.ring.valuation_surjective.forall.2 fun x ↦
      (V.exists_valuation_eq x).elim fun a eq ↦ ⟨W.valuation a, eq.symm⟩
  ⟨.ofBijective _ ⟨mono.injective, onto⟩, mono.le_iff_le⟩

/-- The norm at a Gauss point: its valuation, taken with values in the value group of `W` so that it
extends the valuation of `W`. Norms at different Gauss points can therefore be compared. -/
def norm : Valuation L W.ValueGroup :=
  V.ring.valuation.map V.valueGroupEquiv.symm

theorem norm_algebraMap (a : K) : V.norm (algebraMap K L a) = W.valuation a :=
  V.valueGroupEquiv.symm_apply_apply (W.valuation a)

theorem norm_smul (a : K) (x : L) : V.norm (a • x) = W.valuation a * V.norm x := by
  rw [Algebra.smul_def, map_mul, norm_algebraMap]

theorem isEquiv_norm : V.norm.IsEquiv V.ring.valuation :=
  Valuation.isEquiv_map_self_of_strictMono _ V.valueGroupEquiv.symm.injective

theorem norm_le_one_iff : V.norm x ≤ 1 ↔ x ∈ V.ring :=
  V.isEquiv_norm.le_one_iff_le_one.trans (V.ring.valuation_le_one_iff x)

/-- Dividing a function by a constant that is at least as large gives an integral function. -/
theorem inv_smul_mem_ring {c : K} (le : V.norm x ≤ W.valuation c) : c⁻¹ • x ∈ V.ring := by
  rw [← V.norm_le_one_iff, V.norm_smul, map_inv₀]
  exact inv_mul_le_one_of_le₀ le zero_le

theorem norm_eq_one_iff : V.norm x = 1 ↔ IsUnitIn V.ring x :=
  V.isEquiv_norm.eq_one_iff_eq_one.trans V.ring.valuation_eq_one_iff_isUnitIn

theorem norm_lt_one_iff : V.norm x < 1 ↔ V.ring.valuation x < 1 :=
  V.isEquiv_norm.lt_one_iff_lt_one

/-- The product of an integral function and a function of norm less than one has norm less than
one. -/
theorem norm_mul_lt_one {y : L} (hx : x ∈ V.ring) (hy : V.norm y < 1) : V.norm (x * y) < 1 := by
  grw [map_mul, V.norm_le_one_iff.2 hx, one_mul, hy]

theorem red_eq_zero_iff_norm_lt_one (hx : x ∈ V.ring) : V.red x = 0 ↔ V.norm x < 1 :=
  (V.ring.place.toSpecialization_eq_zero_iff hx).trans V.norm_lt_one_iff.symm

/-- Two integral functions have the same reduction if and only if their difference is small. -/
theorem red_eq_red_iff {y : L} (hx : x ∈ V.ring) (hy : y ∈ V.ring) :
    V.red x = V.red y ↔ V.norm (x - y) < 1 := by
  rw [← sub_eq_zero, ← V.red.map_sub hx hy, V.red_eq_zero_iff_norm_lt_one (sub_mem hx hy)]

/-- Every function is a constant times a unit of the valuation ring of `V`. -/
theorem exists_eq_smul (x : L) : ∃ (c : K) (u : L), IsUnitIn V.ring u ∧ x = c • u := by
  obtain ⟨c, hc⟩ := V.exists_valuation_eq x
  obtain ⟨u, eq⟩ := (V.ring.valuation_eq_iff ..).1 hc
  exact ⟨c, u, isUnitIn_iff_isUnit.2 u.isUnit, by rw [← eq, mul_comm, Algebra.smul_def]⟩

end ConstantReduction

/-! ### The valuation rings of branches and of places -/

namespace Branch

variable (b : Branch W L)

theorem mem_ring_iff : x ∈ b.ring ↔ x ∈ b.1.ring ∧ b.redValuation x ≤ 1 :=
  Iff.rfl

theorem valuation_lt_one_iff : b.ring.valuation x < 1 ↔ x ∈ b.1.ring ∧ b.redValuation x < 1 :=
  b.1.ring.place.valuation_composite_lt_one_iff.trans
    (and_congr_right' b.2.valuation_ring_lt_one_iff)

/-- The valuation ring of a branch meets the field of constants in `W`. -/
theorem liesOver : b.ring.LiesOver W := by
  refine SetLike.ext fun a ↦ ?_
  rw [ValuationSubring.mem_comap, mem_ring_iff, b.1.algebraMap_mem_iff, and_iff_left_iff_imp]
  exact fun ha ↦ Set.mem_of_eq_of_mem (b.1.red_algebraMap ⟨a, ha⟩) (b.2.algebraMap_mem_ring _)

variable {b} in
/-- If the reduction of `x` has a zero or a pole at a branch, then it is not constant, so the
component of the branch is a Gauss point of `x`. -/
theorem isGauss_of_ord_ne_zero (hx : b.ord x ≠ 0) : b.1.IsGauss x :=
  b.2.transcendental_of_ord_ne_zero hx

theorem ring_le_component_ring : b.ring ≤ b.1.ring := fun _ hx ↦ (b.mem_ring_iff.1 hx).1

variable [IsAlgClosed K] [IsFunctionField K L]

/-- A function of norm less than one at a Gauss point lies in the maximal ideal of each of its
branches. -/
theorem valuation_lt_one_of_component_lt_one (hx : b.1.norm x < 1) : b.ring.valuation x < 1 :=
  ValuationSubring.nonunits_le_nonunits.2 b.ring_le_component_ring (b.1.norm_lt_one_iff.1 hx)

/-- Evaluation at a branch is a homomorphism on its valuation ring. -/
theorem isAlgHomOn_value : IsAlgHomOn W b.value b.ring where
  map_one := by simp [value]
  map_add hf hg := by simp [value, b.1.red.map_add hf.1 hg.1]
  map_mul hf hg :=
    (congrArg _ (b.1.red.map_mul hf.1 hg.1)).trans (b.2.value_mul b.2.deg_eq_one hf.2 hg.2)
  algebraMap_mem := b.liesOver.algebraMap_mem
  map_algebraMap c := by
    rw [value, b.1.red_algebraMap, b.2.value_algebraMap, ResidueField.algebraMap_eq]

theorem value_eq_zero_iff (hx : x ∈ b.ring) : b.value x = 0 ↔ b.ring.valuation x < 1 := by
  obtain ⟨mem, regular⟩ := b.mem_ring_iff.1 hx
  rw [valuation_lt_one_iff, and_iff_right mem, value, b.2.value_eq_zero_iff b.2.deg_eq_one regular]

/-- Let `x` lie in the valuation ring of a branch, and let `a ∈ W`. Then `x - a` lies in the maximal
ideal if and only if the residue of `a` is the value of `x` at the branch. -/
theorem valuation_sub_lt_one_iff (hx : x ∈ b.ring) (a : W) :
    b.ring.valuation (x - algebraMap W L a) < 1 ↔ residue W a = b.value x := by
  have mem : algebraMap W L a ∈ b.ring := b.liesOver.algebraMap_mem a
  rw [← b.value_eq_zero_iff (sub_mem hx mem), b.isAlgHomOn_value.map_sub hx mem,
    b.isAlgHomOn_value.map_algebraMap, sub_eq_zero, eq_comm, ResidueField.algebraMap_eq]

/-- A function in the valuation ring of a branch is congruent there to a constant of `W`. -/
theorem exists_valuation_sub_lt_one (hx : x ∈ b.ring) :
    ∃ a : W, b.ring.valuation (x - algebraMap W L a) < 1 :=
  (residue_surjective (b.value x)).imp fun a ↦ (b.valuation_sub_lt_one_iff hx a).2

/-- The valuation ring of a branch contains no smaller valuation ring over `W`. -/
theorem eq_ring_of_le (le : U ≤ b.ring) (hU : U.LiesOver W) : U = b.ring :=
  le.antisymm fun _ hx ↦ (b.exists_valuation_sub_lt_one hx).elim fun _ value ↦
    hU.mem_of_valuation_sub_lt_one (ValuationSubring.nonunits_le_nonunits.2 le value)

end Branch

namespace Place

variable (Q : Place K L)

/-- A function that vanishes at `Q` lies in each valuation ring inside the ring of `Q`. -/
theorem mem_of_valuation_lt_one (le : U ≤ Q.ring) (zero : Q.1 x < 1) : x ∈ U :=
  U.nonunits_subset (ValuationSubring.nonunits_le_nonunits.2 le
    (Q.valuation_ring_lt_one_iff.2 zero))

variable [IsAlgClosed K] [IsFunctionField K L]

theorem compositeRing_le : Q.compositeRing W ≤ Q.ring := Q.ring.place.composite_le _

/-- The composite of a place with `W` meets `K` in `W`. -/
theorem liesOver_compositeRing : (Q.compositeRing W).LiesOver W := by
  -- A constant is regular at `Q`, and it is its own value.
  ext a
  have mem_iff : algebraMap K L a ∈ Q.compositeRing W ↔ algebraMap K Q.ResidueField a ∈ W.comap _ :=
    Q.ring.place.coe_mem_composite _ (algebraMap K Q.ring a)
  simpa using mem_iff

/-- A valuation ring over `W` inside the ring of `Q` consists of the functions that are regular at
`Q` and whose value there lies in `W`. -/
theorem mem_iff_value_mem (le : U ≤ Q.ring) (hU : U.LiesOver W) :
    x ∈ U ↔ Q.1 x ≤ 1 ∧ Q.value x ∈ W := by
  refine (and_iff_right_of_imp (le ·)).symm.trans (and_congr_right fun hx ↦ ?_)
  -- The function `x - x(Q)` vanishes at `Q`, so it lies in `U`.
  have sub_mem : x - algebraMap K L (Q.value x) ∈ U :=
    Q.mem_of_valuation_lt_one le (Q.mem_fibre_value Q.deg_eq_one hx)
  rw [← hU, ValuationSubring.mem_comap, ← add_mem_cancel_left (y := algebraMap K L _) sub_mem,
    sub_add_cancel]

theorem mem_compositeRing_iff : x ∈ Q.compositeRing W ↔ Q.1 x ≤ 1 ∧ Q.value x ∈ W :=
  Q.mem_iff_value_mem Q.compositeRing_le Q.liesOver_compositeRing

variable (W) in
/-- Evaluation at `Q`, on the ring of the functions that have a value in `W` there. -/
def compositeValue : Q.compositeRing W →+* W :=
  ((Q.isAlgHomOn_value Q.deg_eq_one).toRingHom.comp
    (ValuationSubring.inclusion _ _ Q.compositeRing_le)).codRestrict W
    fun x ↦ (Q.mem_compositeRing_iff.1 x.2).2

/-- Evaluation at `Q` is onto `W`, so it is a local map. -/
instance : IsLocalHom (Q.compositeValue W) :=
  .of_surjective _ fun a ↦
    ⟨⟨_, Q.liesOver_compositeRing.algebraMap_mem a⟩, Subtype.ext (Q.value_algebraMap _)⟩

/-- Evaluation at `Q` on an `R`-algebra `A` of functions that have a value in `W` there. It is a
point of the spectrum of `A` with values in `W`. -/
def evalOn (R : Type*) {A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra R W]
    [Algebra R L] [Algebra A L] [IsScalarTower R A L] [IsScalarTower R W L]
    (hA : (Q.compositeRing W).IsOver A) : A →ₐ[R] W where
  __ := (Q.compositeValue W).comp ((algebraMap A L).codRestrict _ hA)
  commutes' r :=
    have constant : algebraMap A L (algebraMap R A r) = algebraMap W L (algebraMap R W r) := by
      simp only [← IsScalarTower.algebraMap_apply]
    Subtype.ext ((congrArg Q.value constant).trans (Q.value_algebraMap _))

/-- The composite of `Q` with `W` is the only valuation ring over `W` inside the ring of `Q`. -/
theorem eq_compositeRing_of_le (le : U ≤ Q.ring) (hU : U.LiesOver W) : U = Q.compositeRing W :=
  SetLike.ext fun _ ↦ (Q.mem_iff_value_mem le hU).trans Q.mem_compositeRing_iff.symm

end Place

end Curve

