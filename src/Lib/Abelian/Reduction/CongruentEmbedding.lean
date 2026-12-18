import Lib.Abelian.Form.GenericIntegrality
import Lib.Projective.ZariskiMain
import Lib.Valuation.Place.SpecializationExtension

/-!
# Congruent embeddings and a generic deformation of parameters

This file supplies the commutative algebra for `Lib.Abelian.Reduction.Trace`, which bounds a top
form of an abelian variety at a prime by adding up conjugate points. Let `O` be a valuation ring of
`L`, and `y` the generic point of an affine variety of dimension `n` over `L`, with the function
field `F`. Let any `n + 1` coordinates have an equation of degree at most `d`, and let the special
fibre of `S = O[y]` not be empty (`IsIntegralModel`). A *Gauss family* consists of integral elements
with algebraically independent residues.

If `O` is the ring of a real valuation, then at some valuation above `O` that is integral on `S`,
some `n` coordinates `t` are a Gauss family. Deform them to `H i = t i + ∑ U w i f w`, with new
variables `U` and given `f w ∈ S`; then `U` and `H` together are a Gauss family
(`Valuation.IsGaussFamily.sumElim_add_sum_mul`). Consider embeddings `σ` of `F` that are
*congruent* to the inclusion, that is, give `y` the same residue, and do not change the values of
`H`. Each `a ∈ S` satisfies `σ a = ∑ c ν σ (y ^ ν)`, a sum over the monomials with exponents below
`d`, with integral `c ν` that do not depend on `σ` (`mem_span_of_add_sum_mul_eq`). This is
Nakayama's lemma at a finer valuation, where `U` has the residue zero: there `t` is constant and
each coordinate is a root of the reduction of its equation with `t`.

Reference: a step towards Pazuki, Theta height and Faltings height, 2012.
-/

open IsLocalRing Module MvPolynomial Set Submodule
open Algebra (adjoin subset_adjoin)

/-! ### Deforming an independent family -/

/-- **Deforming an independent family.** Let the `H i` be polynomials over a `k`-algebra whose
constant terms are algebraically independent over `k`. Then the variables and the `H i` together are
algebraically independent over `k`. -/
theorem AlgebraicIndependent.sumElim_X {k A τ ι : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {H : ι → MvPolynomial τ A} (free : AlgebraicIndependent k (constantCoeff ∘ H)) :
    AlgebraicIndependent k (Sum.elim X H) := by
  -- Write a relation as `∑ Pₘ(H) Xᵐ = 0`, and let `μ` be minimal with `P_μ ≠ 0`.
  classical
  let e := (sumAlgEquiv k τ ι).symm
  refine algebraicIndependent_iff.2 (e.surjective.forall.2 fun P root ↦ by_contra fun ne ↦ ?_)
  let term (m) := aeval H (P.coeff m) * monomial m 1
  have relation : ∑ m ∈ P.support, term m = 0 := by
    have expand : (aeval (Sum.elim X H)).comp e.toAlgHom = aevalTower (aeval H) X := by
      ext : 2 <;> simp [e]
    simpa only [term, ← prod_X_pow_eq_monomial] using! congr($expand P).symm.trans root
  obtain ⟨μ, mem, minimal⟩ := P.support.exists_minimal (by simpa using ne)
  -- The coefficient of `X ^ μ` is `P_μ` at the constant terms, which is not zero.
  have constants : constantCoeff.comp (algebraMap k (MvPolynomial τ A)) = algebraMap k A :=
    RingHom.ext fun _ ↦ constantCoeff_C ..
  have others (m) (hm : m ∈ P.support) (ne : m ≠ μ) : (term m).coeff μ = 0 := by
    rw [coeff_mul_monomial', ite_eq_right fun le ↦ ne (le.antisymm (minimal hm le))]
  refine mem_support_iff.1 mem (free.eq_zero_of_aeval_eq_zero _ ?_)
  calc aeval (constantCoeff ∘ H) (P.coeff μ) = (term μ).coeff μ := by
        simp [term, coeff_mul_monomial', ← constantCoeff_eq, aeval_def, eval₂_comp_left, constants]
    _ = 0 := by simp [← Finset.sum_eq_single_of_mem μ mem others, ← coeff_sum, relation]

/-- **Deforming a Gauss family.** Let `W` be a valuation on the largest of the fields `L ⊆ F ⊆ Ω`.
Let `t` in `F` be a Gauss family (integral, with algebraically independent residues) over `L`, let
`U` be one over `F`, and let the `f w` in `F` be integral. Then `U` and the deformed parameters
`t i + ∑ U w i f w` together are a Gauss family over `L`. -/
theorem Valuation.IsGaussFamily.sumElim_add_sum_mul {L F Ω ι Ψ Γ : Type} [Field L] [Field F]
    [Field Ω] [Algebra L F] [Algebra F Ω] [Algebra L Ω] [IsScalarTower L F Ω] [Fintype Ψ]
    [LinearOrderedCommGroupWithZero Γ] {W : Valuation Ω Γ} {t : ι → F} {U : Ψ × ι → Ω} {f : Ψ → F}
    (ht : (W.comap (algebraMap F Ω)).IsGaussFamily L t) (hU : W.IsGaussFamily F U)
    (integral : ∀ w, W (algebraMap F Ω (f w)) ≤ 1) : W.IsGaussFamily L
      (Sum.elim U fun i ↦ algebraMap F Ω (t i) + ∑ w, U (w, i) * algebraMap F Ω (f w)) := by
  -- Let `O ⊆ B ⊆ V` be the valuation rings in `L ⊆ F ⊆ Ω`. The residues of the new parameters `H`
  -- are polynomials `P` in those of `U`, whose constant terms are the residues of `t`.
  let v := W.comap (algebraMap F Ω)
  let O := (v.comap (algebraMap L F)).valuationSubring
  let B := v.valuationSubring
  let V := W.valuationSubring
  have : (v.comap (algebraMap L F)).HasExtension W := .comp _ v W
  have : IsScalarTower O B V :=
    .of_algebraMap_eq fun a ↦ Subtype.ext (IsScalarTower.algebraMap_apply L F Ω _)
  lift U to Ψ × ι → V using hU.le_one
  lift f to Ψ → B using integral
  lift t to ι → B using ht.le_one
  let H (i) := algebraMap B V (t i) + ∑ w, U (w, i) * algebraMap B V (f w)
  let P (i) := C (residue B (t i)) + ∑ w, X (w, i) * C (residue B (f w))
  have constants : AlgebraicIndependent (ResidueField O) (constantCoeff ∘ P) := by
    simpa [P, Function.comp_def] using (v.isGaussFamily_iff_algIndependent_residue rfl rfl t).1 ht
  -- Substituting the independent residues of `U` for the variables keeps `(X, P)` independent.
  let put := (aeval (R := ResidueField B) (residue V ∘ U)).restrictScalars (ResidueField O)
  have injective : Function.Injective put :=
    (W.isGaussFamily_iff_algIndependent_residue rfl rfl U).1 hU
  have residues : put ∘ Sum.elim X P = residue V ∘ Sum.elim U H := by
    ext (_ | _) <;> simp [put, H, P]
  have deformed : W.IsGaussFamily L (Subtype.val ∘ Sum.elim U H) :=
    (W.isGaussFamily_iff_algIndependent_residue (O := O)
      (by rw [IsScalarTower.algebraMap_eq L F Ω]; rfl) rfl _).2
      (residues ▸ constants.sumElim_X.map' injective :)
  simpa only [↓Sum.comp_elim, Function.comp_def, H, push_cast] using! deformed

variable {N : Type} {d : ℕ}

/-! ### Finite fibres -/

open TensorProduct in
/-- **Nakayama's lemma for a finite fibre.** Let `B → V` be a local map of local rings, and let the
finite family `x` be integral over `V`. In `V[x]` modulo the maximal ideal of `V`, let some members
`x (I i)` be congruent to elements `t i` of `V` whose residues are algebraically independent over
the residue field of `B`. For each `c`, let `x c` and the `x (I i)` satisfy an equation over `B` of
degree at most `d` whose reduction is not zero. Then the monomials in `x` with exponents below `d`
span `V[x]`. -/
theorem adjoin_le_span_prod_pow {B V A ι : Type} [CommRing B] [IsLocalRing B] [CommRing V]
    [IsLocalRing V] [CommRing A] [Algebra B V] [IsLocalHom (algebraMap B V)] [Algebra B A]
    [Algebra V A] [IsScalarTower B V A] [Fintype N] {x : N → A}
    (integral : ∀ c, IsIntegral V (x c)) {t : ι → V}
    (free : AlgebraicIndependent (ResidueField B) (residue V ∘ t)) {I : ι → N}
    (congruent : ∀ i,
      x (I i) - algebraMap V A (t i) ∈ maximalIdeal V • (adjoin V (range x)).toSubmodule)
    (related : ∀ c, ∃ Q : MvPolynomial _ B, Q.map (residue B) ≠ 0 ∧ Q.totalDegree ≤ d ∧
      aeval (x ∘ (Option.elim · c I)) Q = 0) :
    (adjoin V (range x)).toSubmodule ≤ span V (range fun ν : N → Fin d ↦ ∏ c, x c ^ (ν c : ℕ)) := by
  -- Regard `x` as a family `y` in the finite algebra `R` that it generates. Let `φ` map `R` to
  -- its fibre, where the coordinates `I` are constants.
  let R := adjoin V (range x)
  have : Module.Finite V R :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (finite_range _) (forall_mem_range.2 integral)
  let y (c) : R := ⟨x c, subset_adjoin ⟨c, rfl⟩⟩
  have generators : range y = (↑) ⁻¹' range x :=
    Set.ext fun _ ↦ exists_congr fun _ ↦ Subtype.ext_iff
  have top : adjoin V (range y) = ⊤ := generators ▸ Algebra.adjoin_adjoin_coe_preimage
  let κ := ResidueField V
  let φ : R →ₐ[V] κ ⊗[V] R := Algebra.TensorProduct.includeRight
  have constant (i) : φ (y (I i)) = algebraMap κ _ (residue V (t i)) := by
    have zero : φ (y (I i) - algebraMap V R (t i)) = 0 :=
      (LinearMap.ker_tensorProductMk R).ge ((mem_smul_top_iff _ R.toSubmodule _).2 (congruent i))
    rwa [map_sub, φ.commutes, sub_eq_zero] at zero
  -- Put them into the reduced equations. This gives polynomials `p c ≠ 0` with the roots `z c`.
  choose Q primitive degree root using related
  let z := φ ∘ y
  let put := (Polynomial.mapAlgHom (aeval (residue V ∘ t))).comp
    (optionEquivLeft (ResidueField B) ι).toAlgHom
  let p (c) := put ((Q c).map (residue B))
  have p_ne (c) : p c ≠ 0 := (Polynomial.map_ne_zero_iff free).2 (by simpa using primitive c)
  have zero (c) : (p c).aeval (z c) = 0 := by
    have value : .comp ((Polynomial.aeval (z c)).restrictScalars _) put =
        aeval (z ∘ (Option.elim · c I)) := by
      ext (_ | i) <;> simp [put, z, constant, κ]
    have root_R : aeval (y ∘ (Option.elim · c I)) (Q c) = 0 :=
      Subtype.ext ((comp_aeval_apply _ (R.val.restrictScalars B) _).trans (root c))
    calc (p c).aeval (z c)
      _ = aeval (z ∘ (Option.elim · c I)) ((Q c).map (residue B)) := congr($value _)
      _ = aeval (z ∘ (Option.elim · c I)) (Q c) := aeval_map_algebraMap ..
      _ = φ (aeval (y ∘ (Option.elim · c I)) (Q c)) :=
        (comp_aeval_apply _ (φ.restrictScalars B) _).symm
      _ = 0 := by rw [root_R, map_zero]
  have small (c) := calc (minpoly κ (z c)).natDegree
    _ ≤ (p c).natDegree := Polynomial.natDegree_le_of_dvd (minpoly.dvd κ _ (zero c)) (p_ne c)
    _ ≤ ((Q c).map (residue B)).totalDegree := Polynomial.natDegree_map_le.trans <|
      (natDegree_optionEquivLeft ..).trans_le (degreeOf_le_totalDegree ..)
    _ ≤ d := (totalDegree_map_le ..).trans (degree c)
  -- The `z c` generate the fibre, so the monomials with exponents below `d` span it, and
  -- their lifts span `R`.
  have generates : adjoin κ (range z) = ⊤ :=
    range_comp φ y ▸ Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ top
  let ω (ν : N → Fin d) := ∏ c, y c ^ (ν c : ℕ)
  have fibre : span κ (range (φ ∘ ω)) = ⊤ := eq_top_iff.2 fun b _ ↦ by
    simpa [ω, z, Function.comp_def] using Algebra.mem_span_prod_pow small (generates.ge trivial)
  have spans : span V (range ω) = ⊤ := by
    rw [← map_tensorProduct_mk_eq_top, map_span, ← restrictScalars_span V κ residue_surjective,
      ← range_comp, restrictScalars_eq_top_iff]
    exact fibre
  intro a ha
  simpa [map_span, ← range_comp, Function.comp_def, ω, y] using
    mem_map_of_mem (f := R.val.toLinearMap) (spans.ge (x := ⟨a, ha⟩) mem_top)

/-- **Specialising a Gauss family to zero.** Let `U` be a Gauss family over a subfield `F` at the
valuation `W`. Then `U` has the residue zero at some finer valuation `W'` that is equivalent to `W`
on `F`. Finer means that the ring of `W'` lies in the ring of `W`. -/
theorem Valuation.IsGaussFamily.exists_finer_valuation_lt_one {F Ω τ Γ : Type} [Field F] [Field Ω]
    [Algebra F Ω] [LinearOrderedCommGroupWithZero Γ] {W : Valuation Ω Γ} {U : τ → Ω}
    (hU : W.IsGaussFamily F U) :
    ∃ (Γ' : Type) (_ : LinearOrderedCommGroupWithZero Γ') (W' : Valuation Ω Γ'),
      W'.valuationSubring ≤ W.valuationSubring ∧
      (W.comap (algebraMap F Ω)).IsEquiv (W'.comap (algebraMap F Ω)) ∧ ∀ q, W' (U q) < 1 := by
  -- The residues of `U` are independent over the residue field `E` of `F`, so some place `π` over
  -- `E` takes them to zero. Let `V` consist of the integers whose residue is finite at `π`.
  lift U to τ → W.valuationSubring using hU.le_one
  let E := W.constantResidueField F
  have independent : AlgebraicIndependent E (residue _ ∘ U) :=
    (W.isGaussFamily_iff_algIndependent_residue rfl rfl U).1 hU
  obtain ⟨π, zero⟩ :=
    (independent.specializesOver fun _ ↦ (0 : AlgebraicClosure E)).exists_placeOver
  let φ := W.valuationSubring.place
  let V := φ.composite π.ring
  have finer (x) (hx : V.valuation x ≤ 1) : W x ≤ 1 := (V.mem_of_valuation_le_one x hx).1
  have constants (a) (ha : W (algebraMap F Ω a) ≤ 1) : V.valuation (algebraMap F Ω a) ≤ 1 :=
    (V.valuation_le_one_iff _).2
      ((φ.coe_mem_composite _ ⟨_, ha⟩).2 (π.algebraMap_mem (residue _ ⟨a, ha⟩)))
  refine ⟨_, _, V.valuation, finer, isEquiv_iff_val_le_one.2 ⟨constants _, finer _⟩,
    fun q ↦ φ.valuation_composite_lt_one_iff.2 ⟨(U q).2, ?_⟩⟩
  rw [φ.toSpecialization_coe (U q)]
  exact (π.toSpecialization_eq_zero_iff (zero q).1).1 (zero q).2

/-! ### Integral models -/

namespace FunctionField

variable {L F Ω Γ : Type} [Field L] [Field F] [Field Ω] [Algebra L F] {O : ValuationSubring L}
  {y : N → F}

variable (O y d) in
/-- The point `y` is the generic point of an affine variety over `L`, of dimension `n` say, whose
projections to `n + 1` coordinates have degree at most `d`. Its closure over the valuation ring `O`
has a point in the special fibre. An example is the curve `s² = f (t)` with `f` over `O`, where `d`
bounds `2` and `deg f`. -/
structure IsIntegralModel : Prop where
  /-- The coordinates generate the field. -/
  top : IntermediateField.adjoin L (range y) = ⊤
  /-- Any `n + 1` coordinates have an equation of degree at most `d`. -/
  related (I : Option (Fin (pointDim L y)) → N) :
    ∃ Q ≠ (0 : MvPolynomial _ L), Q.totalDegree ≤ d ∧ aeval (y ∘ I) Q = 0
  /-- The coordinates lie in some valuation ring above `O`. -/
  fibre : ∃ U : ValuationSubring F, U.LiesOver O ∧ range y ⊆ U

namespace IsIntegralModel

variable [Algebra F Ω] [Algebra L Ω] [IsScalarTower L F Ω] [Fintype N]
  [LinearOrderedCommGroupWithZero Γ] {W : Valuation Ω Γ} {Ψ α : Type} [Fintype Ψ] [Fintype α]
  {f : Ψ → F} {σ : α → F →ₐ[L] Ω}

local notation "j" => algebraMap F Ω

/-- An index set with as many members as the dimension. -/
local notation "ι" => Fin (pointDim L y)

/-- **Monomials of bounded degree span on congruent embeddings.** Let `L ⊆ F ⊆ Ω` be fields, and let
`y` generate `F / L` with equations of degree at most `d` (`IsIntegralModel`). Let the ring
`S = O[y]` be integral at a valuation `W` of `Ω` above `O`. Let `t = y ∘ I` be coordinates, as
many as the dimension, whose residues are algebraically independent over those of `L`, and let the
residues of the variables `U` be independent over those of `F`. Let finitely many embeddings `σ p`
of `F` over `L` give `y` the same residue as the inclusion does, and the same values to the deformed
parameters `t i + ∑ U w i f w`, where `f w ∈ S`. Then each `a ∈ S` has integral coefficients `c ν`
with `σ p a = ∑ c ν σ p (y ^ ν)` for all `p`, where the exponents `ν` are below `d`. -/
theorem mem_span_of_add_sum_mul_eq (model : IsIntegralModel d O y)
    (above : W.valuationSubring.LiesOver O)
    (integral : ∀ a ∈ adjoin O (range y), W (j a) ≤ 1)
    {I : ι → N} (ht : (W.comap j).IsGaussFamily L (y ∘ I))
    {U : Ψ × ι → Ω} (hU : W.IsGaussFamily F U)
    (f_mem : ∀ w, f w ∈ adjoin O (range y))
    (near : ∀ p c, σ p (y c) - j (y c) ∈ W.valuationSubring.nonunits)
    (equations : ∀ p i,
      σ p (y (I i)) + ∑ w, U (w, i) * σ p (f w) = j (y (I i)) + ∑ w, U (w, i) * j (f w))
    {a} (ha : a ∈ adjoin O (range y)) : (σ · a) ∈
      span W.valuationSubring (range fun (ν : N → Fin d) p ↦ σ p (∏ c, y c ^ (ν c : ℕ))) := by
  -- Pass to a finer valuation `W'`, with the ring `V`, at which `U` has the residue zero. It is
  -- still above `O` and integral on `S`, and the coordinates `I` still have independent residues.
  classical
  obtain ⟨_, _, W', finer : W'.valuationSubring ≤ W.valuationSubring,
      equiv : (W.comap j).IsEquiv (W'.comap j), small : ∀ q, W' (U q) < 1⟩ :=
    hU.exists_finer_valuation_lt_one
  obtain rfl : O = (W'.comap (algebraMap L Ω)).valuationSubring := by
    rw [← above, IsScalarTower.algebraMap_eq L F Ω]
    exact (Valuation.isEquiv_iff_valuationSubring ..).1 (equiv.comap (algebraMap L F))
  let O := (W'.comap (algebraMap L Ω)).valuationSubring
  let V := W'.valuationSubring
  -- Write `g` for a member of `S` and `t c` for a coordinate, seen in `V`.
  let g {a} (ha : a ∈ adjoin O (range y)) : V := ⟨j a, equiv.le_one_iff_le_one.1 (integral a ha)⟩
  let t (c) := g (subset_adjoin ⟨c, rfl⟩)
  have free : AlgebraicIndependent (ResidueField O) (residue V ∘ t ∘ I) :=
    (W'.isGaussFamily_iff_algIndependent_residue rfl rfl _).1
      (W'.isGaussFamily_comap_algebraMap_iff.1 (ht.of_isEquiv equiv))
  -- The tuples `ρ y` of the values at the embeddings have entries in `V`, so they are integral.
  -- The algebra `R` that they generate contains the tuples of all members of `S`.
  let ρ : F →ₐ[O] α → Ω := .pi fun p ↦ (σ p).restrictScalars O
  let R := adjoin V (range (ρ ∘ y))
  have finite (c) : IsIntegral V (ρ (y c)) := by
    -- The maximal ideal of `W` lies in that of the smaller ring `V`.
    have mem (p) : σ p (y c) - j (y c) ∈ V.nonunits :=
      ValuationSubring.nonunits_le_nonunits.2 finer (near p c)
    let b (p) : V := t c + ⟨_, V.nonunits_subset (mem p)⟩
    rw [show ρ (y c) = (algebraMap V Ω <| b ·) from funext (by simp [b, g, t, ρ])]
    exact (Algebra.IsIntegral.isIntegral b).map ((Algebra.ofId V Ω).compLeft α)
  have maps : adjoin O (range y) ≤ (R.restrictScalars O).comap ρ :=
    Algebra.adjoin_le (forall_mem_range.2 fun c ↦ subset_adjoin ⟨c, rfl⟩)
  -- By the equations `σ t - t = ∑ U (f - σ f)`, which vanishes on the closed fibre.
  lift U to Ψ × ι → V using fun q ↦ (small q).le
  have congruent (i) : ρ (y (I i)) - algebraMap V _ (t (I i)) ∈ maximalIdeal V • R.toSubmodule := by
    have expand : ρ (y (I i)) - algebraMap V _ (t (I i)) =
        ∑ w, U (w, i) • (algebraMap V _ (g (f_mem w)) - ρ (f w)) := by
      ext p
      simpa [g, t, ρ, Algebra.smul_def, mul_sub, sub_eq_sub_iff_add_eq_add, add_comm]
        using equations p i
    exact expand ▸ sum_mem fun w _ ↦ smul_mem_smul ((W'.mem_maximalIdeal_iff _).2 (small _))
      (sub_mem (R.algebraMap_mem _) (maps (f_mem w)))
  -- Scale the equations of the model to have a nonzero reduction. They hold for the tuples.
  have related (c) : ∃ Q : MvPolynomial _ O, Q.map (residue O) ≠ 0 ∧ Q.totalDegree ≤ d ∧
      aeval ((ρ ∘ y) ∘ (Option.elim · c I)) Q = 0 := by
    obtain ⟨P, ne, degree, root⟩ := model.related (Option.elim · c I)
    obtain ⟨Q, primitive, same : Q.support = P.support, root⟩ :=
      O.exists_map_residue_ne_zero_and_aeval_eq_zero ne root
    exact ⟨Q, primitive, (Finset.sup_mono same.le).trans degree,
      SpecializesOver.algHom_comp _ ρ Q root⟩
  -- So Nakayama's lemma says that the monomials span `R`.
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun V).1
    (adjoin_le_span_prod_pow finite free congruent related (maps ha))
  -- The coefficients `c` lie in `V`, so they are integral at `W`.
  refine (mem_span_range_iff_exists_fun _).2 ⟨fun ν ↦ ⟨c ν, finer (c ν).2⟩, funext fun p ↦ ?_⟩
  simpa [ρ, Algebra.smul_def] using congr($hc p)

variable {u : Valuation L NNReal} (model : IsIntegralModel d u.valuationSubring y)
include model

/-- **A component of the special fibre.** Let `y` be a model over the ring `O` of a real valuation
`u` of `L`. Then `u` extends to a real valuation of `F` that is integral on `O[y]`, and at which
some coordinates `y ∘ I`, as many as the dimension, have algebraically independent residues. They
are a transcendence basis. -/
theorem exists_isGaussFamily : ∃ (v : Valuation F NNReal) (I : ι → N),
    v.comap (algebraMap L F) = u ∧ (∀ a ∈ adjoin u.valuationSubring (range y), v a ≤ 1) ∧
      v.IsGaussFamily L (y ∘ I) ∧ IsTranscendenceBasis L (y ∘ I) := by
  -- The special fibre has the dimension of the variety. This gives `I` and a valuation ring `V`.
  obtain ⟨V₀, above₀, mem₀⟩ := model.fibre
  have isOver : V₀.IsOver u.valuationSubring := (above₀.ge ·.2)
  obtain ⟨V, above, near, t, mem : range t ⊆ range y, gauss⟩ :=
    exists_isGaussFamily_subset isOver (finite_range y) mem₀
      ((Fintype.card_fin (pointDim L y)).trans_le (pointDim_mono Subtype.range_coe.ge))
  obtain ⟨I, rfl⟩ := range_subset_range_iff_exists_comp.1 mem
  -- The coordinates `I` are independent and as many as the dimension.
  have basis : IsTranscendenceBasis L (y ∘ I) :=
    gauss.algebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite <| by
      rw [Cardinal.mk_fin, ← trdeg_adjoin_eq_pointDim, model.top,
        IntermediateField.topEquiv.trdeg_eq]
  -- Hence the values at `V` are roots of values of constants, and `V` has a real valuation.
  obtain ⟨v, rfl, rfl⟩ := exists_valuation_comap_eq_and_valuationSubring_eq u V
    (gauss.exists_pow_eq basis) (above.trans above₀)
  exact ⟨v, I, rfl, fun a ha ↦ near (le_localAt _ V₀ ha),
    gauss.of_isEquiv v.isEquiv_valuation_valuationSubring.symm, basis⟩

end FunctionField.IsIntegralModel
