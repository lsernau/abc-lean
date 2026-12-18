import Lib.Automorphic.Wronskian.CovariantWord
import New.Period.Defs
import New.Period.AlgebraicPoint.Height
import New.Period.JetConditions.HeckeValues
import New.Shimura.SmallForms.Model.Existence

/-!
# Monomials in Hecke translates

The auxiliary functions of the interpolation determinant in the period bound are monomials in Hecke
translates of a few fixed forms. Up to a common factor they span the forms of a deep level, and
unlike arbitrary forms they have values of known height; this file keeps track of that height. `D`
is a Lie algebra over `ℤ` with a base point `x₀` of its hermitian symmetric domain, and `F ∣ β` is
the slash operator. A *Hecke map* of denominator `N` is a rational automorphism `β` of the domain
with `N β` and `N β⁻¹` integral. Forms of weight `w` and of one level at most `2 ^ X`
(`HasLogLevelLE w X`) have *small Hecke values* at the *rate* `m`, where `0 < w ≤ m ≤ 2 ^ X`, if for
the `β` of one denominator `N ≤ 2 ^ Y` the values `(F ∣ β)(x₀)` have logarithmic height at most
`m (X + Y)` (`HasSmallHeckeValues`). The model is `Δ / Δ(x₀)` for a CM point `x₀`.

Main results, used in `AuxiliaryForms.Main`: Hecke translates of such forms have small Hecke values
(`HasSmallHeckeValues.heckeTranslates`), and so have products of `j` of them, at `j` times the
weight and rate (`HasSmallHeckeValues.of_mem_pow`). Two side results pass from a form of deep
level to polynomials in the coordinates: symmetric functions of its translates over cosets are forms
for the larger group (`esymm_slashHom_mem_formSpace`, for `Interpolation` and
`SliceIsogeny.Hypersurfaces`), and these are polynomials up to a factor (`pow_mul_mem_span_pow`,
for the latter).
-/

open Matrix Pointwise Size

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {w e j m L N X X' Y : ℕ} {κ ι : Type}
  {g : GL (Fin n) ℚ} {F : ι → D.holomorphic} {u : κ → D.holomorphic}

/-!
### Polynomials in forms

A form occurs either as a function on `ℝⁿ` (`D.automorphicForms`) or as a holomorphic function on
the domain (`D.formSpace`, inside the ring `D.holomorphic`). `D.restrict` restricts a function to
the domain. `D.toHolomorphic` does so with the value in `D.holomorphic`, and
`D.holomorphicComponent` for each member of a family.
-/

section Span

variable {Γ : Subgroup D.aut} {z : (Fin n → ℝ) → κ → ℂ} {G : D.holomorphic}

/-- A product of `j` forms of weight `w` is a form of weight `w j`. -/
theorem mem_formSpace_of_mem_pow (hu : ∀ i, u i ∈ D.formSpace Γ w) (mem : G ∈ Set.range u ^ j) :
    G ∈ D.formSpace Γ (w * j) := by
  obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.1 mem
  simpa [mul_comm j] using SetLike.prod_mem_graded _ _ _ fun x (_ : x ∈ Finset.univ) =>
    Set.forall_mem_range.2 hu _ (hf x)

/-- A homogeneous polynomial of degree `j` in forms of weight `w` is a form of weight `w j`. -/
theorem span_pow_le_formSpace (hu : ∀ i, u i ∈ D.formSpace Γ w) :
    Submodule.span ℂ (.range u) ^ j ≤ D.formSpace Γ (w * j) :=
  (Submodule.span_pow ..).trans_le (Submodule.span_le.2 fun _ ↦ mem_formSpace_of_mem_pow hu)

/-- Let `Γ` be a group of integral automorphisms of finite index that are all `1` modulo `3`, and
let `z` span the cusp forms of weight `w` for `Γ`. If `G` is a form of weight `w j` for `Γ`, then
`β ^ (j + 1) G` is a homogeneous polynomial of degree `2 j + 1` in `z`. Here `β` is no Hecke map but
a *boundary form* (`IsBoundaryForm`): a cusp form of weight `w` for `Γ(3)` whose powers multiply
such forms `G` into polynomials in cusp forms, as `Δ F` is a cusp form for each modular form `F`. -/
theorem IsBoundaryForm.pow_mul_mem_span_pow {β} (boundary : D.IsBoundaryForm w β)
    (le : Γ ≤ D.congruenceSubgroup 3) [Γ.FiniteIndex]
    (hz : D.SpansCuspForms Γ w z) (form : G ∈ D.formSpace Γ (w * j)) :
    D.toHolomorphic β ^ (j + 1) * G ∈
      Submodule.span ℂ (.range (D.holomorphicComponent z)) ^ (2 * j + 1) := by
  -- The inclusion `ι` of the holomorphic functions is injective and keeps powers of spans.
  let ι := D.holomorphic.val.toLinearMap
  have image : (Submodule.span ℂ (.range (D.holomorphicComponent z)) ^ (2 * j + 1)).map ι =
      Submodule.span ℂ (.range fun i ↦ D.restrict (z · i)) ^ (2 * j + 1) := by
    rw [Submodule.map_pow, Submodule.map_span, ← Set.range_comp]
    congr 3
    exact funext fun i ↦ funext (toHolomorphic_apply (hz.mem_boundedForms i).1)
  -- On the domain `G` is a form `f`, and `β ^ (j + 1) f` lies in the power of the span of `z`.
  obtain ⟨f, hf, eq⟩ := form
  have product : ι (D.toHolomorphic β ^ (j + 1) * G) = D.restrict (β ^ (j + 1) * f) :=
    funext fun y ↦ by simp [ι, toHolomorphic_apply boundary.mem.1, ← eq, restrict]
  rw [← Submodule.comap_map_eq_of_injective (f := ι) Subtype.val_injective (_ ^ _),
    Submodule.mem_comap, image, product]
  exact pow_le_pow_left' hz.spans _ (boundary.pow_mul_mem Γ le ‹_› j f hf)

end Span

/-! ### Levels -/

namespace HasLogLevelLE

variable (h : D.HasLogLevelLE w X F)
include h

/-- One may raise the bound for the logarithm of the level. -/
theorem mono (le : X ≤ X') : D.HasLogLevelLE w X' F :=
  h.imp fun _ => .imp_left (Set.Ioc_subset_Ioc_right (by gcongr) ·)

/-- In products of forms the weights add, and so do the bounds for the logarithm of the level, since
the levels multiply. -/
theorem mul {w' : ℕ} {G : ι → D.holomorphic} (h' : D.HasLogLevelLE w' X' G) :
    D.HasLogLevelLE (w + w') (X + X') (F * G) :=
  have ⟨M, hM, forms⟩ := h
  have ⟨M', hM', forms'⟩ := h'
  ⟨M * M', ⟨mul_pos hM.1 hM'.1, by grw [hM.2, hM'.2, pow_add]⟩, fun i => SetLike.mul_mem_graded
    (formSpace_anti (congruenceSubgroup_anti (by simp)) (forms i))
    (formSpace_anti (congruenceSubgroup_anti (by simp)) (forms' i))⟩

end HasLogLevelLE

/-! ### Translates of products -/

/-- The slash operator is multiplicative, with the weights added. -/
theorem IsRealAut.slashHom_mul {g : Matrix (Fin n) (Fin n) ℝ} (hg : D.IsRealAut g) (w w' : ℕ)
    (F G : D.holomorphic) : hg.slashHom (w + w') (F * G) = hg.slashHom w F * hg.slashHom w' G := by
  simp only [D.fixedChart.slashHom_eq, map_mul, pow_add, mul_mul_mul_comm]

/-- The slash operator commutes with products of functions of one weight. -/
theorem IsRealAut.slashHom_prod {g : Matrix (Fin n) (Fin n) ℝ} (hg : D.IsRealAut g) (w : ℕ)
    (s : Finset ι) (F : ι → D.holomorphic) :
    hg.slashHom (w * s.card) (∏ i ∈ s, F i) = ∏ i ∈ s, hg.slashHom w (F i) := by
  simp [D.fixedChart.slashHom_eq, Finset.prod_mul_distrib, pow_mul]

/-- Let the functions `u l` dominate `G` in degree `j`: `|G| ≤ ‖u‖ ^ j` at all valuations, and up
to the factor `2 ^ e` at complex points (`IntegrallyDominates`). Then their translates in weight `w`
dominate the translate of `G` in weight `w j`. -/
theorem IsRealAut.integrallyDominates_slashHom {β} (aut : D.IsRealAut β) {G}
    (hG : IntegrallyDominates e j u G) :
    IntegrallyDominates e j (aut.slashHom w <| u ·) (aut.slashHom (w * j) G) := by
  simpa [D.fixedChart.slashHom_eq, pow_mul] using
    hG.pow_mul_map aut.pullback.toRingHom (aut.slashHom w 1)

/-- For a form `F` of weight `k` for `Λ`, the `j`-th elementary symmetric function of the `F ∣ x`,
over representatives `x` of the right cosets of `Λ ∩ Γ`, is a form of weight `k j` for `Γ`. For
`j = 1` it is the trace of `F`. -/
theorem esymm_slashHom_mem_formSpace {Γ Λ : Subgroup D.aut} {T : Finset Γ}
    (hT : Subgroup.IsComplement (Λ.subgroupOf Γ : Set Γ) T) {k F} (hF : F ∈ D.formSpace Λ k) (j) :
    (Finset.univ.val.map fun x : T => (isRealAut_coe x.1.1).slashHom k F).esymm j ∈
      D.formSpace Γ (k * j) := by
  -- Compare the values with those of the translates of a function `f` that extends `F`.
  obtain ⟨f, hf, eq⟩ := hF
  refine ⟨_, esymm_slash_mem_automorphicForms hT hf j, funext fun y => ?_⟩
  rw [← Multiset.attach_map_val', ← Finset.attach_val, Finset.esymm_map_val, Finset.esymm_map_val]
  simp [IsRealAut.slashHom_apply, ← eq, slash, restrict]

/-! ### Forms with small Hecke values -/

namespace HasSmallHeckeValues

variable (h : D.HasSmallHeckeValues w F m X) {m' : ℕ} {α : Type}
include h

/-- One may raise the bound `X` for the logarithm of the level to `X'`, and the rate `m` to any
`m' ≤ 2 ^ X'`, the upper bound that the definition imposes on a rate. -/
theorem of_le (le : X ≤ X') (hm : m' ∈ Set.Icc m (2 ^ X')) : D.HasSmallHeckeValues w F m' X' :=
  ⟨h.hasLogLevelLE.mono le, ⟨h.weight_mem.1, h.weight_mem.2.trans hm.1⟩, hm.2,
    fun _ _ hN => (h.hasSmallDenominator_heckeTranslates hN).mono (by grw [le, hm.1])⟩

/-- One may raise the bound for the logarithm of the level and keep the rate. -/
theorem mono (le : X ≤ X') : D.HasSmallHeckeValues w F m X' :=
  h.of_le le ⟨le_rfl, by grw [h.le_two_pow, le]⟩

/-- A subfamily of forms with small Hecke values has them too. -/
theorem comp (f : α → ι) : D.HasSmallHeckeValues w (F ∘ f) m X :=
  { h with
    hasLogLevelLE := h.hasLogLevelLE.imp fun _ => .imp_right fun forms i => forms (f i)
    hasSmallDenominator_heckeTranslates _ _ hN :=
      (h.hasSmallDenominator_heckeTranslates hN).comp (Prod.map id f) }

/-- Translates of forms with small Hecke values (`HasSmallHeckeValues`) have them too. The
translates by the Hecke maps of one denominator `N ≤ 2 ^ Y` have the same rate `m`, and `X + 2 Y`
bounds the binary logarithm of their level. -/
theorem heckeTranslates (hN : N ∈ Set.Ioc 0 (2 ^ Y)) :
    D.HasSmallHeckeValues w (D.heckeTranslates w F N) m (X + Y * 2) :=
  { h.mono le_self_add with
    -- A Hecke map of denominator `N` takes forms of level `M` to forms of level `M N ^ 2`.
    hasLogLevelLE :=
      have ⟨M, hM, forms⟩ := h.hasLogLevelLE
      ⟨M * N ^ 2, ⟨by positivity [hM.1, hN.1], by grw [hM.2, hN.2, pow_add, pow_mul]⟩,
        fun p => p.1.2.slashHom_mem_formSpace (forms p.2)⟩
    -- The slash operators form a right action: `(F ∣ η) ∣ β = F ∣ (η β)`, and denominators
    -- multiply.
    hasSmallDenominator_heckeTranslates Y' N' hN' := by
      have product : N * N' ∈ Set.Ioc 0 (2 ^ (Y + Y')) :=
        ⟨mul_pos hN.1 hN'.1, by grw [hN.2, hN'.2, pow_add]⟩
      have hecke (η : {η // D.IsHecke N η}) (β : {β // D.IsHecke N' β}) := η.2.mul β.2
      have values := (h.hasSmallDenominator_heckeTranslates product).comp
        fun p : _ × _ × ι => (⟨_, hecke p.2.1 p.1⟩, p.2.2)
      simpa only [HermitianDatum.heckeTranslates, IsRealAut.slashHom_slashHom,
        ← map_mul_ratCast] using! values.mono (by lia) }

/-- The case of one map: the translates by a rational automorphism of denominator at most `2 ^ Y`
have small Hecke values. -/
theorem slashHom (hg : g ∈ D.autDenLE (2 ^ Y)) :
    D.HasSmallHeckeValues w (fun i => hg.1.slashHom w (F i)) m (X + Y * 2) :=
  have ⟨_, le, hecke⟩ := hg.2
  (h.heckeTranslates ⟨hecke.pos, le⟩).comp fun i => (⟨g, hecke⟩, i)

/-- The case `N = 1`: translation by integral automorphisms `γ i` changes no bound. -/
theorem slashHom_coe (γ : ι → D.aut) :
    D.HasSmallHeckeValues w (fun i => (isRealAut_coe (γ i)).slashHom w (F i)) m X := by
  simpa [HermitianDatum.heckeTranslates, Function.comp_def] using!
    (h.heckeTranslates (Y := 0) ⟨one_pos, le_rfl⟩).comp fun i =>
      (⟨_, isHecke_one_of_mem_aut (γ i).2⟩, i)

/-- **Heights add in products.** Let the forms `F` of weight `w` and level at most `2 ^ X` have
small Hecke values at the rate `m`, and let each `G i` be a product of `j > 0` of them. Then the
`G i` have small Hecke values at any rate `m'` with `j m ≤ m' ≤ 2 ^ X`. The upper bound on `m'` is
part of the definition of small Hecke values; it lets estimates absorb `log m'` in the logarithm of
the level. -/
theorem of_mem_pow (pos : 0 < j) (hm : m' ∈ Set.Icc (j * m) (2 ^ X)) {G : α → _}
    (mem : ∀ i, G i ∈ Set.range F ^ j) : D.HasSmallHeckeValues (w * j) G m' X where
  hasLogLevelLE := h.hasLogLevelLE.imp fun _ => .imp_right fun forms i =>
    mem_formSpace_of_mem_pow forms (mem i)
  weight_mem := ⟨mul_pos h.weight_mem.1 pos, by grw [h.weight_mem.2, mul_comm, hm.1]⟩
  le_two_pow := hm.2
  hasSmallDenominator_heckeTranslates Y N hN := by
    -- The translate of a product of the `F (v x)` is the product of their translates.
    have monomial (p) :
        D.heckeTranslates (w * j) G N p ∈ Set.range (D.heckeTranslates w F N) ^ j := by
      obtain ⟨f, hf, eq⟩ := Set.mem_pow_iff_prod.1 (mem p.2)
      choose v hv using hf
      refine Set.mem_pow_iff_prod.2
        ⟨fun x => p.1.2.isRealAut.slashHom w (F (v x)), fun x => ⟨(p.1, v x), rfl⟩, ?_⟩
      simp [HermitianDatum.heckeTranslates, ← IsRealAut.slashHom_prod, eq, hv]
    exact ((h.hasSmallDenominator_heckeTranslates hN).of_mem_pow monomial).mono
      (by grw [← mul_assoc, hm.1])

/-- Given a rational automorphism `g` of denominator at most `2 ^ Y`, one has `F i = G i ∣ g` for
forms `G i` of one level at most `2 ^ (X + 2 Y)` with small Hecke values at the same rate. -/
theorem exists_slashHom_eq (hg : g ∈ D.autDenLE (2 ^ Y)) :
    ∃ G, D.HasSmallHeckeValues w G m (X + Y * 2) ∧ ∀ i, hg.1.slashHom w (G i) = F i := by
  refine ⟨_, h.slashHom (inv_mem_autDenLE hg), fun i => ?_⟩
  simp [IsRealAut.slashHom_slashHom, ← map_mul_ratCast, -Matrix.coe_units_inv]

/-- For a rational automorphism `g` of denominator at most `2 ^ Y`, the values `(F i ∣ g)(x₀)` have
a common denominator and numerators with conjugates at most `2 ^ (m (X + Y))`. -/
theorem hasSmallDenominator_slashHom (hg : g ∈ D.autDenLE (2 ^ Y)) :
    HasSmallDenominator (m * (X + Y)) fun i => evalAtPoint D.basePoint (hg.1.slashHom w (F i)) :=
  have ⟨_, le, hecke⟩ := hg.2
  (h.hasSmallDenominator_heckeTranslates ⟨hecke.pos, le⟩).comp fun i => (⟨g, hecke⟩, i)

/-- The values at the base point have a common denominator and numerators with conjugates at most
`2 ^ (m X)`. -/
theorem hasSmallDenominator :
    HasSmallDenominator (m * X) fun i => evalAtPoint D.basePoint (F i) := by
  simpa using h.hasSmallDenominator_slashHom (Y := 0) (one_mem_autDenLE one_pos)

end HasSmallHeckeValues

end HermitianDatum
