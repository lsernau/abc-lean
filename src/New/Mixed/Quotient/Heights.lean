import Definitions.Shimura.Model
import New.Mixed.Quotient.ChangeOfGroup
import New.Shimura.ZilberPink.Quotient.Equations

/-!
# Heights of optimal subvarieties in a theta model

This file proves, for `Main`, the parts of `Theorems.zilber_pink_mixed_heights` for one theta
model. Here `D` is a mixed Shimura datum with domain `X` and subspace `u`. The theta model `R` is a
group `Λ` with projective coordinates `θ` on `Λ \ X`, where `u` is not divided out; a subset of
`Γ \ X / u_ℂ`, for `Γ ⊇ Λ`, is read as its preimage. The term `σ s` of a fast-growing sequence
(`GrowthScale`) bounds the constants of `R` (`ThetaModel.SizeLE`); the offset `10 ^ 4` is crude. The
height of a subvariety is the size of its equations, in one of two measures:
* *integer equations of size* `b` (`IsCutOutOfSize`) are polynomials `F(η, θ)`, such as
  `θ₀ - η θ₁` with `η² = 2`, where `F` and an equation of the one number `η` are integer polynomials
  of degree and coefficients at most `b`;
* `HasEquationsOfSize g` asks for polynomials in `θ` of degree at most `g` whose coefficients are
  roots of integer polynomials of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`.

The model has integer equations of bounded size (`isModel_thetaModel`); so have special
subvarieties, with a bound that depends on the height of their Lie algebra
(`isCutOutOfSize_translates`); and, the main result, the optimal subvarieties of a closed set
with integer equations of size `b` are few and have them, with bounds that depend on `b`
(`encard_isOptimal_le_of_isCutOutOfSize`). The components in `Λ \ X` of an optimal subvariety
are optimal, so `Uniform` bounds their number and their equations in the second measure
(`FamilySizeLE.of_isOpenQuotient`). A primitive element `η` makes these integer equations.
-/

open Matrix MvPolynomial Set

noncomputable section

namespace MixedShimuraDatum

variable {n : ℕ} {σ : GrowthScale} {s b : ℕ} {D : MixedShimuraDatum n} {Y : Set (Fin n → ℂ)}
  (R : D.toGraded.ThetaModel) (hσ : σ.Absorbs (ack 9)) (size : R.SizeLE (σ s))

/-- The group `Λ` of the model as a group of integer matrices. -/
local notation "Λ'" => Subgroup.map (Subgroup.subtype _) R.Λ

/-- Integer equations of size `b` in the coordinates of `R` are those of its quasi-projective
model. -/
theorem isCutOutOfSize_iff :
    D.IsCutOutOfSize R.model.coords b Y ↔ R.model.IsCutOutOfSize b Y := by
  rw [MixedShimuraDatum.IsCutOutOfSize, D.domain_eq_toGraded]
  rfl

include size in
/-- For `Γ ⊇ Λ` the variety `Γ \ X / u_ℂ` is an open quotient of the projective model of
`R`, as this model has the closed sets of an embedding by forms. -/
theorem isOpenQuotient_model {Γ} (le : R.Λ ≤ Γ) :
    Zariski.IsOpenQuotient R.model.carrier R.model.IsClosed (D.toGraded.IsSpecialSubvariety R.Λ)
      (D.IsZariskiClosed (Γ.map (Subgroup.subtype _))) (D.IsSpecial (Γ.map (Subgroup.subtype _)))
      (Zariski.orbit Γ <| GradedShimuraDatum.coset D.u ·) (Module.finrank ℚ D.u) := by
  obtain ⟨_, _, _, hz, closed_eq⟩ := R.exists_isClosed_model_eq size
  rw [closed_eq]
  exact D.isOpenQuotient hz le

/-! ### Equations of bounded size -/

include hσ size

/-- **A theta model is a projective model** (`IsModel`). If its constants are at most
`σ s`, then for every `b ≥ σ (s + 10 ^ 4)`:
* there are at most `b` coordinates, without a common zero;
* for each point they are proportional to forms of weight and Jacobi index at most `b`, by a factor
  that is not zero at that point;
* they separate the orbits of `Λ`;
* sets that are cut out by forms are cut out by polynomials in them;
* the cone over the image is given by integer equations and inequations of size `b`. -/
theorem isModel_thetaModel (hb : σ (s + 10 ^ 4) ≤ b) :
    D.IsModel Λ' R.model.coords b := by
  -- Translate each field to the graded datum and the projective model of `R`, where it is known.
  have X_eq : D.domain = R.model.carrier := D.domain_eq_toGraded
  have le (c : ℕ) (hc : c ≤ 10 ^ 4 := by norm_num) : σ (s + c) ≤ b := (σ.mono (by omega)).trans hb
  have small : R.model.SizeLE (σ (s + 1000)) := R.sizeLE_model hσ size
  constructor
  case card => exact small.card_le.trans (le 1000)
  case form =>
    -- Up to a factor `t` that is not zero at `μ₁`, the coordinates are forms with small indices
    -- `χ i`. Their lifts `f i` are forms of `D`. At a frame `B` the factor is divided by a power
    -- of the determinant.
    obtain ⟨E, -, frame_eq, form_iff⟩ := D.exists_frameBundle R.Λ
    intro μ₁ hμ₁
    obtain ⟨t, forms, ne, -⟩ := R.exists_isAutomorphicForm_coords_mul hσ.id_of_ack size le_rfl
      (fun _ => And.left) le_rfl (X_eq.le hμ₁)
    choose χ index form using forms
    choose f lifts using fun i => E.exists_isHomogeneousLift (σ (s + 100))
      ((R.model.coords · i) * t)
    have isForm (i) : D.IsForm Λ' (σ (s + 100)) (χ i) (f i) :=
      (form_iff ..).2 ⟨_, form i, lifts i⟩
    have height (i) : HeightAtMost b (χ i) :=
      (index i).heightAtMost (le_trans (by small [hσ.id_of_ack]) (le 110))
    refine ⟨σ (s + 100), le 100, χ, f, fun i => ⟨height i, isForm i⟩, fun μ B hB => ?_⟩
    replace hB : E.IsFrame μ B := frame_eq ▸ hB
    have value (i) : f i B = t μ / E.relativeDet B ^ σ (s + 100) * R.model.coords μ i := by
      rw [(lifts i).eq_div hB, Pi.mul_apply]
      ring
    exact ⟨_, by simp +contextual [ne, E.relativeDet_ne_zero hB], value⟩
  case ne => exact X_eq ▸ R.model.zero_notMem_cone
  case sep =>
    -- Points with proportional coordinates lie in one orbit.
    rw [X_eq]
    intro μ hμ ν hν same
    exact exists_mem_image.2 <| (R.proportional_iff hμ hν).1 (coneOver_singleton_eq_iff.1 same)
  case cl =>
    -- A set cut out by automorphic forms is cut out by polynomials on the cone.
    intro Y hY
    obtain ⟨𝒢, Y_eq⟩ : R.model.IsClosed Y :=
      (isOpenQuotient_model R size le_rfl).isClosed_of_quotient hY
    exact ⟨𝒢, X_eq ▸ Y_eq⟩
  case eqn =>
    -- One small number `ζ` generates the coefficients of the equations.
    obtain ⟨ζ, algebraic, -, equations⟩ :=
      exists_isLocallyClosedOfSize hσ.id_of_ack (le 1138) small
    rw [← X_eq] at equations
    exact ⟨ζ, algebraic, equations⟩

/-- **Special subvarieties of small height have small equations.** Let `U` be a rational subalgebra
of the Lie algebra of `D`, spanned by vectors whose entries have numerators and denominators at most
`ω`, and let `X_U` be the set of points of `X` that lie in `U_ℂ`. Let the term `σ s` of the
fast-growing sequence `σ` bound the data of the theta model. Then the union `Λ X_U` of the
`Λ`-translates of `X_U` has, in the coordinates `θ`, integer equations of size `c` (polynomials in
`θ` and one algebraic number, of degree and coefficients so bounded), if
`σ (ω + s + 10 ^ 4) ≤ c`. -/
theorem isCutOutOfSize_translates {ω c : ℕ} (le : σ (ω + s + 10 ^ 4) ≤ c) {U}
    (hU : D.IsRationalSubalgebra U) (spanned : U ≤ Submodule.span ℚ {x ∈ U | HeightAtMost ω x}) :
    D.IsCutOutOfSize R.model.coords c ((Λ').translates (D.subdomain U)) := by
  -- Clearing denominators gives small integer vectors that span `U`. So the image of `X_U` has
  -- small equations in the ambient model, and these pull back to equations of `Λ X_U`.
  have ω_le : ω ≤ σ (ω + s) := (Nat.le_add_right ω s).trans σ.strictMono.le_apply
  have integral : Submodule.SpanSizeLE U (σ (ω + s + 5)) := by
    rw [spanned.antisymm (Submodule.span_le.2 fun _ hx => hx.1)]
    exact Submodule.spanSizeLE_span_of_mem_smallPolyRoots hσ.id_of_ack fun _ hx j =>
      Size.smallPolyRoots_mono ω_le subset_rfl (Size.mem_smallPolyRoots_of_num_den_le (hx.2 j))
  have ambient := R.hasEquationsOfSize_orbit hσ (size.mono (σ.mono (by omega))) hU integral
  have small : R.model.HasEquationsOfSize (σ (ω + s + 1000))
      (Zariski.orbit R.Λ (D.toGraded.subdomain U)) := by
    rw [← R.inter_preimage_orbit (Y := GradedShimuraDatum.subdomain _ U) fun _ h => h.1]
    exact R.isCutOut_preimage (ambient.of_le (σ.mono (by omega)))
  rw [← D.subdomain_eq_toGraded, Zariski.orbit_eq_setOf] at small
  rw [isCutOutOfSize_iff R]
  exact .of_hasEquationsOfSize hσ.id_of_ack ((σ.mono (by omega)).trans le) (size.card_le _) small

omit hσ in
/-- **Heights of optimal subvarieties.** Let the term `σ s` of a fast growing sequence bound the
data of the theta model, whose group is `Λ`, and let `σ (b + s + 10 ^ 4) ≤ c`.
Let `Γ ⊇ Λ` be arithmetic, and let
`Y ⊆ X` be the preimage of a closed subset of `Γ \ X / u_ℂ`, with integer equations of size `b`
(polynomials in `θ` and one algebraic number, of degree and coefficients so bounded). Then `Y` has
at most `c` optimal subvarieties in `Γ \ X / u_ℂ`, and the preimage of each has integer equations
of size `c`. A subvariety of `Y` is *optimal* if every larger one has larger codimension in its
special closure. -/
theorem encard_isOptimal_le_of_isCutOutOfSize (hσ : σ.Absorbs (ack 11)) {c : ℕ}
    (le : σ (b + s + 10 ^ 4) ≤ c) {Γ} (Λ_le : Λ' ≤ Γ) (arithmetic : D.IsArithmetic Γ)
    (closed : D.IsZariskiClosed Γ Y) (cut : D.IsCutOutOfSize R.model.coords b Y) :
    {Z | D.IsOptimal Γ Y Z}.encard ≤ c ∧
      ∀ Z, D.IsOptimal Γ Y Z → D.IsCutOutOfSize R.model.coords c Z := by
  -- The variety is a quotient of the model of `Λ`, where optimal subvarieties have small equations.
  obtain ⟨Γ, rfl, -⟩ := arithmetic.exists_eq_map
  have quotient := isOpenQuotient_model R size (Subgroup.map_subtype_le_map_subtype.1 Λ_le)
  simp only [isCutOutOfSize_iff R] at cut ⊢
  -- The steps below add `23`, `1021`, `23` and at most `138` levels, well within `10 ^ 4`.
  have equations : R.model.HasEquationsOfSize (σ (b + s + 23)) Y :=
    cut.hasEquationsOfSize hσ.id_of_ack (size.card_le _)
  have upstairs := R.optimalLE_of_hasEquationsOfSize hσ (size.mono (σ.mono (by omega))) equations
  have few := upstairs.of_isOpenQuotient hσ.id_of_ack (size.card_le _) quotient closed
  have le_c {u} (hu : u ≤ b + s + 10 ^ 4 := by omega) : σ u ≤ c := (σ.mono hu).trans le
  exact ⟨encard_le_coe_iff_finite_ncard_le.2 ⟨few.finite, few.ncard_le.trans le_c⟩, fun Z hZ =>
    .of_hasEquationsOfSize hσ.id_of_ack le_c (size.card_le _) (few.small Z hZ)⟩

end MixedShimuraDatum
