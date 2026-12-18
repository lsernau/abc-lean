import Lib.Projective.Cone.BoundedEquations
import New.Mixed.Quotient.FewForms

/-!
# Weight and degree

`Definitions.Shimura.Mixed` measures a closed set by the weight of automorphic forms that cut it
out, while the Zilber–Pink theorem for theta towers measures it by the degree of its equations. This
file shows that each bounds the other, as on a modular curve embedded by forms of weight `k`, where
an equation of degree `d` is a form of weight `k d`; `Uniform` and `Main` use it. Here `R` is a
theta model of the graded datum `D`: a group `Λ` acting on the domain `X`, with coordinates `θ` that
embed `Λ \ X` as the variety `R.model`. The group `Γ ≤ Λ` has finite index.
* `automorphicForms Γ (l, b)`: sums of forms of weight `l`, of various Jacobi indices (characters of
  the torus directions) of size at most `b`, a logarithmic height (`IndexSizeLE`).
* `D.IsCutOutByForms Γ l Y`: `Y` is cut out by such sums, of weight and index size at most `l`.
* embedding (`IsAutomorphicEmbedding`): coordinates `z` that are such sums, of one weight, separate
  the orbits of `Γ` and contain at each point a multiple of `θ`, as a matrix `θ ⊗ ψ = (θ_i ψ_o)`
  does. Its *size* `δ` bounds the weight, the index size, `R` and the index of `Γ`. Its *cone* over
  `S` (`coneOver`) is the set of the `t z(μ)` with `t ≠ 0`, `μ ∈ S`, and `hz.model` is `X` with the
  coordinates `z`.
* `hz.model.IsCutOut univ d Y`: `Y` is cut out by complex polynomials in `z` of degree at most `d`.
* small: at most `σ (s + c)` for a crude numeral `c`, where `σ s` bounds the data and `σ`
  (`GrowthScale`) grows so fast that `ack 9 (σ s) ≤ σ.dim (s + 1)`, where `ack` is the Ackermann
  function and `σ.dim t ≤ σ t` is the bound of the scale for exponents.

Main result (`SizeLE.exists_isAutomorphicEmbedding`): if `s` bounds the datum and the index of an
arithmetic group, this group has a subgroup of small index whose quotient has a small embedding, in
which the sets of weight `s` are linear sections. Indeed, if `Γ` contains the translations in `Λ`,
then all the columns `t θ` of one large weight embed `Γ \ X`, and few of them span the others
(`ThetaModel.exists_isAutomorphicEmbedding`). Conversely the equations of the model of an embedding
are sums of forms (`isCutOutByForms_of_model`). Further coordinates can be eliminated
(`isClosed_eq_isClosed_model`); this gives Krull's theorem for forms and the closed sets of
`R.model`.

Reference: Baily, Borel, Compactification of arithmetic quotients of bounded symmetric domains,
1966, §10 (via Milne 2011, Thm 4.2); Pink 1990, 9.24 (via Pink 2005, Facts 2.3).
-/

open MvPolynomial Set Zariski

noncomputable section

namespace GradedShimuraDatum.ThetaModel

variable {n : ℕ} {D : GradedShimuraDatum n} {R : D.ThetaModel} {Γ : Subgroup D.aut}
  {σ : GrowthScale} {s d l δ b : ℕ} {S Y : Set (Fin n → ℂ)} {μ : Fin n → ℂ} {ι : Type}
  {z : (Fin n → ℂ) → ι → ℂ} {f : (Fin n → ℂ) → ℂ}

namespace IsAutomorphicEmbedding

/-! ### Closed sets in an embedding -/

/-- **From degree to weight.** A set cut out in the model of `z` in degree `d` is cut out by forms
in weight `δ d`: a homogeneous polynomial in forms is a sum of forms. -/
theorem isCutOutByForms_of_model [Fintype ι] (hz : R.IsAutomorphicEmbedding Γ δ z)
    (hY : hz.model.IsCutOut univ d Y) : D.IsCutOutByForms Γ (δ * d) Y := by
  refine ⟨hY.isClosed.subset, fun μ hμ notMem => ?_⟩
  obtain ⟨e, he, P, hP, -, zero, ne⟩ := (hz.model.isCutOut_iff.1 hY).2 μ hμ notMem
  obtain ⟨k, ⟨-, hk⟩, forms⟩ := hz.exists_mem
  have form : (fun ν => eval (z ν) P) ∈ D.automorphicForms Γ (e * k, e * δ) :=
    hP.eval_mem_graded forms
  exact ⟨_, by grw [mul_comm, hk, he], _,
    automorphicForms_le_automorphicForms le_rfl (by grw [mul_comm, he]) form, zero, ne⟩

/-- **More coordinates give the same closed sets.** Let the coordinates `x` of `P` separate the
orbits of `Γ`, and at each point let some of them form a nonzero multiple of the coordinates `θ` of
`R` (`columns`). Let `ψ` be further functions such that the products `x_i ψ_o` are an embedding by
automorphic forms (`IsAutomorphicEmbedding`). Then `x` and `x ⊗ ψ` define the same Zariski topology
on the domain, as `ψ` can be eliminated. -/
theorem isClosed_eq_isClosed_model {P : QuasiProjectiveModel (Fin n → ℂ)} [Fintype ι]
    {ψ : _ → ι → ℂ} (hw : R.IsAutomorphicEmbedding Γ b fun μ => segreProduct (P.coords μ) (ψ μ))
    (carrier : P.carrier = D.domain) (columns : RefinesCoords D.domain P.coords R.model.coords)
    (separates : ∀ μ ∈ D.domain, ∀ ν ∈ D.domain,
      Proportional (P.coords μ) (P.coords ν) → ∃ γ ∈ Γ, ν = γ • μ) :
    P.IsClosed = hw.model.IsClosed := by
  have ne {ν} (hν : ν ∈ D.domain) : P.coords ν ≠ 0 ∧ ψ ν ≠ 0 :=
    segreProduct_ne_zero.1 (hw.refines.ne_zero ν hν)
  refine funext fun Y => propext
    ⟨fun closed : P.IsClosed Y => ?_, fun closed : hw.model.IsClosed Y => ?_⟩
  · -- The products refine `x`. Substitute a column `ψ_o x` into the equations of `Y`.
    obtain ⟨d, cut : P.IsCutOut univ d Y⟩ := closed.exists_isCutOut
    have cut' : hw.model.IsCutOut univ d (D.domain ∩ Y) :=
      cut.preimage (f := id) .id carrier.ge (RefinesCoords.segreProduct hw.refines.ne_zero :)
    exact inter_eq_right.2 (closed.subset.trans_eq carrier) ▸ cut'.isClosed
  -- Let `x μ` satisfy the equations of `Y`; we show `μ ∈ Y`. Some `y = x μ ⊗ u` does so as well.
  refine QuasiProjectiveModel.isClosed_of_forall (closed.subset.trans_eq carrier.symm)
    fun μ hμ zero => ?_
  rw [carrier] at hμ
  obtain ⟨u, hu, closure⟩ :
      ∃ u ≠ 0, segreProduct (P.coords μ) u ∈ zeroLocus ℂ (hw.model.ideal Y) :=
    exists_segreProduct_mem_zeroLocus zero fun ν hν => (ne (closed.subset hν)).2
  set y := segreProduct (P.coords μ) u
  -- Let `x ∘ j` be a multiple of `θ`, not zero at `μ`, and `u_o ≠ 0`. The column `(j, o)` of
  -- `x ⊗ ψ` is a multiple of `θ` too, and that of `y` is a nonzero multiple of `θ μ`. So `y` is off
  -- the boundary and lies over a point `ν`, which is in `Y`.
  obtain ⟨⟨j, x_ne, multiple⟩, o, u_ne⟩ := columns μ hμ, Function.ne_iff.1 hu
  have product (ν) (hν : ν ∈ D.domain) : hw.model.coords ν ∘ (j ·, o) ∈ ℂ ∙ R.model.coords ν :=
    mapsTo_comp_span (multiple ν hν) (segreProduct_column_mem_span o)
  have column : P.coords μ ∘ j ∈ R.model.cone D.domain := ⟨μ, hμ, .of_mem_span (multiple μ hμ) x_ne⟩
  obtain ⟨ν, hν, above⟩ : y ∈ hw.model.cone D.domain :=
    hw.mem_coneOver_of_column isWeaklySpecial_domain product column
      (fun _ ne => mul_ne_zero ne u_ne) fun F hF => closure F (hw.model.ideal_anti closed.subset hF)
  have mem : ν ∈ Y := closed.mem_of_proportional_of_mem_zeroLocus hν above closure
  -- It has the coordinates `x` of `μ`, so `μ` is a translate of `ν`.
  have same : Proportional (P.coords ν) (P.coords μ) :=
    ((proportional_segreProduct_iff (ne hν).1 (ne hν).2).1 above).1
  obtain ⟨γ, hγ, rfl⟩ := separates ν hν μ hμ same
  exact closed.mem_of_proportional mem hμ (hw.proportional_act hγ hν)

variable [Fintype ι] (hz : R.IsAutomorphicEmbedding Γ δ z)
include hz

open PolarizedMixedDatum in
/-- Let `S` be weakly special of dimension `d`: the points of `X` in a coset `μ + U_ℂ` of a rational
subalgebra `U` normalised by `μ ∈ X` (`IsWeaklySpecial`). Then the union `Γ S` of its translates
under `Γ` is a subvariety of dimension `d` of the model with the coordinates `z`. -/
theorem isSubvariety_orbit_and_dim_eq (hS : D.IsWeaklySpecial S d) :
    hz.model.IsSubvariety (orbit Γ S) ∧ hz.model.dim (orbit Γ S) = d := by
  -- In the ambient datum `S` is a slice `slice U p` of dimension `d`, with a linear system on it.
  obtain ⟨U, p, normalized, image : R.toFun '' S = slice U p, rfl⟩ :=
    hS.exists_image_eq R.toEmbedding
  obtain ⟨b, system⟩ : ∃ b, R.ambient.IsLinearSystem (slice U p) b (z ∘ R.back) :=
    image ▸ hz.exists_isLinearSystem hS
  have cone_eq : hz.model.cone S = coneOver (z ∘ R.back) (slice U p) :=
    image ▸ (R.coneOver_comp_back hS.subset).symm
  -- So the cone is immersed of dimension `d + 1` and any `d + 2` linear forms are related on it.
  have immersed : (hz.model.cone S).IsImmersed (sliceDim U + 1) :=
    cone_eq ▸ system.isImmersed_cone normalized
  obtain ⟨k, related⟩ :
      ∃ k, (vanishingIdeal ℂ (hz.model.cone S)).ProjectsToDegree (sliceDim U + 1) k :=
    cone_eq ▸ system.exists_projectsToDegree normalized
  -- It is also Zariski closed in the cone of the model.
  exact hz.model.isSubvariety_orbit (fun γ _ _ => act_mem_domain γ) hz.proportional_iff hS.subset
    (closed := fun x hx mem => hz.mem_coneOver hS mem (fun _ => id) hx) immersed related

/-- **Krull's theorem for forms.** The zero set of a sum of forms is closed, and cuts each
subvariety in codimension at most one. -/
theorem isHypersurface (hf : f ∈ D.automorphicForms Γ (l, b)) :
    IsHypersurface hz.model.IsClosed (D.zeros f) := by
  -- Let `z` have weight `k`. The functions `ψ`, namely `f ^ k` and the `z_c ^ l`, have one weight.
  obtain ⟨k, ⟨pos, hk⟩, forms⟩ := hz.exists_mem
  let ψ (o : Option ι) := o.elim (f ^ k) fun c => (z · c) ^ l
  let b' := k * l + k * b + l * δ
  have hψ : ∀ o, ψ o ∈ D.automorphicForms Γ (k * l, b') := by
    rintro (_ | c)
    · exact automorphicForms_le_automorphicForms le_rfl (show k * b ≤ b' by omega)
        (SetLike.pow_mem_graded k hf)
    · rw [mul_comm k]
      exact automorphicForms_le_automorphicForms le_rfl (show l * δ ≤ b' by omega)
        (SetLike.pow_mem_graded l (forms c))
  -- So the products of `z` with them are an embedding `w`, with the same closed sets.
  have z_ne := hz.refines.ne_zero
  have ψ_ne (μ) (hμ : μ ∈ D.domain) : (ψ · μ) ≠ 0 :=
    have ⟨c, ne⟩ := Function.ne_iff.1 (z_ne μ hμ)
    Function.ne_iff.2 ⟨some c, pow_ne_zero l ne⟩
  have product (c o) : (z · c) * ψ o ∈ D.automorphicForms Γ ((k, δ) + (k * l, b')) :=
    SetLike.mul_mem_graded (forms c) (hψ o)
  have hw : R.IsAutomorphicEmbedding Γ (δ + b') fun μ => segreProduct (z μ) (ψ · μ) :=
    { hz.mono le_self_add with
      exists_mem := ⟨k + k * l, ⟨by omega, by omega⟩, fun (c, o) => product c o⟩
      refines := .trans (.segreProduct fun μ hμ => segreProduct_ne_zero.2 ⟨z_ne μ hμ, ψ_ne μ hμ⟩)
        hz.refines
      separates := fun μ hμ ν hν same => hz.separates μ hμ ν hν
        ((proportional_segreProduct_iff (z_ne μ hμ) (ψ_ne μ hμ)).1 same).1 }
  rw [hw.isClosed_eq_isClosed_model (P := hz.model) rfl hz.refines hz.separates]
  -- The coordinate `z_c f ^ k` has the zeros of `f` and those of the coordinate `z_c ^ (l + 1)`.
  refine QuasiProjectiveModel.isHypersurface (sep_subset ..) fun μ hμ => ?_
  obtain ⟨c, c_ne⟩ := Function.ne_iff.1 (z_ne μ hμ)
  have zero_iff (ν) (hν : ν ∈ D.domain) :
      z ν c * f ν ^ k = 0 ↔ ν ∈ D.zeros f ∨ z ν c * z ν c ^ l = 0 := by
    simp [zeros, hν, pos.ne', ← pow_succ', or_comm]
  refine ⟨X (c, none), X (c, some c), 1, 1, isHomogeneous_X .., isHomogeneous_X .., ?_⟩
  simp only [eval_X]
  exact ⟨mul_ne_zero c_ne (pow_ne_zero l c_ne), zero_iff⟩

end IsAutomorphicEmbedding

/-! ### Existence of embeddings -/

/-- **Embedding by multiples of `θ`.** Let `Γ` be a subgroup of the group `Λ` of the theta model
that contains the translations. Let the term `σ s` of a fast-growing sequence bound the model and
the index of `Γ`. Then there are at most `σ (s + 876)` functions `ψ_o` such that the products
`θ_i ψ_o` are sums of forms and embed `Γ \ X`. The embedding has size `σ (s + 101)`, and the sets
cut out in weight `σ s` are linear sections in it. -/
theorem exists_isAutomorphicEmbedding (hσ : σ.Absorbs (ack 9)) (size : R.SizeLE (σ s))
    (le : Γ ≤ R.Λ)
    (translations_le : R.translations ≤ Γ) [Γ.FiniteIndex] (index_le : Γ.index ≤ σ s) :
    ∃ r ≤ σ (s + 876), ∃ ψ : _ → Fin r → ℂ,
      ∃ hz : R.IsAutomorphicEmbedding Γ (σ (s + 101)) fun μ => segreProduct
        (R.model.coords μ) (ψ μ),
        ∀ Y, D.IsCutOutByForms Γ (σ s) Y → hz.model.IsCutOut univ 1 Y := by
  -- Let `ψ` be the family of all functions `t` such that the `t θ_i` are sums of forms of weight
  -- `K`.
  let K := σ (s + 101)
  let ψ (μ) (t : {t // ∀ i, (R.model.coords · i) * t ∈ D.automorphicForms Γ (K, K)}) := t.1 μ
  -- Some member is not zero at `μ`, and vanishes on `Λ μ` outside `Γ μ`.
  have isolating (μ) (hμ : μ ∈ D.domain) :
      ∃ t, ψ μ t ≠ 0 ∧ ∀ β ∈ R.Λ, ψ (β • μ) t ≠ 0 → β ∈ Γ := by
    obtain ⟨t, forms, isolates⟩ := R.exists_isAutomorphicForm_coords_mul hσ.id_of_ack size le
      translations_le (k := K) (by small) hμ
    exact ⟨⟨t, fun i => automorphicForms_le_automorphicForms le_rfl (by small)
      (Submodule.subset_span (forms i))⟩, isolates⟩
  have θ_ne := R.model.ne_zero
  have ψ_ne (μ) (hμ : μ ∈ D.domain) : ψ μ ≠ 0 :=
    Function.ne_iff.2 ((isolating μ hμ).imp fun _ => And.left)
  -- As `θ` separates the orbits of `Λ`, the family `θ ⊗ ψ` separates those of `Γ`.
  have complete : R.IsAutomorphicEmbedding Γ K fun μ => segreProduct (R.model.coords μ) (ψ μ) := {
    size := size.mono (σ.mono le_self_add)
    index_le := by small
    exists_mem := ⟨K, ⟨σ.one_le _, le_rfl⟩, fun (i, t) => t.2 i⟩
    refines := .segreProduct fun μ hμ => segreProduct_ne_zero.2 ⟨θ_ne μ hμ, ψ_ne μ hμ⟩
    separates μ hμ ν hν same := by
      obtain ⟨θ_same, ψ_same⟩ := (proportional_segreProduct_iff (θ_ne μ hμ) (ψ_ne μ hμ)).1 same
      obtain ⟨β, hβ, rfl⟩ := (R.proportional_iff hμ hν).1 θ_same
      obtain ⟨t, t_ne, isolates⟩ := isolating μ hμ
      exact ⟨β, isolates β hβ (ψ_same.apply_ne_zero t_ne), rfl⟩ }
  -- Take few columns that span the others.
  obtain ⟨r, r_le, o, hz, spans⟩ := complete.exists_spanning_columns hσ
  refine ⟨r, r_le, (ψ · ∘ o), hz, fun Y hY => ?_⟩
  -- Let a sum of forms `f` of weight `k` separate `μ` from `Y`.
  refine hz.model.isCutOut_iff.2 ⟨hY.subset, fun μ hμ notMem => ?_⟩
  obtain ⟨k, hk, f, hf, vanish, f_ne⟩ := hY.exists_eqOn_zero μ hμ notMem
  -- Raise it to weight `K` by forms `θ_i t` of the weight `j = K - k`.
  have sum_le : σ (s + 100) + σ s ≤ K := by small
  obtain ⟨j, weight⟩ : ∃ j, j + k = K := ⟨_, Nat.sub_add_cancel (by omega)⟩
  obtain ⟨t, forms, t_ne, -⟩ := R.exists_isAutomorphicForm_coords_mul hσ.id_of_ack size le
    translations_le (k := j) (by omega) hμ
  have raised (i) : (R.model.coords · i) * (t * f) ∈ D.automorphicForms Γ (K, K) := by
    have product : (R.model.coords · i) * t * f ∈
        D.automorphicForms Γ ((j, σ (s + 100)) + (k, σ s)) :=
      SetLike.mul_mem_graded (Submodule.subset_span (forms i)) hf
    rw [Prod.mk_add_mk, weight, mul_assoc] at product
    exact automorphicForms_le_automorphicForms le_rfl sum_le product
  -- Some `θ_i t f` separates `μ` from `Y` too, and it is a linear form `L` in the columns.
  obtain ⟨i, i_ne⟩ := Function.ne_iff.1 (θ_ne μ hμ)
  obtain ⟨L, linear, value⟩ := spans i ⟨t * f, raised⟩
  exact ⟨1, le_rfl, L, linear, subset_univ _,
    fun ν hν => (value ν (hY.subset hν)).trans (by simp [ψ, vanish hν]),
    (value μ hμ).trans_ne (mul_ne_zero i_ne (mul_ne_zero t_ne f_ne))⟩

variable (R) in
/-- A theta model of any size `b` has the closed sets of an embedding of `Λ \ X` by forms. -/
theorem exists_isClosed_model_eq (size : R.SizeLE b) : ∃ δ r, ∃ z : _ → R.model.κ × Fin r → ℂ,
    ∃ hz : R.IsAutomorphicEmbedding R.Λ δ z, R.model.IsClosed = hz.model.IsClosed := by
  -- Take an embedding `θ ⊗ ψ` of `Λ \ X`, in any fast scale `σ`.
  obtain ⟨σ, hσ, -⟩ := GrowthScale.exists_absorbs_le_ack 9 11
  replace size : R.SizeLE (σ b) := size.mono σ.strictMono.le_apply
  have := size.finiteIndex
  have translations_le : R.translations ≤ R.Λ := fun _ => And.left
  obtain ⟨r, -, ψ, hz, -⟩ :=
    exists_isAutomorphicEmbedding hσ size le_rfl translations_le size.index_le
  refine ⟨_, r, _, hz, ?_⟩
  -- Eliminate `ψ`: the coordinates `θ` alone separate the orbits of `Λ`.
  exact hz.isClosed_eq_isClosed_model (carrier := rfl) (columns := .refl R.model.ne_zero)
    (separates := fun _ hμ _ hν => (R.proportional_iff hμ hν).1)

/-- **Embedding by automorphic forms, with bounds.** Let `s` bound the datum and the index of `Γ`.
There are a theta model and a subgroup `Γ₀` of `Γ` such that sums of forms `z` embed `Γ₀ \ X` in
projective space. The term `σ (s + 11900)` bounds the theta model, the index of `Γ₀`, and the
number, weight and Jacobi index size of the `z`. The sets cut out in weight `s` are linear
sections. -/
theorem _root_.GradedShimuraDatum.SizeLE.exists_isAutomorphicEmbedding (size : D.SizeLE s)
    (hσ : σ.Absorbs (ack 9)) [Γ.FiniteIndex] (index_le : Γ.index ≤ s) :
    ∃ R : D.ThetaModel, ∃ Γ₀ ≤ Γ, ∃ r, ∃ z : _ → R.model.κ × Fin r → ℂ,
      ∃ hz : R.IsAutomorphicEmbedding Γ₀ (σ (s + 11900)) z,
        Fintype.card (R.model.κ × Fin r) ≤ σ (s + 11900) ∧
        ∀ Y, D.IsCutOutByForms Γ₀ s Y → hz.model.IsCutOut univ 1 Y := by
  -- Let `Γ` have index `m`. It contains all `m!`-th powers. So it contains the translations of a
  -- model of level `m!`.
  obtain ⟨R, bounded, level⟩ := (size.mono (by small)).exists_thetaModel (s := s + 10) hσ
    Γ.index.factorial_pos (by small [hσ.id_of_ack])
  have translations_le : R.translations ≤ Γ ⊓ R.Λ := fun γ hγ => by
    obtain ⟨η, rfl, -⟩ := R.exists_pow_eq_of_mem_translations hγ
    exact ⟨Γ.pow_mem_of_index_ne_zero_of_dvd Subgroup.index_ne_zero η
      fun _ => level ▸ Nat.dvd_factorial, hγ.1⟩
  -- The group `Γ₀ = Γ ∩ Λ` has small index.
  have := bounded.finiteIndex
  have index : (Γ ⊓ R.Λ).index ≤ σ (s + 11000) :=
    Subgroup.index_inf_le.trans (by small [bounded.index_le])
  obtain ⟨r, r_le, ψ, hz, linear⟩ :=
    ThetaModel.exists_isAutomorphicEmbedding hσ (bounded.mono (by small))
    inf_le_right translations_le index
  refine ⟨R, _, inf_le_left, r, _, hz.mono (by small), ?_,
    fun Y hY => linear Y (hY.mono le_rfl (by small))⟩
  small [bounded.card_le _ le_rfl]

end GradedShimuraDatum.ThetaModel
