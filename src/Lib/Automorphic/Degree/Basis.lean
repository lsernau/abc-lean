import Lib.Automorphic.Degree.Dimension

/-!
# Bases of spaces of cusp forms

This file shows that the cusp forms of a given weight have a finite basis. Let `D` be a Lie algebra
over `ℤ` with a hermitian symmetric domain (`HermitianDatum`), and `Γ` an arithmetic group: a
subgroup of finite index in the integral automorphisms of the domain. A *bounded form* of weight `w`
is a holomorphic function of weight `w` for `Γ` with bounded pointwise Petersson norm; for `w > 0`
these are the cusp forms. Forms are functions on the whole real Lie algebra, so independence and
span refer to their restrictions to the domain (`SpansCuspForms`, `IsFormBasis`). The bounded forms
have a finite basis (`exists_isFormBasis`), because they lie in the finite dimensional space of all
forms of weight `w`. Spanning families serve as coordinates of projective embeddings. Some basis is
dual to the scaled values at well chosen points, and its members have Petersson norm less than `2`
(`exists_isLagrangeBasis`). Both bases exist for `w = 0` too. The file is imported, among others, by
`Lib.Automorphic.Model`, `Series.Petersson` and `Degree.Peak`.

Reference: Borel, Introduction to automorphic forms, 1966; Borel, Automorphic forms on reductive
groups, 2007, Theorem 8.4.
-/

open Matrix Set Filter Asymptotics

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {Γ : Subgroup D.aut} {w : ℕ} {κ : Type}
  {z : (Fin n → ℝ) → κ → ℂ}

variable (D Γ w) in
/-- The forms of weight `w` for `Γ` with bounded Petersson norm, as functions on the domain alone.
For an arithmetic group and `w > 0` this is the space of cusp forms. -/
noncomputable def cuspFormSpace : Submodule ℂ (D.domain → ℂ) :=
  (D.boundedForms Γ w).map D.restrict.toLinearMap

/-- On the domain, a bounded form is a form of the same weight. -/
theorem cuspFormSpace_le :
    D.cuspFormSpace Γ w ≤ (D.formSpace Γ w).map D.holomorphic.val.toLinearMap := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨_, toHolomorphic_mem_formSpace (boundedForms_le_automorphicForms hf),
    val_toHolomorphic hf.1⟩

/-- The bounded forms of a given weight for an arithmetic group form a finite dimensional space of
functions on the domain. -/
instance finite_cuspFormSpace (Γ : Subgroup D.aut) [Γ.FiniteIndex] (w : ℕ) :
    Module.Finite ℂ (D.cuspFormSpace Γ w) :=
  Submodule.finiteDimensional_of_le cuspFormSpace_le

variable (D Γ w z) in
/-- The functions `z_i` are forms of weight `w` for `Γ` with bounded Petersson norm, and on the
domain they span all such forms. -/
structure SpansCuspForms : Prop where
  /-- Each `z_i` is a bounded form of weight `w` for `Γ`. -/
  mem_boundedForms : ∀ i, (z · i) ∈ D.boundedForms Γ w
  /-- On the domain each bounded form of weight `w` is a linear combination of the `z_i`. -/
  spans : D.cuspFormSpace Γ w ≤ .span ℂ (range fun i => D.restrict (z · i))

variable (D Γ w z) in
/-- The `z_i` span the bounded forms of weight `w` for `Γ` and are linearly independent on the
domain. -/
structure IsFormBasis : Prop extends D.SpansCuspForms Γ w z where
  linearIndependent : LinearIndependent ℂ fun i => D.restrict (z · i)

/-- Every basis of `cuspFormSpace Γ w` consists of the restrictions to the domain of a basis of
forms. -/
theorem exists_isFormBasis_restrict_eq (B : Module.Basis κ ℂ (D.cuspFormSpace Γ w)) :
    ∃ z : (Fin n → ℝ) → κ → ℂ, D.IsFormBasis Γ w z ∧ ∀ i, D.restrict (z · i) = B i := by
  choose z mem restrict_eq using fun i => Submodule.mem_map.1 (B i).2
  have eq : (fun i => D.restrict (z i)) = (D.cuspFormSpace Γ w).subtype ∘ B := funext restrict_eq
  refine ⟨fun y i => z i y, ⟨⟨mem, ?_⟩, ?_⟩, restrict_eq⟩
  · rw [eq, range_comp, Submodule.span_image, B.span_eq, Submodule.map_subtype_top]
  · rw [eq]
    exact B.linearIndependent.map' _ (Submodule.ker_subtype _)

/-- The bounded forms of a given weight for an arithmetic group have a finite basis. -/
theorem exists_isFormBasis (Γ : Subgroup D.aut) [Γ.FiniteIndex] (w : ℕ) :
    ∃ (r : ℕ) (z : (Fin n → ℝ) → Fin r → ℂ), D.IsFormBasis Γ w z :=
  have ⟨z, basis, _⟩ := exists_isFormBasis_restrict_eq (Module.finBasis ℂ (D.cuspFormSpace Γ w))
  ⟨_, z, basis⟩

/-- A family of bounded forms spans if a subfamily does. -/
theorem SpansCuspForms.of_comp {ι : Type} (η : ι → κ) (hη : D.SpansCuspForms Γ w (z · ∘ η))
    (mem : ∀ i, (z · i) ∈ D.boundedForms Γ w) : D.SpansCuspForms Γ w z where
  mem_boundedForms := mem
  spans := hη.spans.trans (Submodule.span_mono fun _ ⟨i, eq⟩ ↦ ⟨η i, eq⟩)

namespace SpansCuspForms

variable (hz : D.SpansCuspForms Γ w z)
include hz

theorem mem_automorphicForms (i) :
    (z · i) ∈ D.automorphicForms Γ w := boundedForms_le_automorphicForms (hz.mem_boundedForms i)

/-- The `z_i`, as elements of the ring of holomorphic functions, are forms of weight `w`. -/
theorem mem_formSpace (i) : D.holomorphicComponent z i ∈ D.formSpace Γ w :=
  toHolomorphic_mem_formSpace (hz.mem_automorphicForms i)

theorem span_eq : .span ℂ (range fun i => D.restrict (z · i)) = D.cuspFormSpace Γ w :=
  hz.spans.antisymm' <| Submodule.span_le.2 <| range_subset_iff.2 fun i ↦
    ⟨_, hz.mem_boundedForms i, rfl⟩

variable [Fintype κ]

/-- On the domain each bounded form is a linear combination of the members of a spanning family. -/
theorem exists_eq_sum {f} (hf : f ∈ D.boundedForms Γ w) :
    ∃ a : κ → ℂ, ∀ y ∈ D.domain, f y = ∑ j, a j * z y j := by
  obtain ⟨a, eq⟩ : ∃ a : κ → ℂ, ∑ j, a j • D.restrict (z · j) = D.restrict f :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hz.spans ⟨f, hf, rfl⟩)
  exact ⟨a, fun y hy ↦ by simpa [restrict] using congrFun eq.symm ⟨y, hy⟩⟩

open MvPolynomial in
/-- On the domain each bounded form is a linear form in the members of a spanning family. -/
theorem exists_eval_eq {f} (hf : f ∈ D.boundedForms Γ w) :
    ∃ L : MvPolynomial κ ℂ, L.IsHomogeneous 1 ∧ ∀ y ∈ D.domain, f y = eval (z y) L :=
  have ⟨b, eq⟩ := hz.exists_eq_sum hf
  ⟨∑ i, C (b i) * X i, .sum _ _ _ fun i _ ↦ (isHomogeneous_X ℂ i).C_mul _, by simpa⟩

end SpansCuspForms

variable (D w z) in
/-- For finitely many functions `z_j` and a weight `w` there is a constant `B` with this property.
Let `y` lie in the domain, and let `f = ∑ a_j z_j` have `|f|(x) < A |f|(y)` for all `x` in the
domain (`IsLargeAt`), where `|·|` is the Petersson norm in weight `w`. Then `1 ≤ A B |z|(y)`, where
`|z|(y)` is the largest of the `|z_j|(y)`. -/
theorem exists_one_le_mul_of_isLargeAt [Fintype κ] : ∃ B, ∀ {y A} {a : κ → ℂ}, y ∈ D.domain →
    D.IsLargeAt w (fun x ↦ ∑ j, a j * z x j) y A → 1 ≤ A * (B * D.peterssonNorm w z y) := by
  -- Scale the vectors `z x` to `Z x`, so that Petersson norms become norms. Some `Z x` are a basis
  -- of the span of all, and the values on a basis bound the norm of a linear form.
  let Z (x) := (D.kernelMetric x ^ w : ℂ) • z x
  have norm_Z (x) : ‖Z x‖ = D.peterssonNorm w z x := by
    simp [Z, norm_smul, peterssonNorm, mul_comm]
  obtain ⟨b, mem, spans, independent⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Z '' D.domain)
  let V := Submodule.span ℂ (range b)
  let β := Module.Basis.span independent
  obtain ⟨B, -, bound : ∀ {φ : V →L[ℂ] ℂ} {M}, 0 ≤ M → (∀ i, ‖φ (β i)‖ ≤ M) → ‖φ‖ ≤ B * M⟩ :=
    β.exists_opNorm_le (F := ℂ)
  refine ⟨B, fun {y A a} hy large ↦ (le_mul_iff_one_le_right large.pos).1 ?_⟩
  -- The form `φ = a ⬝ᵥ ·` has at `Z x` the absolute value `P x`, the norm of the combination.
  set P := D.peterssonNorm w fun x ↦ ∑ j, a j * z x j
  let φ := ((dotProductBilin ℂ ℂ a).domRestrict V).toContinuousLinearMap
  have value (x) : ‖a ⬝ᵥ Z x‖ = P x := by
    rw [dotProduct_smul, norm_smul, mul_comm]
    simp [P, peterssonNorm, dotProduct]
  have on_basis (i) : ‖φ (β i)‖ ≤ A * P y := by
    obtain ⟨x, hx, eq⟩ := mem i
    simpa [φ, β, V, ← eq, value] using (large x hx).le
  have φ_le : ‖φ‖ ≤ B * (A * P y) := bound (large.pos.trans (large y hy)).le on_basis
  -- Evaluate at `Z y`; the factor `P y > 0` cancels.
  let v : V := ⟨Z y, spans.ge (Submodule.subset_span ⟨y, hy, rfl⟩)⟩
  calc P y = ‖φ v‖ := (value y).symm
    _ ≤ B * (A * P y) * ‖Z y‖ := φ.le_of_opNorm_le φ_le v
    _ = P y * (A * (B * D.peterssonNorm w z y)) := by
        rw [norm_Z]
        ring

/-- The size of a basis of the bounded forms is at most the dimension of the space of all forms of
the same weight. -/
theorem IsFormBasis.card_le [Fintype κ] (hz : D.IsFormBasis Γ w z) [Γ.FiniteIndex] :
    Fintype.card κ ≤ Module.finrank ℂ (D.formSpace Γ w) := by
  grw [← finrank_span_eq_card hz.linearIndependent, hz.span_eq,
    Submodule.finrank_mono cuspFormSpace_le, Submodule.finrank_map_le]

/-- A basis of the bounded forms of weight `w` for `Γ` has at most `8 ^ w` members, if `w` is at
least the index of `Γ` and at least `τ (s + 85)`. Here `τ` is a fast growing sequence
(`GrowthScale`), `τ s` bounds the discriminant of the Killing form, and the rank is small
(`DiscrLE`). The offset `85` makes `τ (s + 85)` a bound for `D.dim ^ D.dim` times the constant
`τ (s + 80)` of `finrank_formSpace_le`. -/
theorem IsFormBasis.card_le_pow {r} {z : _ → Fin r → ℂ} (hz : D.IsFormBasis Γ w z)
    {τ : GrowthScale} {s : ℕ} (disc : D.DiscrLE τ s) [Γ.FiniteIndex]
    (hΓ : Γ.index ≤ w) (hw : τ (s + 85) ≤ w) : r ≤ 8 ^ w := by
  -- The index and the constant in the bound for all forms are at most `w`, so at most `2 ^ w`.
  have constant : τ (s + 80) * D.dim ^ D.dim ≤ τ (s + 85) := by
    small [D.dim_le_rank.trans disc.dim_le]
  calc r ≤ τ (s + 80) * Γ.index * (w + 1) ^ D.dim := by
        grw [← finrank_formSpace_le disc, ← hz.card_le, Fintype.card_fin]
    _ ≤ τ (s + 80) * D.dim ^ D.dim * (Γ.index * 2 ^ w) := by
        grw [w.add_one_pow_le_pow_self_mul_two_pow, mul_mul_mul_comm]
    _ ≤ 2 ^ w * (2 ^ w * 2 ^ w) := by
        grw [constant, hw.trans w.lt_two_pow_self.le, hΓ.trans w.lt_two_pow_self.le]
    _ = 8 ^ w := by simp [← mul_pow]

/-! ### Lagrange bases -/

variable (D Γ w) in
/-- A *Lagrange basis* of the cusp forms of weight `w` for `Γ`: a basis `ℓ j` dual to the values at
points `p j`, the *nodes*, such that the Petersson norm of `ℓ j` is nearly largest at `p j`. -/
structure IsLagrangeBasis {r : ℕ} (p : Fin r → Fin n → ℝ) (ℓ : Fin r → (Fin n → ℝ) → ℂ) : Prop
    extends D.IsFormBasis Γ w fun y j ↦ ℓ j y where
  mem_domain : ∀ j, p j ∈ D.domain
  /-- `ℓ j` is zero at the other nodes. At `p j` it is positive, of Petersson norm one. -/
  dual : ∀ i j, ℓ j (p i) * D.kernelMetric (p i) ^ w = if i = j then 1 else 0
  lt_two : ∀ j, ∀ y ∈ D.domain, D.peterssonNorm w (ℓ j) y < 2

/-- **Lagrange bases exist** for the cusp forms of each weight for an arithmetic group. The proof
takes approximate Fekete points as the nodes. -/
theorem exists_isLagrangeBasis (Γ : Subgroup D.aut) [Γ.FiniteIndex] (w : ℕ) :
    ∃ (r : ℕ) (p : Fin r → _) (ℓ : _), D.IsLagrangeBasis Γ w p ℓ := by
  -- Interpolate the forms scaled by a map `S` that turns Petersson norms into absolute values.
  let S := LinearMap.mulRight ℂ (fun y : D.domain ↦ (D.kernelMetric y ^ w : ℂ)) ∘ₗ
    (D.cuspFormSpace Γ w).subtype
  have norm_eq {f φ} (eq : D.restrict f = φ.1) (y) : ‖S φ y‖ = D.peterssonNorm w f y := by
    simp [S, ← eq, restrict, peterssonNorm]
  have injective : Function.Injective S := fun φ ψ eq ↦ Subtype.ext <| funext fun y ↦
    mul_right_cancel₀ (by simp [(kernelMetric_pos y.2).ne']) (congrFun eq y)
  obtain ⟨p, B, dual, lt_two⟩ := LinearMap.exists_lagrange_basis injective
    fun ⟨_, f, ⟨_, _, M, le_M⟩, eq⟩ ↦ ⟨M, fun y ↦ (norm_eq eq y).trans_le (le_M y y.2)⟩
  obtain ⟨z, basis, eq⟩ := exists_isFormBasis_restrict_eq B
  exact ⟨_, (p ·), fun j ↦ (z · j),
    { basis with
      mem_domain j := (p j).2
      dual i j := by simpa [S, ← eq, restrict] using dual i j
      lt_two j y hy := (norm_eq (eq j) ⟨y, hy⟩).symm.trans_lt (lt_two j _) }⟩

namespace IsLagrangeBasis

variable {r : ℕ} {p : Fin r → Fin n → ℝ} {ℓ : Fin r → (Fin n → ℝ) → ℂ}
  (nodes : D.IsLagrangeBasis Γ w p ℓ)
include nodes

/-- The norm of `ℓ j` is one on the orbit of `p j`, and zero on the orbits of the other nodes. -/
theorem peterssonNorm_act (i j) (γ) (hγ : γ ∈ Γ) :
    D.peterssonNorm w (ℓ j) (γ • p i) = if i = j then 1 else 0 := by
  rw [(nodes.mem_automorphicForms j).2.peterssonNorm_act hγ (nodes.mem_domain i)]
  simpa [peterssonNorm, apply_ite norm] using congr(‖$(nodes.dual i j)‖)

variable {f y} (hf : f ∈ D.boundedForms Γ w) (hy : y ∈ D.domain)
include hf hy

/-- **Interpolation.** The coordinates of a cusp form are its scaled values at the nodes. -/
theorem eq_sum : f y = ∑ j, f (p j) * D.kernelMetric (p j) ^ w * ℓ j y := by
  obtain ⟨a, eq⟩ := nodes.exists_eq_sum hf
  simp [eq _ (nodes.mem_domain _), eq y hy, Finset.sum_mul _ _ (_ ^ w), mul_assoc (a _), nodes.dual]

/-- The Petersson norm of a cusp form at any point is at most twice the sum of its norms at the
nodes `p j`, as the `ℓ j` have norm less than two. -/
theorem peterssonNorm_le_sum : D.peterssonNorm w f y ≤ 2 * ∑ j, D.peterssonNorm w f (p j) :=
  calc _ ≤ ∑ j, D.peterssonNorm w f (p j) * D.peterssonNorm w (ℓ j) y := by
        simpa [peterssonNorm, nodes.eq_sum hf hy] using
          peterssonNorm_sum_smul_le (fun j ↦ f (p j) * D.kernelMetric (p j) ^ w) ℓ
    _ ≤ ∑ j, D.peterssonNorm w f (p j) * 2 := by
        grw [nodes.lt_two _ y hy]
        exact peterssonNorm_nonneg
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

end IsLagrangeBasis

end HermitianDatum
