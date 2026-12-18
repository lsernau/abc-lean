import Lib.LFunction.Artin.Basic

/-!
# Completed Artin L-functions

This file states the meromorphic continuation of Artin L-functions in a form that is stable under
sums, differences, induction and inflation. Let `χ` be a complex function on a finite group `G`
acting on a number field `L`, usually the Galois group of `L / K`. Artin's Gamma factor of `χ` is
`Γ_ℝ(s) ^ a Γ_ℝ(s + 1) ^ (d - a)`, where `a` and `d` are the means of `χ` against the numbers of
infinite places and of complex embeddings of `L` that an element fixes
(`Representation.multiplicity`); in the Galois case `d = χ 1 * [K : ℚ]`. The completed L-function is
the product of `L(s, χ)`, this factor and `(s (s - 1)) ^ r`, with the mean `r` of `χ`
(`completedArtinLSeries`). It turns sums into products.

So the `χ` whose completed L-function is meromorphic on `ℂ`, with all zeros and poles among the
zeros of completed Dedekind zeta functions (`dedekindZeros`), form an additive group
(`meromorphicSubgroup`). By Frobenius reciprocity it is stable under induction
(`inducedClassFun_mem_meromorphicSubgroup`). Inflation to a larger field keeps the completed
L-function (`completedArtinLSeries_comp_restrictHom`). If `G` acts faithfully, the group contains
the permutation characters. A linear character that is trivial on all complex conjugations
(`IsEvenChar`) has the Gamma factor of `ζ_K`; `Lib.LFunction.Artin.Linear` goes on with these.
`New.Zeta.Artin` uses the group for the conjectures of Artin and Dedekind.

Reference: Artin, Zur Theorie der L-Reihen mit allgemeinen Gruppencharakteren, 1930 (Gamma factor);
Neukirch, Algebraic Number Theory, 1999, VII §12.
-/

open Complex Finset LSeries Module
open scoped BigOperators

namespace NumberField

/-! ### Permutation characters -/

/-- Let `E` be embedded in a Galois number field `N`. For `re s > 1`, the L-function of the
character of `Gal(N/ℚ)` induced from the trivial character of `Gal(N/E)` is Dedekind's zeta function
of `E`. -/
theorem artinLSeries_inducedClassFun_fixingSubgroup {E N : Type*} [Field E] [NumberField E]
    [Field N] [NumberField N] [Algebra ℚ N] [IsGalois ℚ N] (φ : E →+* N) {s : ℂ} (hs : 1 < s.re) :
    artinLSeries N
    ((fixingSubgroup Gal(N/ℚ) (Set.range φ)).inducedClassFun 1) s = dedekindZeta E s := by
  -- The L-function is invariant under induction, and `H` is the Galois group of `N / E`.
  algebraize [φ]
  set H := fixingSubgroup Gal(N/ℚ) (Set.range φ)
  have : Fintype H := .ofFinite _
  have : IsGaloisGroup H E N := IsGaloisGroup.of_isScalarTower Gal(N/ℚ) ℚ N E
  rw [artinLSeries_inducedClassFun]
  exact artinLSeries_one E N hs

/-! ### Artin's Gamma factor -/

section Gamma

open InfinitePlace MulAction MulSemiringAction Representation

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {G : Type*} [Group G] [MulSemiringAction G L]

/-- A group of automorphisms of `L` acts on the infinite places of `L`. -/
noncomputable instance (priority := low) : MulAction G (InfinitePlace L) :=
  .compHom _ (toAlgAut G ℚ L)

/-- A group of automorphisms of `L` acts on the complex embeddings of `L`. -/
instance : MulAction G (L →+* ℂ) where
  smul σ φ := φ.comp (toRingHom G L σ⁻¹)
  one_smul φ := RingHom.ext fun x => congrArg φ (by simp)
  mul_smul σ τ φ := RingHom.ext fun x => congrArg φ (by simp [mul_smul])

/-- A linear character is *even* if it is trivial on the stabilisers of all infinite places, that
is, on all complex conjugations in `G`. Then no real place becomes complex in the field that it cuts
out. For `L` cyclotomic over `ℚ` these are the Dirichlet characters with the value `1` at `-1`. -/
def IsEvenChar (ψ : G →* ℂˣ) : Prop := ∀ w : InfinitePlace L, stabilizer G w ≤ ψ.ker

variable {L} in
/-- The restriction of an even character to a subgroup is even. -/
theorem IsEvenChar.comp_subtype {ψ : G →* ℂˣ} (even : IsEvenChar L ψ) (H : Subgroup G) :
    IsEvenChar L (ψ.comp H.subtype) := fun w _ fixes => even w fixes

variable [Fintype G]

section

variable [IsGaloisGroup G K L]

open Classical in
/-- The multiplicity of the permutation representation on the embeddings of `L` is the degree
`χ 1 * [K : ℚ]`. -/
theorem multiplicity_embeddings (χ : G → ℂ) :
    (ofMulAction ℂ G (L →+* ℂ)).multiplicity χ = χ 1 * finrank ℚ K := by
  -- Only `1` fixes an embedding, and there are `[L : ℚ] = [K : ℚ] * #G` embeddings.
  have free (σ : G) (φ : L →+* ℂ) : σ • φ = φ ↔ σ = 1 := by
    have : FaithfulSMul G L := IsGaloisGroup.faithful K
    refine ⟨fun eq => inv_eq_one.1 (eq_of_smul_eq_smul fun x : L => ?_), by simp +contextual⟩
    simpa using! φ.injective congr($eq x)
  have character (σ : G) : (ofMulAction ℂ G (L →+* ℂ)).character σ =
      if σ = 1 then finrank ℚ K * Fintype.card G else 0 := by
    simp [character_ofMulAction, free, filter_const, apply_ite card, Embeddings.card,
      ← finrank_mul_finrank ℚ K L, ← IsGaloisGroup.card_eq_finrank G K L]
  simp [Representation.multiplicity, character, NNRat.smul_def, field]

variable {K L} in
omit [NumberField K] in
/-- Two infinite places of `L` lie above the same place of `K` if and only if they are conjugate
under the Galois group. -/
theorem comap_eq_comap_iff {w w' : InfinitePlace L} :
    w'.comap (algebraMap K L) = w.comap (algebraMap K L) ↔ w' ∈ orbit G w :=
  have := IsGaloisGroup.isGalois G K L
  (eq_comm.trans mem_orbit_iff.symm).trans (IsGaloisGroup.mulEquivAlgEquiv G K L).surjective.exists

variable {K L} in
open Classical in
/-- Let `χ` be a class function, and choose a place `u v` of `L` above each infinite place `v` of
`K`. The multiplicity of the permutation representation on the infinite places of `L` is the sum
over `v` of the mean of `χ` on the stabiliser of `u v`. -/
theorem multiplicity_infinitePlace_eq_sum {χ : G → ℂ} (hχ : IsClassFun χ)
    {u : InfinitePlace K → InfinitePlace L} (above : ∀ v, (u v).comap (algebraMap K L) = v) :
    (ofMulAction ℂ G (InfinitePlace L)).multiplicity χ = ∑ v, 𝔼 σ : stabilizer G (u v), χ σ := by
  -- The places above `v` form one orbit, so their permutation character is induced from the
  -- stabiliser of `u v`. Apply Frobenius reciprocity.
  have fixed (v σ) : (stabilizer G (u v)).inducedClassFun 1 σ =
      #{w | comap w (algebraMap K L) = v ∧ σ • w = w} := by
    simp [inducedClassFun_stabilizer_one, ← comap_eq_comap_iff (K := K), above]
  have character (σ : G) : (ofMulAction ℂ G (InfinitePlace L)).character σ =
      ∑ v, (stabilizer G (u v)).inducedClassFun 1 σ := by
    -- Count the places that `σ` fixes according to the place of `K` below them.
    rw [character_ofMulAction,
      card_eq_sum_card_fiberwise (f := (comap · (algebraMap K L))) (t := univ) (by simp)]
    simp [fixed, filter_filter, and_comm]
  calc _ = ∑ v, 𝔼 σ, (stabilizer G (u v)).inducedClassFun 1 σ * χ σ := by
        simp [Representation.multiplicity, character, mul_comm, mul_sum, expect_sum_comm]
    _ = _ := by simp [Subgroup.expect_inducedClassFun_mul _ _ hχ]

open IsGaloisGroup in
omit [NumberField K] [Fintype G] in
variable (G) in
/-- Restriction to a Galois subextension `E` maps the stabiliser of an infinite place of `L` onto
that of the place of `E` below it. -/
theorem map_restrictHom_stabilizer [Finite G] (E : Type*) [Field E] [NumberField E] [Algebra K E]
    [Algebra E L] [IsScalarTower K E L] (Γ : Type*) [Group Γ] [Finite Γ] [MulSemiringAction Γ E]
    [IsGaloisGroup Γ K E] (u : InfinitePlace L) :
    (stabilizer G u).map (restrictHom G Γ K E L) = stabilizer Γ (u.comap (algebraMap E L)) := by
  -- The image of `σ` fixes the place below `u` if and only if `σ u` lies above this place.
  set r := restrictHom G Γ K E L
  have below (σ : G) : r σ • u.comap (algebraMap E L) = (σ • u).comap (algebraMap E L) := by
    ext x
    change u (algebraMap E L ((r σ)⁻¹ • x)) = u (σ⁻¹ • algebraMap E L x)
    rw [← map_inv, algebraMap_restrictHom_smul]
  refine le_antisymm ?_ ((restrictHom_surjective G Γ K E L).forall.2 fun σ fixes => ?_)
  · rintro _ ⟨σ, fixes : σ • u = u, rfl⟩
    rw [mem_stabilizer_iff, below, fixes]
  -- Then some `ν` over `E` moves `u` as `σ` does, and `ν⁻¹ σ` has the same image as `σ`.
  let H := fixingSubgroup G (Set.range (algebraMap E L))
  have : IsGaloisGroup H E L := .of_isScalarTower G K L E
  have := Fintype.ofFinite H
  obtain ⟨ν, eq : ν.1 • u = σ • u⟩ := (comap_eq_comap_iff (G := H)).1 ((below σ).symm.trans fixes)
  have trivial : r ν = 1 := fixingSubgroup_le_ker_restrictHom K L G E Γ ν.2
  exact ⟨ν.1⁻¹ * σ, by simp [mul_smul, ← eq], by simp [r, trivial]⟩

end

/-! ### The completed L-function -/

/-- The completed Artin L-function `(s (s - 1)) ^ r Γ_ℝ(s) ^ a Γ_ℝ(s + 1) ^ (d - a) L(s, χ)`, for
`re s > 1`. Here `r`, `a` and `d` are the means of `χ` against the permutation characters of a
point, of the infinite places of `L` and of its complex embeddings; for a character `r ≤ a ≤ d` are
natural numbers. The power of the conductor, which has no zero or pole, is left out. -/
noncomputable def completedArtinLSeries (χ : G → ℂ) (s : ℂ) : ℂ :=
  letI a := (ofMulAction ℂ G (InfinitePlace L)).multiplicity χ
  letI d := (ofMulAction ℂ G (L →+* ℂ)).multiplicity χ
  (s * (s - 1)) ^ (𝔼 σ, χ σ) * (Gammaℝ s ^ a * Gammaℝ (s + 1) ^ (d - a)) * artinLSeries L χ s

theorem completedArtinLSeries_zero (s : ℂ) : completedArtinLSeries L (0 : G → ℂ) s = 1 := by
  simp [completedArtinLSeries, artinLSeries_zero]

/-- For `re s > 1` the completed L-function of a sum is the product of those of the terms. -/
theorem completedArtinLSeries_add (χ ψ : G → ℂ) {s : ℂ} (hs : 1 < s.re) :
    completedArtinLSeries L (χ + ψ) s =
      completedArtinLSeries L χ s * completedArtinLSeries L ψ s := by
  have poles : s * (s - 1) ≠ 0 :=
    mul_ne_zero (ne_zero_of_one_lt_re hs) (sub_one_ne_zero_of_one_lt_re hs)
  have even : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (one_pos.trans hs)
  have odd : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (add_pos (one_pos.trans hs) one_pos)
  simp only [completedArtinLSeries, artinLSeries_add L χ ψ hs, map_add, Pi.add_apply,
    expect_add_distrib, add_sub_add_comm, cpow_add _ _ poles, cpow_add _ _ even, cpow_add _ _ odd]
  ring

theorem completedArtinLSeries_sum {ι : Type*} (I : Finset ι) (χ : ι → G → ℂ) {s : ℂ}
    (hs : 1 < s.re) :
    completedArtinLSeries L (∑ i ∈ I, χ i) s = ∏ i ∈ I, completedArtinLSeries L (χ i) s := by
  induction I using Finset.cons_induction <;>
    simp [completedArtinLSeries_zero, completedArtinLSeries_add, *]

open IsGaloisGroup in
variable (G) in
/-- **Invariance under inflation.** Let `E / K` be a Galois subextension of `L / K` with group `Γ`.
A class function on `Γ` and its composite with the restriction from `G` have the same completed
L-function. -/
theorem completedArtinLSeries_comp_restrictHom [IsGaloisGroup G K L] {E : Type*}
    [Field E] [NumberField E] [Algebra K E] [Algebra E L] [IsScalarTower K E L] {Γ : Type*}
    [Group Γ] [Fintype Γ] [MulSemiringAction Γ E] [IsGaloisGroup Γ K E] {φ : Γ → ℂ}
    (hφ : IsClassFun φ) :
    completedArtinLSeries L (φ ∘ restrictHom G Γ K E L) = completedArtinLSeries E φ := by
  -- Both exponents of `Γ_ℝ(s)` are sums of means over stabilisers, which restriction maps onto each
  -- other. Both degrees are `φ 1 * [K : ℚ]`.
  classical
  set r := restrictHom G Γ K E L
  obtain ⟨u, above⟩ := (comap_surjective (k := K) (K := L)).hasRightInverse
  have below (v) : ((u v).comap (algebraMap E L)).comap (algebraMap K E) = v := by
    simpa [← comap_comp, ← IsScalarTower.algebraMap_eq] using above v
  have places : (ofMulAction ℂ G (InfinitePlace L)).multiplicity (φ ∘ r) =
      (ofMulAction ℂ Γ (InfinitePlace E)).multiplicity φ := by
    rw [multiplicity_infinitePlace_eq_sum (hφ.comp r) above,
      multiplicity_infinitePlace_eq_sum hφ below]
    exact sum_congr rfl fun v _ =>
      Subgroup.expect_comp_of_map_eq (map_restrictHom_stabilizer K L G E Γ (u v)) φ
  have mean : 𝔼 σ, φ (r σ) = 𝔼 τ, φ τ :=
    r.expect_comp_of_surjective (restrictHom_surjective G Γ K E L) φ
  -- So the exponents, the mean and the L-function agree.
  have degree : (ofMulAction ℂ G (L →+* ℂ)).multiplicity (φ ∘ r) =
      (ofMulAction ℂ Γ (E →+* ℂ)).multiplicity φ := by simp [multiplicity_embeddings K]
  ext
  simp [completedArtinLSeries, places, degree, mean, r, artinLSeries_comp_restrictHom K L G E hφ]

variable {L} in
/-- An even character has the Gamma factor `Γ_ℝ(s) ^ (r₁ + r₂) Γ_ℝ(s + 1) ^ r₂` of `ζ_K`. So its
completed L-function is the product of `(s (s - 1)) ^ r`, where `r` is the mean of `ψ`, of `L(s, ψ)`
and of `dedekindGammaFactor K s` without its power `|discr K| ^ (s / 2)` of the discriminant. -/
theorem IsEvenChar.completedArtinLSeries_eq [IsGaloisGroup G K L] {ψ : G →* ℂˣ}
    (even : IsEvenChar L ψ) (s : ℂ) :
    completedArtinLSeries L (ψ ·) s = (s * (s - 1)) ^ (𝔼 σ, (ψ σ : ℂ)) *
      (dedekindGammaFactor K s * artinLSeries L (ψ ·) s) / sqrtDiscrPow K s := by
  -- The mean of `ψ` on each stabiliser is `1`, and the degree is `r₁ + 2 r₂`.
  classical
  obtain ⟨u, above⟩ := (comap_surjective (k := K) (K := L)).hasRightInverse
  have places :
      (ofMulAction ℂ G (InfinitePlace L)).multiplicity (ψ ·) = Fintype.card (InfinitePlace K) := by
    simp [multiplicity_infinitePlace_eq_sum ψ.isClassFun above,
      ψ.mem_ker.1 (even _ (Subtype.prop _))]
  have degree : (ofMulAction ℂ G (L →+* ℂ)).multiplicity (ψ ·) =
      Fintype.card (InfinitePlace K) + nrComplexPlaces K := by
    simp [multiplicity_embeddings K, finrank_eq_card_add_nrComplexPlaces]
  simp [completedArtinLSeries, places, degree, dedekindGammaFactor, field]

variable (G) in
/-- Up to a power of the discriminant, the completed L-function of the trivial character is
`ξ_K`. -/
theorem completedArtinLSeries_one [IsGaloisGroup G K L] {s : ℂ} (hs : 1 < s.re) :
    completedArtinLSeries L (fun _ : G => 1) s = dedekindXi K s / sqrtDiscrPow K s := by
  simpa [dedekindXi_eq K hs, artinLSeries_one K L hs] using
    IsEvenChar.completedArtinLSeries_eq K (L := L) (G := G) (ψ := 1) (fun _ => by simp) s

/-- The set of the zeros of the completed zeta functions `ξ_F` of all number fields `F`. The Riemann
hypothesis for all number fields says that it lies on the critical line. -/
def dedekindZeros : Set ℂ :=
  {ρ | ∃ (F : Type) (_ : Field F) (_ : NumberField F), dedekindXi F ρ = 0}

variable (G) in
/-- The additive group of the functions `χ` on `G` whose completed L-function continues to a
meromorphic function on the plane, with zeros and poles among the zeros of completed Dedekind zeta
functions. -/
def meromorphicSubgroup : AddSubgroup (G → ℂ) where
  carrier := {χ | ∃ f, Meromorphic f ∧ (∀ ρ ∉ dedekindZeros, AnalyticAt ℂ f ρ ∧ f ρ ≠ 0) ∧
    ∀ s : ℂ, 1 < s.re → f s = completedArtinLSeries L χ s}
  zero_mem' := ⟨1, .const 1, fun _ _ => ⟨analyticAt_const, one_ne_zero⟩,
    by simp [completedArtinLSeries_zero]⟩
  add_mem' := fun ⟨f, hf, unit, eq⟩ ⟨g, hg, unit', eq'⟩ => ⟨f * g, hf.mul hg,
    fun ρ hρ => ⟨(unit ρ hρ).1.mul (unit' ρ hρ).1, mul_ne_zero (unit ρ hρ).2 (unit' ρ hρ).2⟩,
    by simp +contextual [completedArtinLSeries_add, eq, eq']⟩
  neg_mem' := fun ⟨f, hf, unit, eq⟩ => ⟨f⁻¹, hf.inv,
    fun ρ hρ => ⟨(unit ρ hρ).1.inv (unit ρ hρ).2, inv_ne_zero (unit ρ hρ).2⟩,
    fun s hs => inv_eq_of_mul_eq_one_right <| by
      simp [eq s hs, ← completedArtinLSeries_add L _ _ hs, completedArtinLSeries_zero]⟩

variable {K L}

/-- Let the completed L-function of a function `φ` on a subgroup `H` of `G` be meromorphic, with
zeros and poles among the zeros of completed Dedekind zeta functions (`meromorphicSubgroup`). Then
the same holds for the class function that `φ` induces on `G`, as the two have the same L-function
and the same Gamma factor. -/
theorem inducedClassFun_mem_meromorphicSubgroup {H : Subgroup G} [Fintype H] {φ : H → ℂ}
    (mem : φ ∈ meromorphicSubgroup L H) :
    H.inducedClassFun φ ∈ meromorphicSubgroup L G := by
  -- By Frobenius reciprocity the exponents, the mean and the L-function are kept.
  simpa [meromorphicSubgroup, completedArtinLSeries, multiplicity_inducedClassFun,
    H.expect_inducedClassFun, artinLSeries_inducedClassFun] using! mem

/-- Let the completed L-function of `χ` continue to an entire function. Then `χ` lies in
`meromorphicSubgroup` if and only if the zeros of this function are zeros of completed Dedekind zeta
functions. -/
theorem mem_meromorphicSubgroup_iff {χ : G → ℂ} {Ξ : ℂ → ℂ} (entire : Differentiable ℂ Ξ)
    (eq : ∀ s : ℂ, 1 < s.re → Ξ s = completedArtinLSeries L χ s) :
    χ ∈ meromorphicSubgroup L G ↔ ∀ ρ ∉ dedekindZeros, Ξ ρ ≠ 0 := by
  refine ⟨fun ⟨f, hf, unit, continues⟩ ρ off => ?_,
    fun ne => ⟨Ξ, entire.meromorphic, fun ρ off => ⟨entire.analyticAt ρ, ne ρ off⟩, eq⟩⟩
  -- By the identity theorem any meromorphic continuation `f` agrees with `Ξ` at `ρ`.
  have same : f ρ = Ξ ρ := hf.meromorphicOn.eq_of_eqOn_one_lt_re
    entire.meromorphic.meromorphicOn isPreconnected_univ trivial
    (fun s hs => (continues s hs).trans (eq s hs).symm) trivial (unit ρ off).1 (entire.analyticAt ρ)
  exact same ▸ (unit ρ off).2

/-- If `G` acts faithfully on `L`, the permutation character of a subgroup `H` lies in
`meromorphicSubgroup`: its L-function is the zeta function of the fixed field. -/
theorem inducedClassFun_one_mem_meromorphicSubgroup (L : Type) [Field L] [NumberField L]
    [MulSemiringAction G L] [FaithfulSMul G L] (H : Subgroup G) :
    H.inducedClassFun 1 ∈ meromorphicSubgroup L G := by
  -- The completed L-function of the trivial character of `H` is `ξ_F` over `|discr F| ^ (s / 2)`,
  -- for the fixed field `F`. This quotient is entire and vanishes only at the zeros of `ξ_F`.
  have := Fintype.ofFinite H
  let F := FixedPoints.subfield H L
  let Ξ (s : ℂ) := dedekindXi F s / sqrtDiscrPow F s
  have entire : Differentiable ℂ Ξ := by fun_prop (disch := simp)
  refine inducedClassFun_mem_meromorphicSubgroup <| (mem_meromorphicSubgroup_iff entire
    fun s hs => (completedArtinLSeries_one F L H hs).symm).2 fun ρ off => ?_
  have xi_ne : dedekindXi F ρ ≠ 0 := fun zero => off ⟨F, _, _, zero⟩
  exact div_ne_zero xi_ne (exp_ne_zero _)

end Gamma

end NumberField
