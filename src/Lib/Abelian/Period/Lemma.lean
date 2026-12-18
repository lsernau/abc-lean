import Lib.Theta.Height.Canonical
import Lib.Abelian.Torus.Rosati
import Lib.Theta.Estimates.Size
import Lib.Theta.SmallHeight.DeterminantInequality

/-!
# The period lemma of Masser and Wüstholz

This file bounds the largest complex subtorus in the kernel of an integer matrix. The
principally polarised torus `ℝ^{2g} / ℤ^{2g}` is that of a point `τ` of Siegel space, with
symplectic form `E`. A group `G` of finite index in `Aut ℂ` fixes the torus and acts on its torsion
points by matrices over `Ẑ` that are `1` modulo `32`, its *markings* (`IsMarking`). Bounds are terms
of a fast growing sequence `σ` (`GrowthScale`): *small* means at most `σ (s + n)` for a numeral `n`,
to be read as polynomial in `σ s` with exponents that depend on the dimension.

Let the height of `τ`, the entries of its complex structure and the index of `G` be small, and let
`ψ` be a small integer matrix. Its kernel is a closed subgroup of the torus, in general not a
complex one. The determinant inequality gives a small projection `p` that kills the points of very
small height whose conjugates all lie in this kernel (`conjugatesIn`). The identity component of the
kernel of `p`, a complex subtorus, lies in the kernel of `ψ`
(`exists_isProjection_of_conjugates_mem_torusKer`). For otherwise a theta function would have a
*peak* of gain `1` (`IsPeakSection`): its absolute value at one point would be at least `exp 1`
times that at any point of a coset of the kernel of `ψ`. Its conjugates would have peaks at more
complex places than the determinant inequality allows. That component contains the complex subtori
in the kernel of `ψ` that are images of a given torus whose field of moduli of level `32` has small
degree and contains that of `τ` (`period_lemma`). The results are used in
`Lib.Abelian.Period.Endomorphisms` and `Lib.Abelian.Height.TinyHeightTorsion`.

Reference: for the dual statement, on the least subtorus through a period, Masser, Wüstholz, Periods
and minimal abelian subvarieties, 1993, as in Bost, Bourbaki 795, 1996, Thm 2.2; Gaudron, Rémond,
Théorème des périodes et degrés minimaux d'isogénies, 2014, Thm 1.3.
-/

open Matrix Module NumberField ProfiniteInt Heisenberg AbsoluteValue

/-- A nonzero integer matrix maps some rational vector to a vector with an entry `1 / 2`. -/
theorem Matrix.exists_mulVec_apply_eq_half {κ ι : Type} [Fintype ι]
    {A : Matrix κ ι ℤ} (ne : A ≠ 0) :
    ∃ x k, SiegelSpace.IsTorsionPoint x ∧ (A.map (↑) *ᵥ x) k = 1 / 2 := by
  classical
  obtain ⟨k, j, entry_ne⟩ : ∃ k j, A k j ≠ 0 := by simpa [← Matrix.ext_iff] using ne
  refine ⟨_, k, ⟨Pi.single j (2 * A k j : ℚ)⁻¹, rfl⟩, ?_⟩
  simp [mulVec, dotProduct, Pi.single_apply, apply_ite ((↑) : ℚ → ℝ), entry_ne]

namespace SiegelSpace

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {τ τ' : SiegelSpace ι} {M : ℕ} [NeZero M]
  {ψ : Matrix κ (ι ⊕ ι) ℤ} {ε : ℝ} {σ : GrowthScale} {s : ℕ}

/-! ### A peak over a coset of the kernel of a small matrix -/

/-- Let `σ.dim s` bound the dimension and `σ s` the entries of the integer matrix `ψ` and of the
complex structure. Let `θ ≠ 0` be a theta function of type `D E` with `256 σ (s + 5) ≤ D`, and let
`ψ ξ` have an entry `1 / 2`. Then for some `c`, some theta function of type `D E` is, in the usual
absolute value, at least `exp 1` times larger at `c + ξ` than on the coset through `c` of the kernel
of `ψ`. It is `θ` plus a multiple of a translate; the factor `256` makes this translation short. -/
theorem hasPeakOverCoset_torusKer {D : ℕ} [NeZero D] {θ} (mem : θ ∈ τ.thetaSpace D) (ne : θ ≠ 0)
    (card : Fintype.card ι ≤ σ.dim s) (entry_le : ∀ i j, |τ.complexStructure i j| ≤ σ s)
    (ψ_le : ∀ k i, |(ψ k i : ℝ)| ≤ σ s) (D_ge : 256 * σ (s + 5) ≤ D) {ξ : ι ⊕ ι → ℝ} {k : κ}
    (half : (ψ.map (↑) *ᵥ ξ) k = 1 / 2) :
    τ.HasPeakOverCoset (NormedField.toAbsoluteValue ℂ) D ψ.torusKer ξ 1 := by
  -- The row `k` of `ψ` is the form `D E(·, v)`, where `v = ω / D` for a period `ω`.
  have D_pos : (0 : ℝ) < D := mod_cast NeZero.pos D
  let ω : ι ⊕ ι → ℤ := Sum.elim (-ψ k ∘ .inr) (ψ k ∘ .inl)
  let v : ι ⊕ ι → ℝ := (ω · / D)
  have v_eq : v = (D : ℝ)⁻¹ • (↑) ∘ ω := funext (by simp [v, div_eq_inv_mul])
  have row (x) : bilinForm (D • -J ι ℤ) x v = (ψ.map (↑) *ᵥ x) k :=
    calc _ = bilinForm (-J ι ℤ) x ((↑) ∘ ω) := by
          simp [v_eq, -nsmul_eq_mul, nsmul_eq_mul _ (_ : ℝ), field]
      _ = _ := by simp [ω, ↓bilinForm_neg_J, mulVec, dotProduct, mul_comm]
  -- The period is small, so the step `v` is short for the type `D E`.
  have ω_le : ∀ i, |(ω i : ℝ)| ≤ σ s := by simp [ω, ψ_le]
  have length_le : |(ψ.map (↑) *ᵥ τ.complexStructure *ᵥ (↑) ∘ ω) k| ≤ σ (s + 5) := by
    simp only [mulVec, dotProduct, Function.comp_apply, map_apply]
    small
  have short : bilinForm (D • -J ι ℤ) (τ.complexStructure *ᵥ v) v ≤ 1 / 256 := by
    grw [row, v_eq, mulVec_smul, mulVec_smul, Pi.smul_apply, le_of_abs_le length_le]
    simpa [field, mul_comm] using (Nat.cast_le (α := ℝ)).2 D_ge
  -- Let `|θ|` be largest at `c + ξ`, with the size `2 β`. Schwarz's lemma gives the peak.
  obtain ⟨_, ⟨y, rfl⟩, largest⟩ := ((isPeriodic_norm mem).isCompact_range
    mem.1.continuous.norm).exists_isGreatest (Set.range_nonempty _)
  obtain ⟨c, rfl⟩ : ∃ c, c + ξ = y := add_right_surjective ξ y
  obtain ⟨z, value_ne⟩ := Function.ne_iff.1 ne
  let β := ‖θ (c + ξ)‖ / 2
  have β_pos : 0 < β := half_pos ((norm_pos_iff.2 value_ne).trans_le (largest ⟨z, rfl⟩))
  let f (a : ℂ) := a • torsionTranslation D ω (-J ι ℤ) θ + θ
  have f_mem (a) : f a ∈ τ.thetaSpace D :=
    add_mem (Submodule.smul_mem _ a (torsionTranslation_mem ω mem (by simp))) mem
  obtain ⟨a, large : 3 * β ≤ ‖f a (c + ξ)‖, small⟩ :=
    mem.1.exists_add_twistedTranslate_peak (by simp [-nsmul_eq_mul]) (largest ⟨·, rfl⟩) short
  -- On the coset the phase of the translate is opposite to that at `c + ξ`, so `f a` is small.
  have small_on (x) (hx : x ∈ ψ.torusKer) : ‖f a (c + x)‖ ≤ β := by
    obtain ⟨n, hn : Int.cast ∘ n = ψ.map Int.cast *ᵥ -x⟩ := neg_mem hx
    have opposite : bilinForm (D • -J ι ℤ) (c + ξ - (c + x)) v = n k + 1 / 2 := by
      rw [row, add_sub_add_left_eq_sub, sub_eq_neg_add, mulVec_add, ← hn, ← half]
      rfl
    exact small _ (n k) opposite
  -- The canonical local height vanishes at the usual absolute value, and `e < 3`.
  refine ⟨f a, c, f_mem a, norm_pos_iff.1 (by linarith), Set.forall_mem_image.2 fun x hx => ?_⟩
  suffices Real.exp 1 * ‖f a (c + x)‖ ≤ ‖f a (c + ξ)‖ by
    simpa [canonicalNorm, canonicalLocalHeight_complex, Real.exp_neg, le_inv_mul_iff₀, Real.exp_pos]
  grw [small_on x hx, Real.exp_one_lt_three, large]

/-! ### Conjugates of peaks -/

section Marking

variable {g : ℂ ≃+* ℂ} {u : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt} (hu : IsMarking g τ τ' u)
  (four_dvd : 4 ∣ M) {w : AbsoluteValue ℂ ℝ}
include hu four_dvd

/-- **Conjugation keeps canonical norms.** Let the automorphism `g` of `ℂ` carry `τ` to `τ'`. For a
theta function `f'` on `τ'` of order `M²`, `4 ∣ M`, there is one, `f`, on `τ` such that the
canonical norm of `f` at a point `z` for the absolute value `w ∘ g` is that of `f'` at the conjugate
`z'` for `w`. -/
theorem IsMarking.exists_canonicalNorm_eq {f' : (ι ⊕ ι → ℝ) → ℂ}
    (hf' : f' ∈ τ'.thetaSpace (M ^ 2)) :
    ∃ f ∈ τ.thetaSpace (M ^ 2), ∀ {z z'}, IsConjugatePoint g τ τ' u z z' →
      τ.canonicalNorm (w.comp g.toRingHom.injective) (M ^ 2) f z =
        τ'.canonicalNorm w (M ^ 2) f' z' := by
  obtain ⟨f, mem, conj⟩ := hu.symm.exists_mem_thetaFunctions (by grind) f' hf'
  refine ⟨f, mem, fun {z z'} hz => ?_⟩
  obtain ⟨a, ne, values⟩ := hz.exists_map_nsmul_eq hu four_dvd
  have value : g (f z) = a * f' z' := by simpa using values 1 f mem f' hf' (conj.symm hu.inv_mul)
  -- The factor measures the change of the canonical local height, so it cancels.
  have growth : τ.canonicalLocalHeight (w.comp g.toRingHom.injective) (M • z) =
      Real.log (w a) + τ'.canonicalLocalHeight w (M • z') :=
    hu.canonicalLocalHeight_eq w (by grind) ne values
  simp only [canonicalNorm, Nat.cast_pow, ← QuadraticMap.map_nsmul_eq, growth]
  simp [value, Real.exp_add, Real.exp_log, ne, mul_div_mul_left]

/-- **Conjugation keeps peaks.** Let the automorphism `g` of `ℂ` map the torus `τ` to `τ'`, acting
on torsion points by the matrix `u` (a marking). Let `x'` be the conjugate of the point `x`, and let
each point of the group `Γ` have its conjugate in the group `Γ'`. Suppose that some theta function
on `τ'` of order `M²`, `4 ∣ M`, is at least `exp ε` times larger at a point `c' + x'` than on
`c' + Γ'`, in the canonical norm at `w`. Then some theta function on `τ` of that order is at least
`exp ε` times larger at a point `c + x` than on `c + Γ`, in the canonical norm for the absolute
value `w ∘ g`. -/
theorem IsMarking.hasPeakOverCoset {Γ Γ' : AddSubgroup (ι ⊕ ι → ℝ)} {x x'}
    (small : τ'.HasPeakOverCoset w (M ^ 2) Γ' x' ε)
    (hΓ : ∀ z ∈ Γ, ∃ z' ∈ Γ', IsConjugatePoint g τ τ' u z z')
    (hx : IsConjugatePoint g τ τ' u x x') :
    τ.HasPeakOverCoset (w.comp g.toRingHom.injective) (M ^ 2) Γ x ε := by
  -- The function `f'` and the centre `c'` are conjugates of some `f` and `c`. The canonical norm of
  -- `f` at a point is that of `f'` at its conjugate (`norm_eq`).
  obtain ⟨f', c', peak⟩ := small
  obtain ⟨f, mem, norm_eq⟩ := hu.exists_canonicalNorm_eq (w := w) four_dvd peak.mem
  obtain ⟨c, hc⟩ := hu.exists_isConjugatePoint_left c'
  -- Conjugation is additive.
  have add {z z'} (conj : IsConjugatePoint g τ τ' u z z') :
      IsConjugatePoint g τ τ' u (c + z) (c' + z') := by
    simpa using hc.sub hu (isConjugatePoint_zero.sub hu conj)
  refine ⟨f, c, mem, fun zero => peak.ne_zero ?_, Set.forall_mem_image.2 fun z hz => ?_⟩
  · simpa [canonicalNorm, zero] using (norm_eq (add hx)).symm
  · obtain ⟨z', hz', conj⟩ := hΓ z hz
    rw [norm_eq (add conj), norm_eq (add hx)]
    exact peak.le _ ⟨z', hz', rfl⟩

end Marking

/-! ### The largest subtorus in the kernel of a small matrix -/

variable (τ) in
/-- The group of the points of the torus, in real coordinates, whose conjugates under `G` all lie in
the group `Γ`. As in `fixedBy`, each `g ∈ G` acts through its markings congruent to `1` modulo `32`.
If `Γ` contains the periods, this is the largest subgroup of `Γ` that `G` maps into itself. -/
def conjugatesIn (G : Subgroup (ℂ ≃+* ℂ)) (Γ : AddSubgroup (ι ⊕ ι → ℝ)) : AddSubgroup (ι ⊕ ι → ℝ) :=
  .ofSub {z | ∀ g ∈ G, ∀ u, IsMarking g τ τ u → u.map (reduce 32) = 1 →
      ∃ z' ∈ Γ, IsConjugatePoint g τ τ u z z'}
    ⟨0, fun _ _ _ _ _ => ⟨0, Γ.zero_mem, isConjugatePoint_zero⟩⟩ fun _ hy _ hz g hg u hu congr =>
      have ⟨_, y_mem, y_conj⟩ := hy g hg u hu congr
      have ⟨_, z_mem, z_conj⟩ := hz g hg u hu congr
      ⟨_, Γ.sub_mem y_mem z_mem, y_conj.sub hu z_conj⟩

variable (card : Fintype.card ι ≤ σ.dim s) (height_le : absLogHeight (τ.thetaNull 4) ≤ σ s)
  (entry_le : ∀ i j, |τ.complexStructure i j| ≤ σ s)
include card height_le entry_le

/-- **Very small points whose conjugates lie in a closed subgroup lie, up to torsion, in a complex
subtorus of it.** Let `σ.dim s` bound the dimension. Let `σ s` bound the absolute values of the
entries of the complex structure and of the integer matrix `ψ`, the height of the theta constants of
level `4`, and the index of a group `G` of automorphisms of `ℂ` that fix the torus with its
structure of level `32`. So each `g ∈ G` acts on torsion by a matrix `u ≡ 1` modulo `32` (a
marking). There is an endomorphism `p` such that `p / N` is an orthogonal projection,
`N ≤ σ (s + 25)`, and `ψ p = N ψ`: the subtorus on which `p` vanishes lies in the kernel of `ψ`.
Moreover `p` kills each point of canonical height at most `1 / σ (s + 30)` whose conjugates under
`G` all lie in the kernel of `ψ`. -/
theorem exists_isProjection_of_conjugates_mem_torusKer (ψ_le : ∀ k i, |(ψ k i : ℝ)| ≤ σ s)
    {G : Subgroup (ℂ ≃+* ℂ)} (le : G ≤ τ.levelStabilizer 32)
    (index : G.index ∈ Set.Icc 1 (σ s)) :
    ∃ p, ∃ N ≤ σ (s + 25), τ.IsProjection p N ∧ ψ * p = N • ψ ∧
      ∀ z ∈ τ.conjugatesIn G ψ.torusKer, τ.CanonicalHeightLE z (1 / σ (s + 30)) →
        z ∈ p.torusKer := by
  -- Take the projection given by the determinant inequality for the group `Γ` of these points and
  -- the order `M²`, with the function `F` of the place that bounds the size of the peaks.
  set Γ := τ.conjugatesIn G ψ.torusKer
  let M := 256 * σ (s + 5)
  have : NeZero M := ⟨by positivity [σ.one_le (s + 5)]⟩
  have M_le : (256 * σ (s + 5)) ^ 2 ≤ σ (s + 10) := by small
  -- The inequality wants a bound that exceeds the height by one.
  have margin : absLogHeight (τ.thetaNull 4) + 1 ≤ σ (s + 1) := by small
  obtain ⟨p, N, N_le, hp, kills, F, degree : arithmeticPlaces.DegreeLE F (σ (s + 7) * σ (s + 1)),
      bounds : ∀ w, τ.localHeightError w 2 ≤ F w ∧ ∀ ξ ε, p.map Int.cast *ᵥ ξ = 0 →
        τ.HasPeakOverCoset w (M ^ 2) Γ ξ ε → σ (s + 15) * ε ≤ F w⟩ :=
    determinant_inequality (hasAlgebraicModuli_of_finiteIndex le index.1) margin card Γ M_le
  refine ⟨p, N, N_le, hp, by_contra fun ne => ?_,
    fun z hz low => kills z hz (low.trans_le (by grw [← σ.one_le_cast (s + 1)]))⟩
  -- Suppose that `ψ e ≠ 0` for `e = N - p`. Then some `ψ (e x)` has an entry `1 / 2`. This gives a
  -- peak over a coset of the kernel of `ψ`, for the usual absolute value.
  let e := N • 1 - p
  have he : IsComplexTorusHom τ.complexStructure τ.complexStructure e := hp.compl.hom
  replace ne : ψ * e ≠ 0 := by
    rwa [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_ne_zero, ne_comm]
  obtain ⟨x, k, -, half⟩ := exists_mulVec_apply_eq_half ne
  rw [map_mul_intCast, ← mulVec_mulVec] at half
  have base : τ.HasPeakOverCoset (NormedField.toAbsoluteValue ℂ) (M ^ 2) ψ.torusKer
      (e.map (↑) *ᵥ x) 1 :=
    hasPeakOverCoset_torusKer (thetaBasis_mem_thetaFunctions (by grind) 0)
      (τ.thetaBasis_ne_zero 0) card entry_le ψ_le (Nat.le_self_pow two_ne_zero M) half
  -- So `F` is large at each place `|g ·|`, `g ∈ G`: if `g` maps `x₀` to `x`, there is a peak at
  -- `e x₀`, since markings commute with `e`.
  have large (g : G) : σ (s + 15) * 1 ≤ F (place (g.1 : ℂ →+* ℂ)) := by
    obtain ⟨u, hu, congr⟩ := le g.2
    obtain ⟨x₀, conj⟩ := hu.exists_isConjugatePoint_left x
    have offset : IsConjugatePoint g.1 τ τ u (e.map (↑) *ᵥ x₀) (e.map (↑) *ᵥ x) :=
      conj.mulVec_of_reduce_eq_one hu hu congr congr he
    exact (bounds _).2 _ 1 (hp.mulVec_compl_mulVec x₀)
      (hu.hasPeakOverCoset (by grind) base (fun z hz => hz g g.2 u hu congr) offset)
  -- These places form an orbit of `G`, whose fixed field `k` has small degree. This contradicts
  -- Liouville's inequality for `F`.
  let k := FixedPoints.subfield G ℂ
  obtain ⟨_, degree_le⟩ : NumberField k ∧ Module.finrank ℚ k ≤ σ s := numberField_fixedPoints index
  have share : σ (s + 15) * 1 ≤ Module.finrank ℚ k * (σ (s + 7) * σ (s + 1) : ℝ) :=
    degree.liouville_inequality k G (fun w => localHeightError_nonneg.trans (bounds w).1)
      (.infinite 1) large
  have level_lt : Module.finrank ℚ k * (σ (s + 7) * σ (s + 1)) < σ (s + 15) := by small
  exact level_lt.not_ge (by simpa [← Nat.cast_le (α := ℝ)] using share)

/-- **Period lemma** of Masser and Wüstholz, in dual form: for kernels of linear forms in place of
subtori through a period. Let `ψ` be an integer matrix. There is an orthogonal projection `p / N`,
with `N` at most the term `σ (s + 25)` of the growth scale `σ`, such that `ψ p = N ψ`, and `p f = 0`
for each homomorphism `f` with `ψ f = 0` from the torus of a given second point `τ₀`. The field of
moduli of level `32` of `τ₀` contains that of `τ`, and `σ s` bounds its degree. Also `σ.dim s`
bounds the dimension of `τ`, and `σ s` bounds the height of its theta constants of level `4`, and
the entries of its complex structure and of `ψ`. -/
theorem period_lemma {μ : Type} [Fintype μ] [DecidableEq μ] {τ₀ : SiegelSpace μ}
    (ψ_le : ∀ k i, |(ψ k i : ℝ)| ≤ σ s) (le : τ₀.levelStabilizer 32 ≤ τ.levelStabilizer 32)
    (index : (τ₀.levelStabilizer 32).index ∈ Set.Icc 1 (σ s)) :
    ∃ p, ∃ N ≤ σ (s + 25), τ.IsProjection p N ∧ ψ * p = N • ψ ∧
      ∀ f, IsComplexTorusHom τ₀.complexStructure τ.complexStructure f → ψ * f = 0 → p * f = 0 := by
  obtain ⟨p, N, N_le, hp, fixes, kills⟩ :=
    exists_isProjection_of_conjugates_mem_torusKer card height_le entry_le ψ_le le index
  -- Suppose that `p f ≠ 0`. Then `p f y` has an entry `1 / 2` for some torsion point `y`.
  refine ⟨p, N, N_le, hp, fixes, fun f hf zero => by_contra fun ne => ?_⟩
  obtain ⟨y, i, torsion, half⟩ := exists_mulVec_apply_eq_half ne
  -- The markings `u₀` of `τ₀` and `u` of `τ` are `1` modulo `32`, so `f` intertwines them. Hence
  -- the conjugates of `f y` lie in the image of `f`, so in the kernel of `ψ`.
  have conjugates : f.map (↑) *ᵥ y ∈ τ.conjugatesIn (τ₀.levelStabilizer 32) ψ.torusKer := by
    intro g ⟨u₀, hu₀, congr₀⟩ u hu congr
    obtain ⟨y', conj⟩ := hu₀.exists_isConjugatePoint y
    exact ⟨f.map (↑) *ᵥ y', mem_torusKer_mul.1 (by simp [zero]),
      conj.mulVec_of_reduce_eq_one hu₀ hu congr₀ congr hf⟩
  -- As `f y` has height zero, `p` maps it to an integer vector.
  obtain ⟨n, integral⟩ : y ∈ (p * f).torusKer := mem_torusKer_mul.2 <|
    kills _ conjugates ((torsion.intMulVec f).canonicalHeightLE.trans_le (by positivity))
  exact absurd (congrArg Int.fract ((congrFun integral i).trans half)) (by norm_num)

end SiegelSpace

