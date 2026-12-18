import Lib.Elimination.Ideal.Cramer
import Lib.Projective.Cone.Basic
import Lib.Theta.LineBundle.Family
import Lib.Theta.LineBundle.Schwarz

/-!
# The Zariski closure of a subgroup in bounded degree

This file develops an analogue of the Zariski closure of a subgroup, with equations of bounded
degree, on a torus `ℝ^κ / ℤ^κ` with a complex structure `j`. The theta functions of type `E` are the
sections of the line bundles `L(E, χ)` with Chern class `E`, and types behave like degrees. The
*Zariski closure* of a subgroup `Γ` in the type `E` (`boundedDegreeZariskiClosure`), or its
*closure*, is the group of the common zeros of the theta functions of type `E` that vanish on `Γ`.

A group cut out by theta functions is topologically closed, and with each real line through the
origin it contains the complex line. So it is the kernel of a homomorphism onto a complex torus
(`exists_eq_torusKer_of_boundedDegreeZariskiClosure_le`); the zero estimate of
`Lib.Theta.Torus.ZeroEstimate` starts from this. Applied to a graph, it shows that an additive map
of tori, not assumed continuous, is holomorphic if the common zeros of the theta functions that
vanish on its graph contain no real line above the origin
(`AddMonoidHom.exists_isComplexTorusHom_of_graph`). `Lib.Abelian.Galois.Conjugation` deduces that
the conjugate of a homomorphism of abelian varieties by an automorphism of `ℂ` is holomorphic.
-/

open AddSubgroup Function Matrix Heisenberg

variable {κ κ' : Type} [Fintype κ] [Fintype κ'] {j : Matrix κ κ ℝ} {j' : Matrix κ' κ' ℝ}
  {E : Matrix κ κ ℤ} {Γ : AddSubgroup (κ → ℝ)}

namespace Heisenberg

variable (j E Γ) in
/-- The *Zariski closure* of the group `Γ` *in the type* `E`: the points at which each section of a
line bundle `L(E, χ)` with Chern class `E` vanishes if it vanishes on `Γ`. It is again a group,
since these sections may be translated. The type limits the equations as a bound on their degree
would. -/
def boundedDegreeZariskiClosure : AddSubgroup (κ → ℝ) where
  carrier := {z | ∀ χ, ∀ f ∈ thetaFunctions j E χ, (∀ x ∈ Γ, f x = 0) → f z = 0}
  zero_mem' _ _ _ zero := zero 0 Γ.zero_mem
  add_mem' {z z'} hz hz' _ f hf zero := by
    -- For `x` in `Γ`, `f` vanishes on `Γ + x`, so at `z' + x`. Hence it vanishes on `Γ + z'`.
    have shifted (x) (hx : x ∈ Γ) : f (z' + x) = 0 := by
      simpa [add_comm] using hz' _ _ (twistedTranslation_mem hf x)
        fun y hy => by simp [zero _ (add_mem hx hy)]
    simpa [add_comm] using hz _ _ (twistedTranslation_mem hf z') (by simpa)
  neg_mem' {z} hz _ f hf zero :=
    -- The function `x ↦ f(-x)` has the same type and vanishes on `Γ`.
    hz _ _ (comp_neg_mem_thetaFunctions hf) fun x hx => zero _ (neg_mem hx)

theorem le_boundedDegreeZariskiClosure :
    Γ ≤ boundedDegreeZariskiClosure j E Γ := fun x hx _ _ _ zero => zero x hx

/-- The closure of `Γ` contains the closure of each of its own subgroups. -/
theorem boundedDegreeZariskiClosure_le_of_le {Γ'} (le : Γ' ≤ boundedDegreeZariskiClosure j E Γ) :
    boundedDegreeZariskiClosure j E Γ' ≤ boundedDegreeZariskiClosure j E Γ :=
  fun _ hz χ f hf zero => hz χ f hf fun _ hx => le hx χ f hf zero

/-- The closure of a group contains the periods, as the zeros of theta functions are periodic. -/
theorem intVectors_le_boundedDegreeZariskiClosure :
    intVectors κ ≤ boundedDegreeZariskiClosure j E Γ := by
  rintro _ ⟨l, rfl⟩ _ f hf zero
  simpa [zero 0 Γ.zero_mem] using! isPeriodic_norm hf l 0

/-- **A group cut out by theta functions is the kernel of a map onto a complex torus.** Let the
group `Γ` be the intersection of its closures in all types. Then it is the kernel of a surjective
homomorphism to a torus `ℝ^m / ℤ^m`: an integer matrix `ψ` with `j₀ ψ = ψ j` for some real matrix
`j₀`, the induced complex structure. Surjectivity is stated as the independence of the rows of
`ψ`. -/
theorem exists_eq_torusKer_of_boundedDegreeZariskiClosure_le
    (cut : ⨅ E, boundedDegreeZariskiClosure j E Γ ≤ Γ) :
    ∃ (m : ℕ) (ψ : Matrix (Fin m) _ ℤ) (j₀ : _), Γ = ψ.torusKer ∧
      IsComplexTorusHom j j₀ ψ ∧ (ψᵀ.map ((↑) : ℤ → ℝ)).mulVec.Injective := by
  -- Theta functions are continuous, so `Γ` is closed. It contains the periods.
  have closed : IsClosed (Γ : Set (κ → ℝ)) := isClosed_of_closure_subset fun z hz =>
    cut <| mem_iInf.2 fun _ _ f hf (zero : Set.EqOn f 0 Γ) =>
      zero.closure hf.1.continuous continuous_zero hz
  obtain ⟨m, ψ, independent, rfl⟩ := Γ.exists_eq_torusKer closed <|
    (le_iInf fun _ => intVectors_le_boundedDegreeZariskiClosure).trans cut
  -- A section that vanishes on a real line vanishes on the complex line. So `j` maps the real
  -- kernel of `ψ` into `Γ`.
  let R := ψ.map ((↑) : ℤ → ℝ)
  have complex (x : _ → ℝ) (hx : R *ᵥ x = 0) : R *ᵥ j *ᵥ x ∈ intVectors _ :=
    cut <| mem_iInf.2 fun _ _ f hf zero => by
      simpa using hf.1.apply_add_mulVec_eq_zero (y := 0) fun s => zero _ (by simp [R, hx])
  -- Push `j` forward by a right inverse `s`. The points `s ψ x - x` lie in the kernel, so
  -- `ψ j (s ψ - 1)` has integer values and is zero.
  obtain ⟨s, inverse : R * s = 1⟩ := mulVec_surjective_iff_exists_right_inverse.1
    independent.mulVec_surjective
  have descends : R * j * s * R - R * j = 0 := eq_zero_of_forall_mulVec_mem_intVectors fun x => by
    simpa only [sub_mulVec, mulVec_sub, ← mulVec_mulVec] using
      complex (s *ᵥ R *ᵥ x - x) (by simp [mulVec_sub, ← Matrix.mul_assoc, inverse])
  exact ⟨m, ψ, R * j * s, rfl, sub_eq_zero.1 descends, mulVec_injective_iff.2 independent⟩

end Heisenberg

open QuotientAddGroup in
/-- **A criterion for an additive map of tori to be holomorphic.** Let `s` be an additive map from
the torus `ℝ^κ / ℤ^κ` to the torus `ℝ^κ' / ℤ^κ'`, not assumed continuous. Consider the theta
functions `f` on the product, of any type `F` and semicharacter `χ`, that vanish on the graph of
`s`. Suppose that their common zeros contain no real line above the origin: if all of them vanish
at the points `(0, t w)` for all real `t`, then `w = 0`. Then `s` is a homomorphism of complex tori:
it is given by an integer matrix `φ` that intertwines `j` and `j'`. -/
theorem AddMonoidHom.exists_isComplexTorusHom_of_graph
    (s : (κ → ℝ) ⧸ intVectors κ →+ (κ' → ℝ) ⧸ intVectors κ')
    (lines : ∀ w : κ' → ℝ,
      (∀ F χ, ∀ f ∈ thetaFunctions (fromBlocks j 0 0 j') F χ,
        (∀ z : κ ⊕ κ' → ℝ, s ↑(z ∘ Sum.inl) = ↑(z ∘ Sum.inr) → f z = 0) →
          ∀ t : ℝ, f (0 ⊕ᵥ t • w) = 0) →
      w = 0) :
    ∃ φ : Matrix κ' κ ℤ, IsComplexTorusHom j j' φ ∧ ∀ x : κ → ℝ, s x = ↑(φ.map (↑) *ᵥ x) := by
  -- The closure `Z` of the graph `Γ` in all types is cut out by theta functions. So it is the
  -- kernel of a holomorphic map `(x, y) ↦ A x + B y`.
  classical
  let proj {μ : Type} (i : μ → κ ⊕ κ') :=
    (QuotientAddGroup.mk' (intVectors μ)).comp (LinearMap.funLeft ℝ ℝ i).toAddMonoidHom
  let Γ := (s.comp (proj .inl)).eqLocus (proj .inr)
  let Z := ⨅ F, boundedDegreeZariskiClosure (fromBlocks j 0 0 j') F Γ
  obtain ⟨m, ψ, j₀, eq, hψ, -⟩ := exists_eq_torusKer_of_boundedDegreeZariskiClosure_le (Γ := Z)
    (iInf_mono fun F => boundedDegreeZariskiClosure_le_of_le (iInf_le _ F))
  obtain ⟨A, B, rfl⟩ : ∃ A B, ψ = fromCols A B := ⟨_, _, (fromCols_toCols ψ).symm⟩
  have ⟨hA, hB⟩ : IsComplexTorusHom j j₀ A ∧ IsComplexTorusHom j' j₀ B := by
    simpa [IsComplexTorusHom, fromCols_map, fromCols_mul_fromBlocks, fromCols_ext_iff] using hψ
  have mem_iff (x y) : x ⊕ᵥ y ∈ Z ↔ A.map (↑) *ᵥ x + B.map (↑) *ᵥ y ∈ intVectors _ := by
    simpa [fromCols_map] using! SetLike.ext_iff.1 eq (x ⊕ᵥ y)
  have relation {x : κ → ℝ} {y : κ' → ℝ} (image : s x = y) :
      A.map (↑) *ᵥ x + B.map (↑) *ᵥ y ∈ intVectors _ :=
    (mem_iff x y).1 (mem_iInf.2 fun _ => le_boundedDegreeZariskiClosure image)
  -- It contains no vertical line. Hence `B` is injective, with a left inverse `C / k`.
  have injective : Injective (B.map ((↑) : ℤ → ℝ)).mulVec := by
    refine (injective_iff_map_eq_zero (mulVecLin _)).2 fun w (kills : _ *ᵥ w = 0) =>
      lines w fun F χ f hf zero t => mem_iInf.1 ((mem_iff 0 (t • w)).2 ?_) F χ f hf zero
    simp [mulVec_smul, kills, -AddMonoidHom.mem_range]
  obtain ⟨k, _, C, inverse : C * B = k • 1⟩ := exists_mul_eq_smul_one_of_injective injective
  -- If `y` is an image of `x`, then `k y` differs from `-C A x` by a period.
  have multiple (x : κ → ℝ) : s ↑(k • x) = ↑((-(C * A)).map (↑) *ᵥ x) := by
    obtain ⟨y, image⟩ := mk_surjective (s x)
    rw [mk_nsmul, map_nsmul, ← image, ← mk_nsmul, eq_iff_sub_mem]
    simpa [mulVec_add, Matrix.map_neg, neg_mulVec, ← map_mul_intCast, inverse, Matrix.map_natCast,
      add_comm] using! mulVec_mem_intVectors C (relation image.symm)
  -- So `s` is induced by `Φ = -C A / k`. This matrix preserves the periods, so it is integral.
  let Φ := (k : ℝ)⁻¹ • (-(C * A)).map ((↑) : ℤ → ℝ)
  have graph : ∀ x : κ → ℝ, s x = ↑(Φ *ᵥ x) := (nsmul_surjective k).forall.2 fun x => by
    rw [multiple, smul_mulVec, mulVec_smul, ← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ (NeZero.ne _)]
  obtain ⟨φ, φ_eq : φ.map (↑) = Φ⟩ := exists_intCast_eq_of_mulVec_mem_intVectors fun l hl => by
    rw [← eq_zero_iff, ← graph, (eq_zero_iff l).2 hl, map_zero]
  rw [← φ_eq] at graph
  -- The vector `A x + B φ x` is always a period, so `B φ = -A` is holomorphic. Cancel `B`.
  have sum : (A.map (↑) + (B * φ).map (↑) : Matrix _ _ ℝ) = 0 :=
    eq_zero_of_forall_mulVec_mem_intVectors fun x => by
      simpa only [add_mulVec, map_mul_intCast, mulVec_mulVec] using relation (graph x)
  exact ⟨φ, hB.of_mul_left injective
    (by simpa [IsComplexTorusHom, eq_neg_of_add_eq_zero_right sum] using hA), graph⟩
