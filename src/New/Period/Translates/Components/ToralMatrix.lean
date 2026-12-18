import New.Period.Translates.Components.Local
import New.Period.GaloisImage.ShortGrading.NonzeroDegreeIdeal

/-!
# Matrices made from a torus

The two translates lemma needs a Hodge class at the lift `x`, its *mark* (`ToralMark`). Such
classes are made from a rational torus that fixes `x`, as the endomorphisms of a CM elliptic curve
come from its field. `D` is a semisimple Lie algebra `𝔤` on `ℤⁿ` with a hermitian symmetric domain,
`𝔷 ⊆ 𝔤` the Lie algebra of the torus, and `F` a totally real field. A
matrix on `𝔤_ℂ` over `F` is *toral* at `x` (`IsToral`) if it commutes with all automorphisms that
fix the stabiliser `𝔰 ⊇ 𝔷` of `x`, the rational vectors that commute with `x`. Examples come from a
*grading* `ρ ∈ 𝔷_ℂ`, a vector with `ad ρ` diagonalisable and integer eigenvalues (*degrees*). Take
for `F` the totally real subfield of a CM field `K` that splits the torus. Then the values of the
cocharacter at the `u ∈ K` with `|u| = 1` are toral, and so are projections onto symmetric sums of
degrees, such as those divisible by a given integer.

Main result (`IsToral.exists_isToral_conj`): each *marking*, the automorphism of `𝔤 ⊗ 𝔸_f` that
relates the level structures at `x` and at a Galois conjugate `x'`, conjugates a toral matrix `A` at
all primes to one toral matrix at `x'`. The reason is that the `l`-adic parts of a marking restrict
on `𝔰` to one rational map, and `g A g⁻¹` for toral `A` depends only on `g|𝔰`. The file `Mark`
deduces that such matrices are absolute Hodge classes, in an `l`-adic sense.
-/

open ConjAct Matrix Matrix.GeneralLinearGroup Submodule

namespace HermitianDatum

variable {n c m : ℕ} {D : HermitianDatum n} {𝔷 : Submodule ℚ (Fin n → ℚ)}
  {x : Fin n → ℝ} {F : IntermediateField ℚ ℂ} {A B : Matrix (Fin n) (Fin n) ℂ} {ρ : Fin n → ℂ}
  {φ : ℂ ≃+* ℂ}

variable (D x F A) in
/-- The matrix `A` on `𝔤_ℂ` is *toral* at the point `x`: it has its entries in the subfield `F` of
`ℂ` and commutes with each automorphism of the Lie algebra that fixes the stabiliser `𝔰` of `x`
pointwise. So `g A g⁻¹` depends only on the restriction of the automorphism `g` to `𝔰`. An example
is a polynomial over `F` in the `ad a`, for `a` in a rational torus that fixes `x`. In use `F` is
the field `X.F` of an extension of scalars. -/
structure IsToral : Prop where
  /-- We have `g A g⁻¹ = A` for the automorphisms `g` of `𝔤_ℂ` that fix `𝔰_ℂ` pointwise. -/
  conj_eq_self : ∀ g ∈ D.autGroup ℂ, (∀ a ∈ (D.stabilizer x).complexSpan, g.1 *ᵥ a = a) →
    toConjAct g • A = A
  /-- The automorphisms of `ℂ` over `F` fix it; that is, its entries lie in `F` (`IsToral.mem`). -/
  map_eq : ∀ φ : ℂ ≃+* ℂ, (∀ z ∈ F, φ z = z) → A.map φ = A

namespace IsToral

variable (hA : D.IsToral x F A)
include hA

/-- A toral matrix has its entries in `F`, as each automorphism of `ℂ` over `F` fixes them. -/
theorem mem (i j) : A i j ∈ F :=
  F.mem_of_forall_ringEquiv_eq fun φ fixes ↦ congr($(hA.map_eq φ fixes) i j)

/-- The product of two toral matrices is toral. -/
theorem mul (hB : D.IsToral x F B) : D.IsToral x F (A * B) where
  conj_eq_self g hg fixes := by
    rw [smul_mul', hA.conj_eq_self g hg fixes, hB.conj_eq_self g hg fixes]
  map_eq φ fixes := by rw [Matrix.map_mul, hA.map_eq φ fixes, hB.map_eq φ fixes]

/-- The conjugate of a toral matrix by an automorphism `g` depends only on the restriction of `g`
to the stabiliser of `x`. -/
theorem conj_eq {g g'} (hg : g ∈ D.autGroup ℂ) (hg' : g' ∈ D.autGroup ℂ)
    (agree : ∀ a ∈ (D.stabilizer x).complexSpan, g.1 *ᵥ a = g'.1 *ᵥ a) :
    toConjAct g • A = toConjAct g' • A := by
  -- The quotient `g'⁻¹ g` fixes the stabiliser.
  rw [← inv_smul_eq_iff, ← mul_smul]
  exact hA.conj_eq_self (g'⁻¹ * g) (mul_mem (inv_mem hg') hg) fun a ha ↦ by
    rw [Units.val_mul, ← mulVec_mulVec, agree a ha, inv_mulVec_mulVec]

/-- If `A` is toral at `x`, then `ad x` commutes with `φ (A)` for each automorphism `φ` of `ℂ`. -/
theorem commute_ad_map (φ : ℂ ≃+* ℂ) : Commute (D.ad ℂ ((↑) ∘ x)) (A.map φ) := by
  -- The conjugate `h = φ⁻¹ x` commutes with the stabiliser, a rational space. So the automorphisms
  -- `exp (t ad h)` fix the stabiliser and commute with `A`.
  let h := φ.symm ∘ (↑) ∘ x
  have central : h ∈ (D.stabilizer x).complexSpan.centralizer := by
    rw [D.centralizer_piBaseChange]
    exact ringEquiv_comp_mem_complexSpan
      (ofReal_mem_piBaseChange_iff.2 (le_stabilizer_iff.1 le_rfl)) _
  have flow (t : ℂ) : Commute (NormedSpace.exp (t • D.ad ℂ h)) A := by
    have aut := D.isAutomorphism_innerAut (t • h)
    rw [← map_smul]
    exact aut.isUnit.unit.mul_inv_eq_iff_eq_mul.1 <| hA.conj_eq_self aut.isUnit.unit aut.isHom
      fun a ha ↦ D.innerAut_mulVec_of_commute (by rw [smul_lie, central a ha, smul_zero])
  -- Differentiate at `t = 0`, and apply `φ`.
  have lie : Commute (D.ad ℂ h) A := by
    open scoped Matrix.Norms.Operator in
    have velocity : HasDerivAt (fun t : ℂ ↦ NormedSpace.exp (t • D.ad ℂ h)) (D.ad ℂ h) 0 := by
      simpa using! hasDerivAt_exp_smul_const (𝕂 := ℂ) (D.ad ℂ h) 0
    exact (velocity.mul_const A).unique (funext (flow · |>.eq) ▸ velocity.const_mul A)
  rw [show ((↑) ∘ x : _ → ℂ) = φ.toRingHom ∘ h from funext (by simp [h]), ← D.map_ad]
  exact lie.map φ.toRingHom.mapMatrix

/-- **Markings carry toral matrices to toral matrices.** Let `A` be toral at `x` (`IsToral`). In a
tower `T` of models let the automorphism `ψ` of `ℂ` take `x` to `x'`, and let the adelic
automorphism `u` be its action on level structures (`Marking`). Then some conjugate `A' = g A g⁻¹`
by an automorphism of `𝔤_ℂ` is toral at `x'`, and `φ(A') = u φ(A) u⁻¹` at all places `v`, for all
automorphisms `φ` of `ℂ`. -/
theorem exists_isToral_conj {T : D.CongruenceTower} {ψ x' u} (marking : T.Marking ψ x x' u) :
    ∃ g ∈ D.autGroup ℂ, D.IsToral x' F (toConjAct g • A) ∧
      ∀ (l : ℕ) [Fact l.Prime] (v : PadicPlace l) (φ : ℂ ≃+* ℂ),
        (toConjAct g • A).map φ = toConjAct (v.actionAt u) • A.map φ := by
  -- Let `g f` be the image of `u` under a ring map `f : 𝔸_f → ℂ`. All `g f` agree on the
  -- stabiliser of `x`, so they conjugate `A` to one matrix `A'`.
  let g (f : FiniteAdele →+* ℂ) := u.1.map f
  have aut (f) : g f ∈ D.autGroup ℂ := u.2.1.map f
  let f₀ := (Classical.arbitrary (PadicPlace 2)).ofPadic.comp (FiniteAdele.component 2)
  let A' := toConjAct (g f₀) • A
  have same (f) : A' = toConjAct (g f) • A :=
    hA.conj_eq (aut f₀) (aut f) fun _ ↦ marking.map_mulVec_eq _ _
  -- The automorphisms of `ℂ` permute the `f`.
  have image (f) (φ : ℂ ≃+* ℂ) : A'.map φ = toConjAct (g f) • A.map φ := by
    obtain ⟨f, rfl⟩ : ∃ f', φ.toRingHom.comp f' = f :=
      ⟨φ.symm.toRingHom.comp f, RingHom.ext fun _ ↦ φ.apply_symm_apply _⟩
    rw [same f, units_smul_def, Matrix.map_mul, Matrix.map_mul]
    rfl
  -- If `k` fixes the stabiliser of `x'`, then `k (g f₀)` and `g f₀` agree on that of `x`.
  have fixed (k) (hk : k ∈ D.autGroup ℂ)
      (fixes : ∀ a ∈ (D.stabilizer x').complexSpan, k.1 *ᵥ a = a) : toConjAct k • A' = A' := by
    rw [← mul_smul, ← map_mul]
    refine hA.conj_eq (mul_mem hk (aut f₀)) (aut f₀) fun a ha ↦ ?_
    rw [Units.val_mul, ← mulVec_mulVec]
    exact fixes _ ((marking.isAdelicImage_stabilizer.smul_piBaseChange f₀).le ⟨a, ha, rfl⟩)
  refine ⟨g f₀, aut f₀, ⟨fixed, fun φ fixes ↦ ?_⟩, fun l _ v φ ↦ ?_⟩
  · rw [image f₀, hA.map_eq φ fixes]
  · exact image (v.ofPadic.comp (FiniteAdele.component l)) φ

end IsToral

namespace IsTorusAt

/-- The splitting field of a torus that fixes a point consists of CM numbers (a number field of such
numbers is totally real or a CM field). For it is generated by the coordinates of the gradings
in `𝔷_ℂ`, all of whose conjugates are purely imaginary. -/
theorem splittingField_le_cmNumbers (torus : D.IsTorusAt 𝔷 x) :
    D.splittingField 𝔷 ≤ Complex.cmNumbers :=
  splittingField_le_iff.2 fun _ hν i ↦
    (torus.isTotallyImaginary_of_mem_cocharacters hν i).mem_cmNumbers

variable (torus : D.IsTorusAt 𝔷 x) (mem : ρ ∈ 𝔷.complexSpan) (graded : D.IsBoundedGrading c ρ)
  {K : IntermediateField ℚ ℂ} (cm : K ≤ Complex.cmNumbers) (split : D.splittingField 𝔷 ≤ K)
include torus mem graded split

include cm in
/-- Let the CM field `K` contain the splitting field of the torus. An automorphism of `ℂ` over the
totally real subfield of `K` fixes `K` and the grading `ρ ∈ 𝔷_ℂ`, or acts on `K` as complex
conjugation and negates `ρ`. -/
theorem comp_eq_or_eq_neg (fixes : ∀ z ∈ K ⊓ Complex.totallyReal, φ z = z) :
    (∀ z ∈ K, φ z = z) ∧ φ ∘ ρ = ρ ∨ (∀ z ∈ K, φ z = star z) ∧ φ ∘ ρ = -ρ := by
  -- The coordinates of `ρ` lie in `K` and are purely imaginary.
  have hρ := graded.mem_cocharacters mem
  have coordinate (i) : ρ i ∈ K := split (apply_mem_splittingField hρ i)
  obtain eq | eq := Complex.eq_or_eq_star cm fixes
  · exact .inl ⟨eq, funext fun i ↦ eq _ (coordinate i)⟩
  · refine .inr ⟨eq, ?_⟩
    calc φ ∘ ρ = star ρ := funext fun i ↦ eq _ (coordinate i)
      _ = -ρ := torus.star_eq_neg hρ

include cm in
/-- Let the CM field `K` contain the splitting field of the torus
`𝔷`, and let `ρ ∈ 𝔷_ℂ` be a grading. For `u ∈ K` of absolute value one, the automorphism `u ^ ρ`,
which multiplies the part of degree `k` by `u ^ k`, is toral over the totally real subfield of `K`:
it is defined there, and commutes with the automorphisms that fix `ρ`. -/
theorem isToral_gradingCocharacter {u : ℂˣ} (u_mem : u.1 ∈ K) (unitary : ‖u.1‖ = 1) :
    D.IsToral x (K ⊓ Complex.totallyReal) (D.gradingCocharacter ρ u).1 where
  conj_eq_self g hg fixes := by
    have same : g * D.gradingCocharacter ρ u * g⁻¹ = D.gradingCocharacter ρ u := by
      rw [D.conj_gradingCocharacter graded hg, fixes ρ (piBaseChange_mono torus.le_stabilizer mem)]
    exact congr(($same).1)
  map_eq φ fixes := by
    refine congrArg Units.val ((graded.map_gradingCocharacter φ.toRingHom u).trans ?_)
    change D.gradingCocharacter (φ ∘ ρ) (u.map φ.toMonoidHom) = _
    obtain ⟨eq, same⟩ | ⟨eq, neg⟩ := torus.comp_eq_or_eq_neg mem graded cm split fixes
    · rw [same, show u.map φ.toMonoidHom = u from Units.ext (eq u u_mem)]
    · rw [neg, D.gradingCocharacter_neg graded, show u.map φ.toMonoidHom = u⁻¹ from
        Units.ext (by simp [eq u u_mem, Complex.inv_eq_conj unitary]), inv_inv]

omit graded in
/-- Let `m ρ ∈ 𝔷_ℂ` be a grading, where `m > 0`, and let `V` attach a subspace to each vector
of `𝔤_ℂ`.
Let `g (V ρ) = V (g ρ)` for all automorphisms `g` of `𝔤_ℂ` and of `ℂ`, and let `V (-ρ) = V ρ`. Then
the Killing projection onto `V ρ` is toral over the totally real subfield of each field `K` that
splits the torus. -/
theorem isToral_proj {V : (Fin n → ℂ) → Submodule ℂ (Fin n → ℂ)}
    (graded : D.IsBoundedGrading c (m • ρ)) (pos : 0 < m)
    (map : ∀ g ∈ D.autGroup ℂ, (V ρ).map g.1.mulVecLin = V (g.1 *ᵥ ρ))
    (comp : ∀ φ : ℂ ≃+* ℂ, letI := φ.toRingHom.toAlgebra; (V ρ).piBaseChange ℂ = V (φ ∘ ρ))
    (neg : V (-ρ) = V ρ) : D.IsToral x (K ⊓ Complex.totallyReal) (D.proj (V ρ)) where
  conj_eq_self g hg fixes := by
    -- The map `g` carries the projection onto `V ρ` to that onto `V (g ρ)`, and `g ρ = ρ`.
    rw [D.conj_proj hg, map g hg, fixes ρ (piBaseChange_mono torus.le_stabilizer mem)]
  map_eq φ fixes := by
    -- The splitting field is a CM field, and `φ` acts on it trivially or by complex conjugation.
    let := φ.toRingHom.toAlgebra
    have same : V (φ ∘ ρ) = V ρ := by
      have cancel {ρ'} (eq : φ ∘ (m • ρ) = m • ρ') : φ ∘ ρ = ρ' :=
        funext fun i ↦ by simpa [pos.ne'] using congrFun eq i
      obtain ⟨-, fixed⟩ | ⟨-, negated⟩ :=
        torus.comp_eq_or_eq_neg (nsmul_mem mem m) graded torus.splittingField_le_cmNumbers le_rfl
          fun z hz ↦ fixes z ⟨split hz.1, hz.2⟩
      · rw [cancel fixed]
      · rw [cancel (negated.trans (smul_neg ..).symm), neg]
    calc (D.proj (V ρ)).map φ = D.proj ((V ρ).piBaseChange ℂ) := D.map_proj _ ℂ
      _ = D.proj (V ρ) := by rw [comp φ, same]

variable (m) in
/-- Let `ρ ∈ 𝔷_ℂ` be a grading. The Killing projection onto the sum of the eigenspaces of `ad ρ`
with degree divisible by `m` is
toral over the totally real subfield of each field `K` that splits the torus. -/
theorem isToral_proj_multipleDegrees :
    D.IsToral x (K ⊓ Complex.totallyReal) (D.proj (D.multipleDegrees m ρ)) :=
  torus.isToral_proj mem split (V := D.multipleDegrees m) (by rwa [one_smul]) one_pos
    (fun _ ↦ D.map_degrees) (fun φ ↦ letI := φ.toRingHom.toAlgebra; D.piBaseChange_degrees ℂ)
    (D.degrees_neg (by simp))

omit graded in
/-- Let the torus `𝔷` fix `x`, let `ρ ∈ 𝔷_ℂ`, and let `m ρ` be a grading, where `m > 0`. The
eigenspaces of `ad ρ` for the integers span a subalgebra, and those for the nonzero integers
generate an ideal in it (`nonzeroDegreeIdeal`). The Killing projection onto this ideal is toral at
`x` over the totally real numbers in `K`, for each field `K`, CM or not, that contains the splitting
field of `𝔷`. -/
theorem isToral_proj_nonzeroDegreeIdeal (graded : D.IsBoundedGrading c (m • ρ))
    (pos : 0 < m := by positivity) :
    D.IsToral x (K ⊓ Complex.totallyReal) (D.proj (D.nonzeroDegreeIdeal ρ)) := by
  refine torus.isToral_proj mem split (V := D.nonzeroDegreeIdeal) graded pos
    (map := fun _ ↦ D.map_nonzeroDegreeIdeal) (comp := fun φ ↦ ?_) (neg := ?_)
  · -- Base change along `φ` takes the degrees of `ρ` to those of `φ ρ`, and respects brackets.
    simp [LieLattice.nonzeroDegreeIdeal, D.piBaseChange_adLieSpan, D.piBaseChange_degrees,
      RingHom.algebraMap_toAlgebra]
  · -- The sets `ℤ` and `ℤ ∖ {0}` of degrees are symmetric, so give the same sums for `-ρ` and `ρ`.
    simp [LieLattice.nonzeroDegreeIdeal, D.degrees_neg]

end IsTorusAt

end HermitianDatum
