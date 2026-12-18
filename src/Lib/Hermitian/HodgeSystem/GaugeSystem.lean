import Lib.Hermitian.HodgeSystem.Basic

/-!
# The theorem of the fixed part for pure and mixed variations

This file proves that the derivative of a pure or mixed variation of Hodge structure lies in the
augmentation ideal of its monodromy, in the mixed case under a rigidity hypothesis on the extension
classes. The base is a finite unramified cover of a hypersurface
complement in `ℂ^σ`, and `Y` a connected covering of it with group `G`. A *Hodge local system*
models a pure variation in a flat basis: an integral representation of `G` with the Hodge metric
`H x`, `x ∈ Y`, and a bounded skew operator `K x` with `dH(w) = H dK(√-1 w)`. A *gauge system*
models a mixed one: a monodromy `π`, the graded pure system, and matrices `U x` that split the
weight filtration. Here `dU = θ(A) U`, where the one-form `A` is the differential of the extension
classes and the linear map `θ` lets its values act by raising the weight. In this file the weight
is minus the Hodge weight.

Main result (`GaugeSystem.variation_mem_span`): if `A` has no nonzero exact quotient
(`IsRigidForm`), then the infinitesimal variation `U⁻¹ (θ(A) + dK) U` lies in the span of the
`π γ - 1`. It kills each invariant vector `v`: by induction on the weight `θ(A) U v = 0`, so
`U v` is constant, and `dK U v = 0` by Liouville's theorem. So it commutes with all maps of gauge
systems. Apply this to a map `Φ` on matrices with that span as kernel (`exists_kernel_eq_span`), at
the matrix `1`, whose image is invariant. Used in `HodgeSystem.FixedPart` and
`Lib.MixedDomain.Monodromy.FixedPart`.
-/

open Matrix MonoidHom Set Submodule SeveralVariables
open Complex (I)
open scoped Kronecker Matrix.Norms.Operator

noncomputable section

namespace UniversalCover

variable {σ : Type} [Fintype σ] {p : UniversalCover σ} {G : Subgroup (deck p)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Invariant vectors of a Hodge local system -/

namespace HodgeLocalSystem

variable (R : p.HodgeLocalSystem G ι) [G.FiniteIndex] {v : ι → ℝ} (fixed : ∀ γ, R.ρ γ *ᵥ v = v)

include fixed in
/-- **Theorem of the fixed part.** The derivatives of `K`, twice the infinitesimal Weil operator,
kill each vector that the monodromy fixes; classically, its Hodge components are flat. -/
theorem fderiv_K_mulVec_of_invariant (y w) : p.fderiv ℝ R.K y w *ᵥ v = 0 := by
  obtain rfl | ne := eq_or_ne v 0
  · simp
  have near (y) := Filter.eventually_of_mem (p.sheet_source_mem_nhds y) (R.isHodgeMetricAt y)
  let N := (R.normSq · v)
  have invariant (γ : G) (y) : N (γ • y) = N y := by
    simpa only [fixed] using R.dotProduct_H_smul γ y v v
  have pos (y) : 0 < N y := (R.posDef y).dotProduct_mulVec_pos ne
  -- The function `N ^ (-ε)` is invariant, analytic, positive and plurisuperharmonic, so it is
  -- constant.
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt one_pos (R.k : ℝ)
  have power : ∀ y y', N y ^ (-ε) = N y' ^ (-ε) := eq_of_leviFormDiag_nonpos (G := G)
    (fun y => (near y).self_of_nhds.analyticAt_rpow ne _) (by simp [invariant])
    (fun y w => IsHodgeMetricAt.leviFormDiag_rpow_nonpos (near y) w ne hε.le (by linarith))
    fun y => Real.rpow_nonneg (pos y).le _
  have const (x) : v ⬝ᵥ R.H x *ᵥ v = N y :=
    Real.rpow_left_injOn (neg_ne_zero.2 hε.ne') (pos x).le (pos y).le (power x y)
  -- Hence the Levi form of `N` vanishes, and it is a sum of two squared lengths.
  let a (w) := p.fderiv ℝ R.K y w *ᵥ v
  have squares : 0 = R.normSq y (a (I • w)) + R.normSq y (a w) := by
    simpa [const, -mulVec_mulVec] using!
      IsHodgeMetricAt.leviFormDiag_normSq_eq_sum_sq (near y) v w
  exact R.normSq_eq_zero.1
    ((add_eq_zero_iff_of_nonneg (R.normSq_nonneg ..) (R.normSq_nonneg ..)).1 squares.symm).2

include fixed in
/-- If the monodromy fixes `v`, then `H x v`, the linear form of pairing with `v` in the metric at
`x`, does not depend on `x`: its derivative `H dK v` is zero. -/
theorem H_mulVec_eq_of_invariant (x x' : p.Y) : R.H x *ᵥ v = R.H x' *ᵥ v := by
  have zero (y w) : p.fderiv ℝ R.H y w *ᵥ v = 0 := by
    have equation : p.fderiv ℝ R.H y w = R.H y * p.fderiv ℝ R.K y (I • w) := by
      simpa using! (R.isHodgeMetricAt y _ (p.mem_sheet_source y)).fderiv_eq w
    rw [equation, ← mulVec_mulVec, R.fderiv_K_mulVec_of_invariant fixed, mulVec_zero]
  exact (forall_map_eq_iff R.analytic_H ((mulVecBilin ℝ ℝ).flip v)).2 zero x x'

variable {R} in
/-- A morphism of the underlying local systems is compatible with the operators `(H x)⁻¹ H y` that
compare the Hodge metrics at two points. Let the matrix `L` intertwine the monodromies of two Hodge
local systems, with metrics `H` and `H'`. If `H x d = H y t`, then `H' x (L d) = H' y (L t)`. -/
theorem H_mulVec_eq_of_intertwines {R' : p.HodgeLocalSystem G κ} {L : Matrix κ ι ℝ}
    (hL : ∀ γ, R'.ρ γ * L = L * R.ρ γ) {x y d t}
    (eq : R.H x *ᵥ d = R.H y *ᵥ t) : R'.H x *ᵥ L *ᵥ d = R'.H y *ᵥ L *ᵥ t := by
  -- As `L` is an invariant vector of `R.hom R'`, the matrix `M = H' L H⁻¹` is constant.
  let M (x) := R'.H x * L * (R.H x)⁻¹
  have constant : M x = M y := by
    simpa [hom, kronecker_mulVec_vec, vec_inj, (R.posDef _).inv.isHermitian.isSymm.eq] using
      (R.hom R').H_mulVec_eq_of_invariant (fun γ => onMatrices_mulVec_vec_of_mul_eq (hL γ)) x y
  have factor (x a) : R'.H x *ᵥ L *ᵥ a = M x *ᵥ R.H x *ᵥ a := by simp [M, Matrix.mul_assoc]
  rw [factor, factor, constant, eq]

end HodgeLocalSystem

/-! ### Gauge systems

The group `G` acts on a real vector space `V` by the maps `Λ γ`. -/

variable {V : Type} [AddCommGroup V] [Module ℝ V] {Λ : G → V → V}
  {A : p.Y → (σ → ℂ) → (σ → ℂ) → V}

variable (Λ A) in
/-- Let `A x b c` be a vector of `V` that depends on a point `x` and two tangent vectors `b`, `c`;
it gives the one-form `w ↦ A x w (i w)`. The form `A` is *rigid* if its image in a Hodge local
system can be exact only by being zero. Precisely, let the linear map `L` intertwine the action `Λ`
with the monodromy of a Hodge local system `R`, and let `u` be a real analytic equivariant section
of `R` with `du(w) = L A x w (i w)`. Then `L A x b c = 0` for all `x`, `b`, `c`. The model is
`dv(b) + dt(c)` for the fibre coordinates `v` and `t` of a mixed period map; the simplest example is
`A = 0`. -/
def IsRigidForm : Prop :=
  ∀ ⦃κ : Type⦄ [Fintype κ] [DecidableEq κ] (R : p.HodgeLocalSystem G κ)
    (L : V →ₗ[ℝ] κ → ℝ) (u : p.Y → κ → ℝ)
    (_intertwines : ∀ γ b, R.ρ γ *ᵥ L b = L (Λ γ b))
    (_analytic : p.Analytic ℝ u)
    (_equivariant : ∀ γ x, u (γ • x) = R.ρ γ *ᵥ u x)
    (_primitive : ∀ x w, p.fderiv ℝ u x w = L (A x w (I • w))),
    ∀ x b c, L (A x b c) = 0

variable (Λ A) in
/-- A *gauge system*: an integral representation `π` of `G` with invertible matrices `U x`, the
*gauge*, that intertwine it with a graded Hodge local system `gr`. The gauge satisfies
`dU(w) = θ(A x w (i w)) U`, where the values of `A` lie in `V` and act through `θ` by raising the
weight.
The model is a variation of mixed Hodge structure in a flat basis over `Y`, with `U` given by a
splitting of the weight filtration; the pure case is `U = 1`, `θ = 0` (`ofHodge`). -/
structure GaugeSystem (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- The associated graded Hodge local system. -/
  gr : p.HodgeLocalSystem G ι
  /-- The monodromy representation. -/
  π : G →* Matrix ι ι ℝ
  /-- The action of the vectors of `V` on the graded system. -/
  θ : V →ₗ[ℝ] Matrix ι ι ℝ
  /-- The weight of a basis vector; in the model, minus its Hodge weight. -/
  degree : ι → ℤ
  /-- The gauge, a matrix from the flat basis to the basis of the graded system. -/
  U : p.Y → Matrix ι ι ℝ
  /-- The monodromy matrices have integer entries. -/
  integral : ∀ γ i j, π γ i j ∈ (Int.castRingHom ℝ).range
  /-- The map `θ` is equivariant for the action `Λ` and the monodromy of the graded system. -/
  ρ_mul_θ : ∀ γ a, gr.ρ γ * θ a = θ (Λ γ a) * gr.ρ γ
  /-- The graded monodromy preserves the weight. -/
  degree_eq : ∀ γ i j, gr.ρ γ i j ≠ 0 → degree i = degree j
  /-- The action of `V` raises the weight. -/
  θ_eq_zero : ∀ a i j, degree i ≤ degree j → θ a i j = 0
  isUnit : ∀ x, IsUnit (U x)
  /-- The gauge is real analytic in the local coordinates of `Y`. -/
  analyticAt : p.Analytic ℝ U
  /-- The gauge intertwines the monodromy with the graded monodromy. -/
  U_smul : ∀ γ x, U (γ • x) * π γ = gr.ρ γ * U x
  /-- The differential equation `dU = θ(A) U`. -/
  fderiv_U : ∀ x w, p.fderiv ℝ U x w = θ (A x w (I • w)) * U x

namespace GaugeSystem

variable (S : GaugeSystem Λ A ι) (S' : GaugeSystem Λ A κ)

instance (x : p.Y) : Invertible (S.U x) := (S.isUnit x).invertible

/-- A Hodge local system is a gauge system with one weight and the gauge `1`. -/
@[simps gr π θ U]
def ofHodge (R : p.HodgeLocalSystem G ι) : GaugeSystem Λ A ι where
  gr := R
  π := R.ρ
  θ := 0
  degree := 0
  U := 1
  integral := R.integral
  ρ_mul_θ := by simp
  degree_eq := by simp
  θ_eq_zero := by simp
  isUnit := by simp
  analyticAt _ := analyticAt_const
  U_smul := by simp
  fderiv_U x w := by simp [RiemannDomain.fderiv, Function.comp_def]

/-- The gauge system of the linear maps from `S` to `S'`. The group acts by
`z ↦ π'(γ) z π(γ)⁻¹`, and the gauge is `z ↦ U' z U⁻¹`. -/
@[simps gr π θ U]
def hom : GaugeSystem Λ A (ι × κ) where
  gr := S.gr.hom S'.gr
  π := S.π.onMatrices S'.π
  θ := commutatorAction ∘ₗ S.θ.prod S'.θ
  degree i := S'.degree i.2 - S.degree i.1
  U x := (S.U x)⁻¹ᵀ ⊗ₖ S'.U x
  integral _ _ _ := mul_mem (S.integral ..) (S'.integral ..)
  ρ_mul_θ γ a := kronecker_mul_commutatorAction
    (SemiconjBy.units_inv_symm_left (a := S.gr.ρ.toHomUnits γ) (S.ρ_mul_θ γ a)) (S'.ρ_mul_θ γ a)
  degree_eq γ i j ne := by
    obtain ⟨left, right⟩ := mul_ne_zero_iff.1 ne
    rw [S.degree_eq _ _ _ left, S'.degree_eq _ _ _ right]
  θ_eq_zero a i j le := by
    have left (eq : i.2 = j.2) : S.θ a j.1 i.1 = 0 := S.θ_eq_zero _ _ _ (by grind)
    have right (eq : i.1 = j.1) : S'.θ a i.2 j.2 = 0 := S'.θ_eq_zero _ _ _ (by grind)
    simp +contextual [Matrix.one_apply, left, right]
  isUnit x :=
    ((isUnit_transpose _).2 (isUnit_nonsing_inv_iff.2 (S.isUnit x))).kronecker (S'.isUnit x)
  analyticAt x :=
    have inverse := (S.analyticAt x).matrix_inv (by simpa using S.isUnit x)
    inverse.matrix_transpose.matrix_kronecker (S'.analyticAt x)
  U_smul γ x := by
    have left : S.π γ⁻¹ * (S.U (γ • x))⁻¹ = (S.U x)⁻¹ * S.gr.ρ γ⁻¹ := by
      simpa [mul_assoc] using congr((S.U x)⁻¹ * $(S.U_smul γ⁻¹ (γ • x)) * (S.U (γ • x))⁻¹)
    simp [HodgeLocalSystem.hom, MonoidHom.onMatrices, ← mul_kronecker_mul, ← transpose_mul, left,
      S'.U_smul]
  fderiv_U x w := by
    have unit : IsUnit ((S.U ∘ p.sheet x) (p x)) := by simpa using S.isUnit x
    have inverse := (S.analyticAt x).matrix_inv unit
    refine (fderiv_kronecker inverse.matrix_transpose (S'.analyticAt x) w).trans ?_
    rw [fderiv_transpose inverse, fderiv_matrix_inv (S.analyticAt x) unit]
    erw [S.fderiv_U, S'.fderiv_U]
    simp [add_mul, ← mul_kronecker_mul, ← transpose_mul, mul_assoc]

/-- The `m`-th tensor power of the monodromy of a gauge system, twisted by a character `χ` with the
values `± 1`, is the monodromy of a gauge system. Its basis is indexed by a type `κ` in bijection
with the `m`-tuples of indices. -/
theorem exists_tensorPower (χ : G →* ℤˣ) (m : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (e : κ ≃ (Fin m → ι))
      (T : GaugeSystem Λ A κ), ∀ γ, T.π γ = (χ γ • (S.π γ).tensorPower _).submatrix e e := by
  induction m with
  | zero =>
    -- For the empty tensor power this is the system of rank one with the monodromy `χ`.
    exact ⟨Fin 0 → ι, _, _, .refl _, ofHodge (.ofSign _ χ), fun _ => rfl⟩
  | succ m ih =>
    -- The linear maps from the dual of `S` to a system `T` form the tensor product of `S` and `T`.
    obtain ⟨κ, _, _, e, T, π_eq⟩ := ih
    let dual := S.hom (ofHodge (.ofSign Unit 1))
    have tensor (γ i j k l) :
        (dual.hom T).π γ ((i, ()), k) ((j, ()), l) = S.π γ i j * T.π γ k l := by
      simp [dual, onMatrices]
    -- An index of `S` is put in front of an `m`-tuple.
    let cons := ((Equiv.prodPUnit ι).prodCongr e).trans (Fin.consEquiv fun _ => ι)
    refine ⟨_, _, _, cons, dual.hom T, fun γ => ext fun _ _ => (tensor ..).trans ?_⟩
    simp [cons, π_eq, piKronecker, Fin.prod_univ_succ, mul_smul_comm]

/-- The gauge system of square matrices, on which the monodromy acts from the left. -/
abbrev matrices : GaugeSystem Λ A (ι × ι) := (ofHodge (.ofSign ι 1)).hom S

/-- **The augmentation ideal is the kernel of an equivariant map.** Let the monodromy of `S` act on
square matrices by multiplication from the left (`S.matrices`). There is an equivariant linear map
`Φ` from the matrices to a gauge system `T` whose kernel is the real span of the `π γ - 1`. It
serves to recognise the members of this span. -/
theorem exists_kernel_eq_span :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (T : GaugeSystem Λ A κ)
      (Φ : Matrix κ (ι × ι) ℝ), (∀ m, Φ *ᵥ vec m = 0 ↔ m ∈ span ℝ (range (S.π · - 1))) ∧
        ∀ γ, T.π γ * Φ = Φ * S.matrices.π γ := by
  -- The images of the vectors `d δ = π δ - 1` are integral and lie in their span.
  let d (δ) := vec (S.π δ - 1)
  have image (γ δ) : S.matrices.π γ *ᵥ d δ = vec (S.π (γ * δ) - S.π γ) := by
    simp [d, onMatrices, kronecker_mulVec_vec, mul_sub, -vec_sub]
  have mem_iff (m) : vec m ∈ span ℝ (range d) ↔ m ∈ span ℝ (range (S.π · - 1)) := by
    simp [d, ← range_comp', ← apply_mem_span_image_iff_mem_span (vecEquiv ι ℝ).injective]
  have integral (γ δ i) : (S.matrices.π γ *ᵥ d δ) i ∈ (Int.castRingHom ℝ).range :=
    image γ δ ▸ sub_mem (S.integral ..) (S.integral ..)
  have stable (γ δ) : S.matrices.π γ *ᵥ d δ ∈ span ℝ (range d) := by
    rw [image, mem_iff, ← sub_sub_sub_cancel_right _ _ 1]
    exact sub_mem (subset_span ⟨_, rfl⟩) (subset_span ⟨_, rfl⟩)
  -- By Chevalley's lemma the span is the kernel of an equivariant map `Ψ` to a tensor power `T`.
  obtain ⟨n, χ, Ψ, kernel, equivariant⟩ := exists_mulVec_eq_zero_iff_mem_span
    (forall_mem_range.2 <| integral ·) (forall_mem_range.2 <| stable ·)
  obtain ⟨κ, _, _, e, T, T_eq⟩ := S.matrices.exists_tensorPower χ n
  refine ⟨κ, _, _, T, Ψ.submatrix e id, fun m => ?_, fun γ => ?_⟩
  · simp [← mem_iff, ← kernel, funext_iff, e.surjective.forall, mulVec]
  · rw [T_eq, submatrix_mul_equiv, equivariant]
    rfl

/-- The *infinitesimal variation* `U⁻¹ (θ (A x b c) + dK a) U` of the mixed Hodge structure at `x`,
in the flat basis. The part `θ (A x b c)` is the derivative of the extension classes; the part
`dK a` is the derivative along `a` of the operator `K` of the graded pieces, classically twice the
infinitesimal Weil operator. -/
def variation (x : p.Y) (a b c : σ → ℂ) : Matrix ι ι ℝ :=
  (S.U x)⁻¹ * (S.θ (A x b c) + p.fderiv ℝ S.gr.K x a) * S.U x

/-- On linear maps `m` from `S` to `S'` the infinitesimal variation is `m ↦ z' m - m z`. -/
theorem variation_hom (x a b c) : (S.hom S').variation x a b c =
    commutatorAction (S.variation x a b c, S'.variation x a b c) := by
  -- The gauge intertwines the variation with `θ(A) + dK`, for `S`, for `S'`, and so for the maps.
  rw [variation, mul_assoc, inv_mul_eq_iff_eq_mul_of_invertible, hom_gr,
    HodgeLocalSystem.fderiv_hom_K, hom_θ, LinearMap.comp_apply, ← map_add]
  exact (kronecker_mul_commutatorAction (by simp [variation]) (by simp [variation, mul_assoc])).symm

variable (rigid : IsRigidForm Λ A)
include rigid

/-- **Flat sections are killed by the extension classes.** The differential `A` of the extension
classes acts on the sum `gr` of the graded pieces of the weight filtration by operators `θ(A)` that
raise the weight `degree`, which is minus the Hodge weight.
Let `u` be a real analytic equivariant section of `gr` with `du = θ(A) u`, such as
`U v` for an invariant vector `v`. If no nonzero image of `A` under a map of local systems is exact
(`IsRigidForm`), then `θ(A) u = 0`. -/
theorem θ_mulVec_eq_zero {u : p.Y → ι → ℝ} (analytic : p.Analytic ℝ u)
    (equivariant : ∀ γ y, u (γ • y) = S.gr.ρ γ *ᵥ u y)
    (deriv : ∀ y w, p.fderiv ℝ u y w = S.θ (A y w (I • w)) *ᵥ u y) (x b c) :
    S.θ (A x b c) *ᵥ u x = 0 := by
  -- Induct on the weight of a coordinate `i`, and let `E` project to that weight.
  ext i
  have weights : WellFounded (S.degree · < S.degree ·) :=
    wellFoundedOn_range.1 (finite_range S.degree).wellFoundedOn
  induction i using weights.induction generalizing x b c with | _ i lower
  let E : Matrix ι ι ℝ := diagonal fun j => if S.degree j = S.degree i then 1 else 0
  have commute (γ) : S.gr.ρ γ * E = E * S.gr.ρ γ := ext fun j l => by
    by_cases ne : S.gr.ρ γ j l = 0 <;> simp [E, ne, S.degree_eq γ j l]
  -- The coordinates of `u` of lower weight have the derivative zero, and `E θ(b)` reads only these.
  -- So the linear map `L b = E θ(b) u` does not depend on the point.
  have flat (l) (lt : S.degree l < S.degree i) : ∀ x y, u x l = u y l :=
    (forall_map_eq_iff analytic (.proj l)).2 fun x w => deriv x w ▸ lower l lt ..
  let L := (mulVecBilin ℝ ℝ).flip (u x) ∘ₗ .mulLeft ℝ E ∘ₗ S.θ
  have L_eq (y b) : L b = (E * S.θ b) *ᵥ u y := by
    refine funext fun j => Finset.sum_congr rfl fun l _ => ?_
    obtain lt | le := lt_or_ge (S.degree l) (S.degree i)
    · exact congrArg _ (flat l lt x y)
    · by_cases eq : S.degree j = S.degree i <;> simp [E, eq, S.θ_eq_zero b j l, le]
  -- It is a map of local systems, and `L A` has the equivariant primitive `E u`.
  have intertwines (γ b) : S.gr.ρ γ *ᵥ L b = L (Λ γ b) :=
    calc _ = (E * (S.gr.ρ γ * S.θ b)) *ᵥ u x := by
          rw [L_eq x, mulVec_mulVec, ← mul_assoc, commute, mul_assoc]
      _ = (E * S.θ (Λ γ b)) *ᵥ u (γ • x) := by simp [S.ρ_mul_θ, equivariant, mul_assoc]
      _ = _ := (L_eq ..).symm
  have primitive (y w) : p.fderiv ℝ (E.mulVecLin <| u ·) y w = L (A y w (I • w)) := by
    rw [analytic.fderiv_map, deriv, L_eq y, mulVecLin_apply, mulVec_mulVec]
  -- So `L A = 0` by rigidity.
  have zero : L (A x b c) = 0 := rigid S.gr L _ intertwines (analytic.map _)
    (by simp [equivariant, commute]) primitive ..
  simpa [L_eq x, E, mulVec_diagonal, ← mulVec_mulVec] using congrFun zero i

variable [G.FiniteIndex]

/-- If `A` is rigid (`IsRigidForm`) and `G` has finite index, the infinitesimal variation kills the
vectors that the monodromy fixes. -/
theorem variation_mulVec_of_invariant {v : ι → ℝ} (invariant : ∀ γ, S.π γ *ᵥ v = v) (x a b c) :
    S.variation x a b c *ᵥ v = 0 := by
  -- The section `u = U v` is equivariant with `du = θ(A) u`. So `θ(A)` kills it.
  let u (y) := S.U y *ᵥ v
  have analytic : p.Analytic ℝ u := fun y => (S.analyticAt y).mulVec analyticAt_const
  have equivariant (γ : G) (y) : u (γ • y) = S.gr.ρ γ *ᵥ u y := by
    rw [mulVec_mulVec, ← S.U_smul, ← mulVec_mulVec, invariant]
  have deriv (y w) := calc p.fderiv ℝ u y w
    _ = p.fderiv ℝ S.U y w *ᵥ v := S.analyticAt.fderiv_map ((mulVecBilin ℝ ℝ).flip v) y w
    _ = S.θ (A y w (I • w)) *ᵥ u y := by rw [S.fderiv_U, mulVec_mulVec]
  have killed := S.θ_mulVec_eq_zero rigid analytic equivariant deriv
  -- Hence it is constant, the graded monodromy fixes it, and `dK` kills it too.
  have constant : ∀ y y', u y = u y' :=
    (forall_eq_iff_fderiv_eq_zero analytic).2 (by simp [deriv, killed])
  have fixed (γ) : S.gr.ρ γ *ᵥ u x = u x := by rw [← equivariant, constant]
  simp [variation, ← mulVec_mulVec, add_mulVec, killed, S.gr.fderiv_K_mulVec_of_invariant fixed, u]

/-- **Theorem of the fixed part for a gauge system**, the model of a mixed variation of Hodge
structure: the derivative of the Hodge structure at `x`, in the flat basis (`variation`), lies in
the augmentation ideal of the monodromy, the real span of the `π γ - 1`. The hypothesis `rigid` says
that the derivative `A` of the extension classes has no nonzero exact quotient (`IsRigidForm`). -/
theorem variation_mem_span (x a b c) : S.variation x a b c ∈ span ℝ (range (S.π · - 1)) := by
  -- Let `Φ` be a map from the system `E` of matrices to `T` with this span as kernel. It is an
  -- invariant vector of `E.hom T`, where the variation is the commutator with those of `E` and `T`.
  obtain ⟨κ, _, _, T, Φ, kernel, intertwines⟩ := S.exists_kernel_eq_span
  let E := S.matrices
  have commutes : Φ * E.variation x a b c = T.variation x a b c * Φ := by
    simpa [E.variation_hom, add_mulVec, kronecker_mulVec_vec, ← vec_add, neg_add_eq_zero] using
      (E.hom T).variation_mulVec_of_invariant rigid
        (fun γ => onMatrices_mulVec_vec_of_mul_eq (intertwines γ)) x a b c
  -- On `E` the variation is multiplication from the left by that of `S`, and `Φ 1` is invariant.
  have invariant (γ) : T.π γ *ᵥ Φ *ᵥ vec 1 = Φ *ᵥ vec 1 := by
    rw [mulVec_mulVec, intertwines]
    simpa [onMatrices, ← mulVec_mulVec, kronecker_mulVec_vec, mulVec_sub, sub_eq_zero] using
      (kernel _).2 (subset_span ⟨γ, rfl⟩)
  rw [← kernel]
  calc Φ *ᵥ vec (S.variation x a b c) = Φ *ᵥ E.variation x a b c *ᵥ vec 1 := by
        rw [variation_hom]
        simp [variation, RiemannDomain.fderiv, Function.comp_def, kronecker_mulVec_vec]
    _ = T.variation x a b c *ᵥ Φ *ᵥ vec 1 := by rw [mulVec_mulVec, commutes, mulVec_mulVec]
    _ = 0 := T.variation_mulVec_of_invariant rigid invariant ..

end GaugeSystem

end UniversalCover
