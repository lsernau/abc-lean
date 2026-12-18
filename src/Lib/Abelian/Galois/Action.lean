import Lib.Abelian.Analytic.Uniformization
import Lib.Abelian.Galois.Zarhin
import Lib.Abelian.Theta.Chart

/-!
# The action of the automorphisms of `ℂ` on an abelian variety

This file describes the Galois action on an abelian variety `A` of dimension `g` over `K ⊆ ℂ` by
matrices. A basis of the period lattice identifies `A(ℂ)` with `ℝ^{2g}/ℤ^{2g}`, and the coordinates
of a morphism from `A` to projective space become theta functions
(`FiniteMorphismToProj.theta`). An automorphism `σ` of `ℂ` conjugates each homomorphism from a
principally polarised torus to `A(ℂ)` (`exists_isComplexTorusHom_conjugate`), because the morphism
commutes with `σ`. For `σ` over `K` the action on the torsion points is given by a matrix over `ℤ̂`,
and these matrices form the Galois representation `ρ` on the Tate module `lim A[N] = ℤ̂^{2g}`
(`tateRepresentation`). Last comes the field `K(A[N])` (`torsionField`), whose group
is the kernel of `ρ` modulo `N`; it is studied in `Lib.Abelian.Galois.TorsionField`.

A marking of `σ` from `τ` to `τ'` (`SiegelSpace.IsMarking`) is the matrix by which `σ` maps the
torsion points of the principally polarised torus of `τ` to those of its conjugate `τ'`.

Reference: Milne, *Abelian Varieties* (course notes, v2.0), 2008, I, Theorems 2.8, 2.9, 7.2 and
Remark 7.3.
-/

open Matrix ProfiniteInt AlgebraicGeometry

noncomputable section

namespace AbelianVariety

variable {K : Type} [Field K] {A : AbelianVariety K} (f : A.FiniteMorphismToProj)

/-! ### Torsion points in coordinates and the Zarhin model -/

section

variable [Algebra K ℂ] {N : ℕ} [NeZero N]

variable (N) in
/-- The `N`-torsion point with the real coordinates `a / N`, for an integer vector `a`. -/
def torsionPoint : (A.PeriodIndex → ℤ) →+ A.points (algebraMap K ℂ) :=
  A.expRealCoord.comp (.mk' (fun a ↦ (a · / N)) (by simp [add_div, Pi.add_def]))

/-- The points `a / N` and `b / N` are equal if and only if `a ≡ b` modulo `N`. -/
theorem torsionPoint_eq_iff {a b} :
    A.torsionPoint N a = A.torsionPoint N b ↔ ((↑) ∘ a : _ → ZMod N) = (↑) ∘ b := by
  rw [← div_sub_div_mem_intVectors_iff, ← A.ker_expRealCoord, AddMonoidHom.sub_mem_ker_iff]
  exact eq_comm

/-- The `N`-torsion points are the points with coordinates `a / N`, for integer vectors `a`. -/
theorem nsmul_eq_zero_iff_exists_eq_torsionPoint {P} : N • P = 0 ↔ ∃ a, P = A.torsionPoint N a := by
  refine ⟨fun killed ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := A.expRealCoord_surjective P
    obtain ⟨a, ha⟩ : N • x ∈ intVectors _ := A.ker_expRealCoord.le ((map_nsmul ..).trans killed)
    refine ⟨a, congrArg A.expRealCoord (funext fun i ↦ ?_)⟩
    simpa [eq_div_iff (NeZero.ne (N : ℝ)), mul_comm] using congrFun ha.symm i
  · rintro ⟨a, rfl⟩
    rw [← map_nsmul, ← map_zero (A.torsionPoint N), torsionPoint_eq_iff]
    exact funext (by simp)

/-- The principally polarised torus `(X^∨)⁴ × X⁴` that Zarhin's trick attaches to `X = A(ℂ)` with
the polarisation given by `f`. -/
def FiniteMorphismToProj.zarhinModel : ZarhinModel A.periodMap.complexStructure f.riemannForm :=
  f.ample.isRiemannForm.nonempty_zarhinModel.some

/-- The inclusion of `A` in a Zarhin model `W` is well defined and injective on points: the images
of `x` and `y` differ by a period of `W` exactly when they are logarithms of the same point of
`A(ℂ)`. -/
theorem _root_.ZarhinModel.incl_sub_mem_iff {E} (Z : ZarhinModel A.periodMap.complexStructure E)
    {x y} : Z.incl.map (↑) *ᵥ x - Z.incl.map (↑) *ᵥ y ∈ intVectors _ ↔
      A.expRealCoord x = A.expRealCoord y := by
  rw [← AddMonoidHom.sub_mem_ker_iff, ker_expRealCoord, ← mulVec_sub]
  refine ⟨fun period => ?_, mulVec_mem_intVectors _⟩
  simpa only [Z.proj_mulVec_incl_mulVec] using mulVec_mem_intVectors Z.proj period

end

/-! ### Two embeddings of the ground field -/

section

/- Here the terms marked `letI := i` belong to an embedding `i` of `K` in `ℂ`; the other terms
belong to `σ ∘ i`. -/
variable {i : Algebra K ℂ} [i' : Algebra K ℂ] {σ : ℂ ≃+* ℂ}
  (hσ : (σ : ℂ →+* ℂ).comp i.algebraMap = algebraMap K ℂ)

/-- If `σ` maps the point with coordinates `y` to the point with coordinates `y'`, the theta values
at `y'` are proportional to the images under `σ` of those at `y`. -/
theorem FiniteMorphismToProj.proportional_comp ⦃y y'⦄
    (image : A.pointsMap _ hσ (letI := i; A.expRealCoord y) = A.expRealCoord y') :
    Proportional (f.theta y') (σ ∘ letI := i; f.theta y) :=
  -- The morphism `f` commutes with `σ`.
  have conjugate : Proportional (f.coord (A.expRealCoord y'))
      (σ ∘ f.coord (letI := i; A.expRealCoord y)) :=
    image ▸ f.proportional_coord_pointsMap hσ _
  (f.lifts y').symm.trans (conjugate.trans ((letI := i; f.lifts y).map σ))

open SiegelSpace

variable {μ : Type} [Fintype μ] [DecidableEq μ] {τ τ' : SiegelSpace μ}
    {v : Matrix (μ ⊕ μ) (μ ⊕ μ) ProfiniteInt}
  (hv : IsMarking σ τ τ' v)

include hv in
/-- **The conjugate of a homomorphism is a homomorphism.** Let `B` and `σB` be the principally
polarised abelian varieties with period matrices `τ` and `τ'`, and `v` the matrix by which
`σ ∈ Aut ℂ` maps the torsion points of `B` to those of `σB` (`IsMarking`). For each homomorphism
`φ : B → A` there is a homomorphism `φ' : σB → σA` with `σ (φ x) = φ' (σ x)` for all `x`. Points are
real vectors in a basis of periods, homomorphisms are integer matrices, and `IsConjugatePoint` says
that `x' = σ x` in the projective embeddings by theta functions. -/
theorem exists_isComplexTorusHom_conjugate {φ}
    (hφ : IsComplexTorusHom τ.complexStructure (letI := i; A.periodMap.complexStructure) φ) :
    ∃ φ', IsComplexTorusHom τ'.complexStructure A.periodMap.complexStructure φ' ∧
      ∀ ⦃x x'⦄, IsConjugatePoint σ τ τ' v x x' →
        A.pointsMap _ hσ (letI := i; A.expRealCoord (φ.map (↑) *ᵥ x)) =
          A.expRealCoord (φ'.map (↑) *ᵥ x') := by
  -- Take a morphism `f` with finite fibres. It has theta functions along `i` and along `σ ∘ i`.
  obtain ⟨f⟩ := A.exists_finiteMorphismToProj
  -- Its theta functions along `σ ∘ i` are constant on no real line: they are homogeneous
  -- coordinates of `f`, whose fibres are finite.
  have moves (w) (same : ∀ t : ℝ, Proportional (f.theta 0) (f.theta (t • w))) : w = 0 :=
    f.eq_zero_of_line_subset_fibre w fun t ↦
      ((f.lifts 0).trans (same t)).trans (f.lifts _).symm
  -- The exponential maps identify tori with the groups of points. So `σ` gives an additive map `s`
  -- of tori, which carries one family of theta functions to the other.
  let exp (i : Algebra K ℂ) :=
    QuotientAddGroup.liftEquiv _ A.expRealCoord_surjective A.ker_expRealCoord.symm
  let s := (exp i').symm.toAddMonoidHom.comp ((A.pointsMap _ hσ).comp (exp i).toAddMonoidHom)
  have s_eq {y y' : _ → ℝ} : s y = y' ↔
      A.pointsMap _ hσ (letI := i; A.expRealCoord y) = A.expRealCoord y' :=
    (exp i').symm_apply_eq
  obtain ⟨φ', hφ', image⟩ :=
    hv.exists_isComplexTorusHom_conjugate_of_proportional (letI := i; f.ample)
    f.ample moves s (fun _ _ image ↦ f.proportional_comp hσ (s_eq.1 image)) hφ
  exact ⟨φ', hφ', fun _ _ conj ↦ s_eq.1 (image conj)⟩

end

variable [Algebra K ℂ]

section Descent

variable {k : Type} [Field k] [Algebra K k] [Algebra k ℂ] [IsScalarTower K k ℂ]
  {P : A.points (algebraMap K ℂ)}

/-- An automorphism fixes a point if and only if it fixes the values at the point of the regular
functions on its affine neighbourhoods. -/
theorem smul_eq_self_iff {σ : Gal(ℂ/k)} : σ • P = P ↔
    ∀ U, IsAffineOpen U → PointMem P U → ∀ s, σ (pointValue P U s) = pointValue P U s := by
  refine ⟨fun fixed U _ mem s ↦ ?_, fun fixed ↦ ?_⟩
  · exact (pointValue_mapPoints mem _ s).symm.trans (congrArg (pointValue · U s) fixed)
  · obtain ⟨U, hU, mem⟩ := P.exists_isAffineOpen_pointMem
    exact points_ext hU (mem.pointsMap ..) mem fun s ↦
      (pointValue_mapPoints mem _ s).trans (fixed U hU mem s)

/-- **Galois descent of points.** A complex point is a point over a subfield `k` if and only if it
is fixed by the automorphisms over `k`. -/
theorem mem_range_mapPoints_iff : P ∈ (A.mapPoints (IsScalarTower.toAlgHom K k ℂ)).range ↔
    ∀ σ : Gal(ℂ/k), σ • P = P := by
  constructor
  · rintro ⟨Q, rfl⟩ σ
    exact (A.mapPoints_mapPoints ..).trans (congrArg (A.mapPoints · Q) (AlgHom.ext σ.commutes))
  · exact fun fixed ↦ A.mem_range_mapPoints _ fun U hU mem s ↦
      IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv fun σ ↦
        smul_eq_self_iff.1 (fixed σ) U hU mem s

end Descent

/-- Let `σ` restrict to `γ` on a subfield `k` of `ℂ` containing `K`. Then `σ` fixes a point of `A`
over `k` if and only if `γ` does. -/
theorem smul_mapPoints_eq_self_iff {k : Type} [Field k] [Algebra K k] (e : k →ₐ[K] ℂ)
    (γ : k →ₐ[K] k) {σ : Gal(ℂ/K)} (comm : ∀ z, σ (e z) = e (γ z)) {P} :
    σ • A.mapPoints e P = A.mapPoints e P ↔ A.mapPoints γ P = P := by
  have acts : σ • A.mapPoints e P = A.mapPoints e (A.mapPoints γ P) := by
    rw [mapPoints_mapPoints, ← show σ.toAlgHom.comp e = e.comp γ from AlgHom.ext comm]
    exact A.mapPoints_mapPoints ..
  rw [acts, (A.mapPoints_injective e).eq_iff]

/-! ### Torsion points -/

variable {N : ℕ} [NeZero N] {P : A.points (algebraMap K ℂ)} {σ : Gal(ℂ/K)}

variable (A N) in
/-- The group `A(ℂ)` has at most `N ^ (2 g)` points of order dividing `N`. -/
theorem encard_setOf_nsmul_eq_zero_le :
    {P : A.points (algebraMap K ℂ) | N • P = 0}.encard ≤ N ^ (2 * A.dim) := by
  choose! a eq using fun P ↦ (A.nsmul_eq_zero_iff_exists_eq_torsionPoint (N := N) (P := P)).1
  calc _ ≤ (Set.univ : Set (A.PeriodIndex → ZMod N)).encard :=
        Set.encard_le_encard_of_injOn (f := fun P ↦ (↑) ∘ a P)
          (Set.mapsTo_univ ..) fun P hP Q hQ same ↦ by
          rw [eq P hP, eq Q hQ, A.torsionPoint_eq_iff.2 same]
    _ = _ := by simp [two_mul, -Nat.cast_add]

/-! ### The Tate module -/

variable (σ) in
/-- An automorphism of `ℂ` over `K` acts on the torsion points of `A` by a matrix `U` over `ℤ̂`: it
maps the point `a / N` to the point `a' / N` exactly when `U a ≡ a'` modulo `N`. -/
theorem exists_smul_torsionPoint_eq_iff : ∃ U : Matrix A.PeriodIndex A.PeriodIndex ProfiniteInt,
    ∀ (N : ℕ) [NeZero N] a a',
      σ • A.torsionPoint N a = A.torsionPoint N a' ↔ MulVecModEq N U a a' := by
  -- On the `N`-torsion `σ` has an integer matrix `C N`: its column `k` gives the image of
  -- `e_k / N`, which is again an `N`-torsion point.
  have matrix (N : ℕ+) : ∃ C, ∀ a, σ • A.torsionPoint N a = A.torsionPoint N (C *ᵥ a) := by
    have column (k) : ∃ c, σ • A.torsionPoint N (Pi.single k 1) = A.torsionPoint N c :=
      nsmul_eq_zero_iff_exists_eq_torsionPoint.1 <| by
        rw [smul_comm, nsmul_eq_zero_iff_exists_eq_torsionPoint.2 ⟨_, rfl⟩, smul_zero]
    choose c image using column
    have maps_eq : (DistribSMul.toAddMonoidHom _ σ).comp (A.torsionPoint N) =
        (A.torsionPoint N).comp (of c)ᵀ.mulVecLin.toAddMonoidHom := by
      ext k
      simpa using! image k
    exact ⟨_, DFunLike.congr_fun maps_eq⟩
  choose C value using matrix
  -- Take a cluster point `U` of the `C N` over `ℤ̂`. Given `N`, some multiple `N' = N m` has
  -- `C N' ≡ U` modulo `N`.
  obtain ⟨U, cluster⟩ := exists_clusterPt_map_reduce fun N ↦ (C N).map (↑)
  refine ⟨U, fun N _ a a' ↦ ?_⟩
  obtain ⟨N', ⟨m, eq : _ = N * m⟩, near : ((C N').map (↑)).map (reduce N) = U.map (reduce N)⟩ :=
    cluster N
  -- Since `b / N = m b / N'`, the matrix `C N'` also gives `σ` on the `N`-torsion.
  have hm : m ≠ 0 := right_ne_zero_of_mul (eq.symm.trans_ne N'.ne_zero)
  have multiple (b) : A.torsionPoint N b = A.torsionPoint N' (m • b) :=
    congrArg A.expRealCoord (funext fun _ ↦ by simp [eq, field])
  have image : σ • A.torsionPoint N a = A.torsionPoint N (C N' *ᵥ a) := by
    rw [multiple, value, mulVec_smul, multiple]
  rw [image, torsionPoint_eq_iff, MulVecModEq, ← near, mulVecModEq_map_intCast]

/-- The **Galois representation on the Tate module** `T̂ A = lim A[N]`, which the basis of the
period lattice identifies with `ℤ̂^{2g}`. An automorphism of `ℂ` over `K` goes to its matrix on the
torsion points. -/
def tateRepresentation : Gal(ℂ/K) →* Matrix A.PeriodIndex A.PeriodIndex ProfiniteInt :=
  let ρ (σ) := (A.exists_smul_torsionPoint_eq_iff σ).choose
  have image (σ) (N : ℕ) [NeZero N] {a a'} :
      σ • A.torsionPoint N a = A.torsionPoint N a' ↔ MulVecModEq N (ρ σ) a a' :=
    (A.exists_smul_torsionPoint_eq_iff σ).choose_spec N a a'
  { toFun := ρ
    map_one' := ext_map_reduce fun N _ ↦ ZMod.ext_iff_mulVec_intCast.2 fun a ↦ by simp [← image]
    map_mul' σ σ' := ext_map_reduce fun N _ ↦ ZMod.ext_iff_mulVec_intCast.2 fun a ↦ by
      -- Let `σ'` take `a / N` to `a' / N`, and let `σ` take this to `a'' / N`.
      obtain ⟨a', first⟩ := exists_mulVecModEq N (ρ σ') a
      obtain ⟨a'', second⟩ := exists_mulVecModEq N (ρ σ) a'
      have product : MulVecModEq N (ρ σ * ρ σ') a a'' := first.mul_iff.2 second
      rw [product, ← MulVecModEq, ← image, mul_smul, (image σ' N).2 first, (image σ N).2 second] }

/-- The automorphism `σ` maps the point `a / N` to the point `a' / N` if and only if
`ρ(σ) a ≡ a'` modulo `N`, for the representation `ρ` on the Tate module. -/
theorem smul_torsionPoint_eq_iff {a a'} :
    σ • A.torsionPoint N a = A.torsionPoint N a' ↔ MulVecModEq N (A.tateRepresentation σ) a a' :=
  (A.exists_smul_torsionPoint_eq_iff σ).choose_spec N a a'

open SiegelSpace in
/-- If `φ'` is the conjugate of the homomorphism `φ` to `A(ℂ)`, then `ρ(σ) φ = φ' v`, where the
marking `v` is the matrix of `σ` on the torsion points of the source. -/
theorem tateRepresentation_mul_eq_mul {μ : Type} [Fintype μ] [DecidableEq μ] {τ τ' : SiegelSpace μ}
    {v} (hv : IsMarking σ.toRingEquiv τ τ' v) {φ φ' : Matrix A.PeriodIndex (μ ⊕ μ) ℤ}
    (image : ∀ ⦃x x'⦄, IsConjugatePoint σ.toRingEquiv τ τ' v x x' →
      σ • A.expRealCoord (φ.map (↑) *ᵥ x) = A.expRealCoord (φ'.map (↑) *ᵥ x')) :
    A.tateRepresentation σ * φ.map (Int.cast : ℤ → ProfiniteInt) =
      φ'.map (Int.cast : ℤ → ProfiniteInt) * v :=
  mul_eq_mul_iff_forall_mulVecModEq.2 fun N _ a a' lifts ↦
    A.smul_torsionPoint_eq_iff.1 <| by
      simpa only [map_intCast_mulVec_div] using! image (hv.isConjugatePoint_div lifts)

/-! ### The field `K(A[N])` -/

variable (A N) in
/-- The torsion field `K(A[N])`: the complex numbers fixed by the automorphisms over `K` that fix
every `N`-torsion point. -/
def torsionField : IntermediateField K ℂ :=
  .fixedField (fixingSubgroup _ {P : A.points (algebraMap K ℂ) | N • P = 0})

omit [NeZero N] in
/-- The field `K(A[N])` contains the values of regular functions at `N`-torsion points. -/
theorem pointValue_mem_torsionField (hP : N • P = 0) {U} (hU : IsAffineOpen U) (mem : PointMem P U)
    (s) : pointValue P U s ∈ A.torsionField N :=
  fun ⟨_, points⟩ ↦ smul_eq_self_iff.1 (points ⟨P, hP⟩) U hU mem s

omit [NeZero N] in
/-- An automorphism fixes the field `K(A[N])` pointwise if and only if it fixes every `N`-torsion
point. -/
theorem mem_fixingSubgroup_torsionField : σ ∈ (A.torsionField N).fixingSubgroup ↔
    ∀ P : A.points (algebraMap K ℂ), N • P = 0 → σ • P = P := by
  refine ⟨fun fixes P hP ↦ ?_, fun points z ↦ z.2 ⟨σ, fun P ↦ points _ P.2⟩⟩
  exact smul_eq_self_iff.2 fun U hU mem s ↦ fixes ⟨_, pointValue_mem_torsionField hP hU mem s⟩

omit [NeZero N] in
/-- A field `L` contains `K(A[N])` if the automorphisms of `ℂ` over `L` fix the `N`-torsion
points. -/
theorem torsionField_le {L : IntermediateField K ℂ} (fixes : ∀ σ ∈ L.fixingSubgroup,
    ∀ P : A.points (algebraMap K ℂ), N • P = 0 → σ • P = P) : A.torsionField N ≤ L := by
  -- The members of `K(A[N])` are fixed by the automorphisms over `L`.
  intro z hz
  obtain ⟨y, rfl⟩ := IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv (F := L)
    fun g ↦ hz ⟨g.restrictScalars K, fun P ↦ fixes (g.restrictScalars K) g.commutes _ P.2⟩
  exact y.2

/-- The group of `K(A[N])` is the kernel of the representation on the Tate module modulo `N`. -/
theorem mem_fixingSubgroup_torsionField_iff :
    σ ∈ (A.torsionField N).fixingSubgroup ↔ (A.tateRepresentation σ).map (reduce N) = 1 := by
  -- Both sides say that `σ` fixes the points `a / N`.
  simp only [mem_fixingSubgroup_torsionField, nsmul_eq_zero_iff_exists_eq_torsionPoint,
    forall_exists_index, forall_eq_apply_imp_iff, smul_torsionPoint_eq_iff,
    ZMod.ext_iff_mulVec_intCast, one_mulVec]

/-- If `M` divides `N`, then `K(A[M])` is contained in `K(A[N])`. -/
theorem torsionField_mono {M N : ℕ} (dvd : M ∣ N) : A.torsionField M ≤ A.torsionField N := by
  obtain ⟨c, rfl⟩ := dvd
  exact IntermediateField.fixedField_le
    (fixingSubgroup_antitone _ _ fun P ↦ by simp +contextual [mul_nsmul])

end AbelianVariety

end
