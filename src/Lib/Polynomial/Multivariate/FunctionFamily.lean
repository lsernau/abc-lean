import Lib.Complex.Variety.Etale
import Lib.Polynomial.Multivariate.TotalDegree

/-!
# Polynomials in a family of functions

This file bounds the degrees of functions that are polynomials in the members of a given family. Let
`𝒢` be a set of functions `E → ℝ`, each with a weight (`FunctionFamily`), and `V` a real vector
space. The predicate `IsPolyIn 𝒢 d u` says that `u : E → V` is a polynomial of weighted degree at
most `d` in the members of `𝒢`, with constant coefficients in `V`.

The degree bounds add under bilinear operations (`IsPolyIn.bilinear`) and multiply under
substitution (`IsPolyIn.comp`). With values in an algebra the polynomials form a graded family of
spaces (`polySpace`), which bounds the degrees of products and determinants. If a graded family of
spaces `𝒱` has `1 ∈ 𝒱 1` and each member of weight `w` in `𝒱 w`, then `𝒱 d` contains the polynomials
of degree at most `d`, which bounds their dimension (`rank_polySpace_le`). The basic proofs are by
induction on the construction of `u`. The file is used for Khovanskii's bounds on numbers of zeros
(`Lib.Khovanskii.Basic`).
-/

open Set Module MvPolynomial

/-- A family of functions: a set of real-valued functions on `E`, in whose members polynomials are
formed. Each member comes with a weight, the degree with which it counts. -/
abbrev FunctionFamily (E : Type*) := Set (ℕ × (E → ℝ))

/-! ### Algebraic operations -/

section Algebra

variable {E E' κ U V W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V]
  [Module ℝ V] [AddCommGroup W] [Module ℝ W] {d e : ℕ} {𝒢 : FunctionFamily E} {u v : E → V}

variable (𝒢) in
/-- `IsPolyIn 𝒢 d u` says that `u : E → V` is a polynomial of degree at most `d` in the members of
the family `𝒢` of scalar functions, with constant coefficients in `V`. A member `(e, g)` is a
function `g` that counts with the degree `e`, its weight. If `𝒢` is the set of coordinate functions
on `ℝ ^ n` with weight one, these are the polynomial maps of degree at most `d`. -/
inductive IsPolyIn : ℕ → (E → V) → Prop
  /-- A constant function satisfies every degree bound. -/
  | const {d : ℕ} (c : V) : IsPolyIn d fun _ => c
  /-- A sum satisfies every degree bound that both terms satisfy. -/
  | add {d : ℕ} {u v : E → V} : IsPolyIn d u → IsPolyIn d v → IsPolyIn d fun x => u x + v x
  /-- Multiplication by a member of the family raises the degree bound by its weight. -/
  | mem_smul {d n : ℕ} {g : ℕ × (E → ℝ)} {u : E → V} :
    g ∈ 𝒢 → IsPolyIn d u → g.1 + d ≤ n → IsPolyIn n fun x => g.2 x • u x

namespace IsPolyIn

theorem mono (hu : IsPolyIn 𝒢 d u) (hde : d ≤ e) : IsPolyIn 𝒢 e u := by
  induction hu with
  | const c => exact const c
  | add _ _ hu hv => exact (hu hde).add (hv hde)
  | mem_smul hg hu le => exact mem_smul hg hu (le.trans hde)

theorem congr (hu : IsPolyIn 𝒢 d u) (eq : ∀ x, u x = v x) : IsPolyIn 𝒢 d v := funext eq ▸ hu

/-- A member of the family is a polynomial in it, whose degree is at most the weight. -/
theorem of_mem {g : ℕ × (E → ℝ)} (hg : g ∈ 𝒢) : IsPolyIn 𝒢 g.1 g.2 := by
  simpa using mem_smul hg (const (d := 0) (1 : ℝ)) le_rfl

/-- If the linear maps `L x` are polynomial in `x` on each vector, and `u` is a polynomial, then
`L x (u x)` is a polynomial; the bounds for the degrees add. -/
theorem apply (hu : IsPolyIn 𝒢 d u) {L : E → V →ₗ[ℝ] W} (hL : ∀ a, IsPolyIn 𝒢 e (L · a)) :
    IsPolyIn 𝒢 (d + e) fun x => L x (u x) := by
  induction hu with
  | const c => exact (hL c).mono le_add_self
  | add _ _ hu hv => simpa only [map_add] using hu.add hv
  | mem_smul hg _ le hu => simpa only [map_smul] using mem_smul hg hu (by omega)

/-- A linear map applied to a polynomial in `𝒢` gives a polynomial with the same degree bound. -/
theorem map (hu : IsPolyIn 𝒢 d u) (l : V →ₗ[ℝ] W) : IsPolyIn 𝒢 d fun x => l (u x) :=
  hu.apply (e := 0) fun a => const (l a)

/-- A function is a polynomial in `𝒢` if its composite with an injective linear map is one: apply a
left inverse. -/
theorem of_map {l : V →ₗ[ℝ] W} (injective : Function.Injective l)
    (hu : IsPolyIn 𝒢 d fun x => l (u x)) : IsPolyIn 𝒢 d u :=
  have ⟨π, left⟩ := l.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 injective)
  (hu.map π).congr fun x => congr($left (u x))

/-- A bilinear map applied to polynomials in `𝒢` of degrees at most `d` and `e` gives a polynomial
of degree at most `d + e`. -/
theorem bilinear {w : E → W} (hu : IsPolyIn 𝒢 d u) (hw : IsPolyIn 𝒢 e w) (B : V →ₗ[ℝ] W →ₗ[ℝ] U) :
    IsPolyIn 𝒢 (d + e) fun x => B (u x) (w x) :=
  hu.apply (L := fun x => B.flip (w x)) fun a => hw.map (B a)

/-- The product of a polynomial with values in a real algebra `A`, such as `ℝ` or `ℂ`, and one with
values in an `A`-module is a polynomial; the bounds for the degrees add. -/
theorem smul {A : Type*} [Ring A] [Algebra ℝ A] [Module A V] [IsScalarTower ℝ A V] {c : E → A}
    (hc : IsPolyIn 𝒢 d c) (hv : IsPolyIn 𝒢 e v) : IsPolyIn 𝒢 (d + e) fun x => c x • v x :=
  hc.bilinear hv (Algebra.lsmul ℝ ℝ V).toLinearMap

/-- Let the polynomial `u` have values in a subspace `S`, and let linear maps `L x` be polynomial in
`x` on each vector of `S`. Then `L x (u x)` is a polynomial; the bounds for the degrees add. -/
theorem apply_of_mem {S : Submodule ℝ V} (hu : IsPolyIn 𝒢 d u) (mem : ∀ x, u x ∈ S)
    {L : E → V →ₗ[ℝ] W} (hL : ∀ a ∈ S, IsPolyIn 𝒢 e (L · a)) :
    IsPolyIn 𝒢 (d + e) fun x => L x (u x) :=
  have inside : IsPolyIn 𝒢 d fun x => (⟨u x, mem x⟩ : S) := of_map S.injective_subtype hu
  inside.apply (L := fun x => (L x).domRestrict S) fun a => hL a a.2

/-- Let `u` be a polynomial of degree at most `d` in `𝒢`. If `g ∘ ψ` is a polynomial in `ℋ` of
degree at most `e` times the weight of `g`, for every `g ∈ 𝒢`, then `u ∘ ψ` is a polynomial of
degree at most `e * d` in `ℋ`. -/
theorem comp {ℋ : FunctionFamily E'} {ψ : E' → E} (hu : IsPolyIn 𝒢 d u)
    (members : ∀ g ∈ 𝒢, IsPolyIn ℋ (e * g.1) fun y => g.2 (ψ y)) :
    IsPolyIn ℋ (e * d) fun y => u (ψ y) := by
  induction hu with
  | const c => exact const c
  | add _ _ hu hv => exact hu.add hv
  | mem_smul hg _ le hu => exact ((members _ hg).smul hu).mono (by grw [← mul_add, le])

theorem mono_left {ℋ} (hu : IsPolyIn 𝒢 d u) (subset : 𝒢 ⊆ ℋ) : IsPolyIn ℋ d u := by
  simpa using hu.comp (e := 1) (ψ := id) fun g hg => by simpa using of_mem (subset hg)

theorem const_smul (hu : IsPolyIn 𝒢 d u) (c : ℝ) : IsPolyIn 𝒢 d fun x => c • u x :=
  hu.map (c • LinearMap.id)

variable (V 𝒢) in
/-- The space of the polynomials of degree at most `d` in `𝒢` with values in `V`. For `V = ℝ` its
dimension, as a function of `d`, is the Hilbert function of the family. -/
def _root_.polySpace (d : ℕ) : Submodule ℝ (E → V) where
  carrier := {u | IsPolyIn 𝒢 d u}
  add_mem' := add
  zero_mem' := const 0
  smul_mem' c _ hu := hu.const_smul c

theorem neg (hu : IsPolyIn 𝒢 d u) : IsPolyIn 𝒢 d fun x => -u x := hu.map (-LinearMap.id)

theorem sub (hu : IsPolyIn 𝒢 d u) (hv : IsPolyIn 𝒢 d v) :
    IsPolyIn 𝒢 d fun x => u x - v x :=
  (polySpace V 𝒢 d).sub_mem hu hv

theorem sum {I : Finset κ} {u : κ → E → V} (hu : ∀ i ∈ I, IsPolyIn 𝒢 d (u i)) :
    IsPolyIn 𝒢 d fun x => ∑ i ∈ I, u i x := by
  simpa only [Finset.sum_fn] using! (polySpace V 𝒢 d).sum_mem hu

theorem prodMk {w : E → W} (hu : IsPolyIn 𝒢 d u) (hw : IsPolyIn 𝒢 d w) :
    IsPolyIn 𝒢 d fun x => (u x, w x) := by
  simpa using (hu.map (.inl ℝ V W)).add (hw.map (.inr ℝ V W))

theorem fst {w : E → V × W} (hw : IsPolyIn 𝒢 d w) : IsPolyIn 𝒢 d fun x => (w x).1 :=
  hw.map (.fst ℝ V W)

theorem snd {w : E → V × W} (hw : IsPolyIn 𝒢 d w) : IsPolyIn 𝒢 d fun x => (w x).2 :=
  hw.map (.snd ℝ V W)

/-- A function with finitely many components is a polynomial in `𝒢` of degree at most `d` if and
only if each component is. -/
theorem _root_.isPolyIn_pi_iff [Finite κ] {u : E → κ → V} :
    IsPolyIn 𝒢 d u ↔ ∀ i, IsPolyIn 𝒢 d fun x => u x i := by
  classical
  refine ⟨fun hu i => hu.map (.proj i), fun hu => ?_⟩
  cases nonempty_fintype κ
  simpa only [LinearMap.single_apply, Finset.univ_sum_single] using
    sum (I := .univ) fun i _ => (hu i).map (.single ℝ (fun _ => V) i)

/-- Two polynomial vectors, written one after the other, form a polynomial vector. -/
theorem sumElim {κ' : Type*} [Finite κ] [Finite κ'] {u : E → κ → V} {v : E → κ' → V}
    (hu : IsPolyIn 𝒢 d u) (hv : IsPolyIn 𝒢 d v) : IsPolyIn 𝒢 d fun x => Sum.elim (u x) (v x) :=
  isPolyIn_pi_iff.2 (Sum.rec (isPolyIn_pi_iff.1 hu) (isPolyIn_pi_iff.1 hv))

/-- A matrix of functions is a polynomial in `𝒢` of degree at most `d` if and only if each entry
is. -/
theorem _root_.isPolyIn_matrix_iff {m n : Type*} [Finite m] [Finite n] {u : E → Matrix m n V} :
    IsPolyIn 𝒢 d u ↔ ∀ i j, IsPolyIn 𝒢 d fun x => u x i j :=
  (isPolyIn_pi_iff (V := n → V)).trans (forall_congr' fun _ => isPolyIn_pi_iff)

theorem transpose {m n : Type*} {u : E → Matrix m n V} (hu : IsPolyIn 𝒢 d u) :
    IsPolyIn 𝒢 d fun x => (u x).transpose :=
  hu.map (Matrix.transposeLinearEquiv m n ℝ V).toLinearMap

section Ring

variable {A : Type*} [Ring A] [Algebra ℝ A] {u v : E → A}

theorem mul (hu : IsPolyIn 𝒢 d u) (hv : IsPolyIn 𝒢 e v) :
    IsPolyIn 𝒢 (d + e) fun x => u x * v x :=
  hu.bilinear hv (.mul ℝ A)

instance : SetLike.GradedMonoid (polySpace A 𝒢) where
  one_mem := const 1
  mul_mem _ _ _ _ := mul

theorem pow (hu : IsPolyIn 𝒢 d u) (k : ℕ) : IsPolyIn 𝒢 (k * d) fun x => u x ^ k :=
  SetLike.pow_mem_graded (A := polySpace A 𝒢) k hu

theorem matrix_mul {l m n : Type*} [Fintype m] {u : E → Matrix l m A}
    {v : E → Matrix m n A} (hu : IsPolyIn 𝒢 d u) (hv : IsPolyIn 𝒢 e v) :
    IsPolyIn 𝒢 (d + e) fun x => u x * v x :=
  hu.bilinear hv (mulLinearMap ℝ)

end Ring

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- The degree of a product is at most the sum of the degrees. -/
theorem prod {I : Finset κ} {d : κ → ℕ} {u : κ → E → A} (hu : ∀ i ∈ I, IsPolyIn 𝒢 (d i) (u i)) :
    IsPolyIn 𝒢 (∑ i ∈ I, d i) fun x => ∏ i ∈ I, u i x := by
  simpa only [Finset.prod_fn] using! SetLike.prod_mem_graded (polySpace A 𝒢) d u hu

/-- Substituting polynomials in `𝒢` of degree at most `d` into a polynomial of degree at most `e`
gives a polynomial in `𝒢` of degree at most `e * d`. -/
theorem eval_mvPolynomial {u : E → κ → A} (hu : ∀ i, IsPolyIn 𝒢 d fun x => u x i)
    {P : MvPolynomial κ A}
    (degree : P.totalDegree ≤ e) : IsPolyIn 𝒢 (e * d) fun x => eval (u x) P := by
  -- Give each variable the weight `d`.
  simpa [eval₂_eq, eval_eq, Finset.sum_fn] using! eval₂_mem_of_mem_weightLE (polySpace A 𝒢)
    (φ := Pi.constRingHom E A) (fun _ _ le _ => (mono · le)) const hu
    (mem_weightLE_of_totalDegree_le d.zero_le degree)

/-- If the entries of a square matrix are polynomials in `𝒢` of degree at most `d`, its determinant
is one of degree at most `d` times the number of rows. -/
theorem det {n : ℕ} {u : E → Matrix (Fin n) (Fin n) A} (hu : IsPolyIn 𝒢 d u) :
    IsPolyIn 𝒢 (n * d) fun x => (u x).det := by
  -- Each term of the Leibniz formula is a sign times a product of `n` entries.
  have product (σ : Equiv.Perm (Fin n)) : IsPolyIn 𝒢 (n * d) fun x => ∏ i, u x (σ i) i := by
    simpa using prod (I := .univ) fun i _ => isPolyIn_matrix_iff.1 hu (σ i) i
  simp only [Matrix.det_apply']
  exact sum fun σ _ => ((const (d := 0) _).mul (product σ)).mono (zero_add _).le

/-- The adjugate satisfies the same bound as the determinant: its entries are the determinants of
the matrix with one row replaced by a constant one. -/
theorem adjugate {n : ℕ} {u : E → Matrix (Fin n) (Fin n) A} (hu : IsPolyIn 𝒢 d u) :
    IsPolyIn 𝒢 (n * d) fun x => (u x).adjugate := by
  simp only [isPolyIn_matrix_iff, Matrix.adjugate_apply]
  refine fun i j => det (isPolyIn_pi_iff.2 fun k => ?_)
  by_cases eq : k = j <;> simp [eq, const, isPolyIn_pi_iff.1 hu]

end IsPolyIn

/-! ### Spaces of polynomials -/

open SetLike Submodule

section Graded

variable {𝕜 A : Type*} [Field 𝕜] [CommRing A] [Algebra 𝕜 A]
  (𝒱 𝒲 : ℕ → Submodule 𝕜 A) [SetLike.GradedMonoid 𝒱] [SetLike.GradedMonoid 𝒲]

theorem Submodule.mul_le_of_gradedMonoid (d e : ℕ) : 𝒱 d * 𝒱 e ≤ 𝒱 (d + e) :=
  mul_le.2 fun _ hu _ hv => mul_mem_graded hu hv

instance : SetLike.GradedMonoid fun d => 𝒱 d * 𝒲 d where
  one_mem := mul_one (1 : A) ▸ mul_mem_mul (one_mem_graded 𝒱) (one_mem_graded 𝒲)
  mul_mem d e _ _ hu hv := by
    grw [← mul_le_of_gradedMonoid 𝒱, ← mul_le_of_gradedMonoid 𝒲, mul_mul_mul_comm]
    exact mul_mem_mul hu hv

end Graded

variable {A : Type*} [CommRing A] [Algebra ℝ A] {𝒱 : ℕ → Submodule ℝ (E → A)}
  [SetLike.GradedMonoid 𝒱]

/-- Let `𝒱` be a graded family of spaces of functions with `1 ∈ 𝒱 1`, and let each member of `𝒢` of
weight `w` lie in `𝒱 w`. Then the real polynomials of degree at most `d` in `𝒢` lie in `𝒱 d`. -/
theorem IsPolyIn.mem_graded {f : E → ℝ} (hf : IsPolyIn 𝒢 d f) (one : 1 ∈ 𝒱 1)
    (members : ∀ g ∈ 𝒢, algebraMap ℝ A ∘ g.2 ∈ 𝒱 g.1) : algebraMap ℝ A ∘ f ∈ 𝒱 d := by
  have mono : Monotone 𝒱 := monotone_nat_of_le_succ fun _ _ mem => by
    simpa using mul_mem_graded mem one
  induction hf with
  | const c => exact mono zero_le (algebraMap_mem_graded 𝒱 c)
  | add _ _ hu hv => simpa [Function.comp_def] using! add_mem hu hv
  | mem_smul hg _ le hu =>
    simpa [Function.comp_def] using! mono le (mul_mem_graded (members _ hg) hu)

end Algebra

/-- Let `𝒱` be a graded family of spaces of functions with `1 ∈ 𝒱 1`, and let each member of `𝒢` of
weight `w` lie in `𝒱 w`. Then the polynomials of degree at most `d` in `𝒢` have at most the
dimension of `𝒱 d`. -/
theorem rank_polySpace_le {E A : Type} [Field A] [Algebra ℝ A] {𝒢 : FunctionFamily E}
    {𝒱 : ℕ → Submodule ℝ (E → A)} [SetLike.GradedMonoid 𝒱] (one : 1 ∈ 𝒱 1)
    (members : ∀ g ∈ 𝒢, algebraMap ℝ A ∘ g.2 ∈ 𝒱 g.1) (d : ℕ) :
    Module.rank ℝ (polySpace ℝ 𝒢 d) ≤ Module.rank ℝ (𝒱 d) := by
  let T := (Algebra.linearMap ℝ A).compLeft E
  have le : (polySpace ℝ 𝒢 d).map T ≤ 𝒱 d :=
    Submodule.map_le_iff_le_comap.2 fun _ hf => hf.mem_graded one members
  grw [← Submodule.rank_mono le, rank_map_eq (algebraMap ℝ A).injective.comp_left]

/-! ### Families of linear maps -/

section LinearMaps

variable {E U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {d e : ℕ}
  {𝒢 : FunctionFamily E} {u : E → V}

/-- A family `L` of linear maps on a finite-dimensional space is a polynomial in `𝒢` of degree at
most `d` if and only if `x ↦ L x v` is one for every vector `v`. -/
theorem isPolyIn_clm_iff [FiniteDimensional ℝ V] {L : E → V →L[ℝ] W} :
    IsPolyIn 𝒢 d L ↔ ∀ v, IsPolyIn 𝒢 d fun x => L x v := by
  let value (v) := (ContinuousLinearMap.apply ℝ W (v : V)).toLinearMap
  refine ⟨fun hL v => hL.map (value v), fun hL => ?_⟩
  -- A linear map is determined by its values on a basis.
  let b := finBasis ℝ V
  exact .of_map (l := .pi (value <| b ·))
    (fun _ _ eq => ContinuousLinearMap.coe_injective (b.ext (congrFun eq)))
    (isPolyIn_pi_iff.2 fun i => hL (b i))

theorem IsPolyIn.clm_apply {L : E → V →L[ℝ] W} (hL : IsPolyIn 𝒢 d L) (hu : IsPolyIn 𝒢 e u) :
    IsPolyIn 𝒢 (d + e) fun x => L x (u x) :=
  hL.bilinear hu (ContinuousLinearMap.coeLM ℝ)

theorem IsPolyIn.clm_comp {L : E → V →L[ℝ] W} {M : E → U →L[ℝ] V} (hL : IsPolyIn 𝒢 d L)
    (hM : IsPolyIn 𝒢 e M) : IsPolyIn 𝒢 (d + e) fun x => L x ∘L M x :=
  (hL.map (ContinuousLinearMap.compL ℝ U V W).toLinearMap).clm_apply hM

end LinearMaps

