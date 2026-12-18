import Mathlib

/-!
# Projective space in homogeneous coordinates

This file describes points of projective space over a field `K` by vectors `κ → K`. Two vectors
give the same point when they differ by a nonzero scalar (`Proportional`). A set `S` of parameters
and a map `f` to complex vectors give the affine cone over the image of `S` (`coneOver f S`).

Two nonzero vectors are proportional if and only if their `2 × 2` minors vanish
(`proportional_iff_forall_mul_eq`). As the minors are continuous, complex projective space is
Hausdorff (`Proportional.of_tendsto`). `InChart` and `IsOffZeroLocus` say that a point lies
in affine charts, with coordinates in a given set, such as a valuation ring or a disc. These notions
are used for projective embeddings by theta functions and for the reduction of points at valuations.
-/

open Filter Topology

variable {A K κ : Type*} [Field K] {x y z : κ → K}

/-- The vector `y` is a nonzero scalar multiple of `x`. For nonzero vectors this says that they give
the same point of projective space. -/
def Proportional (x y : κ → K) : Prop := ∃ s : K, s ≠ 0 ∧ y = s • x

/-- The vectors `s • f p` with `s ≠ 0` and `p ∈ S`. If `f` does not vanish on `S`, this is the
affine cone over the image of `S` in projective space, without its vertex. -/
def coneOver (f : A → κ → ℂ) (S : Set A) : Set (κ → ℂ) := {x | ∃ p ∈ S, Proportional (f p) x}

/-- The point with homogeneous coordinates `x` lies in the affine chart `x j ≠ 0`, and all its
affine coordinates `x i / x j` lie in `P`. If `P` is a valuation ring, `x j` is a largest
coordinate; if `P` is a disc about zero, it is a largest one up to a bounded factor. -/
def InChart (x : κ → K) (j : κ) (P : Set K) : Prop :=
  x j ≠ 0 ∧ ∀ i, x i / x j ∈ P

/-- The point `x` is not a common zero of the monomials `∏ j ∈ T, x j` with `T ∈ 𝓑`: there is a
monomial such that `x j ≠ 0` for each of its variables `j`. A set `P` makes this quantitative: for
these `j` all ratios `x i / x j` lie in `P`. If `P` is a valuation ring, this says that the
reduction of `x` is not a common zero of the monomials. If `∅ ∈ 𝓑`, it holds for every `x`. -/
def IsOffZeroLocus (𝓑 : Set (Finset κ)) (x : κ → K) (P : Set K := .univ) : Prop :=
  ∃ T ∈ 𝓑, ∀ j ∈ T, InChart x j P

@[simp] theorem inChart_univ {j : κ} : InChart x j .univ ↔ x j ≠ 0 := by simp [InChart]

/-- Two vectors are proportional if and only if they span the same subspace. -/
theorem proportional_iff_span_eq : Proportional x y ↔ K ∙ x = K ∙ y := by
  rw [Submodule.span_singleton_eq_span_singleton]
  exact ⟨fun ⟨c, ne, eq⟩ => ⟨.mk0 c ne, eq.symm⟩, fun ⟨c, eq⟩ => ⟨c, c.ne_zero, eq.symm⟩⟩

/-- Two vectors have the same class up to nonzero scalars if and only if they are proportional. -/
theorem Units.mk_eq_mk_iff :
    (⟦y⟧ : MulAction.orbitRel.Quotient Kˣ (κ → K)) = ⟦x⟧ ↔ Proportional x y :=
  Quotient.eq.trans <| (Units.exists_iff_ne_zero (p := (· • x = y))).trans
    (by simp [Proportional, eq_comm])

protected theorem Proportional.rfl : Proportional x x := proportional_iff_span_eq.2 rfl

theorem Proportional.symm (h : Proportional x y) : Proportional y x := by
  simp_all only [proportional_iff_span_eq]

theorem Proportional.trans (hxy : Proportional x y) (hyz : Proportional y z) :
    Proportional x z := by
  simp_all only [proportional_iff_span_eq]

theorem Proportional.smul {c : K} (h : Proportional x y) (hc : c ≠ 0) : Proportional x (c • y) :=
  h.trans ⟨c, hc, rfl⟩

/-- The affine coordinates in a chart `x i ≠ 0` represent the same point as `x`. -/
theorem Proportional.div {i : κ} (ne : x i ≠ 0) : Proportional x (x · / x i) :=
  ⟨_, inv_ne_zero ne, funext fun _ => div_eq_inv_mul ..⟩

/-- A field automorphism, applied to all coordinates, preserves proportionality. -/
theorem Proportional.map (h : Proportional x y) (τ : K ≃+* K) : Proportional (τ ∘ x) (τ ∘ y) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨τ s, by simpa using hs, funext fun i => by simp⟩

/-- The conjugate of a polynomial vanishes at the conjugate of `x` if and only if the polynomial
vanishes at `x`. -/
theorem MvPolynomial.eval_comp_map_eq_zero_iff (τ : K ≃+* K) {F : MvPolynomial κ K} :
    eval (τ ∘ x) (F.map (τ : K →+* K)) = 0 ↔ eval x F = 0 := by
  rw [← τ.coe_toRingHom, ← map_eval, map_eq_zero]

theorem Proportional.ne_zero (h : Proportional x y) (hx : x ≠ 0) : y ≠ 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  exact smul_ne_zero hs hx

theorem Proportional.apply_ne_zero (h : Proportional x y) {i : κ} (ne : x i ≠ 0) : y i ≠ 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  exact mul_ne_zero hs ne

/-- Proportional vectors have the same affine coordinates. -/
theorem Proportional.div_eq (h : Proportional x y) (i j : κ) : y i / y j = x i / x j := by
  obtain ⟨s, hs, rfl⟩ := h
  exact mul_div_mul_left _ _ hs

/-- Two vectors with the same affine coordinates in a chart are proportional. -/
theorem Proportional.of_div_eq {j : κ} (ne : y j ≠ 0) (eq : ∀ i, y i / y j = x i / x j) :
    Proportional x y :=
  have chart : x j ≠ 0 := fun zero => by simpa [zero, ne] using eq j
  (div chart).trans (by simpa only [eq] using (div ne).symm)

theorem Proportional.mem_span (h : Proportional x y) : y ∈ K ∙ x :=
  (proportional_iff_span_eq.1 h).ge (Submodule.mem_span_singleton_self y)

/-- A nonzero vector on the line through `x` is proportional to `x`. -/
theorem Proportional.of_mem_span (mem : y ∈ K ∙ x) (ne : y ≠ 0) : Proportional x y :=
  have ⟨c, eq⟩ := Submodule.mem_span_singleton.1 mem
  ⟨c, left_ne_zero_of_smul (eq.trans_ne ne), eq.symm⟩

/-- A vector `u` is a multiple of `v ≠ 0` if and only if all `2 × 2` minors of the pair `u`, `v`
vanish. -/
theorem Pi.exists_eq_smul_iff_forall_mul_eq {u v : κ → K} (hv : v ≠ 0) :
    (∃ a : K, u = a • v) ↔ ∀ i j, u i * v j = u j * v i := by
  constructor
  · rintro ⟨a, rfl⟩ i j
    exact mul_right_comm a (v i) (v j)
  · obtain ⟨j, hj : v j ≠ 0⟩ := Function.ne_iff.1 hv
    exact fun minors => ⟨u j / v j, funext fun i => by simp [field, minors i j]⟩

/-- A nonzero vector `x` is proportional to `y` if and only if `y ≠ 0` and all `2 × 2` minors of the
pair `x`, `y` vanish. -/
theorem proportional_iff_forall_mul_eq (hx : x ≠ 0) :
    Proportional x y ↔ y ≠ 0 ∧ ∀ i j, x i * y j = x j * y i := by
  have minors : y ∈ K ∙ x ↔ ∀ i j, x i * y j = x j * y i := by
    simpa only [Submodule.mem_span_singleton, eq_comm, mul_comm] using
      Pi.exists_eq_smul_iff_forall_mul_eq (u := y) hx
  rw [← minors]
  exact ⟨fun h => ⟨h.ne_zero hx, h.mem_span⟩, fun ⟨ne, mem⟩ => .of_mem_span mem ne⟩

/-- **Complex projective space is Hausdorff**, in terms of vectors: nonzero limits of proportional
vectors are proportional. -/
theorem Proportional.of_tendsto {l : Filter A} [l.NeBot] {f g : A → κ → ℂ} {x y : κ → ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y))
    (h : ∀ᶠ a in l, Proportional (f a) (g a)) : Proportional x y := by
  -- The minors vanish along the filter, so in the limit.
  have minors (i j) : ∀ᶠ a in l, f a i * g a j = f a j * g a i :=
    h.mono fun a ⟨s, _, eq⟩ => by simp [eq, mul_comm, mul_left_comm]
  exact (proportional_iff_forall_mul_eq hx).2 ⟨hy, fun i j => tendsto_nhds_unique_of_eventuallyEq
    ((hf.apply_nhds i).mul (hg.apply_nhds j))
      ((hf.apply_nhds j).mul (hg.apply_nhds i)) (minors i j)⟩
