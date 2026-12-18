import Lib.Elimination.Variety.Component

/-!
# Sections by general hyperplanes

A point `ξ` is a finite tuple in an extension of a field `k`, and its dimension `pointDim k ξ` is
the transcendence degree of `k(ξ)`. A zero set has dimension at most `n` if all its points have
(`ZerosDimLE`). A point of the largest dimension is generic on a component. So a positive dimension
drops on a hypersurface that contains no component of the largest dimension, for instance on almost
every real hyperplane through a given point (`ZerosDimLE.ae_sup_span`). So a bound `m + n` for it
drops to `n` on the real points of the fibres of one suitable linear map to `ℝ ^ m` through
countably many given points
(`exists_linearMap_zerosDimLE_fiber`). A zero set of dimension zero is finite. The Zariski closure
of a set of points over `k` has no larger dimension when it is taken over an extension of `k`
(`ZerosDimLE.baseChange`). The semi-rational counting theorem and the Ax–Schanuel theorem read this.
-/

open Set Filter MeasureTheory Topology

namespace MvPolynomial

variable {k L Λ : Type} [Field k] [Field L] [Algebra k L] {n : ℕ} {ξ : Λ → L}
  {I : Ideal (MvPolynomial Λ k)} {F : MvPolynomial Λ k}

/-- The zero set of the ideal `I` has dimension at most `n`: every zero, in any extension field of
`k`, generates a field of transcendence degree at most `n` over `k`. -/
def ZerosDimLE (I : Ideal (MvPolynomial Λ k)) (n : ℕ) : Prop :=
  ∀ ⦃L : Type⦄ [Field L] [Algebra k L] ⦃ξ : Λ → L⦄, ξ ∈ zeroLocus L I → pointDim k ξ ≤ n

/-- A smaller zero set has no larger dimension. -/
theorem ZerosDimLE.mono (dim : ZerosDimLE I n) {J} (le : I ≤ J) : ZerosDimLE J n :=
  fun _ _ _ _ root => dim (zeroLocus_anti_mono le root)

/-- The zeros of `I` and one more polynomial `F`. -/
theorem mem_zeroLocus_sup_span :
    ξ ∈ zeroLocus L (I ⊔ .span {F}) ↔ ξ ∈ zeroLocus L I ∧ aeval ξ F = 0 :=
  (sup_le_iff (c := RingHom.ker (aeval ξ))).trans
    (and_congr_right' (Ideal.span_singleton_le_iff_mem _))

variable [Fintype Λ]

/-- If `I` has a nonzero polynomial in any `n + 1` coordinates, its zero set has dimension at most
`n`. -/
theorem zerosDimLE_of_rename_mem
    (related : ∀ j : Fin (n + 1) → Λ, ∃ G ≠ 0, rename j G ∈ I) : ZerosDimLE I n :=
  fun _ _ _ _ zero => pointDim_le_iff_forall_not_algebraicIndependent.2 fun j free =>
    have ⟨G, ne, mem⟩ := related j
    ne (free.eq_zero_of_aeval_eq_zero G ((aeval_rename ..).symm.trans (zero _ mem)))

/-- A point has dimension zero. -/
theorem zerosDimLE_of_X_sub_C_mem {a : Λ → k} (mem : ∀ j, X j - C (a j) ∈ I) : ZerosDimLE I n := by
  -- Among `n + 1` coordinates `j` the first has the relation `X 0 - a (j 0)`, which is not zero,
  -- as it has the value `1` where `X 0 = a (j 0) + 1`.
  refine zerosDimLE_of_rename_mem fun j => ⟨X 0 - C (a (j 0)), fun zero => ?_, ?_⟩
  · simpa using congr(eval (fun _ => a (j 0) + 1) $zero)
  · simpa using mem (j 0)

/-- Extension of the base field: if the Zariski closure of a set `S` of points over `k` has
dimension at most `n`, so has its Zariski closure over an extension `K`. -/
theorem ZerosDimLE.baseChange {S : Set (Λ → k)} (dim : ZerosDimLE (vanishingIdeal k S) n)
    (K : Type) [Field K] [Algebra k K] :
    ZerosDimLE (vanishingIdeal K ((algebraMap k K ∘ ·) '' S)) n := by
  intro L _ _ ξ zero
  -- A point `ξ` of the closure over `K` is a zero of the polynomials over `k` that vanish on `S`.
  algebraize [(algebraMap K L).comp (algebraMap k K)]
  have root : ξ ∈ zeroLocus L (vanishingIdeal k S) := fun F hF => by
    rw [← aeval_map_algebraMap K]
    exact zero _ <| forall_mem_image.2 fun v hv => by
      rw [aeval_map_algebraMap, aeval_algebraMap_apply, hF v hv, map_zero]
  have le : pointDim k ξ ≤ n := dim root
  -- Coordinates that are independent over `K` are independent over `k`.
  rw [pointDim_le_iff_forall_not_algebraicIndependent] at le ⊢
  exact fun j free => le j (free.restrictScalars (algebraMap k K).injective)

/-- If the zero set of `I` has dimension at most `n`, then a zero `ξ` of dimension at least `n` is
the generic point of a component: its ideal of relations is a minimal prime of `I`. -/
theorem ZerosDimLE.ker_mem (dim : ZerosDimLE I n) (zero : ξ ∈ zeroLocus L I)
    (le : n ≤ pointDim k ξ) : RingHom.ker (aeval ξ) ∈ I.minimalPrimes := by
  obtain ⟨w, minimal, special⟩ := exists_ker_mem_minimalPrimes (y := ξ) zero
  have general := special.symm_of_pointDim_le ((dim minimal.le).trans le)
  rwa [show RingHom.ker (aeval ξ) = RingHom.ker (aeval w) from le_antisymm general special]

/-- A zero set of dimension zero is finite, as its points are components. -/
theorem ZerosDimLE.finite (dim : ZerosDimLE I 0) : (zeroLocus k I).Finite := by
  refine .of_injOn (f := fun u => RingHom.ker (aeval u)) (fun u hu => dim.ker_mem hu zero_le)
    (fun u _ v _ eq => _root_.funext fun j => ?_)
      (Ideal.finite_minimalPrimes_of_isNoetherianRing ..)
  have zero : eval u (X j - C (v j)) = 0 := eq.ge (show eval v _ = 0 by simp)
  simpa [sub_eq_zero] using zero

/-- A zero set of dimension zero has no point near `a` other than `a`. -/
theorem ZerosDimLE.eventually_eq [TopologicalSpace k] [T1Space k]
    (dim : ZerosDimLE I 0) (a : Λ → k) : ∀ᶠ u in 𝓝 a, u ∈ zeroLocus k I → u = a :=
  (eventually_nhdsWithin_iff.1 (nhdsNE_le_cofinite a dim.finite.compl_mem_cofinite)).mono fun _ =>
    not_imp_not.1

/-- The dimension drops on a hypersurface that contains only components of smaller dimension. -/
theorem ZerosDimLE.sup_span (dim : ZerosDimLE I (n + 1))
    (cuts : ∀ q ∈ I.minimalPrimes, F ∈ q → ZerosDimLE q n) : ZerosDimLE (I ⊔ .span {F}) n :=
  fun _ _ _ _ zero => le_of_not_gt fun lt =>
    have ⟨zero, root⟩ := mem_zeroLocus_sup_span.1 zero
    lt.not_ge (cuts _ (dim.ker_mem zero lt) root fun _ => id)

/-- A positive dimension drops on almost every hyperplane with real coefficients through a given
point; here `k` is `ℝ` or `ℂ`, or any extension of `ℝ`. -/
theorem ZerosDimLE.ae_sup_span [Algebra ℝ k] (dim : ZerosDimLE I (n + 1)) (a : Λ → k) :
    ∀ᵐ c : Λ → ℝ, ZerosDimLE (I ⊔ .span {∑ j, c j • (X j - C (a j))}) n := by
  -- The hyperplanes `ℓ c` that contain a component `q` are a subspace `W`, which is proper unless
  -- `q` is the point.
  classical
  let ℓ := Fintype.linearCombination ℝ fun j => (X j - C (a j) : MvPolynomial Λ k)
  have component (q : Ideal (MvPolynomial Λ k)) : ∀ᵐ c, ℓ c ∈ q → ZerosDimLE q n := by
    let W := (q.restrictScalars ℝ).comap ℓ
    by_cases top : W = ⊤
    · have point (j) : X j - C (a j) ∈ q := by
        simpa [W, ℓ] using top.ge (x := Pi.single j 1) trivial
      exact .of_forall fun _ _ => zerosDimLE_of_X_sub_C_mem point
    · have null : ∀ᵐ c, c ∉ W :=
        measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_submodule volume W top)
      exact null.mono fun c off mem => absurd mem off
  have finite := I.finite_minimalPrimes_of_isNoetherianRing _
  exact (finite.eventually_all.2 fun q _ => component q).mono fun _ => dim.sup_span

/-- **Linear sections that lower the dimension.** Take countably many real varieties `I l = 0`, each
with a point `a l` of the space. There is one linear map `π` to `ℝ ^ m` that lowers all their
dimensions by `m`: if `I l = 0` has dimension at most `m + n`, then its real points in the fibre of
`π` through `a l` have a Zariski closure of dimension at most `n`. -/
theorem exists_linearMap_zerosDimLE_fiber {ι : Type} [Countable ι] (m : ℕ)
    (I : ι → Ideal (MvPolynomial Λ ℝ)) (a : ι → Λ → ℝ) :
    ∃ π : (Λ → ℝ) →ₗ[ℝ] Fin m → ℝ, ∀ l n, ZerosDimLE (I l) (m + n) →
      ZerosDimLE (vanishingIdeal ℝ {v ∈ zeroLocus ℝ (I l) | π v = π (a l)}) n := by
  induction m generalizing I with
  | zero => exact ⟨0, fun l n dim => .mono (by simpa using dim) fun F hF v hv => hv.1 F hF⟩
  | succ m ih =>
    -- Almost every family of parallel hyperplanes `ℓ c l = 0` through the points lowers all the
    -- dimensions by one. Put such a row `c` on top of a map `π` for the sections.
    let ℓ (c : Λ → ℝ) (l) : MvPolynomial Λ ℝ := ∑ j, c j • (X j - C (a l j))
    have general : ∀ᵐ c, ∀ l n,
        ZerosDimLE (I l) (n + 1) → ZerosDimLE (I l ⊔ .span {ℓ c l}) n := by
      simp only [ae_all_iff, eventually_imp_distrib_left]
      exact fun l n dim => dim.ae_sup_span (a l)
    obtain ⟨c, lowers⟩ := general.exists
    obtain ⟨π, sections⟩ := ih fun l => I l ⊔ .span {ℓ c l}
    refine ⟨.vecCons (Fintype.linearCombination ℝ c) π, fun l n dim => ?_⟩
    convert sections l n (lowers l _ (by rwa [add_right_comm])) using 2
    ext v
    simp only [mem_ofPred_eq, mem_zeroLocus_sup_span, and_assoc]
    simp [ℓ, Fintype.linearCombination_apply, mul_sub, sub_eq_zero, mul_comm]

end MvPolynomial
