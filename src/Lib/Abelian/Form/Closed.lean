import Lib.Abelian.Form.InvariantField

/-!
# The invariant forms of an abelian variety are closed

Let `A` be an abelian variety over a field `K`, and `P` a point over an extension field `L`. The
values of the invariant 1-forms `ω` on a derivation `δ` of `L` are the logarithmic derivative of
`P` along `δ`. The forms are closed: `ω([δ, δ']) = δ ω(δ') - δ' ω(δ)` (`logDeriv_lie`). This is
the Maurer–Cartan equation of a commutative group. The proof differentiates along `δ` the tangent
vector `δ' P`, a point over the dual numbers `L[ε]`, once directly and once as the sum of `P` and
a vector at the origin. It is used in `Lib.Abelian.LogGroup.Abelian`.
-/

open TrivSqZeroExt

variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- A derivation `δ` extends to the dual numbers by `a + ε b ↦ δ a + ε δ b`. -/
theorem Derivation.exists_trivSqZeroExt (δ : Derivation K L L) :
    ∃ Δ : Derivation K (TrivSqZeroExt L L) (TrivSqZeroExt L L),
      ∀ z, Δ z = inl (δ z.fst) + inr (δ z.snd) := by
  let Δ : TrivSqZeroExt L L →ₗ[K] TrivSqZeroExt L L := δ.toLinearMap.prodMap δ.toLinearMap
  have split (z) : Δ z = inl (δ z.fst) + inr (δ z.snd) := (inl_fst_add_inr_snd_eq _).symm
  refine ⟨.mk' Δ fun a b ↦ ?_, split⟩
  ext
  · simp [split]
  · simp [split]
    ring

/-- **The invariant forms are closed.** The logarithmic derivative `λ` of a point satisfies
`λ([δ, δ']) = δ λ(δ') - δ' λ(δ)`. -/
theorem AbelianVariety.logDeriv_lie (A : AbelianVariety K) (P : A.points (algebraMap K L))
    (δ δ' : Derivation K L L) (a : Fin A.dim) :
    A.logDeriv ⁅δ, δ'⁆ P a = δ (A.logDeriv δ' P a) - δ' (A.logDeriv δ P a) := by
  -- Let `j = 1 + ε δ'`, and let `Δ` extend `δ`. Compute `λ(Δ)` at the point `Z = j P` in two ways.
  obtain ⟨Δ, hΔ⟩ := δ.exists_trivSqZeroExt
  let j := δ'.toTrivSqZeroExt L
  let Z := A.mapPoints j P
  have above : A.mapPoints (fstHom K L L) Z = P := by
    rw [A.mapPoints_mapPoints]
    exact (congrArg (A.mapPoints · P) (AlgHom.ext (by simp [j]))).trans (A.mapPoints_id P)
  -- Directly: `Δ j = j δ + ε [δ, δ']`.
  have direct : A.logDeriv Δ Z = fun l ↦ j (A.logDeriv δ P l) + inr (A.logDeriv ⁅δ, δ'⁆ P l) := by
    obtain ⟨U, hU, mem⟩ := P.exists_isAffineOpen_pointMem
    refine (logDeriv_eq_iff hU (mem.tangent above)).2 fun s ↦ ?_
    have bracket (x) : Δ (j x) = j (δ x) + inr (⁅δ, δ'⁆ x) := by
      ext <;> simp [hΔ, j, Derivation.commutator_apply]
    have square_zero (x y : L) : inr x * j y = inr (x * y) := by ext <;> simp [j]
    simp only [Z, pointValue_mapPoints mem, bracket, (logDeriv_eq_iff hU mem).1 rfl s, map_sum,
      map_mul, add_mul, Finset.sum_add_distrib, square_zero, inr_sum]
  -- The constant point `P` contributes `λ(δ)`.
  have base : A.logDeriv Δ (A.mapPoints (inlAlgHom K L L) P) = fun l ↦ inl (A.logDeriv δ P l) :=
    A.logDeriv_mapPoints (inlAlgHom K L L) (RingHom.toSemilinearMap _)
      (by simp [hΔ, RingHom.toSemilinearMap]) P
  -- The translate `E` of `Z` to the origin contributes `ε δ λ(δ')`, as values there are constants.
  let E := Z - A.mapPoints (inlAlgHom K L L) P
  have origin : A.logDeriv Δ E = fun l ↦ inr (δ (A.logDeriv δ' P l)) := by
    have hU := A.originChart.isAffineOpen
    have mem := A.zero_mem_originChart (algebraMap K L)
    have at_zero : A.mapPoints (fstHom K L L) E = 0 := by simp [E, above]
    have constant (s) : δ (pointValue (0 : A.points (algebraMap K L)) A.originChart.U s) = 0 := by
      simpa using (logDeriv_eq_iff hU mem).1 (map_zero (A.logDeriv δ)) s
    have coordinates : A.tangentCoord E = A.logDeriv δ' P := by simp [E, Z, j, logDeriv]
    refine (logDeriv_eq_iff hU (mem.tangent at_zero)).2 fun s ↦ ?_
    ext <;> simp [hΔ, fst_pointValue mem at_zero, snd_pointValue_eq_sum hU mem at_zero, constant,
      coordinates, fst_sum, snd_sum, mul_comm]
  -- Compare the coefficients of `ε`.
  rw [map_sub, direct, base] at origin
  simpa [j, eq_sub_iff_add_eq'] using congr(($origin a).snd)
