import New.Abelian.LangSilverman.Main

/-!
# The height gap, small points and the regulator

This file proves the companions of the Lang–Silverman inequality
of `Main`. Let `A` be an abelian variety over a number field `K` and `c` a projective embedding,
with canonical height `ĥ`. Let `B ≥ σ (l + 20)` for an
index `l ≥ s + 6000 (dim A + 1)` of a scale (`HasDefinitionFieldOfSmallDegree`);
a power of `2 [K : ℚ]` with exponent depending on `dim A` serves
(`exists_hasDefinitionFieldOfSmallDegree`). Then:
* A point of `A(K)` of infinite order has `ĥ ≥ 1 / B` (`one_le_mul_canonicalHeight`, for all
  `B ≥ σ l`), since by `ZarhinModel` one `n > 0` kills all points of smaller height. So `A(K)` has
  at most `B` torsion points (`encard_torsion_le`).
* For `T ∈ ℕ`, a group of rank at most `r` has at most `B (⌊√(B T)⌋ + 1) ^ r` points with `ĥ ≤ T`
  (`encard_le`).
* If `r` independent points generate `A ≠ 0` (the division points of their module over `End A` are
  Zariski dense), the Faltings height over `K` is at most `(B r) ^ r` times their regulator
  (`faltingsHeight_le_pow_mul_regulator`). Their successive minima are at least `1 / B`, so by
  Minkowski's theorem the regulator bounds the last; the points up to that height generate `A`, and
  `Main` applies.
-/

open Matrix NumberField Module ComplexTorus ProfiniteInt SiegelSpace AlgebraicNumbers

noncomputable section

namespace AbelianVariety

variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField K] {A : AbelianVariety K}
  {m : ℕ} {c : Embedding A m} {σ : GrowthScale} {s : ℕ} {S : Set (RationalPoint A)}

omit [NumberField K] in
open CategoryTheory MonObj in
/-- A set `S` of points *generates* `A` if, for some `k ≠ 0`, the points `Q` with `k Q` in the
`End A`-module spanned by `S` are Zariski dense. If `S` generates `A` and `n S` lies in the subgroup
spanned by `S'` for some `n ≠ 0`, then `S'` generates `A`. -/
theorem Generates.of_nsmul_mem_closure {S' : Set (RationalPoint A)} (generates : Generates S)
    {n : ℕ} (n_ne : n ≠ 0) (mem : ∀ P ∈ S, n • P ∈ AddSubgroup.closure S') : Generates S' := by
  -- Endomorphisms are additive, so `n` takes one module to the other.
  have module_le : endSpan S ≤ (endSpan S').comap (nsmulAddMonoidHom n) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨P, P_mem, f, hom, rfl⟩
    let φ : RationalPoint A →+ RationalPoint A := (IsMonHom.monoidHom f _).toAdditive
    have closure_le : AddSubgroup.closure S' ≤ (endSpan S').comap φ :=
      (AddSubgroup.closure_le _).2 fun Q Q_mem => AddSubgroup.subset_closure ⟨Q, Q_mem, f, hom, rfl⟩
    simpa using! closure_le (mem P P_mem)
  -- So `n k Q` lies in the second module if `k Q` lies in the first.
  obtain ⟨k, k_ne, dense⟩ := generates
  exact ⟨n * k, mul_ne_zero n_ne k_ne, fun O nonempty =>
    (dense O nonempty).imp fun Q => .imp_left fun mem => mul_nsmul' Q n k ▸ module_le mem⟩

omit [NumberField K] in
open CategoryTheory in
/-- If the multiples of `P` are Zariski dense, then `P` generates `A`. -/
theorem generates_of_dense {P : A.RationalPoint}
    (dense : Dense (⋃ n : ℤ, Set.range (n • P).toMul.left)) : Generates {P} := by
  refine ⟨1, one_ne_zero, fun U ⟨z, hz⟩ ↦ ?_⟩
  obtain ⟨_, mem, image_mem⟩ := dense.inter_open_nonempty U U.isOpen ⟨z, hz⟩
  obtain ⟨n, x, rfl⟩ := Set.mem_iUnion.1 image_mem
  have self_mem : P ∈ endSpan {P} :=
    AddSubgroup.subset_closure ⟨P, rfl, 𝟙 _, inferInstance, (Category.comp_id P.toMul).symm⟩
  refine ⟨n • P, nsmul_mem (zsmul_mem self_mem n) 1, fun y _ ↦ ?_⟩
  -- The spectrum of a field has only one point.
  obtain rfl : y = x := Subsingleton.elim (α := PrimeSpectrum K) y x
  exact mem

namespace Embedding

variable (c)
  (model : c.toMorphism.zarhinModel.periodMatrix.HasDefinitionFieldOfSmallDegree
    A.modelGroup σ s)
  {B l : ℕ} (hl : s + 6000 * (A.dim + 1) ≤ l)
include model hl

/-- **Height gap.** The canonical height `ĥ` of the embedding `c` satisfies `ĥ(P) ≥ 1 / B`
for every rational point `P` of infinite order. Here `B` is any integer with `B ≥ σ l`. The scale
`σ` bounds the data of the Zarhin model at the index `s` (`model`), and `l` is any index with
`l ≥ s + 6000 (dim A + 1)`; it is called `r` in `Main`, but here `r` is a rank. -/
theorem one_le_mul_canonicalHeight (le : σ l ≤ B) (P : RationalPoint A)
    (infinite : ¬IsOfFinAddOrder P) : 1 ≤ B * c.canonicalHeight P := by
  have nonneg : 0 ≤ c.canonicalHeight P := c.canonicalHeight_nonneg P
  by_contra! lt
  obtain ⟨n, ⟨pos, -⟩, kills⟩ :=
    c.exists_nsmul_eq_zero_of_canonicalHeight_le model hl nonneg (by grw [le, lt])
  exact infinite (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, pos, kills P le_rfl⟩)

variable (le : σ (l + 20) ≤ B)
include le

/-- **Rational torsion.** There are at most `B` torsion points over `K`, for `B ≥ σ (l + 20)`: they
have height zero, so one integer `n ≤ σ l` kills them all. -/
theorem encard_torsion_le : {P : RationalPoint A | IsOfFinAddOrder P}.encard ≤ B := by
  obtain ⟨n, ⟨pos, n_le⟩, kills⟩ :=
    c.exists_nsmul_eq_zero_of_canonicalHeight_le model hl le_rfl (by simp)
  have : NeZero n := ⟨Nat.ne_zero_of_lt pos⟩
  have zero (P) (finite : IsOfFinAddOrder P) : n • RationalPoint.toComplex (A := A) P = 0 := by
    rw [← map_nsmul, kills P (c.canonicalHeightForm.map_eq_zero_of_isOfFinAddOrder finite).le,
      map_zero]
  have dim_le : 2 * A.dim ≤ σ.dim s := le_trans (by simp; omega) model.card_le_dim
  calc {P : RationalPoint A | IsOfFinAddOrder P}.encard
      ≤ {Q : A.points (algebraMap K ℂ) | n • Q = 0}.encard :=
        Set.encard_le_encard_of_injOn (f := RationalPoint.toComplex) zero
          (AbelianVariety.pointsMap_injective (RingHom.injective _) _).injOn
    _ ≤ n ^ (2 * A.dim) := A.encard_setOf_nsmul_eq_zero_le n
    _ ≤ σ (l + 1) := mod_cast σ.pow_le_size_succ_of_le_dim n_le (by small)
    _ ≤ B := mod_cast le_trans (by small) le

/-- **Small points.** For `B ≥ σ (l + 20)` and a natural number `T`, a group of rational points of
rank at most `r` has at most `B (⌊√(B T)⌋ + 1) ^ r` points of canonical height at most `T`. For by
the height gap, two of them that are congruent modulo an integer `n > √(B T)` differ by a torsion
point. -/
theorem encard_le (r T : ℕ) (Γ : AddSubgroup (RationalPoint A)) (rank_le : Module.rank ℤ Γ ≤ r) :
    {P ∈ Γ | c.canonicalHeight P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ) := by
  have four_mul_le : 4 * σ l ≤ B := le_trans (by small) le
  refine c.canonicalHeightForm.encard_le_mul_pow_of_rank_le
    (c.one_le_mul_canonicalHeight model hl le_rfl) (c.encard_torsion_le model hl le) rank_le ?_
  calc 4 * σ l * T ≤ B * T := by gcongr
    _ < ((B * T).sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' _

/-- **The Faltings height is bounded by the regulator.** Let `A ≠ 0`, and let `P₁, …, P_r` be
`ℤ`-independent rational points that generate `A` (`Generates`); a point of infinite order on a
simple variety is an example. Let `Reg` be the determinant of their height pairing and
`H = (B r) ^ r Reg`, for `B ≥ σ (l + 20)` with `σ`, `l` as in `one_le_mul_canonicalHeight`. Then `H`
bounds `1`, `∑ log N v` over the bad primes and the Faltings height of `A` over `K`. -/
theorem faltingsHeight_le_pow_mul_regulator (dim_ne : A.dim ≠ 0) {r : ℕ}
    {P : Fin r → RationalPoint A} (independent : LinearIndependent ℤ P)
    (generates : Generates (Set.range P)) :
    A.BadPrimesAndHeightLE ((B * r) ^ r * c.regulator P) := by
  -- The set `S` of the points of height at most `t` generates too.
  let t := (B * r) ^ r * c.regulator P / σ (l + 19)
  let S := {Q | c.canonicalHeight Q ≤ t}
  obtain ⟨n, n_ne, mem⟩ : ∃ n ≠ 0, ∀ i, n • P i ∈ AddSubgroup.closure S :=
    c.canonicalHeightForm.exists_nsmul_mem_closure_le_regulator
      (c.one_le_mul_canonicalHeight model hl (by small))
      independent (σ.one_le _) (lt_of_lt_of_le (by small) le)
  have generates' : Generates S := generates.of_nsmul_mem_closure n_ne (Set.forall_mem_range.2 mem)
  have bound : A.BadPrimesAndHeightLE (σ (l + 19) * t) :=
    c.faltingsHeight_le_of_generates model dim_ne generates' (fun _ ↦ id) hl le_rfl
  rwa [mul_div_cancel₀ _ (σ.cast_pos _).ne'] at bound

end Embedding

/-! ### The choice of the scale -/

variable (c) in
/-- The bounds of the proof are at most `B = (2 d) ^ ack 7 (dim A + 1)`, where `d = [K : ℚ]`. There
are an increasing sequence of bounds `σ` (a `GrowthScale`) and a level `s` with two properties. The
principally polarised variety `(A^∨)⁴ × A⁴` (the Zarhin model) is defined over a field of degree at
most `σ s`, the torsion field that `modelGroup ≤ Aut ℂ` fixes (`HasDefinitionFieldOfSmallDegree`).
And `σ (s + 6000 (dim A + 1) + 20) ≤ B`: the induction on the dimension in
`faltingsHeight_le_of_generates` goes `6000 (dim A + 1)` levels (indices of `σ`) beyond `s`, and the
last estimates another `20`. -/
theorem Embedding.exists_hasDefinitionFieldOfSmallDegree :
    ∃ σ s, c.toMorphism.zarhinModel.periodMatrix.HasDefinitionFieldOfSmallDegree A.modelGroup σ s ∧
      σ (s + 6000 * (A.dim + 1) + 20) ≤ (2 * finrank ℚ K) ^ ack 7 (A.dim + 1) := by
  -- Take the scale with sizes polynomial in `2 d` and the dimensions of a scale `τ` that absorbs
  -- `ack 5` and is at most `ack 7 (dim A + 1)` at the levels linear in `dim A`.
  obtain ⟨τ, hτ, le_ack⟩ := GrowthScale.exists_absorbs_le_ack 5 7
  set d := finrank ℚ K
  have pos : 0 < d := finrank_pos
  let σ := τ.polySameDim (2 * d)
  let s := A.dim
  have model := c.toMorphism.hasDefinitionFieldOfSmallDegree (σ := σ) (s := s) (n := 0)
    (hσ := hτ.dimAbsorbs.polySameDim _)
    (data_le := τ.le_dim_of_le_add_two (Nat.le_add_right s 2))
    (degree_le := le_trans (by omega) (GrowthScale.le_polySameDim ..))
  refine ⟨σ, s + 20, model, ?_⟩
  set l := s + 20 + 6000 * (A.dim + 1) + 20
  have exponent_le : τ (l + 2) ≤ ack 7 (A.dim + 1) := le_ack (by omega)
  calc σ l ≤ (2 * d) ^ τ (l + 2) := τ.polySameDim_le_pow_size (by omega) l
    _ ≤ (2 * d) ^ ack 7 (A.dim + 1) := Nat.pow_le_pow_right (by omega) exponent_le

end AbelianVariety

end
