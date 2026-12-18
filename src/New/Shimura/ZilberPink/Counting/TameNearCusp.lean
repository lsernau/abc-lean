import New.Shimura.ZilberPink.Counting.CuspParameter
import New.Shimura.ZilberPink.Counting.QuotientsOfForms
import New.Shimura.ZilberPink.Counting.TameMap

/-!
# Tameness near a cusp: automorphic forms are of Pfaffian type

This file proves, near one cusp, the substitute for the definability of the uniformising map that
the Pila–Zannier method needs; `TameOnSiegelSet` assembles the cusps. A cusp chart of the domain `X`
covers a set like a vertical strip (`coveredSet`). A *chain* is a family of functions with a Bézout
bound; a *tame set* is a polynomial image of a zero set in a chain. The *degree* bounds degrees,
the *format* the number of variables and the exponent in the bound. Main result
(`CuspChart.isTameOn_automorphicForms`): let the forms of weight `j` have dimension `O(j ^ dim X)`;
for a cusp chart and a vector `ψ` of forms of one weight, a multiple of that of the chart, the pairs
`(y, z ψ(y))`, `z ∈ ℂ`, over the covered set are tame (`IsTameOn`), as they lie in one tame set. No
oscillating function enters: the variables are taken on the quotient side, and `y` is recovered from
a period matrix.

1. A cusp chart `A` (`MovingChart`, with the case of the upper half plane) has forms `T₀, T₁, …` and
   a matrix `F` of forms. The depths `t` and ratios `w = T_i / T₀`, like `Im τ` and one modular
   function, give the point `y` (`A.point`). Free real parameters replace their inequalities
   (`CuspParameter`).
2. The quotients `f / T₀ ^ d` of forms (`quotientFamily` in `QuotientsOfForms`) make a chain. For
   their polynomials of degree `d` span only `O(d ^ N)` dimensions, `N` the number of parameters; so
   any `N + 1` of them have a relation of small degree, as algebraic functions do. The `t_j` are
   logarithms.
3. The matrix `G = F / T₀` (`frame`) solves `dG = G Ω`, like a period matrix, with `Ω`
   (`connection`) polynomial. Near the cusp `G` is controlled (`ControlledSolution`), so it can be
   adjoined (`LinearSystem`), and `y` is algebraic over it.
-/

open Complex Khovanskii Matrix SeveralVariables Set
open scoped Matrix.Norms.Operator

noncomputable section

namespace HermitianDatum

variable {n m k K s : ℕ} [NeZero K] {D : HermitianDatum n} {σ : GrowthScale}
  {Γ : Subgroup D.aut}

namespace CuspChart

-- The cusp chart `A` gives the parameters `(t, w)` near a cusp.
-- They are built from `K ^ m` forms of weight `k` for `Γ`, with coefficients monomials in the
-- `exp (t_j / K)`. In the growth scale `σ` (see `ControlledArea`) each step allows a power; `σ.dim`
-- bounds dimensions, and by `hσ` one step allows `2 ^ ·` on these. By `rank_le` the forms of weight
-- `j` have dimension `O(j ^ dim X)`.
variable (A : D.CuspChart Γ m k K)

variable (hσ : σ.DimAbsorbs (2 ^ ·)) (hm : m ≤ σ.dim s) (hn : n ≤ σ.dim s)
  (size : k + K ≤ σ s)
  (rank_le : ∀ j, Module.rank ℂ (D.formSpace Γ j) ≤ (σ s * (j + 1) ^ D.dim : ℕ))
include hσ hm hn size rank_le

/-- The algebraic part of `exists_isKhovanskiiChain_supset_quotientFamily`, before the depths `t`
are adjoined. The quotients of forms lie in a chain of algebraic functions of the parameters, in
which the derivative of `(t, w)`, the pair `(exp (-t) / 8, w)` and `G⁻¹ dG` are polynomial. -/
theorem exists_isKhovanskiiChain_hasPolyDeriv_cuspParam : ∃ ℋ ⊇ A.quotientFamily,
    IsKhovanskiiChain ℋ (σ (s + 30)) 9 ∧ HasPolyDeriv ℋ (σ (s + 30)) (cuspParam K) ∧
      IsPolyIn ℋ (σ (s + 30)) (cuspArg ∘ cuspParam K) ∧
        IsPolyIn ℋ (σ (s + 30)) (A.connection ∘ cuspParam K) := by
  -- A family becomes a chain if it has few polynomials and, once the inverse of a polynomial is
  -- adjoined, the parameters and the derivatives of all members are polynomial. We check this for
  -- the family `𝒢` of the quotients and the parameters `a_j` of the depths. Each degree comes from
  -- a lemma of `QuotientsOfForms` or `CuspParameter`; only the bound `σ (s + 20)` matters.
  have dim_le := D.dim_le_rank.trans hn
  have K_le : K ≤ σ s := by omega
  set π := cuspParam (m := m) (κ := Fin D.dim) K
  have hπ (x) : π x ∈ cuspDomain := cuspParam_mem_cuspDomain K x
  let E := (Fin m → ℝ) × (Fin D.dim ⊕ Fin D.dim → ℝ)
  let 𝒢 := A.quotientFamily
  -- The coefficients of the moving form are polynomial in the `a_j`. So `𝒢` has few polynomials,
  -- and the ratios `w` are among them.
  replace size : D.dim + k + m * (K * 2) ≤ σ (s + 5) := by small
  have few (d) :
      Module.rank ℝ (polySpace ℝ 𝒢 d) ≤ (σ (s + 20) * (d + 1) ^ Module.finrank ℝ E : ℕ) := by
    grw [A.rank_polySpace_quotientFamily_le size (fun j ↦ by grw [rank_le, σ.mono le_self_add])
      (by small), show σ (s + 5 + 9) ≤ σ (s + 20) by small]
    simp [E, two_mul]
  have ratio : IsPolyIn 𝒢 (σ (s + 6)) fun x ↦ (π x).2 := (A.isPolyIn_ratio size).mono (by small)
  have depth : IsPolyIn 𝒢 1 Prod.fst := isPolyIn_adjoin _
  -- Adjoin the inverse `φ` of the polynomial `r` made of the denominators of the parametrisation,
  -- the Wronskian and the matrix of the Killing form in the frame. Then `x` is polynomial.
  let r (x) :=
    (cuspDenominator x, A.denominator (π x), (A.frame (π x))ᵀ * D.killing ℂ * A.frame (π x))
  let φ (x) := (r x)⁻¹
  let ℋ := adjoin 𝒢 φ
  have hr : IsPolyIn 𝒢 (σ (s + 20)) r := by
    refine .prodMk ?_ (.prodMk ?_ ?_)
    · exact (isPolyIn_cuspDenominator depth ratio).mono (by small)
    · exact (A.isPolyIn_denominator size).mono (by small)
    · simpa only [← A.frame_eq (cuspParam_mem_cuspDomain K _)] using
        (A.isPolyIn_killing_mul_matrix size A.forms).mono (by small)
  have inverse (x) : r x * φ x = 1 := by
    simp [r, φ, cuspDenominator_mul_inv, A.denominator_ne_zero (hπ x),
      mul_nonsing_inv _ (A.isUnit_det_killing_frame (hπ x)), Prod.mk_one_one]
  have hφ : IsPolyIn ℋ 1 φ := isPolyIn_adjoin φ
  have subset : 𝒢 ⊆ ℋ := subset_adjoin φ
  have depth' : IsPolyIn ℋ 1 Prod.fst := depth.mono_left subset
  have ratio' : IsPolyIn ℋ (σ (s + 6)) fun x ↦ (π x).2 := ratio.mono_left subset
  have point : IsPolyIn ℋ (σ (s + 20)) id :=
    (isPolyIn_id_of_cuspParam depth' ratio' hφ.fst).mono (by small)
  have param : HasPolyDeriv ℋ (σ (s + 12)) π :=
    (hasPolyDeriv_cuspParam depth' ratio' hφ.fst).mono (by small)
  -- In `ℋ` one can divide by the power of the Wronskian.
  have divide {V d} [AddCommGroup V] [Module ℂ V] {f : E → V}
      (hf : IsPolyIn 𝒢 d fun x ↦ A.denominator (π x) • f x) : IsPolyIn ℋ (1 + d) f :=
    (hφ.snd.fst.smul (hf.mono_left subset)).congr fun x ↦
      inv_smul_smul₀ (A.denominator_ne_zero (hπ x)) _
  -- The derivatives of the members of `𝒢` are polynomial, so `ℋ` is a chain.
  have members : ∀ g ∈ 𝒢, HasPolyDeriv ℋ (g.1 + σ (s + 20)) g.2 := by
    refine forall_mem_adjoin ?_ (hasPolyDeriv_id.map (V := E) (.fst ℝ (Fin m → ℝ) _) :)
    -- For the real part of `h / T₀ ^ d` apply the chain rule; the degrees add up.
    rintro _ ⟨d, _, ⟨h, hh, rfl⟩, rfl⟩
    have outer : IsPolyIn ℋ (1 + (d + σ (s + 12))) fun x ↦ fderiv ℝ (A.quotient d · h) (π x) :=
      divide (A.isPolyIn_denominator_smul_fderiv_quotient size hh)
    have composite : HasPolyDeriv ℋ _ fun x ↦ A.quotient d (π x) h :=
      param.comp (fun x ↦ (A.differentiableAt_quotient (hπ x) h).hasFDerivAt)
        (outer.mono_left (subset_adjoin id))
    have degree : 1 + σ (s + 12) + σ (s + 12) ≤ σ (s + 20) := by small
    exact (composite.map reCLM).mono (by omega)
  have chain : IsKhovanskiiChain ℋ (σ (s + 30)) 9 :=
    isKhovanskiiChain_adjoin_inverse_of_rank_le inverse few hr point members
      (dim := by simpa [E, Module.finrank_matrix] using by small)
  -- For `Ω` divide also by the matrix of the Killing form.
  have system : IsPolyIn ℋ (1 + (1 + σ (s + 13))) (A.connection ∘ π) :=
    (hφ.snd.snd.smul (divide (A.isPolyIn_denominator_smul_connection size))).congr fun x ↦ by
      simp [φ, r, π, smul_smul, nonsing_inv_mul _ (A.isUnit_det_killing_frame (hπ x))]
  have arg : IsPolyIn ℋ (K + σ (s + 6)) (cuspArg ∘ π) := isPolyIn_cuspArg ratio' hφ.fst
  exact ⟨ℋ, subset, chain, param.mono (by small), arg.mono (by small), system.mono (by small)⟩

/-- **Quotients of forms and the depths make a chain.** A point near the cusp has *depths* `t`, like
`Im τ`, and *ratios* `w = T_i / T₀` of the forms of the chart. Read `(t, w)` as functions of free
parameters `x = (a, b)` (`cuspParam`), since chains are defined on a whole vector space;
`exp (t_j / K) = 1 + a_j²`, and `w` is algebraic in `b`. Assume the standing bounds, above all that
the forms of weight `j` have dimension `O(j ^ dim X)` (`rank_le`). Then the quotients of all forms
by powers of `T₀` (`quotientFamily`) lie in one Khovanskii chain, a family with a Bézout bound, of
degree `σ (s + 40)` and format `σ.dim (s + 40)` in the growth scale `σ`. Three maps are polynomials
of this degree in it: `(t, w)`, the pair `(exp (-t) / 8, w)` (`cuspArg`), and `G⁻¹ dG`
(`connection`) for the matrix `G = F / T₀` that replaces the period matrix. The quotients are
algebraic functions of `x`, and the depths are logarithms. -/
theorem exists_isKhovanskiiChain_supset_quotientFamily : ∃ ℋ ⊇ A.quotientFamily,
    IsKhovanskiiChain ℋ (σ (s + 40)) (σ.dim (s + 40)) ∧ IsPoly ℋ (σ (s + 40)) (cuspParam K) ∧
      IsPoly ℋ (σ (s + 40)) (cuspArg ∘ cuspParam K) ∧
        IsPoly ℋ (σ (s + 40)) (A.connection ∘ cuspParam K) := by
  -- Take the chain `ℋ` of algebraic functions and adjoin `π = (t, w)`, whose derivative is
  -- polynomial in `ℋ`.
  obtain ⟨ℋ, subset, chain, param, arg, system⟩ :=
    A.exists_isKhovanskiiChain_hasPolyDeriv_cuspParam hσ hm hn size rank_le
  set π := cuspParam (m := m) (κ := Fin D.dim) K
  have dim_le := D.dim_le_rank.trans hn
  have level : σ (s + 30) ≤ σ (s + 40) := σ.mono (by omega)
  have larger : IsKhovanskiiChain (adjoin ℋ π) (σ (s + 40)) (σ.dim (s + 40)) :=
    (chain.adjoin_of_hasPolyDeriv param).mono level
      (by simpa [Module.finrank_pi_fintype] using by small)
  -- `IsPoly` allows the coordinates of `x` as well.
  have lift : ℋ ⊆ adjoin (adjoin ℋ π) id := (subset_adjoin π).trans (subset_adjoin id)
  exact ⟨adjoin ℋ π, subset.trans (subset_adjoin π), larger, (isPoly_adjoin π).mono (σ.one_le _),
    (arg.mono_left lift).mono level, (system.mono_left lift).mono level⟩

/-- **The frame can be adjoined.** The *frame* `G = F / T₀` is the matrix that determines the point
as a period matrix does. Read the coordinates of the chart as functions of real parameters
(`cuspParam`). Some Khovanskii chain, a family with a Bézout bound, contains the quotients of forms
(`quotientFamily`), and `G` has degree at most one in it. Its degree and format are `60` steps above
the data in the growth scale `σ`. The data include the bound `O(j ^ dim X)` for the dimension of the
forms of weight `j` (`rank_le`), and `2 ^ σ.dim r ≤ σ.dim (r + 1)` for all `r` (`hσ`). -/
theorem exists_isPoly_frame : ∃ ℋ ⊇ A.quotientFamily,
    IsKhovanskiiChain ℋ (σ (s + 60)) (σ.dim (s + 60)) ∧ IsPoly ℋ 1 (A.frame ∘ cuspParam K) := by
  -- The frame is `G = exp (N t) C`, with `C` near `1` and holomorphic in `(q, w)`. It solves a
  -- linear system that is polynomial in the chain `𝒢` of the quotients and the depths. By
  -- `ControlledSolution` such a solution is controlled, so it can be adjoined.
  have dim_le := D.dim_le_rank.trans hn
  obtain ⟨𝒢, supset, chain, coords, arg, hΩ⟩ :=
    A.exists_isKhovanskiiChain_supset_quotientFamily hσ hm hn size rank_le
  set π := cuspParam (m := m) (κ := Fin D.dim) K
  let Ω := A.connection ∘ π
  have param : HasPolyDeriv 𝒢 (σ (s + 40) + σ (s + 40)) π := coords.hasPolyDeriv chain.1
  -- The frame `G` solves `dG = G Ω` in the coordinates `π = (t, w)`, so in the parameters.
  let G := A.frame ∘ π
  have hπ (x) : π x ∈ cuspDomain := cuspParam_mem_cuspDomain K x
  have frame (x) := A.differentiableAt_frame_and_log_mul_eq (hπ x)
  have solves (x) : HasFDerivAt G (G x • (Ω x ∘L fderiv ℝ π x)) x :=
    ((frame x).1.hasFDerivAt.comp x (param.1 x).hasFDerivAt).congr_fderiv <|
      ContinuousLinearMap.ext fun ξ ↦ (A.frame_mul_connection (hπ x) _).symm
  have poly : IsPoly 𝒢 (σ (s + 55)) fun x ↦ Ω x ∘L fderiv ℝ π x :=
    (hΩ.clm_comp param.2).mono (by small)
  -- The depth `t_j` moves `(q, w)` in the direction `-v j` with the speed `exp (-t_j)`.
  let t (x) := (π x).1
  let v (j) : (Fin m → ℂ) × (Fin D.dim → ℂ) := (Pi.single j 8⁻¹, 0)
  let C := A.boundedFactor
  let X (x j) := Ω x (Pi.single j 1, 0)
  have equation (x j) : A.log (Pi.single j 1) * C (cuspArg (π x)) =
      C (cuspArg (π x)) * X x j + fderiv ℂ C (cuspArg (π x)) (exp (-t x j) • v j) :=
    (frame x).2 j
  -- Both `exp (t_j) = (1 + a_j²) ^ K` and `X` are polynomial.
  have depth : IsPoly 𝒢 1 Prod.fst := (isPoly_linear .id).fst
  have growth (j) : IsPoly 𝒢 (σ (s + 40)) fun x ↦ exp (t x j) := by
    have power : IsPoly 𝒢 (K * 2) fun x ↦ (1 + x.1 j ^ 2) ^ K :=
      ((IsPolyIn.const 1).add ((isPolyIn_pi_iff.1 depth j).pow 2)).pow K
    refine ((power.map ofRealAm.toLinearMap).mono (by small)).congr fun x ↦ ?_
    simpa [NeZero.ne] using (exp_mul_cuspParam K x j K).symm
  have hX (j) : IsPoly 𝒢 (σ (s + 40)) (X · j) := isPolyIn_clm_iff.1 hΩ _
  -- So `G x * P`, for a variable matrix `P`, is controlled near `1` in a larger chain `ℋ`.
  have v_le (j) : ‖v j‖ ≤ 1 := by norm_num [v, Pi.norm_single]
  obtain ⟨ℋ, subset, larger, control⟩ :
      ∃ ℋ ⊇ 𝒢, IsKhovanskiiChain ℋ (σ (s + 55)) (σ.dim (s + 55)) ∧
        IsControlled (comap (.fst ..) ℋ) (σ (s + 55)) 1 fun z : _ × _ ↦ G z.1 * z.2 :=
    exists_isControlled_mul (C := C) linfty_opNorm_one_le A.isUnipotentExp hσ chain
      (dim := by simpa [Module.finrank_matrix] using by small)
      (near_one := A.boundedHolomorphicOnBall)
      (q_le := fun x ↦ norm_cuspArg_cuspParam_le K x) (nonneg := cuspParam_nonneg K)
      (w_le := v_le) (poly_q := arg) (poly_t := coords.fst) growth hX equation
  -- A controlled solution of a polynomial linear system can be adjoined.
  have adjoined : IsKhovanskiiChain (adjoin ℋ G) (σ (s + 60)) (σ.dim (s + 60)) :=
    (larger.adjoin_of_linearSystem solves (fun x ↦ A.isUnit_frame (hπ x)) (poly.of_subset subset)
      control).mono (by small) (by simpa [Module.finrank_matrix] using by small)
  exact ⟨adjoin ℋ G, supset.trans (subset.trans (subset_adjoin G)), adjoined, isPoly_adjoin G⟩

/-- **Forms are tame near a cusp.** Let `ψ` be a vector of forms whose weight is `j` times the
weight `k` of the forms of the cusp chart `A`. The pairs `(y, z ψ y)`, `z ∈ ℂ`, with `y` covered by
`A` lie in one tame set of such pairs over the domain: the image of a zero set, both given by
polynomials in a Khovanskii chain. This is stated in the weaker form `IsTameOn`, which passes to
unions. The chart has `m` depths `t_j`, and its coefficients are monomials in the `exp (t_j / K)`.
Let `j`, `k + K` and the growth of the dimensions of the spaces of forms be bounded by `σ s`, let
`m, n ≤ σ.dim s`, and let `2 ^ σ.dim r ≤ σ.dim (r + 1)` for all `r` (`hσ`). Then the degree is at
most `σ (s + 60)`. The format, which bounds the number of variables and governs the exponent in the
Bézout bound, is at most `σ.dim (s + 60)`. -/
theorem isTameOn_automorphicForms {j : ℕ} (hj : j ≤ σ s) {κ : Type} [Fintype κ]
    {ψ : (Fin n → ℝ) → κ → ℂ} (hψ : ∀ i, (ψ · i) ∈ D.automorphicForms Γ (k * j)) :
    IsTameOn (σ (s + 60)) (σ.dim (s + 60)) ψ A.coveredSet D.domain := by
  -- Add unknowns `z`, `y` to the parameters `x`. For the fixed vector `ν` of the chart, the point
  -- `p` with the parameters `x` has `-i p ≡ v = G ν` modulo `𝔭⁺_p`. It is the only real solution
  -- `y` of `g = 0`, that is, `⁅v, -i y⁆ = -i y - v`. The pairs are the image of the solutions under
  -- `φ = (y, z u)`, where `u = ψ / T₀ ^ j`.
  obtain ⟨ℋ, subset, chain, frame⟩ := A.exists_isPoly_frame hσ hm hn size rank_le
  set π := cuspParam (m := m) (κ := Fin D.dim) K
  have hπ (x) : π x ∈ cuspDomain := cuspParam_mem_cuspDomain K x
  let v (x) := A.frame (π x) *ᵥ A.ν
  let u (x i) := A.quotient j (π x) (D.moderateGrowthToHolomorphic ⟨_, (hψ i).1⟩)
  let Z := ((Fin m → ℝ) × (Fin D.dim ⊕ Fin D.dim → ℝ)) × ℂ × (Fin n → ℝ)
  let φ : Z → _ := fun (x, z, y) ↦ (y, z • u x)
  let g : Z → _ := fun (x, _, y) ↦ ⁅v x, hodgeCocharacter y⁆ - (hodgeCocharacter y - v x)
  have solves (x z y) : g (x, z, y) = 0 ↔ y = A.point (π x) := by
    have mem := (A.point (π x)).2
    obtain ⟨μ, eq⟩ := A.exists_smul_apply_point_eq (hπ x)
    have congruent : (A.frame (π x), 1, (π x).2) ∈ D.congruentPairs A.ν (A.point (π x)) :=
      mem_of_eq_of_mem eq.symm <|
        Submodule.smul_mem _ μ ((movingForm A.forms (π x).1).2.congruent _ mem)
    calc g (x, z, y) = 0 ↔ ⁅v x, hodgeCocharacter y⁆ = hodgeCocharacter y - v x := sub_eq_zero
      _ ↔ y = A.point (π x) := lie_eq_sub_iff_eq mem (by simpa [congruentPairs] using congruent)
  -- The vector `u x` is the value of `ψ` divided by `T₀ ^ j ≠ 0`, so it spans the same line.
  have line (x) : ℂ ∙ u x = ℂ ∙ ψ (A.point (π x)) :=
    Submodule.span_singleton_smul_eq ((A.coordForms_ne_zero (hπ x)).isUnit.inv.pow j) _
  -- So the pairs over the image `Y` of the chart are the images of the solutions.
  let Y := range fun x ↦ (A.point (π x)).1
  have eq : tautologicalLines ψ Y = φ '' {z | g z = 0} := by
    ext ⟨y, w⟩
    calc _ ↔ ∃ x, A.point (π x) = y ∧ w ∈ ℂ ∙ ψ y := exists_and_right.symm
      _ ↔ ∃ x, A.point (π x) = y ∧ w ∈ ℂ ∙ u x :=
        exists_congr fun x ↦ and_congr_right fun eq ↦ by rw [← eq, line]
      _ ↔ _ := by simp [φ, solves, Z, Submodule.mem_span_singleton, eq_comm]
  -- Both `φ` and `g` are polynomial: `u` consists of quotients of forms, `v` is linear in the
  -- frame, and the bracket is bilinear.
  let ℋ' : FunctionFamily Z := comap (.fst ..) ℋ
  have unknown : IsPoly ℋ' 1 fun z : Z ↦ z.2 := (isPoly_linear .id).snd
  have hu : IsPoly ℋ (0 + j) u := isPolyIn_pi_iff.2 fun i ↦
    (A.isPolyIn_quotient (.const _) fun _ ↦ ⟨_, hψ i, rfl⟩).mono_left
      (subset.trans (subset_adjoin _))
  have hφ : IsPoly ℋ' (1 + (0 + j)) φ :=
    (unknown.snd.mono le_self_add).prodMk (unknown.fst.smul (hu.comap _))
  have hv : IsPoly ℋ' 1 fun z ↦ v z.1 := (frame.map ((mulVecBilin ℝ ℝ).flip A.ν)).comap _
  have hy : IsPoly ℋ' 1 fun z ↦ hodgeCocharacter z.2.2 :=
    unknown.snd.map hodgeCocharacter.toLinearMap
  have bracket : IsPoly ℋ' 2 fun z ↦ ⁅v z.1, hodgeCocharacter z.2.2⁆ :=
    (hv.map ((D.ad ℂ).restrictScalars ℝ)).bilinear hy (mulVecBilin ℝ ℝ)
  have hg : IsPoly ℋ' 2 g := bracket.sub ((hy.sub hv).mono one_le_two)
  have dim : Module.finrank ℝ Z ≤ σ.dim (s + 60) :=
    calc Module.finrank ℝ Z = m + (D.dim + D.dim) + (2 + n) := by simp [Z]
      _ ≤ σ.dim (s + 60) := by small [D.dim_le_rank.trans hn]
  have tame : IsTameSet (σ (s + 60)) (σ.dim (s + 60)) (tautologicalLines ψ Y) := by
    rw [eq]
    exact .image dim (chain.comap _ Prod.fst_surjective) (hφ.mono (by small))
      (hg.mono (σ.two_le _))
  -- The image `Y` of the chart lies between the covered set and the domain.
  have covers : A.coveredSet ⊆ Y := by
    rintro _ ⟨t, w, nonneg, w_le, rfl⟩
    exact (exists_cuspParam_eq K nonneg w_le).imp fun _ ↦ congrArg (A.point · |>.1)
  have inside : Y ⊆ D.domain := range_subset_iff.2 fun x ↦ (A.point (π x)).2
  exact IsTameOn.mono tame.isTameLimit le_rfl le_rfl covers inside

end CuspChart

end HermitianDatum
