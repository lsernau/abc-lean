import Lib.Automorphic.BailyBorel.Embedding
import Lib.Polynomial.Derivative.Directional

/-!
# Covers and tangent spaces of a projective model

This file bounds the degrees of equations for covers and for tangent spaces of an arithmetic
quotient in projective space. Let `D` be a Lie algebra on `ℤⁿ` with a hermitian symmetric domain
(`HermitianDatum`), `Γ` an arithmetic group, and `Λ` a subgroup of finite index. Let `θ` be a family
of forms of weight `k` for `Λ`. Assume that `Γ` has level three, that `k` is large and that `θ`
includes forms that span the cusp forms of weight `k` for `Γ` (`GeneratesForms`); these embed the
quotient by `Γ` and near each point generate its forms. Assume also that `θ(γ y)` is a multiple of
`θ(y)`, for `γ ∈ Γ`, only if `γ ∈ Λ`.

First, near `y` the forms for `Λ` of weight divisible by `k` are rational functions of `θ` of degree
bounded by the index and the weight (`GeneratesForms.exists_mul_eq_eval`); this rests on Lagrange
interpolation at the translates of one form. Secondly, equations of bounded degree cut out the
tangent space at `θ(y)` of the affine cone over the image of `θ`
(`GeneratesForms.exists_eq_firstJet_mulVec`). They come from Cramer's rule for *Bezoutians*, the
determinants of difference quotients that equal the Wronskian on the diagonal, summed over `Λ` as
Poincaré series. Used for models in `New.Period` and in `New.Shimura.SmallForms.Deformation.Cones`.

Reference: cf. Baily, Borel, Compactification of arithmetic quotients of bounded symmetric domains,
1966, §10; for the different of a primitive element, Serre, Local Fields, III §6.
-/

open Matrix MvPolynomial Function Finset

namespace HermitianDatum

variable {n k : ℕ} {D : HermitianDatum n} {Γ Λ : Subgroup D.aut} {κ : Type}
  {θ : (Fin n → ℝ) → κ → ℂ} {y : Fin n → ℝ}

/-! ### Covers -/

/-- **Forms for a subgroup as polynomials in one of them.** Let `T ∋ 1` represent the cosets of `Λ`
in `Γ`, and let `s` and `f` be forms for `Λ` of weights `k` and `w`. Then on the domain
`f ∏_(t ≠ 1) (s ∣ t - s)` is the sum of `a_i (-s) ^ d` over `i + d = #T - 1`, with forms `a_i` for
`Γ` of weight `w + k i`. -/
theorem exists_prod_slash_sub_mul_eq_sum {T : Finset Γ}
    (hT : Subgroup.IsComplement (Λ.subgroupOf Γ : Set Γ) T) (one_mem : 1 ∈ T)
    {s f w} (hs : s ∈ D.automorphicForms Λ k) (hf : f ∈ D.automorphicForms Λ w) :
    ∃ a : ℕ → _, (∀ i, a i ∈ D.automorphicForms Γ (w + k * i)) ∧
      D.restrict ((∏ t ∈ T.erase 1, (D.slash k (D.realMatrix t) s - s)) * f) =
        ∑ p ∈ antidiagonal (#T - 1), D.restrict (a p.1 * (-s) ^ p.2) := by
  -- Let `S t = s ∣ t`. The `a_i` are the coefficients of Lagrange's interpolation polynomial
  -- `∑_t (f ∣ t) ∏_(u ≠ t) (S u + X)`. Those of a product are elementary symmetric functions `e`.
  let S (t : Γ) := D.slash k (D.realMatrix t) s
  let e (U : Finset Γ) := (U.val.map S).esymm
  let a (w f i) := ∑ t ∈ T, D.slash w (D.realMatrix t) f * e (T.erase t) i
  refine ⟨a w f, fun i => ?form, funext fun x => ?value⟩
  case form =>
    -- Sort the terms of `e T (i + 1)` by whether they contain `S t`. This gives a recursion in
    -- which only traces and symmetric functions of all translates enter.
    have split (t) (ht : t ∈ T) (i) :
        e (T.erase t) (i + 1) = e T (i + 1) - S t * e (T.erase t) i := by
      rw [show e T = (S t ::ₘ (T.erase t).val.map S).esymm by simp [e, ← Multiset.map_cons, ht]]
      simp [e, Multiset.esymm, Multiset.sum_map_mul_left]
    have recursion (w f i) : a w f (i + 1) =
        (∑ t ∈ T, D.slash w (D.realMatrix t) f) * e T (i + 1) - a (w + k) (f * s) i := by
      simp +contextual only [a, S, split, slash_mul_slash, sum_mul, mul_sub, sum_sub_distrib,
        mul_assoc]
    induction i generalizing w f with
    | zero => simpa [a, e] using sum_slash_mem_automorphicForms hT hf
    | succ i ih =>
      rw [recursion]
      exact sub_mem (mul_mem_automorphicForms (sum_slash_mem_automorphicForms hT hf)
        (esymm_slash_mem_automorphicForms hT hs _))
        (by simpa only [mul_add_one, add_assoc, add_comm k] using
          ih (mul_mem_automorphicForms hf hs))
  case value =>
    have vieta (t) (ht : t ∈ T) : ∏ u ∈ T.erase t, (S u - s) =
        ∑ p ∈ antidiagonal (#T - 1), e (T.erase t) p.1 * (-s) ^ p.2 := by
      have formula := ((T.erase t).val.map S).prod_X_add_C_eq_sum_esymm
      simpa [Nat.sum_antidiagonal_eq_sum_range_succ_mk, Polynomial.eval_finsetSum, ht,
        Polynomial.eval_multiset_prod, neg_add_eq_sub] using! congr(($formula).eval (-s))
    -- At `X = -s` the products for `t ≠ 1` have the factor `S 1 - s = 0`.
    calc _ = (∑ t ∈ T, D.slash w (D.realMatrix t) f * ∏ u ∈ T.erase t, (S u - s)) x := by
          rw [Finset.sum_apply, sum_eq_single_of_mem 1 one_mem fun t _ ne => ?_]
          · simp [S, restrict, slash_one x.2, mul_comm]
          · simp [S, prod_eq_zero (mem_erase.2 ⟨ne.symm, one_mem⟩), slash_one x.2]
      _ = (∑ p ∈ antidiagonal (#T - 1), a w f p.1 * (-s) ^ p.2) x := by
          simp +contextual only [a, vieta, mul_sum, sum_mul, mul_assoc, sum_comm (s := T)]
      _ = _ := by simp [restrict]

/-- Let `θ(t y)` not be a multiple of `θ(y)`, for the members `t` of a finite set `T`. Then one
linear combination `s` of the `θ_i` takes at `y` a value different from those of its slashes by all
`t`. -/
theorem exists_mem_span_ne_slash {T : Finset Γ} (hy : y ∈ D.domain)
    (apart : ∀ t ∈ T, ∀ b : ℂ, θ (t.1 • y) ≠ b • θ y) :
    ∃ s ∈ Submodule.span ℂ (.range fun i => (θ · i)),
      ∀ t ∈ T, D.slash k (D.realMatrix t) s y ≠ s y := by
  -- Each `t ∈ T` changes the value at `y` of some `θ_i`, and finitely many proper subspaces do not
  -- cover the span `V`.
  set V := Submodule.span ℂ (.range fun i => (θ · i))
  let J (t : Γ) := D.automorphyFactor ((D.realMatrix t).map (↑)) y ^ k
  have J_ne (t) : J t ≠ 0 := pow_ne_zero k ((isRealAut_coe t.1).automorphyFactor_ne_zero hy)
  let change (t : T) : Module.Dual ℂ (_ → ℂ) := .proj (t.1.1 • y) - J t • .proj y
  have moves (t : T) : ∃ s ∈ V, change t s ≠ 0 :=
    have ⟨i, ne⟩ := ne_iff.1 (apart t t.2 (J t))
    ⟨_, Submodule.subset_span ⟨i, rfl⟩, sub_ne_zero.2 ne⟩
  obtain ⟨s, hs, moved⟩ : ∃ s ∈ V, ∀ t, change t s ≠ 0 :=
    Module.Dual.exists_forall_mem_ne_zero_of_forall_exists _ change moves
  exact ⟨s, hs, fun t ht eq => moved ⟨t, ht⟩ <| sub_eq_zero.2 <|
    ((div_eq_iff (J_ne t)).1 eq).trans (mul_comm ..)⟩

/-- **Generation passes to covers.** Let the forms `θ` of weight `k` for `Λ` include, on the domain,
generators `z` for `Γ` (`GeneratesForms`), and let `θ(γ y)` be a multiple of `θ(y)`, for `γ ∈ Γ`,
only if `γ ∈ Λ`. There is a homogeneous polynomial `G` of degree `2 [Γ : Λ] + j` with `G(θ(y)) ≠ 0`
such that each form `f` of weight `k j` for `Λ` satisfies `G(θ) f = F(θ)` on the domain, for some
homogeneous `F` of degree `2 ([Γ : Λ] + j)`. -/
theorem GeneratesForms.exists_mul_eq_eval {ι : Type} [Fintype ι] {z : _ → ι → ℂ}
    (generates : D.GeneratesForms Γ k z) [Λ.FiniteIndex]
    (hθ : ∀ i, (θ · i) ∈ D.automorphicForms Λ k)
    (among : ∀ i, ∃ o, D.restrict (θ · o) = D.restrict (z · i)) (hy : y ∈ D.domain)
    (separates : ∀ γ ∈ Γ, ∀ b : ℂ, θ (γ • y) = b • θ y → γ ∈ Λ) (j : ℕ) :
    ∃ G : MvPolynomial κ ℂ, G.IsHomogeneous (2 * Λ.relIndex Γ + j) ∧ eval (θ y) G ≠ 0 ∧
      ∀ f ∈ D.automorphicForms Λ (k * j), ∃ F : MvPolynomial κ ℂ,
      F.IsHomogeneous (2 * (Λ.relIndex Γ + j)) ∧
        ∀ x ∈ D.domain, eval (θ x) G * f x = eval (θ x) F := by
  -- A linear form `s` in `θ` serves as a primitive element. Its different `Δ`, the product of the
  -- differences between `s` and its conjugates, does not vanish at `y`.
  obtain ⟨T, hT, one_mem, card_eq⟩ := Λ.exists_transversal Γ
  rw [← card_eq]
  have notMem (t) (ht : t ∈ T.erase 1) : t.1 ∉ Λ := fun mem => ne_of_mem_erase ht <|
    hT.eq_of_mul_inv_mem (mem_of_mem_erase ht) one_mem (by simpa)
  obtain ⟨s, linear, moved⟩ :=
    exists_mem_span_ne_slash (k := k) hy fun t ht b eq => notMem t ht (separates t t.2 b eq)
  have hs : s ∈ D.automorphicForms Λ k := Submodule.span_le.2 (Set.range_subset_iff.2 hθ) linear
  let Δ := ∏ t ∈ T.erase 1, (D.slash k (D.realMatrix t) s - s)
  have Δ_ne : Δ y ≠ 0 := by
    simpa only [Δ, Finset.prod_apply, prod_ne_zero_iff, Pi.sub_apply, sub_ne_zero]
  -- On the domain let `V` be the span of the `θ_i`. It holds `s` and the cusp forms for `Γ`, among
  -- them a boundary form (`IsBoundaryForm`) `β` with `β y ≠ 0`.
  obtain ⟨β, boundary, β_ne⟩ := generates.exists_isBoundaryForm y hy
  let V := Submodule.span ℂ (.range fun i => D.restrict (θ · i))
  have cusp : D.cuspFormSpace Γ k ≤ V :=
    generates.spans.trans (Submodule.span_mono (Set.range_subset_iff.2 among))
  have β_mem : D.restrict β ∈ V :=
    cusp ⟨β, boundedForms_anti generates.le_congruenceSubgroup boundary.mem, rfl⟩
  have s_mem : D.restrict s ∈ V := by
    simpa [V, ← Set.range_comp'] using
      Submodule.apply_mem_span_image_of_mem_span D.restrict.toLinearMap linear
  -- Now `Δ f` is a sum of terms `a_i (-s) ^ d` with forms `a_i` for `Γ`. Powers of `β` make these
  -- polynomials.
  have polynomial (j f) (hf : f ∈ D.automorphicForms Λ (k * j)) :
      D.restrict (β ^ (#T + j + 1) * Δ * f) ∈ V ^ (2 * (#T + j)) := by
    obtain ⟨a, form, eq⟩ := exists_prod_slash_sub_mul_eq_sum hT one_mem hs hf
    rw [mul_assoc, map_mul, eq, mul_sum]
    refine sum_mem fun (i, d) hi => ?_
    have cleared : D.restrict (β ^ (j + i + 1) * a i) ∈ V ^ (2 * (j + i) + 1) :=
      pow_le_pow_left' cusp _ <| boundary.pow_mul_mem Γ generates.le_congruenceSubgroup
        generates.finiteIndex _ _ (mul_add k j i ▸ form i)
    have degree : #T = i + d + 1 :=
      Nat.eq_add_of_sub_eq (card_pos.2 ⟨1, one_mem⟩) (mem_antidiagonal.1 hi).symm
    rw [degree]
    convert Submodule.mul_mem_mul cleared (Submodule.mul_mem_mul (V.pow_mem_pow β_mem (d + 1))
      (V.pow_mem_pow (neg_mem s_mem) d)) using 1
    · ring
    · simp only [map_mul, map_pow, map_neg]
      ring
  -- The denominator is `β ^ (#T + j + 1) Δ`, a polynomial in `θ` by the case `f = 1`.
  have denominator : D.restrict (β ^ (#T + j + 1) * Δ) ∈ V ^ (2 * #T + j) := by
    convert SetLike.mul_mem_graded (polynomial 0 1 one_mem_automorphicForms)
      (V.pow_mem_pow β_mem j) using 1
    simp only [map_mul, map_pow, mul_one]
    ring
  obtain ⟨G, hG, G_eq⟩ := exists_eq_eval_of_mem_span_pow denominator
  refine ⟨G, hG, G_eq y hy ▸ mul_ne_zero (pow_ne_zero _ β_ne) Δ_ne, fun f hf => ?_⟩
  simpa +contextual only [← G_eq] using! exists_eq_eval_of_mem_span_pow (polynomial j f hf)

/-! ### Tangent spaces -/

/-- **Cramer's rule with forms as coefficients.** Let `Γ` lie in the principal congruence subgroup
of level three, let `N` be the dimension of the domain, and let `T_0, …, T_(N + 1)` be forms for `Γ`
of weight `k > 0`. There are forms `g_o` with `∑ g_o T_o = 0` and `∑ g_o T_o(y) = 0` on the domain,
such that `g_i(y)` is `(-1) ^ i` times the Wronskian at `y` of all forms but `T_i`. The weight of
the `g_o` is `12 (n + 1) ^ 2 k`, where `n` is the dimension of the Lie algebra; the factor makes
Poincaré series converge. -/
theorem exists_sum_mul_eq_zero [Γ.FiniteIndex] (three : Γ ≤ D.congruenceSubgroup 3)
    (pos : 0 < k) (c : D.Chart) (hy : y ∈ D.domain) {T : Fin (D.dim + 2) → _}
    (hT : ∀ o, T o ∈ D.automorphicForms Γ k) :
    ∃ g : Fin _ → _, (∀ o, g o ∈ D.automorphicForms Γ (k * (12 * (n + 1) ^ 2))) ∧
      (∀ x ∈ D.domain, ∑ o, g o x * T o x = 0 ∧ ∑ o, g o x * T o y = 0) ∧
      ∀ i : Fin _, g i y = (-1) ^ (i : ℕ) * c.wronskian (T ∘ i.succAbove) y := by
  -- Up to sign let `B o` be the Bezoutian of all forms but `T o`. Their Poincaré series `g o`
  -- converge in this weight, are Wronskians at `y`, and keep each relation `∑ B_o t_o = 0` with
  -- forms.
  let B (o : Fin (D.dim + 2)) := (-1 : ℂ) ^ (o : ℕ) • c.bezoutian (T ∘ o.succAbove) y
  set w := k * (12 * (n + 1) ^ 2)
  let g (o) := D.poincareSeries Γ w (B o)
  have large : (D.dim + 1) * (3 * n * k + 1) + 4 * n ^ 2 ≤ k * (12 * (n + 1) ^ 2) := by
    nlinarith [Nat.mul_le_mul_right (3 * n * k + 1) D.two_mul_dim_le,
      Nat.mul_le_mul_left (n ^ 2 + n) pos]
  have mem (o) : B o ∈ D.growthLE _ :=
    Submodule.smul_mem _ _
      (c.bezoutian_apply_mem (fun _ => automorphicForms_le_growthLE k (hT _)) hy)
  have at_y (o : Fin _) : g o y = (-1) ^ (o : ℕ) * c.wronskian (T ∘ o.succAbove) y := by
    simpa [g, B, poincareSeries, slash, mul_div_assoc, tsum_mul_left] using
      c.poincareSeries_bezoutian three (t := T ∘ o.succAbove) (fun _ => hT _) hy
  have keeps {r} {t : Fin _ → _} (ht : ∀ o, t o ∈ D.automorphicForms Γ r) {x} (hx : x ∈ D.domain)
      (rule : ∀ x ∈ D.domain, ∑ o, B o x * t o x = 0) : ∑ o, g o x * t o x = 0 := by
    simpa [poincareSeries, slash] using! (poincareSeries_eq_sum large (h := 0) (ht · |>.2) mem
      (by simp +contextual [rule]) hx).symm
  -- Cramer's rule holds for the rows `secantJet`. Take the product with the vector of Hadamard's
  -- lemma, or take the first entry.
  have cramer (x) : ∑ o, B o x • c.secantJet (T o) y x = 0 := c.sum_bezoutian_smul_secantJet T
  have values (x) (hx : x ∈ D.domain) : ∑ o, B o x * T o x = 0 := by
    simpa [sum_dotProduct, c.secantJet_dotProduct (hT _).1.1 hy hx] using
      congr($(cramer x) ⬝ᵥ Fin.cons 1 (c.coord x - c.coord y))
  have constants (x) : ∑ o, B o x * T o y = 0 := by simpa using! congrFun (cramer x) 0
  refine ⟨g, fun o => boundedForms_le_automorphicForms
    (poincareSeries_mem_boundedForms large (mem o)),
    fun x hx => ⟨keeps hT hx values, ?_⟩, at_y⟩
  -- The constants `T_o(y)` are forms of weight zero.
  simpa using keeps (fun o => Submodule.smul_mem _ (T o y) one_mem_automorphicForms) hx
    (by simp [constants])

/-- **Equations of bounded degree cut out the tangent space.** Let `Γ` have level three, and let the
forms `θ` of large weight `k` for `Λ ≤ Γ` include forms `θ ∘ e` that span the cusp forms for `Γ`
(`GeneratesForms`). Let `θ(γ y)` be a multiple of `θ(y)`, for `γ ∈ Γ`, only if `γ ∈ Λ`, and let
`a ≠ 0`. If all homogeneous relations of the `θ_i` of degree at most
`2 ([Γ : Λ] + 12 (n + 1) ^ 2) + 1` have derivative zero at `a θ(y)` along `u`, then `u` is a linear
combination of `θ(y)` and the first partial derivatives of `θ` at `y` in the chart `c`. That is, `u`
is tangent to the cone over the image. Here `n` is the dimension of the Lie algebra; the degree
comes from `exists_mul_eq_eval` for forms of weight `12 (n + 1) ^ 2 k`. -/
theorem GeneratesForms.exists_eq_firstJet_mulVec [Fintype κ] {ι : Type} [Fintype ι] {e : ι → κ}
    (generates : D.GeneratesForms Γ k (θ · ∘ e)) (le : Λ ≤ Γ)
    [Λ.FiniteIndex] (hθ : ∀ i, (θ · i) ∈ D.automorphicForms Λ k) (hy : y ∈ D.domain)
    (separates : ∀ γ ∈ Γ, ∀ b : ℂ, θ (γ • y) = b • θ y → γ ∈ Λ) (c : D.Chart) {a : ℂ} (ha : a ≠ 0)
    {u : κ → ℂ} (tangent : ∀ d ≤ 2 * (Λ.relIndex Γ + 12 * (n + 1) ^ 2) + 1, ∀ P,
      IsHomogeneous P d → (∀ x ∈ D.domain, eval (θ x) P = 0) → derivAlong (a • θ y) u P = 0) :
    ∃ v, u = (of fun i => c.firstJet (θ · i) y) *ᵥ v := by
  -- The columns of the matrix `M` of jets are independent, as a Wronskian is nonzero. If `u` is not
  -- in their span, then the matrix `(u, M)` has a nonzero minor, with the rows `I` say.
  set M := of fun i => c.firstJet (θ · i) y
  obtain ⟨J, etale⟩ := generates.exists_wronskian_ne_zero c y hy
  have jets : LinearIndependent ℂ M.col :=
    linearIndependent_iff_exists_det_ne_zero.2 ⟨e ∘ J, (det_transpose _).trans_ne etale⟩
  by_contra! outside
  have notMem : u ∉ Submodule.span ℂ (.range M.col) := by
    rw [← range_mulVecLin]
    exact fun ⟨v, eq⟩ => outside v eq.symm
  obtain ⟨I, minor⟩ :=
    linearIndependent_iff_exists_det_ne_zero.1 (linearIndependent_finCons.2 ⟨jets, notMem⟩)
  -- Apply Cramer's rule to the forms `θ ∘ I`. A denominator `G` makes the `g` polynomials `Q` in
  -- `θ`.
  obtain ⟨g, form, rule, value⟩ :=
    exists_sum_mul_eq_zero (le.trans generates.le_congruenceSubgroup) generates.pos c hy (hθ <| I ·)
  obtain ⟨G, -, G_ne, rational⟩ := generates.exists_mul_eq_eval hθ (⟨e ·, rfl⟩) hy separates _
  choose Q hQ Q_eq using fun o => rational _ (form o)
  -- The rule gives two homogeneous relations.
  have first : derivAlong (a • θ y) u (∑ o, Q o * X (I o)) = 0 :=
    tangent _ le_rfl _ (.sum _ _ _ fun o _ => (hQ o).mul (isHomogeneous_X ..)) fun x hx => by
      simp [← Q_eq _ x hx, mul_assoc, ← mul_sum, (rule x hx).1]
  have second : derivAlong (a • θ y) u (∑ o, Q o * C (θ y (I o))) = 0 :=
    tangent _ le_self_add _ (.sum _ _ _ fun o _ => (hQ o).mul (isHomogeneous_C ..)) fun x hx => by
      simp [← Q_eq _ x hx, mul_assoc, ← mul_sum, (rule x hx).2]
  -- In the first minus `a` times the second the derivatives of the `Q_o` cancel.
  have relation : ∑ o, g o y * u (I o) = 0 := by
    simpa [derivAlong_mul, sum_add_distrib, mul_left_comm _ a, ← mul_sum, aeval_eq_eval,
      (hQ _).eval_smul, ← Q_eq _ y hy, mul_assoc, ha, G_ne] using congr($first - a * $second)
  -- This sum is the expansion of the minor along `u`: the cofactors are the signed Wronskians.
  refine minor <| (det_succ_row_zero _).trans <|
    .trans (sum_congr rfl fun (o : Fin _) _ => ?_) relation
  show (-1) ^ (o : ℕ) * u (I o) * (M.submatrix (I ∘ o.succAbove) id)ᵀ.det = g o y * u (I o)
  rw [det_transpose, value, mul_right_comm]
  rfl

end HermitianDatum
