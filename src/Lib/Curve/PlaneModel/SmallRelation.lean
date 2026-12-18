import Lib.Curve.PlaneModel.Monic
import Lib.Elimination.Ideal.Cramer
import Lib.Elimination.Polynomial.Factor

/-!
# Small equations on a plane curve

This file bounds the degree and height of the equation between two functions on a plane curve. Let
`G(x, y) = 0` be a plane model of `K/k`, with `k` algebraically closed, and `S` a set of constants.
A polynomial has size `g` over `S` if it comes from an integer polynomial of degree at most `g` and
`ℓ¹`-norm at most `2 ^ g` by substituting variables and elements of `S`. A quotient of size `g` is a
quotient of the values at `(x, y)` of two such polynomials.

There are many independent polynomials in `x`, `y` of bounded size with few poles
(`IsPlaneModel.exists_linearIndependent_mem_sections`). So the genus is below `(deg G)²`, and a
function of bounded degree is a quotient of polynomials in `x`, `y` of bounded degree, with
arbitrary coefficients in `k`.

If `G` and the quotients `t`, `u` have size `g`, and `t` is transcendental, then `t` and `u` satisfy
an irreducible equation of size polynomial in `g`
(`IsPlaneModel.exists_small_isIrreducibleEquation`). For after denominators are cleared it is a
linear relation between functions of bounded size, and Cramer's rule holds on the curve
(`IsPlaneModel.hasSmallLinearRelations`). At each zero of such an equation the second coordinate is
a small root over the first (`IsIrreducibleEquation.mem_smallPolyRoots`). So the value of `t` at a
point bounds the degree and height of the value of `u`
(`IsPlaneModel.mem_smallPolyRoots_of_mem_fibre`). The main use is in `New.Corollaries.Mordell`.

Reference: cf. van den Dries, Schmidt, Bounds in the theory of polynomial rings over fields. A
nonstandard approach, 1984.
-/

open IntermediateField Module Size MvPolynomial Set

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The constants `S` together with the two coordinates `x`, `y` of a plane curve. The size of a
function on the curve is measured by writing it in terms of these elements. -/
abbrev planeGenerators (S : Set k) (x y : K) : Set K := algebraMap k K '' S ∪ range ![x, y]

/-- The coordinates have every positive size. -/
theorem coord_mem_smallFractions {S : Set k} {x y : K} {g : ℕ} (hg : 0 < g) (l : Fin 2) :
    ![x, y] l ∈ smallFractions g (planeGenerators S x y) :=
  mem_smallFractions_of_mem_smallPolyValues (mem_smallPolyValues_self hg (.inr ⟨l, rfl⟩))

/-- A monomial of degree at most `g` in two elements of `S` has size `g` over `S`. -/
theorem _root_.Size.pow_mul_pow_mem_smallPolyValues {S : Set K} {a b : K} {i j g : ℕ} (ha : a ∈ S)
    (hb : b ∈ S) (le : i + j ≤ g) : a ^ i * b ^ j ∈ smallPolyValues g S :=
  smallPolyValues_mono (by omega) subset_rfl <| mul_mem_smallPolyValues_add
    (pow_mem_smallPolyValues_mul (mem_smallPolyValues_self le_rfl ha) i)
    (pow_mem_smallPolyValues_mul (mem_smallPolyValues_self le_rfl hb) j)

/-- **A small equation from small linear relations.** Write `deg x = [K : k(x)]`; sizes are those of
the head of the file. Let `x` be nonconstant and `deg x + deg y ≤ d`. Let a factor `δ ≠ 0` take the
monomials `x ^ i y ^ j` with `i + j ≤ deg x + deg y` into a set `V`, and let the linear relations
among at most `(d + 1)²` members of `V` be spanned by those with coefficients of size `g` over `S`.
Then `x` and `y` satisfy an irreducible equation of size `g + 3 d` over `S`. -/
theorem exists_isIrreducibleEquation_mem_smallPolysOver [IsFunctionField k K] {x y δ : K}
    {d g : ℕ} {S : Set k} {V : Set K} (hx : Transcendental k x)
    (degree : finrank k⟮x⟯ K + finrank k⟮y⟯ K ≤ d)
    (rel : HasSmallLinearRelations ((d + 1) ^ 2) (smallPolyValues g S) V) (ne : δ ≠ 0)
    (monomials : ∀ i j : ℕ,
      i + j ≤ finrank k⟮x⟯ K + finrank k⟮y⟯ K → δ * (x ^ i * y ^ j) ∈ V) :
    ∃ Q ∈ smallPolysOver (g + 3 * d) S (Fin 2), IsIrreducibleEquation Q x y := by
  -- An irreducible equation `H` has degree at most `deg x + deg y`. As it is a linear relation
  -- between members of `V`, it has a small constant multiple.
  obtain ⟨H, h⟩ := exists_isIrreducibleEquation hx y
  have H_le := h.totalDegree_le_finrank_add
  replace degree : H.totalDegree ≤ d := H_le.trans degree
  replace monomials (m) (hm : m ∈ H.support) : δ * aeval ![x, y] (monomial m (1 : k)) ∈ V := by
    simpa [aeval_monomial] using monomials _ _ (totalDegree_le_iff_fin_two.1 H_le m hm)
  obtain ⟨c, c_ne, coeff_mem⟩ := rel.exists_coeff_C_mul_mem (δ • (aeval ![x, y]).toLinearMap)
    h.irreducible.ne_zero (card_support_le_pow_of_totalDegree_le degree) monomials
    (by simp [ne, h.aeval_eq_zero_iff_dvd])
  exact ⟨C c * H, mem_smallPolysOver_of_totalDegree_le
    ((totalDegree_mul ..).trans (by simpa using degree)) (fun m _ ↦ coeff_mem m) (by simp; omega),
    h.C_mul c_ne⟩

open Polynomial Bivariate in
/-- If an irreducible equation `G` of `x` and `y`, with `x` transcendental, has size `g` over the
constants `S`, then at each zero `(a, b)` of `G`, in any extension field, `b` is a root of a nonzero
polynomial in one variable of size `g` over `S` and `a`, namely `G(a, Y)`. -/
theorem IsIrreducibleEquation.mem_smallPolyRoots {G : MvPolynomial (Fin 2) k} {x y : K} {g : ℕ}
    {S : Set k} (h : IsIrreducibleEquation G x y) (hG : G ∈ smallPolysOver g S (Fin 2)) {L : Type*}
    [Field L] [Algebra k L] {a b : L} (root : aeval ![a, b] G = 0) :
    b ∈ smallPolyRoots g (algebraMap k L '' S ∪ {a}) := by
  obtain ⟨H, rfl⟩ := (equivMvPolynomial k).surjective G
  let r := H.map (Polynomial.aeval a).toRingHom
  have r_mem : r ∈ smallUnivariatePolys g (algebraMap k L '' S ∪ {a}) := by
    let φ := (mapRingHom (Polynomial.aeval a).toRingHom).comp (equivMvPolynomial k).symm.toRingHom
    simpa [φ, r] using map_mem_smallPolyValues φ
      (by simp +contextual [φ, MapsTo, or_imp, forall_and]) hG
  have r_root : r.IsRoot b := by
    rwa [aeval_equivMvPolynomial, aevalAeval_eq_eval₂, Polynomial.eval₂_eq_eval_map] at root
  refine ⟨r, r_mem, fun zero ↦ ?_, r_root⟩
  -- If `r = 0`, then `a` is a root of all coefficients of `H`. So its minimal polynomial, which is
  -- `0` for transcendental `a`, divides them.
  have dvd : .C (minpoly k a) ∣ H := (Polynomial.C_dvd_iff_dvd_coeff ..).2
    fun n ↦ minpoly.dvd k a (by simpa [r] using congr(($zero).coeff n))
  -- But `H` is irreducible and involves `Y`, so only units divide all its coefficients.
  have primitive : H.IsPrimitive := (Irreducible.of_map h.irreducible).isPrimitive
    (by simpa [degreeOf_one_equivMvPolynomial] using h.degreeOf_ne_zero)
  exact minpoly.not_isUnit k a (primitive _ dvd)

namespace IsPlaneModel

variable {g : ℕ} {S : Set k} {x y t u : K} {G : MvPolynomial (Fin 2) k}
  (model : IsPlaneModel G x y) (hG : G ∈ smallPolysOver g S (Fin 2))
  (t_mem : t ∈ smallFractions g (planeGenerators S x y))
  (u_mem : u ∈ smallFractions g (planeGenerators S x y))
include model

/-- **Cramer's rule on a plane curve.** Size `d` means: an integer polynomial of degree at most `d`
and `ℓ¹`-norm at most `2 ^ d` in the coordinates and elements of `S`. Let `G` have size `d`. Then
the linear relations among `(d + 1) ^ 2` or fewer functions of size `d` on the curve are spanned by
those with coefficients of size `8 (d + 1) ^ 4` over `S`. -/
theorem hasSmallLinearRelations {d : ℕ} (hG : G ∈ smallPolysOver d S (Fin 2)) :
    HasSmallLinearRelations ((d + 1) ^ 2) (smallPolyValues (8 * (d + 1) ^ 4) S)
      (smallPolyValues d (planeGenerators S x y)) := by
  refine ⟨zero_mem_smallPolyValues, fun m few w hw a (zero : ∑ i, a i • w i = 0) ↦ ?_⟩
  -- Lift the functions to polynomials `V i`. The relation holds up to a multiple `G R`.
  choose V small value using fun i ↦ mem_smallPolyValues_iff_exists_aeval.1 (hw i)
  obtain ⟨R, deg, eq⟩ : ∃ R, R.totalDegree ≤ d ∧ ∑ i, a i • V i = G * R :=
    exists_totalDegree_le_and_eq_mul_of_dvd ((model.aeval_eq_zero_iff_dvd _).1 (by simpa [value]))
      (le_add_right <| totalDegree_finsetSum_le fun i _ ↦
        (totalDegree_smul_le ..).trans (totalDegree_le_of_mem_smallPolysOver (small i)))
  -- This is a linear relation between the `V i` and the multiples of `G` by the monomials of `R`.
  let v : Fin m ⊕ R.support → _ := Sum.elim V fun e ↦ G * monomial e 1
  have relation : ∑ l, Sum.elim a (fun e : R.support ↦ -R.coeff e) l • v l = 0 := by
    simp [-Finset.univ_eq_attach, v, eq, ← mul_smul_comm, smul_monomial, ← Finset.mul_sum,
      R.support.sum_coe_sort fun e ↦ monomial e (R.coeff e)]
  have card : Fintype.card (Fin m ⊕ R.support) ≤ 2 * (d + 1) ^ 2 := by
    simpa [two_mul] using add_le_add few (card_support_le_pow_of_totalDegree_le deg)
  have v_mem : ∀ l, v l ∈ smallPolysOver (2 * (d + 1) ^ 2) S (Fin 2)
    | .inl i => smallPolysOver_mono (by nlinarith) subset_rfl (small i)
    | .inr e => smallPolysOver_mono (by nlinarith) subset_rfl <| mul_mem_smallPolyValues_add hG <|
      monomial_mem_smallPolysOver_add (one_mem_smallPolyValues (g := 0))
        ((le_totalDegree e.2).trans deg)
  -- By Cramer's rule for polynomials it is a combination of small ones. On the curve the multiples
  -- of `G` vanish.
  have spanned := (hasSmallLinearRelations_smallPolysOver
    (g' := 8 * (d + 1) ^ 4) (by lia)).isSpannedBy_ker card v_mem relation
  refine Submodule.span_mono ?_
    (Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft k k .inl) spanned)
  rintro _ ⟨c, ⟨c_zero : ∑ l, c l • v l = 0, c_mem⟩, rfl⟩
  refine ⟨(?_ : ∑ i, _ • w i = 0), fun _ ↦ c_mem _⟩
  simpa [v, value, model.aeval_eq_zero] using congr(aeval ![x, y] $c_zero)

variable [IsAlgClosed k]

/-- **A weak form of Riemann's inequality, with explicit sections.** For each `n` there are
`n + 1` linearly
independent polynomials in `x`, `y`, each of size at most `n` over `S`, that lie in `L(E)` for
an effective divisor `E` of degree less than `n + (deg G)²`. -/
theorem exists_linearIndependent_mem_sections (S : Set k) (n : ℕ) :
    ∃ E ≥ (0 : Divisor k K), E.deg < n + G.totalDegree ^ 2 ∧ ∃ μ : Fin (n + 1) → K,
      LinearIndependent k μ ∧ (∀ l, μ l ∈ E.sections) ∧
        ∀ l, μ l ∈ smallPolyValues n (planeGenerators S x y) := by
  -- For `N = [K : k(x)]` the monomials `x ^ i y ^ j` with `j < N` are independent. Take those with
  -- `i N + j ≤ n`.
  have := model.isFunctionField
  have := model.finiteDimensional
  set N := finrank k⟮x⟯ K
  have : NeZero N := ⟨finrank_pos.ne'⟩
  let e (l : Fin (n + 1)) : ℕ × Fin N := Nat.divModEquiv N l
  have le (l) : (e l).1 * N + (e l).2 ≤ n := ((Nat.divModEquiv N).left_inv l).trans_le l.is_le
  let μ (l) := x ^ (e l).1 * y ^ ((e l).2 : ℕ)
  have powers : LinearIndependent k (x ^ · : ℕ → K) :=
    transcendental_iff_linearIndependent_pow.1 model.transcendental
  have independent : LinearIndependent k μ :=
    (powers.mul_of_forall_mem (S := k⟮x⟯.toSubalgebra) model.linearIndependent_pow
      (pow_mem (mem_adjoin_simple_self k x))).comp e
      ((Nat.divModEquiv N).injective.comp Fin.val_injective)
  let E := (n / N) • poles k x + (N - 1) • poles k y
  have lt : N - 1 < G.totalDegree :=
    (Nat.sub_one_lt (NeZero.ne N)).trans_le model.finrank_le_totalDegree
  have deg_le := calc E.deg
    _ = (n / N * N : ℕ) + (N - 1 : ℕ) * finrank k⟮y⟯ K := by simp [E, N, deg_poles_eq_finrank]
    _ ≤ n + (N - 1 : ℕ) * G.totalDegree := by
      grw [Nat.div_mul_le_self, model.finrank_snd_le_totalDegree]
    _ < n + G.totalDegree ^ 2 := mod_cast by nlinarith only [lt]
  refine ⟨E, by apply_rules [add_nonneg, nsmul_nonneg, poles_nonneg], deg_le, μ, independent,
    fun l ↦ ?_, fun l ↦ ?_⟩
  · exact Divisor.mul_mem_sections (pow_mem_sections_poles x (Nat.div_le_div_right l.is_le))
      (pow_mem_sections_poles y (Nat.le_sub_one_of_lt (Fin.is_lt _)))
  · exact pow_mul_pow_mem_smallPolyValues (by simp) (by simp) (by nlinarith [le l, NeZero.pos N])

/-- The genus of the plane curve `G(x, y) = 0` is less than the square of the degree of `G`. -/
theorem genus_lt_totalDegree_sq : genus k K < G.totalDegree ^ 2 := by
  -- A divisor `E` with `2 g + 1` independent sections has degree at least `2 g`, so is not special.
  have := model.isFunctionField
  obtain ⟨E, effective, deg_le, μ, independent, mem, -⟩ :=
    model.exists_linearIndependent_mem_sections ∅ (2 * genus k K)
  have many : 2 * genus k K + 1 ≤ E.ell := by
    simpa using Divisor.card_le_ell_of_linearIndependent independent mem
  have large : E.ell ≤ E.deg + 1 := E.ell_le_deg_add_one effective
  have riemannRoch : E.ell = E.deg + 1 - genus k K :=
    E.ell_eq_deg_add_one_sub_genus_of_le_deg (by omega)
  zify
  omega

/-- A function of bounded degree is a quotient of polynomials in `x`, `y` of bounded degree. Let `σ`
be a fast growing sequence of bounds (`GrowthScale`). If `G` and `u` have degree at most `σ s`,
then `u` is a quotient of two values at `x`, `y` and constants of integer polynomials of degree at
most `σ (s + 10)` and `ℓ¹`-norm at most `2 ^ σ (s + 10)`. The numeral is not sharp. -/
theorem mem_smallFractions_of_finrank_le {σ : GrowthScale} {s : ℕ}
    (degree : G.totalDegree ≤ σ s) (deg : finrank k⟮u⟯ K ≤ σ s) :
    u ∈ smallFractions (σ (s + 10)) (planeGenerators (univ : Set k) x y) := by
  -- Let `V` be spanned by many independent monomials. Its members are small.
  have := model.isFunctionField
  obtain ⟨E, effective, deg_le, μ, independent, mem, μ_small⟩ :=
    model.exists_linearIndependent_mem_sections univ (σ (s + 5))
  let V := Submodule.span k (range μ)
  have small {p} (hp : p ∈ V) :
      p ∈ smallPolyValues (σ (s + 10)) (planeGenerators (univ : Set k) x y) := by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 hp
    simp only [Algebra.smul_def]
    small [μ_small]
  suffices ∃ q ∈ V, q * u ∈ V ∧ q ≠ 0 from
    have ⟨q, hq, hp, ne⟩ := this
    ⟨_, small hp, q, small hq, ne.isUnit, rfl⟩
  -- Otherwise the monomials and their multiples by `u` are independent.
  by_contra! none
  have free : LinearIndependent k (Sum.elim μ (μ · * u)) :=
    (linearIndependent_span independent).sumElim_of_quotient _ <|
      independent.map (f := V.mkQ ∘ₗ .mulRight k u) (by simpa [Submodule.disjoint_def] using none)
  -- But these are too many sections of the divisor `D`.
  let D := E + poles k u
  have section_mem : ∀ j, Sum.elim μ (μ · * u) j ∈ D.sections := Sum.forall.2
    ⟨fun i ↦ Divisor.sections_mono (le_add_of_nonneg_right (poles_nonneg u)) (mem i),
      fun i ↦ Divisor.mul_mem_sections (mem i) (mem_sections_poles u)⟩
  have many : σ (s + 5) + 1 + (σ (s + 5) + 1) ≤ D.ell := by
    simpa using Divisor.card_le_ell_of_linearIndependent free section_mem
  have few : (D.ell : ℤ) ≤ σ (s + 5) + σ s ^ 2 + σ s + 1 := by
    grw [D.ell_le_deg_add_one (add_nonneg effective (poles_nonneg u)), map_add, deg_le, degree,
      deg_poles_eq_finrank, deg]
  have le : σ s ^ 2 + σ s ≤ σ (s + 5) := by small
  linarith

include u_mem

/-- If `u` is a quotient of size `g`, so that its numerator and denominator have degree at most `g`
in `x` and `y`, then it has degree at most `2 g deg G`. -/
theorem finrank_le_of_mem_smallFractions : finrank k⟮u⟯ K ≤ g * (2 * G.totalDegree) := by
  have := model.isFunctionField
  obtain ⟨_, hp, _, hq, unit, eq⟩ := u_mem
  obtain ⟨B, hB, rfl⟩ := mem_smallPolyValues_iff_exists_aeval.1 hp
  obtain ⟨A, hA, rfl⟩ := mem_smallPolyValues_iff_exists_aeval.1 hq
  calc finrank k⟮u⟯ K
      ≤ g * (finrank k⟮x⟯ K + finrank k⟮y⟯ K) :=
        finrank_le_of_aeval_mul_eq (totalDegree_le_of_mem_smallPolysOver hA)
          (totalDegree_le_of_mem_smallPolysOver hB) unit.ne_zero eq
    _ ≤ g * (2 * G.totalDegree) := by
      grw [model.finrank_le_totalDegree, model.finrank_snd_le_totalDegree, two_mul]

include hG t_mem

/-- **Two functions on a plane curve satisfy an equation of polynomially bounded degree and
height.** A polynomial has size `g` over `S` if it is an integer polynomial of degree at most `g`
and `ℓ¹`-norm at most `2 ^ g` in its variables and elements of `S`. Let the equation `G` of the
curve and the numerators and denominators of `t`, `u` have size `g`, and let `t` be transcendental.
Then `H(t, u) = 0` for an irreducible `H` of size `(2 g) ^ 33` over `S`. The exponent `33` is not
sharp. -/
theorem exists_small_isIrreducibleEquation (ht : Transcendental k t) :
    ∃ H ∈ smallPolysOver ((2 * g) ^ 33) S (Fin 2), IsIrreducibleEquation H t u := by
  -- The degrees of `t` and `u` are bounded.
  have := model.isFunctionField
  have G_le := totalDegree_le_of_mem_smallPolysOver hG
  have pos := model.totalDegree_pos.trans_le G_le
  have degree_le : finrank k⟮t⟯ K + finrank k⟮u⟯ K ≤ 2 * g * (2 * g) := by
    grw [model.finrank_le_of_mem_smallFractions t_mem,
      model.finrank_le_of_mem_smallFractions u_mem, G_le, ← two_mul, mul_assoc]
  -- A common denominator `δ` takes the monomials in `t`, `u` of that degree to functions of size
  -- `d`.
  obtain ⟨δ, -, unit, clears⟩ := exists_mapsTo_mul_smallPolyValues (I := .univ) (z := ![t, u])
    (by simpa using ⟨t_mem, u_mem⟩) (2 * g * (2 * g))
  set d := 2 * g * (2 * g) * (2 * g + 1) with d_eq
  have le_d : 2 * g * (2 * g) + g ≤ d := by nlinarith
  -- By Cramer's rule there is a small equation `Q`.
  have cramer := model.hasSmallLinearRelations (d := d) (smallPolysOver_mono (by omega) le_rfl hG)
  obtain ⟨Q, small, hQ⟩ := exists_isIrreducibleEquation_mem_smallPolysOver ht (by omega) cramer
    unit.ne_zero fun i j le ↦
      clears (pow_mul_pow_mem_smallPolyValues (by simp) (by simp) (le.trans degree_le))
  refine ⟨Q, smallPolysOver_mono ?_ le_rfl small, hQ⟩
  have d_le : d + 1 ≤ (2 * g) ^ 5 := by nlinarith [pow_pos pos 2, pow_pos pos 3, pow_pos pos 4]
  calc 8 * (d + 1) ^ 4 + 3 * d ≤ 2 ^ 3 * (d + 1) ^ 6 := by lia
    _ ≤ (2 * g) ^ 3 * ((2 * g) ^ 5) ^ 6 := by gcongr; omega
    _ = (2 * g) ^ 33 := by ring

/-- **The value of one function bounds the value of another.** Let the equation `G` of the curve and
the numerators and denominators of `t`, `u` have size `g` over `S`. Let `t` and `u` have the values
`a` and `b` at a place. If `t` is not the constant `a`, then `b` is a root of a nonzero polynomial
of size `(2 g) ^ 33` over `S` and `a`. -/
theorem mem_smallPolyRoots_of_mem_fibre {P : Place k K} {a b : k} (ha : P ∈ fibre k t a)
    (hb : P ∈ fibre k u b) (ne : t ≠ algebraMap k K a) :
    b ∈ smallPolyRoots ((2 * g) ^ 33) (insert a S) := by
  -- The function `t` is not constant. The small equation `H` of `t`, `u` vanishes at `(a, b)`.
  obtain ⟨H, H_mem, equation⟩ :=
    model.exists_small_isIrreducibleEquation hG t_mem u_mem (fibre.transcendental ha ne)
  have root : aeval ![a, b] H = 0 :=
    P.specializesOver_of_mem_fibre (Fin.forall_fin_two.2 ⟨ha, hb⟩) H equation.aeval_eq_zero
  simpa using equation.mem_smallPolyRoots H_mem root

end IsPlaneModel

end Curve
