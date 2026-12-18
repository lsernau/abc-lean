import Lib.Complex.Germ.Puiseux
import Lib.Field.Automorphism.GenericPoint
import Lib.Polynomial.Homogeneous.Basic
import Lib.Ramification.Unramified

/-!
# Puiseux expansions along monomial curves

This file studies the expansions of algebraic functions of coordinates `t` along the *monomial
curve* `q ↦ (q ^ b i * y i)` with exponents `b` and parameters `y` (`weightedSMul`). A *branch* of
a finite extension of `ℚ(t)` above the curve is an embedding in `ℂ((X))` that sends `t` to the point
of the curve at `q = X ^ e` (`IsPuiseuxBranch`).

If `t` is algebraically independent, a branch with `y = t` exists by Puiseux's theorem
(`exists_isPuiseuxBranch`). The degree bounds the number of branches of a given index `e` above one
curve, and the ramification index of a branch (`IsPuiseuxBranch.exists_substXPow_eq`). An
automorphism of the coefficients and a scaling of `X` move a branch to another curve
(`IsPuiseuxBranch.twist`).
`Lib.Ramification.Arc` uses branches to compare inertia at a place with the monodromy round the
origin of the curve.

Reference: Puiseux's theorem; cf. Serre, Local Fields, 1979, IV §2.
-/

open UpperHalfPlane LaurentSeries Modular Filter Set IntermediateField MvPolynomial
open Function.Periodic (qParam qParam_ne_zero)
open scoped Manifold Topology Polynomial

/-! ### Substitutions in Laurent series -/

namespace LaurentSeries

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Let `twist σ μ` apply the isomorphism `σ` to the coefficients and substitute `μ X` for `X`. Then
`f (ζ X) = g` if and only if substituting `σ ζ • X` for `X` carries the twist of `f` to that of
`g`. -/
theorem rotate_twist_eq_iff {σ : R ≃+* S} {μ : Sˣ} {ζ : Rˣ} {f g : R⸨X⸩} :
    rescale (Units.mapEquiv (σ : R ≃* S) ζ) (twist σ μ f) = twist σ μ g ↔ rescale ζ f = g := by
  simp [HahnSeries.ext_iff, _root_.funext_iff, ← map_zpow, mul_left_comm (σ _), ← map_mul]

variable {e : ℕ} [NeZero e]

/-- A series that is fixed by the rotation `X ↦ ζ X`, for a primitive `e`-th root of unity `ζ`, is a
series in `X ^ e`. -/
theorem exists_substXPow_eq {u : ℂ⸨X⸩} {ζ : ℂˣ} (primitive : IsPrimitiveRoot ζ e)
    (fixed : rescale ζ u = u) : ∃ g, substXPow e g = u := by
  -- Take the coefficients at the multiples of `e`.
  have bounded : BddBelow (Function.support fun i : ℤ ↦ u.coeff (e * i)) :=
    ⟨u.order / e, fun i ne ↦ Int.ediv_le_of_le_mul (mod_cast NeZero.pos e)
      ((HahnSeries.order_le_of_coeff_ne_zero ne).trans_eq (mul_comm ..))⟩
  refine ⟨.ofSuppBddBelow _ bounded, ?_⟩
  ext j
  obtain zero | ne := eq_or_ne (u.coeff j) 0
  · simp +contextual [coeff_substXPow_eq_ite, Int.mul_ediv_cancel', zero]
  -- A nonzero coefficient has `ζ ^ j = 1`, so `e` divides its index `j`.
  obtain ⟨i, rfl⟩ := (primitive.zpow_eq_one_iff_dvd j).1
    (Units.ext (by simpa [ne] using congr(($fixed).coeff j)))
  simp [coeff_substXPow]

end LaurentSeries

/-! ### Expansions round a puncture -/

section Puncture

variable {e : ℕ} [NeZero e] {f : ℍ → ℂ} {φ : ℂ⸨X⸩}

/-- **Cauchy's inequality.** If `|f| ≤ M` on the upper half-plane, each coefficient of the expansion
of `f` has absolute value at most `M`. -/
theorem Modular.HasQExpansion.norm_coeff_le (hf : HasQExpansion e f φ) {M : ℝ} (le : ∀ τ, ‖f τ‖ ≤ M)
    (n : ℕ) : ‖φ.coeff n‖ ≤ M := by
  -- Bound the term on the circle `|q| = r`, and let `r` tend to `1`.
  have limit : Tendsto (fun r : ℝ ↦ ‖φ.coeff n‖ * r ^ n) (𝓝[<] 1) (𝓝 ‖φ.coeff n‖) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto limit ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with r ⟨pos, lt⟩
  obtain ⟨w, eq⟩ := Complex.exists_qParam_eq (q := r) (Nat.cast_pos.2 (NeZero.pos e))
    (by simpa [abs_of_pos pos]) (mod_cast pos.ne')
  simpa [eq, abs_of_pos pos] using hf.norm_coeff_mul_le (w := w) (fun τ _ ↦ le τ) n

/-- Let two families of functions have expansions in `q = exp (2πiτ / e)`. A rotation `X ↦ ζ X` with
`ζ ^ e = 1` carries the expansions of the first to those of the second if and only if a translation
`τ ↦ τ + n` carries the functions of the first to those of the second. -/
theorem Modular.exists_rescale_eq_iff_exists_vadd {ι : Type} {f f' : ι → ℍ → ℂ} {φ φ' : ι → ℂ⸨X⸩}
    (hf : ∀ a, HasQExpansion e (f a) (φ a)) (hf' : ∀ a, HasQExpansion e (f' a) (φ' a)) :
    (∃ ζ : ℂˣ, ζ ^ e = 1 ∧ ∀ a, rescale ζ (φ a) = φ' a) ↔
      ∃ n : ℕ, ∀ τ a, f a ((n : ℝ) +ᵥ τ) = f' a τ := by
  -- The translation by `n` is the rotation by `exp (2πi n / e)`, and these are the roots of unity.
  constructor
  · rintro ⟨ζ, root, eq⟩
    obtain ⟨n, -, ζ_eq⟩ := (Complex.mem_rootsOfUnity e ζ).1 root
    have turn : ζ = qParam e (n : ℝ) := by simp [← ζ_eq, qParam, mul_div_assoc]
    exact ⟨n, fun τ a ↦ congrFun (((hf a).vadd turn).eq (eq a ▸ hf' a)) τ⟩
  · rintro ⟨n, eq⟩
    refine ⟨.mk0 (qParam e (n : ℝ)) (qParam_ne_zero _), ?_,
      fun a ↦ ((hf a).vadd rfl).unique (funext (eq · a) ▸ hf' a)⟩
    -- The `e`-th power of `exp (2πi n / e)` is `exp (2πi n) = 1`.
    ext
    simp [qParam, ← Complex.exp_nat_mul, mul_div_cancel₀, NeZero.ne, mul_comm _ (n : ℂ)]

/-- If a function with an expansion has a limit as the imaginary part of the argument tends to
infinity, the limit is the constant term. -/
theorem Modular.HasQExpansion.coeff_zero_eq_of_tendsto (hf : HasQExpansion e f φ) {c : ℂ}
    (limit : Tendsto f atImInfty (𝓝 c)) : φ.coeff 0 = c := by
  -- The function is bounded near the puncture, so its expansion has no pole.
  obtain ⟨ψ, hψ, regular⟩ := exists_hasQExpansion hf.mdifferentiable hf.vadd_eq (A := 0)
    (by simpa only [zpow_zero, one_mul] using! limit.isBigO_one ℝ)
  exact tendsto_nhds_unique (hf.tendsto_coeff_zero (hψ.unique hf ▸ regular)) limit

end Puncture

/-! ### Branches -/

namespace AffineBranch

variable {ι : Type} {e : ℕ} {b : ι → ℕ} {t y : ι → ℂ} {E : IntermediateField (adjoin ℚ (range t)) ℂ}
  {φ : E →+* ℂ⸨X⸩}

/-- The point at a rational number `c ≠ 0` of a monomial curve with algebraically independent
parameters has algebraically independent coordinates. -/
theorem _root_.AlgebraicIndependent.weightedSMul (hy : AlgebraicIndependent ℚ y) (b : ι → ℕ)
    {c : ℚ} (ne : c ≠ 0) : AlgebraicIndependent ℚ (weightedSMul b (c : ℂ) y) := by
  -- The coordinates are the values at the parameters of polynomials of degree one.
  simpa using! hy.polynomial_aeval_of_transcendental (f := fun i ↦ .C (c ^ b i) * .X)
    fun i ↦ Polynomial.transcendental _ (by simp [ne]) (by simp [ne])

/-- On the punctured disc `q = exp (2πiτ)` a coordinate of the curve has a monomial as its
expansion of level `e`. -/
theorem hasQExpansion_weightedSMul [NeZero e] (i : ι) :
    HasQExpansion e (fun τ ↦ weightedSMul b (qParam 1 τ) y i) (.single (e * b i : ℤ) (y i)) := by
  simpa [weightedSMul, mul_comm (y i)] using
    (hasQExpansion_substXPow_iff (one_mul e)).2 (hasQExpansion_single (b i) (y i))

variable (e b y φ) in
/-- An embedding `φ` of an extension of `ℚ(t)` in `ℂ((X))` is a *branch* above the monomial curve
with the exponents `b` and the parameters `y` if it sends `t i` to `y i * (X ^ e) ^ b i`. It is a
Puiseux expansion along the curve: for instance `√t ↦ X` for `b = y = 1`, with `e = 2`. -/
def IsPuiseuxBranch : Prop :=
  ∀ i, φ ⟨t i, Ramification.generator_mem_intermediateField E i⟩ = .single (e * b i : ℤ) (y i)

/-- A function that is integral over functions without a pole has no pole. -/
theorem zero_le_orderTop_of_mem_integralOver {κ : Type} {x : κ → E}
    (regular : ∀ i, 0 ≤ (φ (x i)).orderTop) {a : E}
    (integral : ↑a ∈ integralOver ℤ (range fun i ↦ (x i : ℂ))) : 0 ≤ (φ a).orderTop := by
  -- The elements of `E` whose series has no pole form a valuation ring.
  let O := Valued.v.valuationSubring.comap φ
  have mem_iff (a : E) : a ∈ O ↔ 0 ≤ (φ a).orderTop :=
    (le_orderTop_iff_valuation_le (n := 0)).symm
  have mem (i) : x i ∈ O := (mem_iff _).2 (regular i)
  exact (mem_iff a).1 <| Ramification.integralOver_subset (range_subset_iff.2 mem) <|
    (isIntegral_adjoin_range_comp_iff (algebraMap E ℂ).toIntAlgHom Subtype.val_injective).1 integral

/-- A function that is integral over `ℤ[t]` has no pole along a branch. -/
theorem IsPuiseuxBranch.zero_le_orderTop (hφ : IsPuiseuxBranch e b y φ) {a : E}
    (integral : ↑a ∈ integralOver ℤ (range t)) : 0 ≤ (φ a).orderTop :=
  zero_le_orderTop_of_mem_integralOver (x := fun i ↦ ⟨t i, _⟩)
    (fun i ↦ hφ i ▸ (startsWith_single ..).le_orderTop (by simp [mul_nonneg])) integral

/-- The composite of a branch with a homomorphism over `ℚ(t)` is a branch. -/
theorem IsPuiseuxBranch.comp (hφ : IsPuiseuxBranch e b y φ)
    {E' : IntermediateField (adjoin ℚ (range t)) ℂ}
    (η : E' →ₐ[adjoin ℚ (range t)] E) : IsPuiseuxBranch e b y (φ.comp η.toRingHom) :=
  fun i ↦ (congrArg φ (η.commutes ⟨t i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩)).trans (hφ i)

/-- Applying `σ` to the coefficients and substituting `μ X` for `X` turns a branch with the
parameters `y i` into a branch with the parameters `y' i = (μ ^ e) ^ b i * σ (y i)`. -/
theorem IsPuiseuxBranch.twist (hφ : IsPuiseuxBranch e b y φ) (σ : ℂ →+* ℂ) (μ : ℂˣ) {y' : ι → ℂ}
    (moves : weightedSMul b (μ ^ e : ℂ) (σ ∘ y) = y') :
    IsPuiseuxBranch e b y' ((twist σ μ).comp φ) :=
  fun i ↦ by simp [hφ i, ← moves, weightedSMul, zpow_mul]

/-- Two branches of the same index `e` above the same curve agree on `ℚ(t)`. -/
theorem IsPuiseuxBranch.comp_algebraMap_eq {ψ : E →+* ℂ⸨X⸩} (hφ : IsPuiseuxBranch e b y φ)
    (hψ : IsPuiseuxBranch e b y ψ) :
    φ.comp (algebraMap (adjoin ℚ (range t)) E) = ψ.comp (algebraMap (adjoin ℚ (range t)) E) :=
  have eq : (φ.comp (algebraMap (adjoin ℚ (range t)) E)).toRatAlgHom =
      (ψ.comp (algebraMap _ E)).toRatAlgHom :=
    adjoin_algHom_ext ℚ <| by
      rintro _ ⟨i, rfl⟩
      exact (hφ i).trans (hψ i).symm
  congrArg AlgHom.toRingHom eq

/-- Two branches of the same index `e` above the same curve that agree on a primitive element are
equal. -/
theorem IsPuiseuxBranch.eq_of_apply_eq {ψ : E →+* ℂ⸨X⸩} (hφ : IsPuiseuxBranch e b y φ)
    (hψ : IsPuiseuxBranch e b y ψ) {u : E} (primitive : (adjoin ℚ (range t))⟮u⟯ = ⊤)
    (eq : φ u = ψ u) : φ = ψ :=
  RingHom.eq_of_eqOn_of_field_closure_eq_top congr(($primitive).toSubfield) <| eqOn_union.2
    ⟨forall_mem_range.2 (RingHom.congr_fun (hφ.comp_algebraMap_eq hψ)), by simpa⟩

/-- A finite extension `E` of `ℚ(t)` has at most `[E : ℚ(t)]` branches of index `e` above a curve.
-/
theorem finite_and_card_isPuiseuxBranch_le_finrank [FiniteDimensional (adjoin ℚ (range t)) E] :
    Finite {φ : E →+* ℂ⸨X⸩ | IsPuiseuxBranch e b y φ} ∧
      Nat.card {φ : E →+* ℂ⸨X⸩ | IsPuiseuxBranch e b y φ} ≤ Module.finrank
      (adjoin ℚ (range t)) E := by
  -- They agree on `K = ℚ(t)`, so they are homomorphisms of `K`-algebras.
  obtain _ | ⟨φ₀, hφ₀⟩ := isEmpty_or_nonempty {φ : E →+* ℂ⸨X⸩ | IsPuiseuxBranch e b y φ}
  · exact ⟨inferInstance, by simp⟩
  let K := adjoin ℚ (range t)
  let := (φ₀.comp (algebraMap K E)).toAlgebra
  have := Module.Free.of_divisionRing K E
  let j (φ : {φ : E →+* ℂ⸨X⸩ | IsPuiseuxBranch e b y φ}) : E →ₐ[K] ℂ⸨X⸩ :=
    ⟨φ, RingHom.congr_fun (IsPuiseuxBranch.comp_algebraMap_eq φ.2 hφ₀)⟩
  have injective : Function.Injective j := fun _ _ eq ↦ Subtype.ext congr(($eq).toRingHom)
  exact ⟨.of_injective j injective,
    (Nat.card_le_card_of_injective j injective).trans (card_algHom_le_finrank ..)⟩

/-- A finite set of branches of one index `e` above a curve has at most `[E : ℚ(t)]` members. -/
theorem card_le_finrank_of_isPuiseuxBranch [FiniteDimensional (adjoin ℚ (range t)) E]
    {B : Finset (E →+* ℂ⸨X⸩)} (branch : ∀ φ ∈ B, IsPuiseuxBranch e b y φ) :
    B.card ≤ Module.finrank (adjoin ℚ (range t)) E := by
  obtain ⟨finite, card_le⟩ := finite_and_card_isPuiseuxBranch_le_finrank (E := E)
  simpa using (Nat.card_mono finite branch).trans card_le

variable (e) in
/-- A nonzero complex number is the `e`-th power of a unit. -/
theorem _root_.Complex.exists_units_pow_eq [NeZero e] {c : ℂ} (ne : c ≠ 0) :
    ∃ μ : ℂˣ, (μ : ℂ) ^ e = c :=
  have ⟨μ, root⟩ := IsAlgClosed.exists_pow_nat_eq c (NeZero.pos e)
  ⟨.mk0 μ (ne_zero_pow (NeZero.ne e) (root.trans_ne ne)), root⟩

/-- **The ramification index is at most the degree.** Let `φ` be a branch of index `e`: it sends
`t i` to `y i * X ^ (e * b i)`. Then `e = k n` for some `k ≤ [E : ℚ(t)]` such that `φ` consists of
series in `X ^ n`: it is `ψ (X ^ n)`, where the embedding `ψ` sends `t i` to
`y i * X ^ (k * b i)`. -/
theorem IsPuiseuxBranch.exists_substXPow_eq [NeZero e] [FiniteDimensional (adjoin ℚ (range t)) E]
    (hφ : IsPuiseuxBranch e b y φ) :
    ∃ k ≤ Module.finrank (adjoin ℚ (range t)) E, ∃ (n : ℕ) (_ : NeZero n) (ψ : E →+* ℂ⸨X⸩),
      e = k * n ∧ IsPuiseuxBranch 1 (k • b) y ψ ∧ ∀ a, substXPow n (ψ a) = φ a := by
  -- The rotations act on the set `Ω` of all branches. Let `k` be the index of the stabiliser `H`.
  let Ω := {φ : E →+* ℂ⸨X⸩ | IsPuiseuxBranch e b y φ}
  obtain ⟨_, card_le⟩ : Finite Ω ∧ Nat.card Ω ≤ _ := finite_and_card_isPuiseuxBranch_le_finrank
  have rotated (ζ : rootsOfUnity e ℂ) (ψ : Ω) : (rescale ζ.1).toRingHom.comp ψ ∈ Ω :=
    ψ.2.twist (.id ℂ) ζ (by simp [(mem_rootsOfUnity' ..).1 ζ.2])
  let _ : MulAction (rootsOfUnity e ℂ) Ω :=
    { smul ζ ψ := ⟨_, rotated ζ ψ⟩
      one_smul ψ := by ext; simp [HSMul.hSMul]
      mul_smul ζ ζ' ψ := by ext; simp [HSMul.hSMul, mul_zpow, mul_assoc] }
  let H := MulAction.stabilizer (rootsOfUnity e ℂ) (⟨φ, hφ⟩ : Ω)
  -- The group `H` is cyclic. A generator `ζ` has the order `n` of `H`, and `e = k n`.
  obtain ⟨⟨ζ, fixes⟩, order⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  let n := Nat.card H
  have primitive : IsPrimitiveRoot ζ.1 n := by
    simpa [n, ← order] using IsPrimitiveRoot.orderOf ζ.1
  have eq : e = H.index * n := (H.index_mul_card.trans (Complex.card_rootsOfUnity e)).symm
  -- It fixes `φ`, so `φ` consists of series in `X ^ n`.
  obtain ⟨ψ, hψ : ∀ a, substXPow n (ψ a) = φ a⟩ :=
    RingHom.exists_comp_eq_of_forall_mem_range (substXPow (R := ℂ) n).toRingHom.injective φ
      fun a ↦ LaurentSeries.exists_substXPow_eq primitive congr(($fixes).1 a)
  refine ⟨H.index, by grw [MulAction.index_stabilizer, ncard_le_card, card_le], n, inferInstance,
    ψ, eq, fun i ↦ (substXPow n).injective ?_, hψ⟩
  generalize H.index = k at eq
  simp [hψ, hφ i, eq, mul_assoc, mul_left_comm]

variable [Fintype ι]

/-- Let `φ` embed a subfield `E` of `ℂ` in `ℂ((X))`, and let `t` and `y` be algebraically
independent tuples. Some automorphism `σ` of `ℂ` takes `t` to `y` and has this property: once `σ` is
applied to the coefficients, `φ` extends to a homomorphism that fixes the algebraic numbers. -/
theorem _root_.RingHom.exists_twist_extension {E : Type} [Field E] [Algebra E ℂ]
    (φ : E →+* ℂ⸨X⸩) (ht : AlgebraicIndependent ℚ t) (hy : AlgebraicIndependent ℚ y) :
    ∃ (σ : ℂ ≃+* ℂ) (ψ : adjoin E (algebraicClosure ℚ ℂ : Set ℂ) →+* ℂ⸨X⸩), σ ∘ t = y ∧
      (∀ a, ψ (algebraMap E _ a) = twist σ.toRingHom 1 (φ a)) ∧
      ∀ c : algebraicClosure ℚ ℂ, ψ ⟨c, subset_adjoin E _ c.2⟩ = .C c := by
  -- The minimal polynomials of the algebraic numbers split in `ℂ((X))`. So `φ` extends to `ψ` on
  -- the field `F` that they generate over `E`, and on them it is an automorphism `α`.
  let k := algebraicClosure ℚ ℂ
  let F := adjoin E (k : Set ℂ)
  let C' := algebraMap k ℂ⸨X⸩
  let := φ.toAlgebra
  have splits (c : ℂ) : ((minpoly ℚ c).map (φ.comp (algebraMap ℚ E))).Splits := by
    rw [Subsingleton.elim (φ.comp _) (HahnSeries.C.comp (algebraMap ℚ ℂ)), ← Polynomial.map_map]
    exact (IsAlgClosed.splits _).map _
  obtain ⟨ψ⟩ : Nonempty (F →ₐ[E] ℂ⸨X⸩) := nonempty_algHom_adjoin_of_splits fun c hc ↦
    ⟨.tower_top (R := ℚ) hc, IsIntegral.minpoly_splits_tower_top' hc (splits c)⟩
  let i : k →+* F := (algebraMap k ℂ).codRestrict F fun c ↦ subset_adjoin E _ c.2
  obtain ⟨α, on_k : ∀ c, C' (α c) = ψ (i c)⟩ :=
    Normal.exists_algEquiv_comp_eq ℚ C' (ψ.toRingHom.comp i) (Subsingleton.elim ..)
  -- Undo `α` by `β`, and move on to `y` by `γ`.
  obtain ⟨β, undoes : ∀ c : k, β c = α.symm c⟩ :=
    k.exists_algEquiv_extend_of_isAlgebraic (k.val.comp α.symm.toAlgHom)
  obtain ⟨γ, moves⟩ : ∃ γ : Gal(ℂ/k), γ ∘ β ∘ t = y :=
    (ht.map' β.toAlgHom.injective).algebraicClosure.exists_algEquiv_comp_eq hy.algebraicClosure
  let σ := β.toRingEquiv.trans γ.toRingEquiv
  refine ⟨σ, (twist σ.toRingHom 1).comp ψ.toRingHom, moves,
    fun a ↦ congrArg (twist σ.toRingHom 1) (ψ.commutes a), fun c ↦ ?_⟩
  calc twist σ.toRingHom 1 (ψ (i c)) = .C (γ (β (α c))) := by
        simp [← on_k, C', σ, IsScalarTower.algebraMap_apply k ℂ ℂ⸨X⸩, algebraMap_eq_hahnSeriesC]
    _ = .C c := by simpa [undoes] using congrArg _ (γ.commutes c)

variable (E) in
omit [Fintype ι] in
/-- **Existence of branches.** Let `t` be algebraically independent and `E` a finite extension of
`ℚ(t)`. Then `E` has a branch, of some index `e ≥ 1`, above each monomial curve through `t`. -/
theorem exists_isPuiseuxBranch [FiniteDimensional (adjoin ℚ (range t)) E]
    (independent : AlgebraicIndependent ℚ t) (b : ι → ℕ) :
    ∃ (e : ℕ) (_ : NeZero e) (φ : E →+* ℂ⸨X⸩), IsPuiseuxBranch e b t φ := by
  -- The monomials `m` are independent, as their values at `1` are. So their germs `j m` define an
  -- embedding `φ` of `ℚ(t)`.
  let m (i) : ℂ[X] := .monomial (b i) (t i)
  have free : AlgebraicIndependent ℚ m :=
    .of_comp ((Polynomial.aeval (1 : ℂ)).restrictScalars ℚ) (by simpa [m, Function.comp_def])
  let j : ℂ[X] →ₐ[ℂ] meromorphicGerms := Polynomial.aeval meromorphicGerms.param
  have injective : Function.Injective j :=
    transcendental_iff_injective.1 meromorphicGerms.transcendental_param
  obtain ⟨φ, value⟩ := (independent.specializesOver _).exists_algHom_adjoin
    ((free.map' (f := j.restrictScalars ℚ) injective).specializesOver t)
  -- Extend it to `E` by Puiseux's theorem, and expand in Laurent series.
  obtain ⟨N, ψ, above⟩ := meromorphicGerms.exists_comp_algebraMap_eq_expand φ.toRingHom E
  refine ⟨N, inferInstance, meromorphicGerms.val.toRingHom.comp ψ, fun i ↦ ?_⟩
  calc _ = (meromorphicGerms.expand N (φ ⟨t i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩)).val :=
        congr(($above ⟨t i, _⟩).val)
    _ = _ := by
      simp [value, j, m, algebraMap_eq_hahnSeriesC, HahnSeries.single_mul_single, mul_comm]

end AffineBranch
