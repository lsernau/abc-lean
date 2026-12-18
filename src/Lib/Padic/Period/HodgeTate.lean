import Lib.Padic.Period.PeriodFrame
import Lib.Padic.Period.Invariant

/-!
# Hodge–Tate representations and the Sen operator

This file shows that a representation of inertia given by a period matrix is Hodge–Tate, and proves
a weak form of Sen's theorem for it. Let `v` be a field isomorphism `ℂ ≃ ℂ_p`, let *inertia* be the
group of isometric automorphisms of `ℂ_p` that fix the residue field pointwise, and let `χ` be the
cyclotomic character. A representation `g` of inertia is *Hodge–Tate* if `τ(C) = χ(τ) ^ d C g(τ)`
for an invertible matrix `C` over `ℂ_p` and a diagonal matrix `d` of integers. Its *Sen operator* is
`-C⁻¹ d C`. This is the derivative of `g` with respect to `χ` at `τ = 1`, if the functions `τ(c)`,
`c ∈ ℂ_p`, count as constants; Tate's theorem makes such a derivative well defined
(`exists_derivative_cyclotomic`). So the Sen operator is a linear combination of the `g(τ) - 1`
(`senOperator_mem_span`), and in particular it keeps each subrepresentation.

Let `H` be a split semisimple Lie algebra over `ℤ` with a minuscule cocharacter `μ`
(`MinusculeChevalleyLattice`), and `θ : B_dR⁺ → ℂ_p` Fontaine's map, with kernel `(ξ)`. A *period
frame* is a Frobenius-invariant matrix `X` over `B_dR` with poles prescribed by `μ`, such that
`θ(μ(ξ) X)` is an automorphism of `H` that keeps the conjugacy class of `μ` (`IsPeriodFrame`). It is
like a basis of a Tate module written in crystalline cohomology. If `τ(X) = X g(τ)`, then `g` is
Hodge–Tate, with the Sen operator `-ad h` for a conjugate `h` of `μ`
(`IsPeriodFrame.exists_ad_mem_span`). The matrix `C` comes from removing the poles of `X` and
applying `θ`. The result is used in `New.Period.GaloisImage.HodgeTate`.

Reference: Tate, p-divisible groups, 1967, §4; Sen, Lie algebras of Galois groups arising from
Hodge-Tate modules, 1973, Thm 1; Brinon, Conrad, CMI Summer School notes on p-adic Hodge theory,
2009, Lemma 2.3.1, Prop 2.4.4.
-/

open Matrix MulAction GeneralLinearGroup ChevalleyLattice PadicPlace Submodule

noncomputable section

variable {m k p : ℕ} [Fact p.Prime] {v : PadicPlace p}

local notation "χ" => PadicPlace.cyclotomic v
local notation "ι" => PadicPlace.ofPadic v

variable (v) in
/-- **A form of the lemma of Serre and Tate.** Some linear form `D` on the functions on inertia
takes `τ(c) / χ(τ) ^ d` to `d c`, for each integer `d` and each `c` in `ℂ_p`. It acts like the
derivative at `τ = 1` with respect to `1 / χ`, where `χ` is the cyclotomic character. -/
theorem PadicPlace.exists_derivative_cyclotomic : ∃ D : (v.inertia → ℂ) →ₗ[ℂ] ℂ,
    ∀ (d : ℤ) (c : ℂ), D (fun τ ↦ τ • c / ι (χ τ).1 ^ d) = d * c := by
  -- Among these functions choose a basis `b` of their span, with the exponents `w`. Define `D` on
  -- it.
  let f (i : ℤ × ℂ) (τ : v.inertia) := τ • i.2 / ι (χ τ).1 ^ i.1
  obtain ⟨κ, b, -, spans, independent⟩ := exists_linearIndependent' ℂ f
  let w j := (b j).1
  let B := Module.Basis.span independent
  obtain ⟨D, extension⟩ := (B.constr ℂ fun j ↦ w j * f (b j) 1).exists_extend
  have value (j) : D (f (b j)) = w j * f (b j) 1 := by
    simpa [B] using congr($extension (B j)).trans (B.constr_basis ..)
  refine ⟨D, fun d c ↦ ?_⟩
  obtain ⟨a, eq : ∑ j ∈ a.support, a j • f (b j) = f (d, c)⟩ :=
    Finsupp.mem_span_range_iff_exists_finsupp.1 (spans.ge (subset_span ⟨(d, c), rfl⟩))
  -- Apply an element `ρ` of inertia to this equation, and compare the coefficients.
  have twist (ρ : v.inertia) (i τ) : ρ • f i τ = ι (χ ρ).1 ^ i.1 * f i (ρ * τ) := by
    simp [f, Subgroup.smul_def, apply_ofPadic_of_isometry ρ.2.abs_map, mul_zpow, ← mul_div_assoc,
      mul_div_mul_left, zpow_ne_zero]
  have coefficients (ρ : v.inertia) :
      ∀ j ∈ a.support, ρ • a j * ι (χ ρ).1 ^ w j = ι (χ ρ).1 ^ d * a j := by
    refine linearIndependent_iff'ₛ.1 independent _ _ _ (funext fun τ ↦ ?_)
    obtain ⟨τ, rfl⟩ := mul_left_surjective ρ τ
    simpa [w, Finset.smul_sum, smul_mul', twist, ← Finset.mul_sum, mul_assoc, ← eq] using
      twist ρ (d, c) τ
  -- By Tate's theorem only the terms with `w j = d` occur.
  have tate (j) (hj : j ∈ a.support) : d = w j := by_contra fun ne ↦ Finsupp.mem_support_iff.1 hj <|
    eq_zero_of_smul_mul_eq (G := ⊤) ne fun ρ _ ↦ coefficients ρ j hj
  calc D (f (d, c)) = d * f (d, c) 1 := by
        simp +contextual [← eq, value, Finset.mul_sum, ← tate, mul_left_comm]
    _ = d * c := by simp [f]

/-- **A weak form of Sen's theorem.** If `τ(C) = χ(τ) ^ d C g(τ)` for all `τ` in inertia, where `C`
is invertible and `χ(τ) ^ d` is a diagonal matrix of powers of the cyclotomic character, then
`C⁻¹ d C`, the negative of the Sen operator, is a linear combination of the matrices `g(τ) - 1`. -/
theorem PadicPlace.senOperator_mem_span {g : v.inertia → Matrix (Fin m) (Fin m) ℂ}
    {C : GL (Fin m) ℂ} {d : Fin m → ℤ}
    (eq : ∀ τ, C.1.map τ.1 = diagonal (ι (χ τ).1 ^ d ·) * (C * g τ)) :
    C⁻¹ * (diagonal (d · : _ → ℂ) * C) ∈ span ℂ (.range (g · - 1)) := by
  -- Write `g(τ) - 1 = ∑ c(τ, n) w n` in a basis `w` of the span.
  obtain ⟨D, derivative⟩ := exists_derivative_cyclotomic v
  have constant : D 1 = 0 := by simpa using! derivative 0 1
  let w := Module.finBasis ℂ (span ℂ (.range (g · - 1)))
  choose c expand using fun τ ↦ w.mem_submodule_iff'.1 (subset_span ⟨τ, rfl⟩)
  -- Read an entry of `χ(τ) ^ (-d) τ(C) - C = C (g(τ) - 1) = ∑ c(τ, n) C w n` as a function of `τ`.
  have entry (j k) : (fun τ ↦ τ • C j k / ι (χ τ).1 ^ d j) - C j k • 1 =
      ∑ n, (C * (w n).1) j k • (c · n) := funext fun τ ↦ by
    have moved : τ • C j k = _ := congr($(eq τ) j k)
    simpa [moved, zpow_ne_zero, mul_sub, Matrix.mul_sum, Matrix.sum_apply, mul_comm (c τ _)]
      using congr((C * $(expand τ)) j k)
  -- Its derivative gives `d C = C ∑ D(c(·, n)) w n`.
  have differentiated (j k) : d j * C j k = ∑ n, (C * (w n).1) j k * D (c · n) := by
    simpa only [map_sub, map_sum, map_smul, derivative, constant, smul_eq_mul, mul_zero, sub_zero]
      using congrArg D (entry j k)
  refine w.mem_submodule_iff'.2 ⟨fun n ↦ D (c · n), C.inv_mul_eq_iff_eq_mul.2 ?_⟩
  ext j k
  simp [differentiated, Matrix.mul_sum, Matrix.sum_apply, mul_comm (D _)]

namespace MinusculeChevalleyLattice.IsPeriodFrame

variable {H : MinusculeChevalleyLattice m k} {b f X} (hX : H.IsPeriodFrame b f 1 X)
  {g : v.inertia → GL (Fin m) ℚ_[p]}
  (moves : ∀ τ, X.map (DeRham.map p (inertiaHom τ)) =
    X * ((g τ).map (DeRhamPlus.ofPadic p v.ring)).map (algebraMap ..))
include hX moves

/-- **The Hodge–Tate decomposition for a period frame.**
Let `X` be a period frame, a Frobenius-invariant matrix over `B_dR` with poles prescribed by the
Hodge cocharacter `μ` of `H`, such that `θ(μ(ξ) X)` is an automorphism of `H` that keeps the class
of `μ` (`IsPeriodFrame`). Suppose that `τ(X) = X g(τ)` for all `τ` in inertia, with `g τ` over
`ℚ_p`. Then some automorphism `C` of `H ⊗ ℂ` preserves the conjugacy class of `μ` and satisfies
`τ(C) = μ(χ(τ)) C g(τ)`, where `χ` is the cyclotomic character. Here `μ(c)` is the diagonal
matrix that acts by `c ^ d` on the basis vectors of degree `d` in the grading by `μ`. -/
theorem exists_map_eq_diagonal_mul : ∃ C ∈ H.conjClassStabilizer ℂ, ∀ τ,
    C.1.map τ.1 = diagonal (ι (χ τ).1 ^ H.degree H.μ ·) * (C * (g τ).1.map ι) := by
  -- For `π = [ε] - 1` the matrix `Z = μ(π) X` has entries in `B_dR⁺`, and `C = θ(Z)` preserves the
  -- conjugacy class of `μ`.
  let e := algebraMap (DeRhamPlus p v.ring) (DeRham p v.ring)
  let q := DeRhamPlus.ofPadic p v.ring
  let θ := DeRhamPlus.theta p v.ring ℂ
  let π₀ := DeRhamPlus.ofCris p v.ring (Cris.fontainePi p v.ring)
  obtain ⟨π, hπ : π = e π₀⟩ := Cris.isUnit_pi (p := p) (O := v.ring)
  obtain ⟨Z, hZ : Z.map (DeRhamPlus.theta p v.ring _) ∈ H.conjClassStabilizer _,
      Z_eq : Z.map e = H.cocharacter H.μ π * X⟩ :=
    (cocharacter_mul_mem_iff Cris.associated_pi hπ).2 (by simpa using hX.noPole)
  have keeps : Z.map θ ∈ H.conjClassStabilizer ℂ := by
    let r : Rationalization v.ring →+* ℂ := (RingHom.id _).rationalize
    have factors : θ = r.comp (DeRhamPlus.theta p v.ring _) :=
      DeRhamPlus.ringHom_ext 0 (by simp [θ]) (by simp [θ, r])
    simpa [factors] using map_mem_classStabilizer r hZ
  refine ⟨Z.map θ, keeps, fun τ ↦ ?_⟩
  -- Let `τ π = π u` with `θ(u) = χ(τ)`. Then `τ Z = μ(u) Z g τ` over `B_dR`, so over `B_dR⁺`.
  let F₀ := DeRhamPlus.map p (inertiaHom τ)
  let F := DeRham.map p (inertiaHom τ)
  obtain ⟨u, ratio : F₀ π₀ = π₀ * u, value : θ u = ι (χ τ).1⟩ := exists_map_pi_eq τ
  have twist : π.map F.toMonoidHom = u.map e.toMonoidHom * π :=
    Units.ext (by simp [hπ, e, F, F₀, ratio, mul_comm])
  have moved : Z.map F₀ = H.cocharacter H.μ u * (Z * (g τ).map q) :=
    map_injective (f := e) DeRham.algebraMap_injective <|
      calc _ = (Z.map e).map F := (DeRham.map_map_of_deRhamPlus ..).symm
        _ = H.cocharacter H.μ (u.map e.toMonoidHom * π) * (X * ((g τ).map q).map e) := by
          rw [Z_eq, map_mul, moves, map_cocharacter, twist]
        _ = _ := by simp [Z_eq, map_cocharacter, mul_assoc]
  -- Apply `θ`, which is equivariant and `ℚ_p`-linear.
  calc (Z.map θ).1.map τ.1 = ((Z.map F₀).map θ).1 := Matrix.ext fun _ _ ↦ (theta_map ..).symm
    _ = diagonal (θ u ^ H.degree H.μ ·) * (Z.map θ * ((g τ).1.map q).map θ) := by
      simp [moved, map_cocharacter, val_cocharacter]
    _ = _ := by simp [value, θ, q, Function.comp_def]

/-- **The Sen operator of a period frame.** Let `X` be a period frame (`IsPeriodFrame`) for the
filtration of the Hodge cocharacter `μ` of the Lie algebra `H`, and let `τ(X) = X g(τ)` for all `τ`
in inertia, with `g τ` over `ℚ_p`. Then `ad h` is a linear combination of the `g(τ) - 1`, for some
`h ∈ H ⊗ ℂ` that is conjugate to `μ` under the group generated by the `exp (ad y)` with `ad y`
nilpotent. -/
theorem exists_ad_mem_span : ∃ h ∈ orbit (H.elementaryGroup (R := ℂ) ⊤) (H.coweight ℂ H.μ),
    H.ad ℂ h ∈ span ℂ (.range fun τ ↦ (g τ).1.map ι - 1) := by
  -- Take `h = C⁻¹ μ`, so that `ad h = C⁻¹ (ad μ) C`.
  obtain ⟨C, mem, decomposition⟩ := hX.exists_map_eq_diagonal_mul moves
  obtain ⟨aut, conj⟩ := mem_conjClassStabilizer_iff.1 (inv_mem mem)
  have sen : H.ad ℂ (C⁻¹.1 *ᵥ H.coweight ℂ H.μ) =
      C⁻¹.1 * (diagonal (H.degree H.μ · : _ → ℂ) * C) := by
    rw [← mul_assoc, ← C.mul_inv_eq_iff_eq_mul, ← aut, ad_coweight]
  exact ⟨_, conj, sen ▸ senOperator_mem_span decomposition⟩

end MinusculeChevalleyLattice.IsPeriodFrame
