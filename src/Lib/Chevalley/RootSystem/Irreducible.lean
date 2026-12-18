import Lib.Chevalley.RootSystem.Subalgebra

/-!
# Irreducible and simply laced root systems

This file proves, without the classification, the facts on irreducible root systems behind Deligne's
list (`Lib.Chevalley.RootSystem.Deligne`). Here `H` is a Chevalley lattice (a split semisimple Lie
algebra over `ℤ`), `H.degree ν i` is the value of the root `i` on the coweight `ν`, and the norm of
`ν` is `H.form ν ν` for the Killing form. A coweight (or weight) is minuscule if its pairings with
all roots (or coroots) are `0` or `± 1`. Conjugates are taken under the Weyl group.

If the root system is irreducible (`IsSimple`), the conjugates of a nonzero coweight span. Each
nonzero minuscule coweight pairs nonintegrally with some minuscule weight
(`exists_forall_apply_ne_intCast`): take a shortest weight that does so. If two orthogonal roots
of an irreducible system pair to `1` with a minuscule coweight, and their coroots pair to `1` with a
minuscule weight, then all roots have the same length (`isSimplyLaced_of_mem_lowering`), by
comparing Cartan integers. The last section treats coweights of small norm in that case. The file
also serves the study of type `E` (`Lib.Chevalley.RootSystem.Exceptional`). Only the extras rest on
it.

Reference: Bourbaki, Lie Groups and Lie Algebras, ch. VI, §1; Humphreys, Introduction to Lie
Algebras and Representation Theory, 1972.
-/

open Matrix

namespace ChevalleyLattice

variable {n : ℕ} {H : ChevalleyLattice n} {i k : Fin n} {u : ℤ} {ν μ x v : Fin H.rank → ℤ}

/-! ### Coroots -/

/-- If two roots are not orthogonal and their two Cartan integers have the same absolute value,
their coroots have the same norm. -/
theorem form_coroot_eq_of_abs_eq (oblique : H.degree (H.coroot i) k ≠ 0)
    (eq : |H.degree (H.coroot k) i| = |H.degree (H.coroot i) k|) :
    H.form (H.coroot i) (H.coroot i) = H.form (H.coroot k) (H.coroot k) := by
  simpa [abs_of_nonneg (H.form_self_nonneg _), oblique,
    eq] using congr(|$(H.form_mul_degree_coroot_comm i k)|)

/-- An index whose coroot pairs nontrivially with some weight is that of a root. -/
theorem wt_ne_zero_of_degree_coroot (ne : H.degree (H.coroot i) k ≠ 0) : H.wt i ≠ 0 :=
  wt_ne_zero_of_degree_ne_zero (degree_coroot_ne_zero_symm ne)

/-- If there is a nonzero coweight, there is a root. -/
theorem exists_wt_ne_zero (ne : ν ≠ 0) : ∃ i, H.wt i ≠ 0 :=
  ⟨H.simpleRoot (Function.ne_iff.1 ne).choose, by simp⟩

/-! ### Irreducibility -/

variable (H) in
/-- The root system is irreducible (or empty), that is, the Lie algebra has at most one simple
factor: no nonzero coweight vanishes on a simple factor (`compactPart` is the sum of the factors on
which it does). Then for any two nonzero coweights some root vanishes on neither
(`exists_degree_ne_zero`). -/
def IsSimple : Prop := ∀ ⦃ν⦄, ν ≠ 0 → H.compactPart ℂ ν = ⊥

/-- In an irreducible root system, each root is positive on some conjugate of a given nonzero
coweight. -/
theorem exists_degree_apply_pos (simple : H.IsSimple) (ne : ν ≠ 0) (root : H.wt i ≠ 0) :
    ∃ w : H.weylGroup, 0 < H.degree (w ν) i := by
  -- It is not zero on some conjugate, and its reflection changes the sign.
  obtain ⟨w, moves⟩ := exists_degree_apply_ne_zero (simple ne) root
  exact moves.lt_or_gt.elim
    (fun neg ↦ ⟨H.reflection i * w, by simpa [degree_reflection_self]⟩) (⟨w, ·⟩)

/-- In an irreducible root system, each root takes the value one on some conjugate of a given
nonzero minuscule coweight. -/
theorem exists_degree_apply_eq_one (simple : H.IsSimple) (hμ : μ ∈ H.minuscule) (ne : μ ≠ 0)
    (root : H.wt i ≠ 0) : ∃ w : H.weylGroup, H.degree (w μ) i = 1 :=
  (exists_degree_apply_pos simple ne root).imp fun w ↦
    (le_of_abs_le (apply_mem_minuscule w hμ i)).antisymm

/-- In an irreducible root system, an element of the root lattice that vanishes on all conjugates
of a nonzero coweight is zero. -/
theorem eq_zero_of_forall_dotProduct_apply_eq_zero (simple : H.IsSimple) (ne : μ ≠ 0)
    (zero : ∀ w : H.weylGroup, v ⬝ᵥ w μ = 0) : v = 0 := by
  -- Else it is not zero on some coroot. A nonzero multiple of this is the difference of two
  -- conjugates.
  by_contra v_ne
  obtain ⟨a, acute⟩ := H.exists_mul_dotProduct_coroot_pos v_ne
  set i := H.simpleRoot a
  obtain ⟨w, pos⟩ := exists_degree_apply_pos simple ne (i := i) (by simp [i])
  have difference : H.degree (w μ) i * v ⬝ᵥ H.coroot i = 0 := by
    simpa [reflection_apply, zero, -zsmul_eq_mul] using zero (H.reflection i * w)
  exact mul_ne_zero pos.ne' (right_ne_zero_of_mul acute.ne') difference

/-! ### Minuscule weights and root lengths -/

variable (H) in
/-- The minuscule weights, zero included: the rational linear forms on the coweights that take one
of the values `0`, `1` and `-1` on every coroot. -/
def minusculeWeights : Set ((Fin H.rank → ℤ) →+ ℚ) :=
  {y | ∀ i, y (H.coroot i) ∈ ({-1, 0, 1} : Set ℚ)}

variable (H) in
/-- The root system is irreducible (or empty) and simply laced: all coroots have the same Killing
norm `2 u`. Thus `H.form / u` is the usual form, for which coroots have norm two, and `u` is twice
the Coxeter number if there is a root. -/
structure IsSimplyLaced (u : ℤ) : Prop where
  /-- The root system is irreducible. -/
  isSimple : H.IsSimple
  /-- The unit `u` is positive. -/
  pos : 0 < u
  /-- The coroot of every root has the Killing norm `2 u`. -/
  form_coroot_self : ∀ i, H.wt i ≠ 0 → H.form (H.coroot i) (H.coroot i) = 2 * u

/-- In an irreducible root system, let `m` divide the values on `ν` of the roots that are positive
on a coweight `μ ≠ 0`. Then `ν` is `m` times a coweight, as these roots generate the root
lattice. -/
theorem exists_eq_smul_of_dvd (simple : H.IsSimple) (ne : μ ≠ 0) {m : ℤ}
    (dvd : ∀ k, 0 < H.degree μ k → m ∣ H.degree ν k) : ∃ x, ν = m • x := by
  replace dvd {k} (sees : H.degree μ k ≠ 0) : m ∣ H.degree ν k :=
    sees.lt_or_gt.elim (fun neg ↦ by simpa using dvd (H.oppositeRoot k) (by simpa)) (dvd k)
  -- A root that vanishes on `μ` is the sum of two roots that do not.
  have all {i} (root : H.wt i ≠ 0) : m ∣ H.degree ν i := by
    refine (ne_or_eq (H.degree μ i) 0).elim dvd fun zero ↦ ?_
    obtain ⟨j, k, hj, hk, sum⟩ := exists_wt_eq_add (simple ne) root zero
    rw [degree_add_degree sum]
    exact dvd_add (dvd hj) (dvd hk)
  choose x eq using fun a ↦ all (i := H.simpleRoot a) (by simp)
  exact ⟨x, funext fun a ↦ by simpa using eq a⟩

/-- If `μ` lies outside a subgroup `Q` of `ℤ ^ l`, some rational linear form is integral on `Q` and
takes no integer value on the coset `μ + Q`. -/
theorem _root_.AddSubgroup.exists_forall_apply_ne_intCast
    {Q : AddSubgroup (Fin H.rank → ℤ)} (hμ : μ ∉ Q) :
    ∃ y : (Fin H.rank → ℤ) →+ ℚ, (∀ q ∈ Q, ∃ m : ℤ, y q = m) ∧ ∀ ν, ν - μ ∈ Q → ∀ m : ℤ, y ν ≠ m :=
      by
  -- Lift a character `c` of the quotient with values in `ℚ / ℤ`.
  obtain ⟨c, nonzero⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (mt (QuotientAddGroup.eq_zero_iff μ).1 hμ)
  obtain ⟨y, lift⟩ := Module.projective_lifting_property (QuotientAddGroup.mk' _).toIntLinearMap
    (c.comp (QuotientAddGroup.mk' Q)).toIntLinearMap (QuotientAddGroup.mk'_surjective _)
  have integral {ν} : (∃ m : ℤ, y ν = m) ↔ c ν = 0 := by
    have residue : (y ν : AddCircle (1 : ℚ)) = c ν := congr($lift ν)
    simp [← residue, AddSubgroup.mem_zmultiples_iff, eq_comm (b := y ν)]
  refine ⟨y, fun q hq ↦ integral.2 ?_, fun ν hν m eq ↦ nonzero ?_⟩
  · rw [(QuotientAddGroup.eq_zero_iff q).2 hq, map_zero]
  · rw [← QuotientAddGroup.eq_iff_sub_mem.2 hν, integral.1 ⟨m, eq⟩]

/-- For a nonzero minuscule coweight `μ`, some minuscule weight takes no integer value on the
conjugates of `μ`. -/
theorem exists_forall_apply_ne_intCast (hμ : μ ∈ H.minuscule) (ne : μ ≠ 0) :
    ∃ y ∈ H.minusculeWeights, ∀ (w : H.weylGroup) (m : ℤ), y (w μ) ≠ m := by
  -- Some weight has no integer value on them, as they lie in a nontrivial coset of the coroot
  -- lattice. Take one whose vector `z` of values on the coroots is shortest.
  let Z := {z : Fin n → ℤ | ∃ y : (Fin H.rank → ℤ) →+ ℚ, (∀ k, y (H.coroot k) = z k) ∧
    ∀ (w : H.weylGroup) (m : ℤ), y (w μ) ≠ m}
  have nonempty : Z.Nonempty := by
    obtain ⟨y, integral, fractional⟩ := H.corootLattice.exists_forall_apply_ne_intCast fun mem ↦
      ne (eq_zero_of_mem_corootLattice_of_mem_minuscule mem hμ)
    choose z value using fun k ↦ integral (H.coroot k) coroot_mem_corootLattice
    exact ⟨z, y, value, fun w ↦ fractional _ (apply_sub_mem_corootLattice w μ)⟩
  obtain ⟨z, ⟨y, value, fractional⟩, least⟩ :=
    (measure fun z ↦ (z ⬝ᵥ z).natAbs).wf.has_min Z nonempty
  suffices le : ∀ i, z i ≤ 1 by
    refine ⟨y, fun i ↦ ?_, fractional⟩
    have ge : -1 ≤ z i := by
      simpa [← Int.cast_le (R := ℚ), ← value, coroot_oppositeRoot, neg_le] using
        le (H.oppositeRoot i)
    obtain eq | eq | eq := Int.abs_le_one_iff.1 (abs_le.2 ⟨ge, le i⟩) <;> simp [value, eq]
  -- Let `z i ≥ 2`, and subtract the root `α` with the values `b`.
  by_contra! ⟨i, large⟩
  let α : (Fin H.rank → ℤ) →+ ℚ := .mk' (H.degree · i) (by simp)
  let b (k) := H.degree (H.coroot k) i
  have mem : z - b ∈ Z := ⟨y - α, by simp [value, b, α],
    fun w m eq ↦ fractional w (m + H.degree (w μ) i) (by simp [← eq, α])⟩
  refine least _ mem (Int.natAbs_lt_natAbs_of_nonneg_of_lt (dotProduct_self_star_nonneg _) ?_)
  -- The reflection `z - z i • b` of `z` has the same norm. So `2 z ⬝ b = z i (b ⬝ b)`, and `z - b`
  -- is shorter than `z`.
  have reflected : z ∘ MulAction.toPerm (H.reflection i) = z - z i • b :=
    funext fun k ↦ Int.cast_injective (α := ℚ) <| by
      simp [b, ← value, reflection_apply, mul_comm, -zsmul_eq_mul, zsmul_eq_mul (y _)]
  have norm : (z - z i • b) ⬝ᵥ (z - z i • b) = z ⬝ᵥ z :=
    reflected ▸ comp_equiv_dotProduct_comp_equiv ..
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm b z] at norm ⊢
  have dual : 2 * z ⬝ᵥ b = z i * b ⬝ᵥ b :=
    mul_left_cancel₀ (one_pos.trans large).ne' (by linear_combination -norm)
  have two : b i = 2 := degree_coroot_self fun zero ↦ by
    norm_num [← Int.cast_lt (R := ℚ), ← value, coroot_eq_zero zero] at large
  have pos : 0 < b ⬝ᵥ b := dotProduct_self_star_pos_iff.2 fun zero ↦ by simp [zero] at two
  linarith [mul_pos (sub_pos.2 large) pos]

variable {y y' : (Fin H.rank → ℤ) →+ ℚ} {j : Fin n}

variable (H ν y) in
/-- The roots that lower the weight `y` along the coweight `ν`: the roots `α` with `⟨α, ν⟩ = 1` and
`y(α^∨) = 1`. For such a root, `y - α` is the reflection of `y`, so a weight of the same
representation, and its value on `ν` is smaller by one. -/
def lowering : Set (Fin n) := {i | H.degree ν i = 1 ∧ y (H.coroot i) = 1}

theorem coroot_ne_zero_of_mem_lowering (hi : i ∈ H.lowering ν y) : H.coroot i ≠ 0 :=
  fun zero ↦ by simpa [zero] using hi.2

variable (hν : ν ∈ H.minuscule) (hy : y ∈ H.minusculeWeights)
include hν hy

/-- Let two minuscule weights satisfy `y - y' = α + β`, where the roots `α` and `β` (with indices
`i` and `j`) take the value one on the minuscule coweight `ν`. Then `α` lowers `y` along `ν`, that
is, `y(α^∨) = 1`, and `α` is orthogonal to `β`. -/
theorem mem_lowering_of_sub_eq (hy' : y' ∈ H.minusculeWeights) (hi : H.degree ν i = 1)
    (hj : H.degree ν j = 1)
    (eq : ∀ ρ, y ρ - y' ρ = H.degree ρ i + H.degree ρ j) :
    i ∈ H.lowering ν y ∧ H.degree (H.coroot i) j = 0 := by
  -- The values at the coroot of `i` differ by two or more, as the angle is not obtuse. So they are
  -- `± 1`.
  have difference : y (H.coroot i) - y' (H.coroot i) = 2 + H.degree (H.coroot i) j := by
    simp [eq, degree_coroot_self (wt_ne_zero_of_degree_eq_one hi)]
  have nonneg : (0 : ℚ) ≤ H.degree (H.coroot i) j :=
    mod_cast by simpa [hj] using (abs_le.1 (abs_degree_sub_degree_coroot_le_one hν hi j)).2
  obtain ⟨one, perp⟩ : y (H.coroot i) = 1 ∧ (H.degree (H.coroot i) j : ℚ) = 0 := by
    grind [hy i, hy' i]
  exact ⟨⟨hi, one⟩, mod_cast perp⟩

variable (hi : i ∈ H.lowering ν y) (hj : j ∈ H.lowering ν y) (perp : H.degree (H.coroot j) i = 0)
include hi hj perp

/-- Let two orthogonal roots `i` and `j` lower a minuscule weight `y` along a minuscule coweight `ν`
(see `lowering`). If a root `k` is orthogonal to neither, then the three coroots have the same
norm. -/
theorem form_coroot_eq_of_mem_lowering (left : H.degree (H.coroot i) k ≠ 0)
    (right : H.degree (H.coroot j) k ≠ 0) :
    H.form (H.coroot i) (H.coroot i) = H.form (H.coroot k) (H.coroot k) ∧
      H.form (H.coroot j) (H.coroot j) = H.form (H.coroot k) (H.coroot k) := by
  -- The reflections in `i` and `j` subtract Cartan integers `a`, `b` from the value `c` of `ν` or
  -- `y` at `k`. All results lie in `[-1, 1]`, so `|a| + |b| ≤ 2` and these integers are `± 1`.
  have le {a b c : ℚ} : |c| ≤ 1 → |c - a| ≤ 1 → |c - b| ≤ 1 → |c - a - b| ≤ 1 →
      |a| + |b| ≤ 2 := by grind
  have units {a b : ℤ} : a ≠ 0 → b ≠ 0 → |a| + |b| ≤ 2 → |a| = 1 ∧ |b| = 1 := by grind
  have bound (w : H.weylGroup) : |(H.degree (w ν) k : ℚ)| ≤ 1 ∧ |y (w (H.coroot k))| ≤ 1 :=
    ⟨mod_cast apply_mem_minuscule w hν k, by grind [hy (w • k), coroot_smul]⟩
  have none := bound 1
  have first := bound (H.reflection i)
  have second := bound (H.reflection j)
  have both := bound (H.reflection i * H.reflection j)
  -- Written out, these bound `c - a`, `c - b` and `c - a - b`.
  simp only [Subgroup.coe_mul, mul_apply_eq_comp, reflection_apply, map_sub,
    map_zsmul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, zsmul_one, hi.1, hi.2, hj.1, hj.2, perp, zero_smul,
    sub_zero, one_mul,
    Int.cast_sub] at first second both
  have roots : |H.degree (H.coroot i) k| = 1 ∧ |H.degree (H.coroot j) k| = 1 :=
    units left right (mod_cast le none.1 first.1 second.1 both.1)
  have coroots : |H.degree (H.coroot k) i| = 1 ∧ |H.degree (H.coroot k) j| = 1 :=
    units (degree_coroot_ne_zero_symm left) (degree_coroot_ne_zero_symm right)
      (mod_cast le none.2 first.2 second.2 both.2)
  exact ⟨form_coroot_eq_of_abs_eq left (by simp only [roots, coroots]),
    form_coroot_eq_of_abs_eq right (by simp only [roots, coroots])⟩

/-- Let the root system be irreducible, `ν` a minuscule coweight and `y` a minuscule weight. Suppose
that two orthogonal roots are *lowering*: they take the value one on `ν`, and `y` takes the value
one on their coroots. Then the root system is simply laced: all coroots have the norm `2 (j^∨, ν)`,
where `j` is one of the two roots. -/
theorem isSimplyLaced_of_mem_lowering (simple : H.IsSimple) :
    H.IsSimplyLaced (H.form (H.coroot j) ν) := by
  -- A lowering root that is orthogonal to `j` has the norm `N j`, as some root is oblique to both.
  let A (i k) := H.degree (H.coroot i) k
  let N (i) := H.form (H.coroot i) (H.coroot i)
  have same {δ} (hδ : δ ∈ H.lowering ν y) (perp : A j δ = 0) : N δ = N j := by
    obtain ⟨ε, left, right⟩ := exists_degree_ne_zero (simple (coroot_ne_zero_of_mem_lowering hδ))
      (coroot_ne_zero_of_mem_lowering hj)
    obtain ⟨eq, eq'⟩ := form_coroot_eq_of_mem_lowering hν hy hδ hj perp left right
    exact eq.trans eq'.symm
  -- Every root has a conjugate `γ` that is acute to `i`. Let its norm differ from `N i = N j`.
  refine ⟨simple, form_coroot_pos_iff.2 hj.1.ge, fun k root ↦ ?_⟩
  obtain ⟨w, acute⟩ := exists_degree_apply_pos simple (coroot_ne_zero_of_mem_lowering hi) root
  rw [two_mul_form_coroot, hj.1, mul_one, ← form_map_map w⁻¹, ← coroot_smul]
  set γ := w⁻¹ • k
  replace acute : 0 < A i γ := acute.trans_eq (degree_apply ..)
  by_contra ne : N γ ≠ N j
  -- Then `γ` is orthogonal to `j`, and its Cartan integers with `i` are positive and distinct.
  have orthogonal : A j γ = 0 := by_contra fun oblique ↦
    ne (form_coroot_eq_of_mem_lowering hν hy hi hj perp acute.ne' oblique).2.symm
  have acute' : 0 < A γ i :=
    form_coroot_pos_iff.1 ((form_coroot_pos_iff.2 acute).trans_eq (form_comm ..))
  have differ : A γ i ≠ A i γ := fun eq ↦
    ne ((form_coroot_eq_of_abs_eq acute.ne' (congrArg abs eq)).symm.trans (same hi perp))
  have three : (3 : ℚ) ≤ A i γ + A γ i := mod_cast by omega
  -- Let `δ` be the reflection of `- γ` in `i`. It has the norm of `γ` and is orthogonal to `j` too.
  let δ := H.reflection i • H.oppositeRoot γ
  have norm : N δ = N γ := by
    simp [N, δ, coroot_oppositeRoot, form_map_map (H.reflection i)]
  have orthogonal' : A j δ = 0 := by
    simpa [A, δ, degree_reflection_smul, perp] using orthogonal
  -- The four values of `ν` and `y` at `γ` and `δ` add up to three or more. At a root that is not
  -- lowering the two values add up to at most one.
  let value (k) := H.degree ν k + y (H.coroot k)
  have sum : value δ + value γ = A i γ + A γ i := by
    simp [value, A, δ, degree_reflection_smul, coroot_oppositeRoot, reflection_apply, hi.1,
      hi.2, -zsmul_eq_mul]
    ring
  have le {k} : k ∉ H.lowering ν y → value k ≤ 1 := by
    obtain eq | eq | eq := Int.abs_le_one_iff.1 (hν k) <;>
      obtain eq' | eq' | (eq' : _ = _) := hy k <;> norm_num [value, lowering, eq, eq']
  linarith [le fun hγ ↦ ne (same hγ orthogonal),
    le fun hδ ↦ ne (norm.symm.trans (same hδ orthogonal'))]

omit hν hy hi hj perp

/-! ### Simply laced root systems -/

namespace IsSimplyLaced

variable (laced : H.IsSimplyLaced u)
include laced

/-- In a simply laced root system, `(α^∨, ν) = u ⟨α, ν⟩` for every root `α` and coweight `ν`. -/
theorem form_coroot (i : Fin n) (ν : Fin H.rank → ℤ) : H.form (H.coroot i) ν = u * H.degree ν i :=
    by
  by_cases root : H.wt i = 0
  · simp [coroot_eq_zero root, degree, root]
  · linarith [laced.form_coroot_self i root ▸ H.two_mul_form_coroot i ν]

/-- In a simply laced root system the Cartan integers are symmetric. -/
theorem degree_coroot_comm (i k : Fin n) : H.degree (H.coroot i) k = H.degree (H.coroot k) i :=
  mul_left_cancel₀ laced.pos.ne' (by rw [← laced.form_coroot, ← laced.form_coroot, form_comm])

/-- In a simply laced root system, `ν - α^∨` has the norm `(ν, ν) - 2 u (⟨α, ν⟩ - 1)`. -/
theorem form_sub_coroot (root : H.wt i ≠ 0) (ν : Fin H.rank → ℤ) :
    H.form (ν - H.coroot i) (ν - H.coroot i) = H.form ν ν - 2 * u * (H.degree ν i - 1) := by
  simpa [laced.form_coroot_self i root, mul_comm, -map_sub] using H.form_sub_smul_coroot ν 1 i

/-- Let all coroots have the norm `2 u`. If a coweight has norm at most `u` and two orthogonal roots
take the value one on it, then it is half the sum of their coroots. -/
theorem add_self_eq_coroot_add_coroot (le : H.form ν ν ≤ u) (one : H.degree ν i = 1)
    (one' : H.degree ν k = 1) (perp : H.degree (H.coroot k) i = 0) :
    ν + ν = H.coroot i + H.coroot k := by
  -- The difference `x` has the norm `4 ((ν, ν) - u) ≤ 0`.
  let x := ν + ν - H.coroot k - H.coroot i
  have norm : H.form x x = 4 * (H.form ν ν - u) := by
    rw [laced.form_sub_coroot (wt_ne_zero_of_degree_eq_one one),
      laced.form_sub_coroot (wt_ne_zero_of_degree_eq_one one'), form_add_self]
    simp [one, one', perp]
    ring
  have zero : x = 0 := by_contra fun ne ↦ by linarith [H.form_self_pos ne]
  linear_combination zero

/-- If two orthogonal roots take the value one on a coweight `ν` of norm at most `u` and on a
minuscule coweight `μ`, then `μ = ν`. -/
theorem eq_of_form_le (le : H.form ν ν ≤ u) (hμ : μ ∈ H.minuscule)
    (one : H.degree μ i = 1 ∧ H.degree ν i = 1) (one' : H.degree μ k = 1 ∧ H.degree ν k = 1)
    (perp : H.degree (H.coroot k) i = 0) : μ = ν := by
  -- The two reflections take `μ` to `μ - i^∨ - k^∨ = μ - 2 ν`, which is therefore minuscule.
  have reflected : (H.reflection i * H.reflection k) μ = μ - (ν + ν) := by
    rw [laced.add_self_eq_coroot_add_coroot le one.2 one'.2 perp]
    simp [reflection_apply, one, one', perp, sub_sub, add_comm]
  -- If `μ ≠ ν`, some root `j` vanishes neither on `ν` nor on `μ - ν`.
  by_contra ne
  have ν_ne : ν ≠ 0 := fun zero ↦ by simp [zero, degree] at one
  obtain ⟨j, sees, differ⟩ := exists_degree_ne_zero (laced.isSimple ν_ne) (sub_ne_zero.2 ne)
  -- But integers with `|a| ≤ 1`, `|a - 2 b| ≤ 1` and `b ≠ 0` are equal.
  have equal {a b : ℤ} : |a| ≤ 1 → |a - (b + b)| ≤ 1 → b ≠ 0 → a - b = 0 := by grind
  have bound : |H.degree (μ - (ν + ν)) j| ≤ 1 := reflected ▸ apply_mem_minuscule _ hμ j
  exact differ (by simpa using equal (hμ j) (by simpa using bound) sees)

/-- A coweight whose norm is less than the norm `2 u` of the coroots is minuscule. -/
theorem mem_minuscule_of_form_self_lt (lt : H.form ν ν < 2 * u) : ν ∈ H.minuscule := by
  -- If a root were at least two on it, subtracting the coroot would leave a negative norm.
  refine mem_minuscule_of_degree_le_one fun i ↦ ?_
  by_contra! large
  nlinarith [laced.form_sub_coroot (wt_ne_zero_of_degree_ne_zero (one_pos.trans large).ne') ν,
    H.form_self_nonneg (ν - H.coroot i), laced.pos]

/-- In a simply laced root system, `⟨β, α^∨⟩ ≤ 1` for distinct roots `α` and `β`. -/
theorem degree_coroot_le_one (ne : k ≠ i) : H.degree (H.coroot i) k ≤ 1 := by
  by_contra! large
  have nonzero := (one_pos.trans large).ne'
  refine large.not_ge (ChevalleyLattice.degree_coroot_le_one ne ?_)
  rw [laced.form_coroot_self i (wt_ne_zero_of_degree_coroot nonzero),
    laced.form_coroot_self k (wt_ne_zero_of_degree_ne_zero nonzero)]

end IsSimplyLaced

end ChevalleyLattice
