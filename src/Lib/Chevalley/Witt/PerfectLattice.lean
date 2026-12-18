import Lib.Chevalley.Group.Conjugacy
import Lib.Chevalley.Hodge.Parabolic

/-!
# Rigidity of Lie lattices that are self-dual for the Killing form

A Lie algebra with perfect Killing form is rigid over an `I`-adically complete ring, since the
projection from matrices to `𝔤` turns an isomorphism modulo `I ^ m`, for `m ≥ 1`, into one modulo
`I ^ (m + 1)` (`LieLattice.exists_smul_eq_table`). Let
a minuscule cocharacter filter a split Lie algebra `𝔤`, and let `V` be a valuation ring of large
characteristic. If a bracket on `Vⁿ` with perfect Killing form has a filtered isomorphism to `𝔤`
over the field of fractions, then it has one over `V`, by Iwasawa (`IsSplitBracket.of_map_subtype`).
Read by `Lib.Padic.Display.GrothendieckMessing`.

Reference: Demazure, Grothendieck, Schémas en groupes (SGA 3).
-/

open Matrix IsLocalRing

variable {n : ℕ} {O R Ω ι : Type} [CommRing O] [CommRing R] [Field Ω]

/-! ### Rigidity -/

namespace LieLattice

variable {L : LieLattice n} {I : Ideal O} {c : StructureConstants n O}

/-- **Descent of the Jacobi identity.** Let `B` embed in `R`, over which `P` carries the structure
constants `c` to those of `L`. Then `ad ⁅eᵢ, eⱼ⁆ = ⁅ad eᵢ, ad eⱼ⁆` for basis vectors, over each ring
`O` to which `B` maps. Here `c i` is `ad eᵢ`, and its column `j` is `⁅eᵢ, eⱼ⁆`. -/
theorem jacobi_of_smul_eq_table {B : Type} [CommRing B] {c : StructureConstants n B}
    {f : B →+* R} (injective : Function.Injective f) {P : GL (Fin n) R}
    (lie : P • c.map f = L.table R) (x : B →+* O) (i j) :
    (c.map x).adjoint ((c.map x i).col j) = ⁅c.map x i, c.map x j⁆ := by
  -- In the basis `P` the matrix of `ad (P y)` is that of `ad y` for `c`. So the identity holds over
  -- `B`, as `P` carries it to that of `L`. Apply `x` to its entries.
  have ad_eq (y) : P.1 * (c.adjoint y).map f = L.ad R (P.1 *ᵥ f ∘ y) * P.1 :=
    c.map_adjoint f y ▸ (c.map f).mul_adjoint _ lie
  have universal (y z) : c.adjoint (c.adjoint y *ᵥ z) = ⁅c.adjoint y, c.adjoint z⁆ :=
    map_injective injective <| P.mul_right_inj.1 <|
    calc _ = L.ad R ⁅P.1 *ᵥ f ∘ y, P.1 *ᵥ f ∘ z⁆ * P.1 := by
          rw [ad_eq, f.comp_mulVec, mulVec_mulVec, ad_eq, ← ad_mulVec, mulVec_mulVec]
      _ = P.1 * ⁅c.adjoint y, c.adjoint z⁆.map f := by
          rw [ad_lie]
          simp [Ring.lie_def, Matrix.map_sub, mul_sub, sub_mul, ← mul_assoc P.1, ad_eq, mul_assoc]
  simpa [c.map_adjoint, Ring.lie_def, Matrix.map_sub] using!
    congr($(universal (Pi.single i 1) (Pi.single j 1)).map x)

variable (unit : IsUnit (L.killing O)) (jacobi : ∀ i j, c.adjoint ((c i).col j) = ⁅c i, c j⁆)
include unit jacobi

/-- **Newton's step.** Let the Killing form of `L` have unit determinant, let the bracket `c`
satisfy the Jacobi identity, let `I` lie in the Jacobson radical of `O`, and let `J ≤ I`. If `κ` is
an isomorphism from `c` to `L` modulo `J`, then some `κ' ≡ κ` modulo `J` is one modulo `J I`. -/
theorem exists_map_smul_eq_table_mul {J} (le : I ≤ Ring.jacobson O) (J_le : J ≤ I)
    (κ : GL (Fin n) O) (hom : (κ • c).map (Ideal.Quotient.mk J) = L.table _) :
    ∃ κ' : GL (Fin n) O, (κ' • c).map (Ideal.Quotient.mk (J * I)) = L.table _ ∧
      κ'.1 - κ.1 ∈ J.matrix (Fin n) := by
  -- Let `ρ x = ad (κ x)` for the transported bracket `κ • c`. Modulo `J` it is `ad (κ x)` for `L`,
  -- so its projection `M` to `𝔤` is `κ`.
  let q := Ideal.Quotient.mk J
  let ℓ := L.killingProj O
  let ρ := (κ • c).adjoint ∘ₗ κ.1.mulVecLin
  obtain ⟨M, M_apply⟩ : ∃ M : Matrix _ _ O, ∀ x, M *ᵥ x = ℓ (ρ x) := ⟨_, (ℓ ∘ₗ ρ).toMatrix'_mulVec⟩
  have near (x) : (ρ x).map q = L.ad _ (q ∘ κ.1.mulVec x) :=
    ((κ • c).map_adjoint q (κ.1 *ᵥ x)).trans (by rw [hom, adjoint_table])
  have close (x) : q ∘ M.mulVec x = q ∘ κ.1.mulVec x := by
    have perfect : IsUnit (L.killing (O ⧸ J)) := L.map_killing q ▸ unit.map q.mapMatrix
    rw [M_apply, comp_killingProj unit, near, killingProj_ad perfect]
  have congruent : M - κ.1 ∈ J.matrix (Fin n) :=
    map_mk_eq_iff.1 (ext fun i j ↦ by simpa using congrFun (close (Pi.single j 1)) i)
  -- The error `ε i` at the basis vector `e i` projects to zero. So only the bracket of two errors
  -- is left of the defect.
  let e (i : Fin n) : Fin n → O := Pi.single i 1
  let ε (i) := ρ (e i) - L.ad O (M *ᵥ e i)
  have small (i) : ε i ∈ J.matrix (Fin n) := map_mk_eq_iff.1 (by rw [near, map_ad, close])
  have product (i j) : ε i * ε j ∈ (J * I).matrix (Fin n) := fun a b ↦
    Ideal.sum_mem _ (t := .univ) fun k _ ↦ Ideal.mul_mem_mul (small i a k) (J_le (small j k b))
  have action (i j) : ⁅ρ (e i), ρ (e j)⁆ = ρ (c i *ᵥ e j) := by
    simp [ρ, e, c.adjoint_smul, jacobi, Ring.lie_def, mul_sub, sub_mul, mul_assoc, -coe_units_inv,
      -mulVec_single, (c i).mulVec_single_one]
  have defect (i j) : ℓ ⁅ε i, ε j⁆ = (M * c i - L.ad O (M *ᵥ e i) * M) *ᵥ e j :=
    calc _ = ℓ (⁅ρ (e i), ρ (e j)⁆ - ⁅ρ (e i), L.ad O (M *ᵥ e j)⁆ + ⁅ε j, L.ad O (M *ᵥ e i)⁆) :=
          congrArg ℓ (by noncomm_ring [ε, Ring.lie_def])
      _ = M *ᵥ c i *ᵥ e j - ⁅M *ᵥ e i, M *ᵥ e j⁆ + ⁅ℓ (ε j), M *ᵥ e i⁆ := by
          rw [map_add, map_sub, action, killingProj_lie_ad unit, killingProj_lie_ad unit,
            ← M_apply, ← M_apply]
      _ = (M * c i - L.ad O (M *ᵥ e i) * M) *ᵥ e j := by
          simp [ε, ← M_apply, ℓ, killingProj_ad unit, sub_mulVec, ← mulVec_mulVec]
  -- So `M` is a homomorphism modulo `J I`. It is invertible, since `κ` is.
  have better (k) : M * c k - L.ad O (M *ᵥ e k) * M ∈ (J * I).matrix (Fin n) := fun i j ↦ by
    have commute : ⁅ε k, ε j⁆.map (Ideal.Quotient.mk (J * I)) = 0 := ext fun a b ↦
      Ideal.Quotient.eq_zero_iff_mem.2 (sub_mem (product k j) (product j k) a b)
    have zero : Ideal.Quotient.mk (J * I) ∘ ℓ ⁅ε k, ε j⁆ = 0 := by
      rw [comp_killingProj unit, commute, map_zero]
    simpa only [defect, e, mulVec_single_one] using!
      Ideal.Quotient.eq_zero_iff_mem.1 (congrFun zero i)
  refine ⟨(isUnit_of_sub_mem (J_le.trans le) congruent).unit, ?_, congruent⟩
  rw [c.map_smul, StructureConstants.smul_eq_iff]
  intro k
  simpa [map_ad, e] using! map_mk_eq_iff.2 (better k)

/-- **Rigidity.** Let the Killing form of `L` have unit determinant, let the bracket `c` satisfy
the Jacobi identity, and let `O` be complete for the kernel of a surjection `π : O → S`. Then each
isomorphism `Q` from `c` to `L` over `S` lifts to one over `O`. -/
theorem exists_smul_eq_table {S : Type} [CommRing S] {π : O →+* S} (onto : Function.Surjective π)
    [IsAdicComplete (RingHom.ker π) O] {Q : GL (Fin n) S} (reduced : Q • c.map π = L.table S) :
    ∃ κ : GL (Fin n) O, κ • c = L.table O ∧ κ.map π = Q := by
  -- A lift `κ` of `Q` is an isomorphism modulo the kernel `I`.
  let I := RingHom.ker π
  have : IsLocalHom π :=
    (RingHom.isLocalHom_iff_ker_le_jacobson onto).2 (IsAdicComplete.le_jacobson _)
  obtain ⟨κ, rfl⟩ := Q.exists_map_eq_of_forall_mem_range π fun i j ↦ onto _
  have start : (κ • c).map π = (L.table O).map π := by rw [c.map_smul, reduced, map_table]
  -- Newton's steps give isomorphisms `u m` modulo `I ^ (m + 1)`.
  let q (m : ℕ) := Ideal.Quotient.mk (I ^ (m + 1))
  choose! next better close using fun m : ℕ ↦ exists_map_smul_eq_table_mul unit jacobi
    (IsAdicComplete.le_jacobson I) (Ideal.pow_le_self m.succ_ne_zero)
  let u : ℕ → GL (Fin n) O := Nat.rec κ next
  have hu (m : ℕ) : (u m • c).map (q m) = L.table _ := by
    induction m with
    | zero =>
      refine (funext fun k ↦ map_mk_eq_iff.2 ?_).trans (map_table _)
      simpa [I] using! map_eq_iff_sub_mem_ker.1 (congrFun start k)
    | succ m ih => exact better m _ ih
  -- Their limit `M` is an isomorphism to every order.
  obtain ⟨M, limit⟩ := I.exists_forall_sub_mem_matrix_pow (u := u) fun m ↦ close m _ (hu m)
  have agree (m) : (M • c).map (q m) = (L.table O).map (q m) := by
    have same : M.map (q m) = (u m).map (q m) := Units.ext (map_mk_eq_iff.2 (limit m))
    rw [c.map_smul, same, ← c.map_smul, hu, map_table]
  have hom (k i) : (M • c) k i = L.table O k i :=
    IsHausdorff.StrictMono.funext' I (strictMono_id.add_const 1) fun m j ↦ congr($(agree m) k i j)
  exact ⟨M, funext₂ hom, Units.ext (map_eq_iff_sub_mem_ker.2 (by simpa [I] using! limit 0))⟩

end LieLattice

/-! ### Lattices over valuation rings -/

/-- Let `H` be a split Lie algebra `𝔤` over `ℤ` with a minuscule cocharacter, which filters it by
degrees. Let the valuation ring `V` of `Ω` have large characteristic for `H`, and let the bracket
`c` on `Vⁿ` have a perfect Killing form. If an isomorphism over `Ω` from `c` to `𝔤` preserves the
filtration (`IsSplitBracket`), then there is such an isomorphism over `V`. -/
theorem MinusculeChevalleyLattice.IsSplitBracket.of_map_subtype {d}
    {H : MinusculeChevalleyLattice n d}
    {V : ValuationSubring Ω} {c : StructureConstants n V}
    (split : H.IsSplitBracket (c.map V.subtype))
    (hV : H.IsLargeCharacteristic V) (unit : IsUnit c.killing) : H.IsSplitBracket c := by
  -- By the Iwasawa decomposition `g⁻¹ P = Q`, with `g` in the parabolic subgroup and `Q` over `V`.
  obtain ⟨P, upper, lie⟩ := split
  obtain ⟨g, hg, -, integral⟩ := hV.exists_mem_parabolic_mul_mem (Λ := ⊤)
    ⟨c, unit, inv_smul_eq_iff.2 lie.symm⟩ (by simp) H.μ
  obtain ⟨Q, eq : Q.map V.subtype = g⁻¹ * P⟩ :=
    Subring.mem_generalLinear_iff_exists_map.1 (by simpa using inv_mem integral)
  -- Both `g` and `P` preserve the filtration, so `Q` does.
  have maps : Q.map V.subtype ∈ H.triangularMod H.μ ⊥ := eq ▸ mul_mem (inv_mem hg).2 upper
  refine ⟨Q, fun i j lt ↦ Subtype.ext (maps i j lt),
    StructureConstants.map_injective V.subtype_injective ?_⟩
  simp only [StructureConstants.map_smul, H.map_table, eq, mul_smul, lie,
    LieLattice.smul_table_eq_iff.2 (inv_mem hg).1]
