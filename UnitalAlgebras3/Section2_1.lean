import UnitalAlgebras3.Section1_3
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Section 2.1 of *Classification of 3-dimensional unital algebras*: the case `N`

Formalization of **Proposition 7** of the paper by M. Eraliyeva and I. Kaygorodov.

The algebras of the list are `𝒜[ξ] = withXi E 𝒜 ξ` (Definition 1) with `ξ = (ξ₀, ξ₁, ξ₂)` the
coordinates in `e₁, e₂, e₃`; they are collected in the type `PropN`.

* `proposition7_existence`: a 3-dimensional unital algebra whose canonical non-unital kernel has
  type `N` is isomorphic to one of the listed algebras (uses the cited existence part of
  Theorem 5, the hypothesis `Theorem5Existence`).
* `proposition7_isomorphic_iff`: the listed algebras are pairwise non-isomorphic except the
  listed isomorphisms (relation `PropN.Rel`); proved, no cited result.
-/

noncomputable section

namespace UnitalAlgebras3

open Module Thm5Alg

/-! ## Isomorphisms `𝒜[ξ] ≅ 𝒜'[ξ']` in coordinates (Corollary 4) -/

section Coords

variable {t22 t23 t33 t22' t23' t33' : Fin 3 → ℂ}

/-- If `g : 𝒜 → 𝒜'` is an isomorphism and `det(ḡ) ξ' = g(ξ)`, then `𝒜[ξ] ≅ 𝒜'[ξ']`. -/
theorem isomorphic_withXi_of_isIso {g : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)}
    (hiso : IsIso (commTable t22 t23 t33) (commTable t22' t23' t33') g) (ξ ξ' : Fin 3 → ℂ)
    (heq : detBarCoord E E g • ξ' = g ξ) :
    Isomorphic (withXi E (commTable t22 t23 t33) ξ) (withXi E (commTable t22' t23' t33') ξ') := by
  have hg : g (E 0) = E 0 := hiso.map_unit (commTable_isUnitOf _ _ _) (commTable_isUnitOf _ _ _)
  obtain ⟨hbij, hmul⟩ := hiso
  have hd := detBarCoord_ne_zero hbij.1 hg
  have hco : ((LinearEquiv.ofBijective g hbij : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) :
      (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) = g := LinearMap.ext fun _ => rfl
  refine (isomorphic_withXi_iff (commTable_isCommutative _ _ _) (commTable_isUnitOf _ _ _)
    (commTable_isCommutative _ _ _) (commTable_isUnitOf _ _ _) ξ ξ').2
    ⟨LinearEquiv.ofBijective g hbij, fun x y => hmul x y,
      by rw [LinearEquiv.ofBijective_apply]; exact hg, ?_⟩
  rw [detBar_eq, hco, LinearEquiv.ofBijective_apply, ← heq, smul_smul, inv_mul_cancel₀ hd,
    one_smul]

/-- Conversely, an isomorphism `𝒜[ξ] ≅ 𝒜'[ξ']` gives an isomorphism `g : 𝒜 → 𝒜'` with
`det(ḡ) ξ' = g(ξ)`, written in coordinates. -/
theorem exists_coords_of_isomorphic_withXi {ξ ξ' : Fin 3 → ℂ}
    (h : Isomorphic (withXi E (commTable t22 t23 t33) ξ) (withXi E (commTable t22' t23' t33') ξ')) :
    ∃ g : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ),
      IsIso (commTable t22 t23 t33) (commTable t22' t23' t33') g ∧
      (g (E 1) 1 * g (E 2) 2 - g (E 1) 2 * g (E 2) 1) • ξ' =
        ξ 0 • E 0 + ξ 1 • g (E 1) + ξ 2 • g (E 2) := by
  obtain ⟨ψ, hψ, hg, hξ⟩ := (isomorphic_withXi_iff (commTable_isCommutative _ _ _)
    (commTable_isUnitOf _ _ _) (commTable_isCommutative _ _ _) (commTable_isUnitOf _ _ _) ξ ξ').1 h
  have hd := detBarCoord_ne_zero (g := (ψ : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))) ψ.injective hg
  refine ⟨ψ, ⟨ψ.bijective, hψ⟩, ?_⟩
  rw [← map_eq_of_unit hg, ← detBarCoord_E, hξ, detBar_eq, smul_smul, mul_inv_cancel₀ hd,
    one_smul]
  rfl

end Coords

/-- `𝒜 ≅ 𝒜'` implies `𝒜⁺ ≅ 𝒜'⁺`. -/
theorem Isomorphic.symm_mult {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {m : Mult V} {m' : Mult W} (h : Isomorphic m m') :
    Isomorphic (UnitalAlgebras3.symm m) (UnitalAlgebras3.symm m') := by
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨ψ, fun x y => ?_⟩
  simp only [symm_apply, map_smul, map_add]
  rw [hψ x y, hψ y x]

theorem gT_E0 (t : ℂ) : gT t (E 0) = E 0 := by rw [gT, mkMap_E0]
theorem gT_E1 (t : ℂ) : gT t (E 1) = t • E 1 := by rw [gT, mkMap_E1]
theorem gT_E2 (t : ℂ) : gT t (E 2) = ((t - t⁻¹) / 2) • E 1 + t⁻¹ • E 2 := by rw [gT, mkMap_E2]

/-! ## The kernel `N` -/

theorem kernelModel_N_apply (x y : Fin 2 → ℂ) : kernelModel .N x y = 0 := by
  have : kernelModel .N = 0 := by
    refine LinearMap.ext_basis E2 E2 fun i j => ?_
    rw [kernelModel, ofTable2_basis]
    fin_cases i <;> fin_cases j <;> rfl
  rw [this]; rfl

/-- `N` is not isomorphic to `A`, `D`, `E`. -/
theorem eq_N_of_isomorphic {t : KernelType} (h : Isomorphic (kernelModel .N) (kernelModel t)) :
    t = .N := by
  obtain ⟨ψ, hψ⟩ := h
  have h0 : ∀ x y, kernelModel t x y = 0 := by
    intro x y
    obtain ⟨x', rfl⟩ := ψ.surjective x
    obtain ⟨y', rfl⟩ := ψ.surjective y
    have := hψ x' y'
    rw [kernelModel_N_apply, map_zero] at this
    exact this.symm
  have h00 := h0 (E2 0) (E2 0)
  rw [kernelModel, ofTable2_basis] at h00
  have h1 := congrFun h00 0
  have h2 := congrFun h00 1
  cases t
  · rfl
  all_goals simp [kernelTable] at h1 h2

/-! ## The list of Proposition 7 -/

/-- The algebras of Proposition 7. -/
inductive PropN
  | a01_000
  | a01_100
  | a01_010
  | a01_110
  | a02_0a0 (α : ℂ)
  | a02_1a0 (α : ℂ)
  | a02_a01 (α : ℂ)
  | a03_a10 (α : ℂ)
  | a03_a0b (α β : ℂ)

namespace PropN

/-- The commutative algebra `𝒜 = 𝔄⁺`. -/
def alg : PropN → Thm5Alg
  | a01_000 => .a01
  | a01_100 => .a01
  | a01_010 => .a01
  | a01_110 => .a01
  | a02_0a0 _ => .a02
  | a02_1a0 _ => .a02
  | a02_a01 _ => .a02
  | a03_a10 _ => .a03
  | a03_a0b _ _ => .a03

/-- The vector `ξ = (ξ₀, ξ₁, ξ₂)`. -/
def xi : PropN → Fin 3 → ℂ
  | a01_000 => ![0, 0, 0]
  | a01_100 => ![1, 0, 0]
  | a01_010 => ![0, 1, 0]
  | a01_110 => ![1, 1, 0]
  | a02_0a0 α => ![0, α, 0]
  | a02_1a0 α => ![1, α, 0]
  | a02_a01 α => ![α, 0, 1]
  | a03_a10 α => ![α, 1, 0]
  | a03_a0b α β => ![α, 0, β]

/-- The algebra `𝒜[ξ]`. -/
def mult (Y : PropN) : Mult (Fin 3 → ℂ) := withXi E Y.alg.mult Y.xi

/-- The isomorphisms listed in Proposition 7 (and the identity):
`𝒜₀₂[(0,α,0)] ≅ 𝒜₀₂[(0,-α,0)]`, `𝒜₀₂[(1,α,0)] ≅ 𝒜₀₂[(1,-α,0)]`, `𝒜₀₂[(α,0,1)] ≅ 𝒜₀₂[(-α,0,1)]`,
`𝒜₀₃[(α,0,β)] ≅ 𝒜₀₃[(-α,0,β)] ≅ 𝒜₀₃[(α,0,-β)] ≅ 𝒜₀₃[(-α,0,-β)]`. -/
def Rel : PropN → PropN → Prop
  | a01_000, a01_000 => True
  | a01_100, a01_100 => True
  | a01_010, a01_010 => True
  | a01_110, a01_110 => True
  | a02_0a0 α, a02_0a0 α' => α' = α ∨ α' = -α
  | a02_1a0 α, a02_1a0 α' => α' = α ∨ α' = -α
  | a02_a01 α, a02_a01 α' => α' = α ∨ α' = -α
  | a03_a10 α, a03_a10 α' => α' = α
  | a03_a0b α β, a03_a0b α' β' => (α' = α ∨ α' = -α) ∧ (β' = β ∨ β' = -β)
  | _, _ => False

end PropN

open PropN

/-! ## Normal forms -/

/-- Isomorphisms `𝒜₀₁[ξ] ≅ 𝒜₀₁[ξ']` given by Lemma 6 (A). -/
theorem iso_A01 {ξ : Fin 3 → ℂ} (p q r s : ℂ) (ξ' : Fin 3 → ℂ) (hd : p * s - q * r ≠ 0)
    (e0 : (p * s - q * r) * ξ' 0 = ξ 0) (e1 : (p * s - q * r) * ξ' 1 = ξ 1 * p + ξ 2 * r)
    (e2 : (p * s - q * r) * ξ' 2 = ξ 1 * q + ξ 2 * s) :
    Isomorphic (withXi E (commTable 0 0 0) ξ) (withXi E (commTable 0 0 0) ξ') := by
    refine isomorphic_withXi_of_isIso
      (lemma6_A.2 ⟨mkMap_E0 _ _, p, q, r, s, hd, mkMap_E1 (p • E 1 + q • E 2) (r • E 1 + s • E 2),
        mkMap_E2 _ _⟩) ξ ξ' ?_
    rw [map_eq_of_unit (mkMap_E0 _ _) ξ, detBarCoord_E, mkMap_E1, mkMap_E2, vec3_ext]
    simp
    grind

theorem normal_A01 (ξ : Fin 3 → ℂ) :
    ∃ Y : PropN, Isomorphic (withXi E (commTable 0 0 0) ξ) Y.mult := by
  have key := @iso_A01 ξ
  by_cases h12 : ξ 1 = 0 ∧ ξ 2 = 0
  · by_cases h0 : ξ 0 = 0
    · exact ⟨a01_000, key 1 0 0 1 _ (by norm_num) (by simp [xi, h0]) (by simp [xi, h12.1, h12.2])
        (by simp [xi, h12.1, h12.2])⟩
    · exact ⟨a01_100, key (ξ 0) 0 0 1 _ (by simpa using h0) (by simp [xi])
        (by simp [xi, h12.1, h12.2]) (by simp [xi, h12.1, h12.2])⟩
  · by_cases h0 : ξ 0 = 0
    · by_cases h1 : ξ 1 = 0
      · have h2 : ξ 2 ≠ 0 := fun h => h12 ⟨h1, h⟩
        exact ⟨a01_010, key 0 (-ξ 2) (1 / ξ 2) 0 _ (by field_simp; simp)
          (by simp [xi, h0]) (by simp [xi, h1]) (by simp [xi, h1])⟩
      · exact ⟨a01_010, key (1 / ξ 1) (-ξ 2) 0 (ξ 1) _ (by field_simp; simp)
          (by simp [xi, h0]) (by simp [xi]; field_simp) (by simp [xi]; ring)⟩
    · by_cases h1 : ξ 1 = 0
      · have h2 : ξ 2 ≠ 0 := fun h => h12 ⟨h1, h⟩
        exact ⟨a01_110, key 0 (-ξ 2) (ξ 0 / ξ 2) 0 _ (by field_simp; simpa using h0)
          (by simp [xi]; field_simp) (by simp [xi, h1]) (by simp [xi, h1])⟩
      · exact ⟨a01_110, key (ξ 0 / ξ 1) (-ξ 2) 0 (ξ 1) _ (by field_simp; simpa using h0)
          (by simp [xi]; field_simp) (by simp [xi]; field_simp) (by simp [xi]; ring)⟩

/-- Isomorphisms `𝒜₀₂[ξ] ≅ 𝒜₀₂[ξ']` given by Lemma 6 (B). -/
theorem iso_A02 {ξ : Fin 3 → ℂ} (p r s : ℂ) (ξ' : Fin 3 → ℂ) (hp : p ≠ 0) (hs : s = 1 ∨ s = -1)
    (e0 : (p * s) * ξ' 0 = ξ 0) (e1 : (p * s) * ξ' 1 = ξ 1 * p + ξ 2 * r)
    (e2 : (p * s) * ξ' 2 = ξ 2 * s) :
    Isomorphic (withXi E (commTable 0 0 (E 0)) ξ) (withXi E (commTable 0 0 (E 0)) ξ') := by
    refine isomorphic_withXi_of_isIso
      (lemma6_B.2 ⟨mkMap_E0 _ _, p, r, s, hp, hs, mkMap_E1 (p • E 1) (r • E 1 + s • E 2),
        mkMap_E2 _ _, by rw [detBar_eq, detBarCoord_E, mkMap_E1, mkMap_E2]; simp⟩) ξ ξ' ?_
    rw [map_eq_of_unit (mkMap_E0 _ _) ξ, detBarCoord_E, mkMap_E1, mkMap_E2, vec3_ext]
    simp
    grind

theorem normal_A02 (ξ : Fin 3 → ℂ) :
    ∃ Y : PropN, Isomorphic (withXi E (commTable 0 0 (E 0)) ξ) Y.mult := by
  have key := @iso_A02 ξ
  by_cases h2 : ξ 2 = 0
  · by_cases h0 : ξ 0 = 0
    · exact ⟨a02_0a0 (ξ 1), key 1 0 1 _ one_ne_zero (Or.inl rfl) (by simp [xi, h0])
        (by simp [xi]) (by simp [xi, h2])⟩
    · exact ⟨a02_1a0 (ξ 1), key (ξ 0) 0 1 _ h0 (Or.inl rfl) (by simp [xi])
        (by simp [xi]; ring) (by simp [xi, h2])⟩
  · exact ⟨a02_a01 (ξ 0 / ξ 2), key (ξ 2) (-ξ 1) 1 _ h2 (Or.inl rfl) (by simp [xi]; field_simp)
      (by simp [xi]; ring) (by simp [xi])⟩

theorem normal_A03 (ξ : Fin 3 → ℂ) :
    ∃ Y : PropN, Isomorphic (withXi E (commTable 0 (E 0) (E 0)) ξ) Y.mult := by
  -- `g_t` and `g_t σ` as isomorphisms of `𝒜₀₃`
  have hT : ∀ t : ℂ, t ≠ 0 → IsIso (commTable 0 (E 0) (E 0)) (commTable 0 (E 0) (E 0)) (gT t) :=
    fun t ht => lemma6_C.2 ⟨t, ht, Or.inl rfl⟩
  have hTS : ∀ t : ℂ, t ≠ 0 →
      IsIso (commTable 0 (E 0) (E 0)) (commTable 0 (E 0) (E 0)) (gT t ∘ₗ sigma) :=
    fun t ht => lemma6_C.2 ⟨t, ht, Or.inr rfl⟩
  by_cases hv : ξ 1 = 0 ∧ ξ 2 = 0
  · -- `v = 0`: `ξ = (ξ₀, 0, 0)`
    refine ⟨a03_a0b (ξ 0) 0, isomorphic_withXi_of_isIso (hT 1 one_ne_zero) ξ _ ?_⟩
    rw [map_eq_of_unit (gT_E0 1) ξ, detBarCoord_E, gT_E1, gT_E2, vec3_ext]
    simp [xi, hv.1, hv.2]
  by_cases hq : ξ 2 * (2 * ξ 1 + ξ 2) = 0
  · rcases mul_eq_zero.1 hq with h2 | h12
    · -- `v = ξ₁ e₂`, `ξ₁ ≠ 0`: `g_{1/ξ₁}` gives `(ξ₀, 1, 0)`
      have h1 : ξ 1 ≠ 0 := fun h => hv ⟨h, h2⟩
      refine ⟨a03_a10 (ξ 0), isomorphic_withXi_of_isIso (hT (ξ 1)⁻¹ (inv_ne_zero h1)) ξ _ ?_⟩
      rw [map_eq_of_unit (gT_E0 _) ξ, detBarCoord_E, gT_E1, gT_E2, vec3_ext]
      simp [xi, h2, h1]
    · -- `v ∈ ℂ*u`, `u = e₂ - 2e₃`: `g_t σ` with `t = -1/ξ₁` gives `(-ξ₀, 1, 0)`
      have h1 : ξ 1 ≠ 0 := by
        intro h; apply hv; refine ⟨h, ?_⟩; rw [h] at h12; simpa using h12
      have h2 : ξ 2 = -2 * ξ 1 := by linear_combination h12
      refine ⟨a03_a10 (-ξ 0), isomorphic_withXi_of_isIso (hTS (-(ξ 1)⁻¹) (by simpa using h1)) ξ _
        ?_⟩
      rw [map_eq_of_unit (gT_sigma_E0 _) ξ, detBarCoord_E, gT_sigma_E1, gT_sigma_E2, vec3_ext]
      simp [xi, h2]
      and_intros <;> field_simp <;> ring1
  · -- `q(v) ≠ 0`: `β² = q(v)`, `g_s` with `s = ξ₂/β` gives `(ξ₀, 0, β)`
    set β : ℂ := (ξ 2 * (2 * ξ 1 + ξ 2)) ^ ((2 : ℕ)⁻¹ : ℂ) with hβdef
    have hβ : β ^ 2 = ξ 2 * (2 * ξ 1 + ξ 2) := Complex.cpow_nat_inv_pow _ two_ne_zero
    have hβ0 : β ≠ 0 := by intro h; rw [h] at hβ; exact hq (by rw [← hβ]; ring)
    have h2 : ξ 2 ≠ 0 := by intro h; apply hq; rw [h]; ring
    refine ⟨a03_a0b (ξ 0) β, isomorphic_withXi_of_isIso (hT (ξ 2 / β) (div_ne_zero h2 hβ0)) ξ _
      ?_⟩
    rw [map_eq_of_unit (gT_E0 _) ξ, detBarCoord_E, gT_E1, gT_E2, vec3_ext]
    simp [xi]
    and_intros
    all_goals first | (field_simp; done) | (field_simp; linear_combination hβ)

/-! ## Proposition 7 -/

/-- **Proposition 7**, existence. Let `𝔄` be a complex 3-dimensional unital algebra with the
canonical non-unital kernel of type `N`. Then `𝔄` is isomorphic to one of the algebras
`𝒜₀₁[ξ]`, `ξ ∈ {(0,0,0), (1,0,0), (0,1,0), (1,1,0)}`; `𝒜₀₂[ξ]`,
`ξ ∈ {(0,α,0), (1,α,0), (α,0,1)}`; `𝒜₀₃[ξ]`, `ξ ∈ {(α,1,0), (α,0,β)}`.
(Uses the cited existence part of Theorem 5.) -/
theorem proposition7_existence (thm5 : Theorem5Existence.{u}) {V : Type u} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] {m : Mult V} {e : V} (hdim : finrank ℂ V = 3)
    (he : IsUnitOf m e) (hN : HasType m e (tau_symm_unit hdim he) .N) :
    ∃ Y : PropN, Isomorphic m Y.mult := by
  obtain ⟨A, ξ, hA, hsA, hmA⟩ := corollary4_i thm5 V m hdim ⟨e, he⟩
  obtain ⟨X, rfl⟩ := (inTheorem5List_iff A).1 hA
  obtain ⟨ψ, hψ⟩ := hsA
  have hψe : ψ e = E 0 :=
    IsIso.map_unit (g := (ψ : V →ₗ[ℂ] (Fin 3 → ℂ))) ⟨ψ.bijective, hψ⟩ (symm_isUnitOf he)
      X.isUnitOf
  have h6X : tau X.mult (E 0) = 6 := tau_unit (Module.finrank_fin_fun ℂ) X.isUnitOf
  have hmu := mu_isomorphic (tau_symm_unit hdim he) h6X ψ hψ hψe
  have hNX : X.kernelType = .N :=
    eq_N_of_isomorphic ((Isomorphic.symm hN).trans (hmu.trans (theorem5_kernel' X h6X).symm))
  cases X <;> simp [Thm5Alg.kernelType] at hNX
  · obtain ⟨Y, hY⟩ := normal_A01 ξ; exact ⟨Y, hmA.trans hY⟩
  · obtain ⟨Y, hY⟩ := normal_A02 ξ; exact ⟨Y, hmA.trans hY⟩
  · obtain ⟨Y, hY⟩ := normal_A03 ξ; exact ⟨Y, hmA.trans hY⟩

/-- The canonical non-unital kernel of every algebra of the list has type `N`. -/
theorem proposition7_type (Y : PropN) :
    HasType Y.mult (E 0) (tau_symm_unit (Module.finrank_fin_fun ℂ)
      (withXi_isUnitOf Y.alg.isCommutative Y.alg.isUnitOf Y.xi)) .N := by
  have hk : Y.alg.kernelType = .N := by cases Y <;> rfl
  have key : ∀ (m : Mult (Fin 3 → ℂ)) (_ : m = Y.alg.mult) (h6 : tau m (E 0) = 6),
      Isomorphic (mu m (E 0) h6) (kernelModel .N) := by
    rintro m rfl h6
    rw [← hk]
    exact (theorem5_kernel' Y.alg h6).symm
  exact key _ (symm_withXi Y.alg.isCommutative Y.xi) _

/-- Lemma 6 (A) for `𝒜₀₁[ξ] ≅ 𝒜₀₁[ξ']`, in coordinates. -/
theorem coords_A01 {ξ ξ' : Fin 3 → ℂ} (h : Isomorphic (withXi E A01 ξ) (withXi E A01 ξ')) :
    ∃ p q r s : ℂ, p * s - q * r ≠ 0 ∧ (p * s - q * r) * ξ' 0 = ξ 0 ∧
      (p * s - q * r) * ξ' 1 = ξ 1 * p + ξ 2 * r ∧ (p * s - q * r) * ξ' 2 = ξ 1 * q + ξ 2 * s := by
  obtain ⟨g, hiso, heq⟩ := exists_coords_of_isomorphic_withXi h
  obtain ⟨-, p, q, r, s, hd, hu, hv⟩ := lemma6_A.1 hiso
  rw [hu, hv, vec3_ext] at heq
  simp at heq
  exact ⟨p, q, r, s, hd, by grind, by grind, by grind⟩

/-- Lemma 6 (B) for `𝒜₀₂[ξ] ≅ 𝒜₀₂[ξ']`, in coordinates. -/
theorem coords_A02 {ξ ξ' : Fin 3 → ℂ} (h : Isomorphic (withXi E A02 ξ) (withXi E A02 ξ')) :
    ∃ p r s : ℂ, p ≠ 0 ∧ (s = 1 ∨ s = -1) ∧ (p * s) * ξ' 0 = ξ 0 ∧
      (p * s) * ξ' 1 = ξ 1 * p + ξ 2 * r ∧ (p * s) * ξ' 2 = ξ 2 * s := by
  obtain ⟨g, hiso, heq⟩ := exists_coords_of_isomorphic_withXi h
  obtain ⟨-, p, r, s, hp, hs, hu, hv, -⟩ := lemma6_B.1 hiso
  rw [hu, hv, vec3_ext] at heq
  simp at heq
  exact ⟨p, r, s, hp, hs, by grind, by grind, by grind⟩

/-- Lemma 6 (C) for `𝒜₀₃[ξ] ≅ 𝒜₀₃[ξ']`, in coordinates: `ξ' = g_t ⋆ ξ` or `ξ' = (g_t σ) ⋆ ξ`. -/
theorem coords_A03 {ξ ξ' : Fin 3 → ℂ} (h : Isomorphic (withXi E A03 ξ) (withXi E A03 ξ')) :
    ∃ t : ℂ, t ≠ 0 ∧
      ((ξ' 0 = ξ 0 ∧ ξ' 1 = ξ 1 * t + ξ 2 * ((t - t⁻¹) / 2) ∧ ξ' 2 = ξ 2 * t⁻¹) ∨
       (ξ' 0 = -ξ 0 ∧ ξ' 1 = -(ξ 1 * t⁻¹) + ξ 2 * ((t - t⁻¹) / 2) ∧
         ξ' 2 = 2 * ξ 1 * t⁻¹ + ξ 2 * t⁻¹)) := by
  obtain ⟨g, hiso, heq⟩ := exists_coords_of_isomorphic_withXi h
  obtain ⟨t, ht, rfl | rfl⟩ := lemma6_C.1 hiso
  · rw [gT_E1, gT_E2, vec3_ext] at heq
    simp at heq
    have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
    exact ⟨t, ht, Or.inl ⟨by grind, by grind, by grind⟩⟩
  · rw [gT_sigma_E1, gT_sigma_E2, vec3_ext] at heq
    simp at heq
    have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
    exact ⟨t, ht, Or.inr ⟨by grind, by grind, by grind⟩⟩

theorem PropN.alg_cases (Y : PropN) : Y.alg = .a01 ∨ Y.alg = .a02 ∨ Y.alg = .a03 := by
  cases Y <;> simp [PropN.alg]

theorem PropN.rel_A01 (Y Y' : PropN) (hY : Y.alg = .a01) (hY' : Y'.alg = .a01)
    (h : ∃ p q r s : ℂ, p * s - q * r ≠ 0 ∧ (p * s - q * r) * Y'.xi 0 = Y.xi 0 ∧
      (p * s - q * r) * Y'.xi 1 = Y.xi 1 * p + Y.xi 2 * r ∧
      (p * s - q * r) * Y'.xi 2 = Y.xi 1 * q + Y.xi 2 * s) : Y.Rel Y' := by
  obtain ⟨p, q, r, s, hd, e0, e1, e2⟩ := h
  cases Y <;> simp [PropN.alg] at hY <;> cases Y' <;> simp [PropN.alg] at hY' <;>
    simp [PropN.xi] at e0 e1 e2 <;>
    first | (simp only [PropN.Rel]; done) | (exfalso; grind)

theorem PropN.rel_A02 (Y Y' : PropN) (hY : Y.alg = .a02) (hY' : Y'.alg = .a02)
    (h : ∃ p r s : ℂ, p ≠ 0 ∧ (s = 1 ∨ s = -1) ∧ (p * s) * Y'.xi 0 = Y.xi 0 ∧
      (p * s) * Y'.xi 1 = Y.xi 1 * p + Y.xi 2 * r ∧ (p * s) * Y'.xi 2 = Y.xi 2 * s) :
    Y.Rel Y' := by
  obtain ⟨p, r, s, hp, hs, e0, e1, e2⟩ := h
  cases Y <;> simp [PropN.alg] at hY <;> cases Y' <;> simp [PropN.alg] at hY' <;>
    simp [PropN.xi] at e0 e1 e2 <;>
    simp only [PropN.Rel] <;> grind

theorem PropN.rel_A03 (Y Y' : PropN) (hY : Y.alg = .a03) (hY' : Y'.alg = .a03)
    (h : ∃ t : ℂ, t ≠ 0 ∧
      ((Y'.xi 0 = Y.xi 0 ∧ Y'.xi 1 = Y.xi 1 * t + Y.xi 2 * ((t - t⁻¹) / 2) ∧
          Y'.xi 2 = Y.xi 2 * t⁻¹) ∨
       (Y'.xi 0 = -Y.xi 0 ∧ Y'.xi 1 = -(Y.xi 1 * t⁻¹) + Y.xi 2 * ((t - t⁻¹) / 2) ∧
         Y'.xi 2 = 2 * Y.xi 1 * t⁻¹ + Y.xi 2 * t⁻¹))) : Y.Rel Y' := by
  obtain ⟨t, ht, ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩⟩ := h <;>
  have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ ht <;>
  cases Y <;> simp [PropN.alg] at hY <;> cases Y' <;> simp [PropN.alg] at hY' <;>
    simp [PropN.xi] at e0 e1 e2 <;>
    simp only [PropN.Rel] <;> grind

/-- **Proposition 7**, second statement: all listed algebras are non-isomorphic, except
`𝒜₀₂[(0,α,0)] ≅ 𝒜₀₂[(0,-α,0)]`, `𝒜₀₂[(1,α,0)] ≅ 𝒜₀₂[(1,-α,0)]`, `𝒜₀₂[(α,0,1)] ≅ 𝒜₀₂[(-α,0,1)]`,
`𝒜₀₃[(α,0,β)] ≅ 𝒜₀₃[(-α,0,β)] ≅ 𝒜₀₃[(α,0,-β)] ≅ 𝒜₀₃[(-α,0,-β)]`. -/
theorem PropN.rel_of_isomorphic {Y Y' : PropN} (h : Isomorphic Y.mult Y'.mult) : Y.Rel Y' := by
  have hb : Y.alg.Rel Y'.alg := by
    have := Isomorphic.symm_mult h
    rw [PropN.mult, PropN.mult, symm_withXi Y.alg.isCommutative,
      symm_withXi Y'.alg.isCommutative] at this
    exact (theorem5_isomorphic_iff _ _).1 this
  rw [PropN.mult, PropN.mult] at h
  rcases Y.alg_cases with h1 | h1 | h1 <;> rcases Y'.alg_cases with h2 | h2 | h2 <;>
    rw [h1, h2] at hb <;> (try exact (hb : False).elim) <;> rw [h1, h2] at h
  · exact PropN.rel_A01 Y Y' h1 h2 (coords_A01 h)
  · exact PropN.rel_A02 Y Y' h1 h2 (coords_A02 h)
  · exact PropN.rel_A03 Y Y' h1 h2 (coords_A03 h)

/-- The isomorphisms listed in Proposition 7 exist. -/
theorem PropN.isomorphic_of_rel {Y Y' : PropN} (hR : Y.Rel Y') : Isomorphic Y.mult Y'.mult := by
  rcases Y with _ | _ | _ | _ | α | α | α | α | ⟨α, β⟩ <;>
    rcases Y' with _ | _ | _ | _ | α' | α' | α' | α' | ⟨α', β'⟩ <;>
    (try exact (hR : False).elim) <;> simp only [PropN.Rel] at hR <;>
    simp only [PropN.mult, PropN.alg, PropN.xi, Thm5Alg.mult, A01, A02, A03]
  · exact Isomorphic.refl _
  · exact Isomorphic.refl _
  · exact Isomorphic.refl _
  · exact Isomorphic.refl _
  · rcases hR with rfl | rfl
    · exact Isomorphic.refl _
    · exact iso_A02 1 0 (-1) _ one_ne_zero (Or.inr rfl) (by simp) (by simp) (by simp)
  · rcases hR with rfl | rfl
    · exact Isomorphic.refl _
    · exact iso_A02 (-1) 0 (-1) _ (by norm_num) (Or.inr rfl) (by simp) (by simp) (by simp)
  · rcases hR with rfl | rfl
    · exact Isomorphic.refl _
    · exact iso_A02 1 0 (-1) _ one_ne_zero (Or.inr rfl) (by simp) (by simp) (by simp)
  · rcases hR with rfl
    exact Isomorphic.refl _
  · -- `g_{-1}` changes the sign of `β`, `g_1 σ` changes the sign of `α`
    have h1 : ∀ a b : ℂ, Isomorphic (withXi E (commTable 0 (E 0) (E 0)) ![a, 0, b])
        (withXi E (commTable 0 (E 0) (E 0)) ![a, 0, -b]) := by
      intro a b
      refine isomorphic_withXi_of_isIso (lemma6_C.2 ⟨-1, by norm_num, Or.inl rfl⟩) _ _ ?_
      rw [map_eq_of_unit (gT_E0 _), detBarCoord_E, gT_E1, gT_E2, vec3_ext]
      norm_num
    have h2 : ∀ a b : ℂ, Isomorphic (withXi E (commTable 0 (E 0) (E 0)) ![a, 0, b])
        (withXi E (commTable 0 (E 0) (E 0)) ![-a, 0, b]) := by
      intro a b
      refine isomorphic_withXi_of_isIso (lemma6_C.2 ⟨1, one_ne_zero, Or.inr rfl⟩) _ _ ?_
      rw [map_eq_of_unit (gT_sigma_E0 _), detBarCoord_E, gT_sigma_E1, gT_sigma_E2, vec3_ext]
      norm_num
    obtain ⟨rfl | rfl, rfl | rfl⟩ := hR
    · exact Isomorphic.refl _
    · exact h1 _ _
    · exact h2 _ _
    · exact (h2 _ _).trans (h1 _ _)

/-- **Proposition 7**, second statement, as an equivalence. -/
theorem proposition7_isomorphic_iff (Y Y' : PropN) : Isomorphic Y.mult Y'.mult ↔ Y.Rel Y' :=
  ⟨PropN.rel_of_isomorphic, PropN.isomorphic_of_rel⟩

end UnitalAlgebras3
