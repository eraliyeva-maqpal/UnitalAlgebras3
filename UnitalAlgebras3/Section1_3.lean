import UnitalAlgebras3.Section1_2

/-!
# Section 1.3 of *Classification of 3-dimensional unital algebras*: unital commutative algebras
and their isomorphisms

Formalization of Section 1.3 of the paper by M. Eraliyeva and I. Kaygorodov.

* **Theorem 5** (= [EK, Theorem 11]): the existence part is cited in the paper (proved in `Theorem5Exist.lean`) and enters as the explicit
  hypothesis `Theorem5Existence` (Section 1.1); the statement "all listed algebras are
  non-isomorphic, except `𝒜₀₇^α ≅ 𝒜₀₇^{-α}`, `𝒜₁₀^{α,β} ≅ 𝒜₁₀^{α,-β}`,
  `𝒜₁₁^{α,β,γ} ≅ 𝒜₁₁^{εα,β,ε²γ} ≅ 𝒜₁₁^{γ,β,α}`" is proved here (`theorem5_isomorphic_iff`), and
  so is the column "canonical kernel" of the table (`theorem5_kernel`); `theorem5` combines them.
* The canonical complements `V = ⟨e₂, e₃⟩` and `V = ⟨3e₂ - e₁, e₃⟩` (`canonComp_eq_span_e2_e3`,
  `canonComp_eq_span_D`), stated in the paper with a reference to [EK, Proposition 8].
* **Lemma 6**, items (A)–(I) (`lemma6_A`, …, `lemma6_I`), together with the absence of
  isomorphisms between different rows of the table (`lemma6_cross`).

The paper derives Lemma 6 from [EK, Lemma 1] and [EK, Lemma 4]; here it is proved directly: an
isomorphism `g` fixes `e₁`, preserves `τ` (Section 1.2), hence maps `V` onto `V`, and the
remaining polynomial equations for the coordinates of `g(e₂)`, `g(e₃)` are solved (with `grind`).
No cited result is used for Lemma 6.
-/

noncomputable section

namespace UnitalAlgebras3

open Module

/-! ## Coordinates on `ℂ³` -/

theorem vec3_ext {x y : Fin 3 → ℂ} : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> assumption

@[simp] theorem E_apply (i j : Fin 3) : E i j = if i = j then 1 else 0 := by
  simp [E, Pi.basisFun_apply, Pi.single_apply, eq_comm]

/-- The product of `commTable t₂₂ t₂₃ t₃₃` in coordinates. -/
theorem commTable_apply (t22 t23 t33 x y : Fin 3 → ℂ) :
    commTable t22 t23 t33 x y =
      (x 0 * y 0) • E 0 + (x 0 * y 1 + x 1 * y 0) • E 1 + (x 0 * y 2 + x 2 * y 0) • E 2 +
        (x 1 * y 1) • t22 + (x 1 * y 2 + x 2 * y 1) • t23 + (x 2 * y 2) • t33 := by
  rw [expand E (commTable t22 t23 t33) x y]
  simp only [commTable, ofTable_basis, Fin.sum_univ_three, Pi.basisFun_repr]
  simp only [Fin.isValue, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
  module

theorem commTable_flip (t22 t23 t33 : Fin 3 → ℂ) :
    (commTable t22 t23 t33).flip = commTable t22 t23 t33 :=
  LinearMap.ext fun x => LinearMap.ext fun y => by
    rw [LinearMap.flip_apply, commTable_isCommutative]

/-- `tr(L_x) = 3x₁ + (t₂₂² + t₂₃³) x₂ + (t₂₃² + t₃₃³) x₃` (upper indices: coordinates). -/
theorem trace_commTable (t22 t23 t33 x : Fin 3 → ℂ) :
    LinearMap.trace ℂ (Fin 3 → ℂ) (commTable t22 t23 t33 x) =
      3 * x 0 + (t22 1 + t23 2) * x 1 + (t23 1 + t33 2) * x 2 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ E, Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, commTable_apply]
  simp
  ring

theorem tau_commTable (t22 t23 t33 x : Fin 3 → ℂ) :
    tau (commTable t22 t23 t33) x =
      6 * x 0 + 2 * (t22 1 + t23 2) * x 1 + 2 * (t23 1 + t33 2) * x 2 := by
  rw [tau_apply, commTable_flip, trace_commTable]
  ring

/-! ## Isomorphisms between algebras `commTable` -/

variable {g : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)}

theorem map_eq_of_unit (hg : g (E 0) = E 0) (x : Fin 3 → ℂ) :
    g x = x 0 • E 0 + x 1 • g (E 1) + x 2 • g (E 2) := by
  conv_lhs => rw [repr_three E x]
  rw [map_add, map_add, map_smul, map_smul, map_smul, hg]
  simp only [Pi.basisFun_repr]

theorem detBarCoord_E (g : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) :
    detBarCoord E E g = g (E 1) 1 * g (E 2) 2 - g (E 1) 2 * g (E 2) 1 := by
  simp only [detBarCoord, Pi.basisFun_repr]

theorem bijective_of_detBarCoord (hg : g (E 0) = E 0) (hd : detBarCoord E E g ≠ 0) :
    Function.Bijective g := by
  rw [detBarCoord_E] at hd
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [map_eq_of_unit hg] at hx
    generalize g (E 1) = u at hx hd
    generalize g (E 2) = v at hx hd
    rw [vec3_ext] at hx
    simp only [Pi.add_apply, Pi.smul_apply, E_apply, smul_eq_mul, Pi.zero_apply] at hx
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, zero_add] at hx
    obtain ⟨h0, h1, h2⟩ := hx
    have hx1 : x 1 = 0 := by
      have : x 1 * (u 1 * v 2 - u 2 * v 1) = 0 := by
        linear_combination v 2 * h1 - v 1 * h2
      exact (mul_eq_zero.1 this).resolve_right hd
    have hx2 : x 2 = 0 := by
      have : x 2 * (u 1 * v 2 - u 2 * v 1) = 0 := by
        linear_combination u 1 * h2 - u 2 * h1
      exact (mul_eq_zero.1 this).resolve_right hd
    rw [vec3_ext]
    refine ⟨?_, hx1, hx2⟩
    rw [hx1, hx2] at h0
    simpa using h0
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

theorem commTable_basis (t22 t23 t33 : Fin 3 → ℂ) :
    commTable t22 t23 t33 (E 1) (E 1) = t22 ∧ commTable t22 t23 t33 (E 1) (E 2) = t23 ∧
      commTable t22 t23 t33 (E 2) (E 2) = t33 := by
  simp only [commTable, ofTable_basis]
  simp

/-- The equations for the images `u = g(e₂)`, `v = g(e₃)` of an isomorphism
`commTable t → commTable t'` with `g(e₁) = e₁`: `det(ḡ) ≠ 0` and `g` respects `e₂e₂`, `e₂e₃`,
`e₃e₃`. -/
def IsoEqs (t22 t23 t33 t22' t23' t33' u v : Fin 3 → ℂ) : Prop :=
  u 1 * v 2 - u 2 * v 1 ≠ 0 ∧
    t22 0 • E 0 + t22 1 • u + t22 2 • v = commTable t22' t23' t33' u u ∧
    t23 0 • E 0 + t23 1 • u + t23 2 • v = commTable t22' t23' t33' u v ∧
    t33 0 • E 0 + t33 1 • u + t33 2 • v = commTable t22' t23' t33' v v

/-- `g` is an isomorphism `commTable t → commTable t'` iff `g(e₁) = e₁` and `IsoEqs` holds for
`g(e₂), g(e₃)`. -/
theorem isIso_commTable_iff (t22 t23 t33 t22' t23' t33' : Fin 3 → ℂ) :
    IsIso (commTable t22 t23 t33) (commTable t22' t23' t33') g ↔
      g (E 0) = E 0 ∧ IsoEqs t22 t23 t33 t22' t23' t33' (g (E 1)) (g (E 2)) := by
  obtain ⟨b11, b12, b22⟩ := commTable_basis t22 t23 t33
  constructor
  · intro h
    have h0 : g (E 0) = E 0 := h.map_unit (commTable_isUnitOf _ _ _) (commTable_isUnitOf _ _ _)
    have hd := detBarCoord_ne_zero h.1.1 h0
    rw [detBarCoord_E] at hd
    refine ⟨h0, hd, ?_, ?_, ?_⟩
    · rw [← map_eq_of_unit h0, ← b11]; exact h.2 _ _
    · rw [← map_eq_of_unit h0, ← b12]; exact h.2 _ _
    · rw [← map_eq_of_unit h0, ← b22]; exact h.2 _ _
  · rintro ⟨h0, hd, h1, h2, h3⟩
    rw [← map_eq_of_unit h0] at h1 h2 h3
    rw [← detBarCoord_E] at hd
    refine ⟨bijective_of_detBarCoord h0 hd, ?_⟩
    have hu := commTable_isUnitOf t22 t23 t33
    have hu' := commTable_isUnitOf t22' t23' t33'
    have hc' := commTable_isCommutative t22' t23' t33'
    have key : (commTable t22 t23 t33).compr₂ g =
        (commTable t22' t23' t33').compl₁₂ g g := by
      refine LinearMap.ext_basis E E fun i j => ?_
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
      fin_cases i
      · show g (commTable t22 t23 t33 (E 0) (E j)) = commTable t22' t23' t33' (g (E 0)) (g (E j))
        rw [(hu _).1, h0, (hu' _).1]
      · fin_cases j
        · show g (commTable t22 t23 t33 (E 1) (E 0)) =
            commTable t22' t23' t33' (g (E 1)) (g (E 0))
          rw [(hu _).2, h0, (hu' _).2]
        · show g (commTable t22 t23 t33 (E 1) (E 1)) =
            commTable t22' t23' t33' (g (E 1)) (g (E 1))
          rw [b11, h1]
        · show g (commTable t22 t23 t33 (E 1) (E 2)) =
            commTable t22' t23' t33' (g (E 1)) (g (E 2))
          rw [b12, h2]
      · fin_cases j
        · show g (commTable t22 t23 t33 (E 2) (E 0)) =
            commTable t22' t23' t33' (g (E 2)) (g (E 0))
          rw [(hu _).2, h0, (hu' _).2]
        · show g (commTable t22 t23 t33 (E 2) (E 1)) =
            commTable t22' t23' t33' (g (E 2)) (g (E 1))
          rw [commTable_isCommutative t22 t23 t33, b12, h2, hc']
        · show g (commTable t22 t23 t33 (E 2) (E 2)) =
            commTable t22' t23' t33' (g (E 2)) (g (E 2))
          rw [b22, h3]
    intro x y
    exact LinearMap.congr_fun₂ key x y

/-- An isomorphism `commTable t → commTable t'` preserves `τ` (Section 1.2): the equations
`τ'(g(e₂)) = τ(e₂)`, `τ'(g(e₃)) = τ(e₃)` in coordinates. -/
theorem IsIso.tau_coords {t22 t23 t33 t22' t23' t33' : Fin 3 → ℂ}
    (h : IsIso (commTable t22 t23 t33) (commTable t22' t23' t33') g) :
    3 * g (E 1) 0 + (t22' 1 + t23' 2) * g (E 1) 1 + (t23' 1 + t33' 2) * g (E 1) 2 =
        t22 1 + t23 2 ∧
      3 * g (E 2) 0 + (t22' 1 + t23' 2) * g (E 2) 1 + (t23' 1 + t33' 2) * g (E 2) 2 =
        t23 1 + t33 2 := by
  have key : ∀ x, 3 * g x 0 + (t22' 1 + t23' 2) * g x 1 + (t23' 1 + t33' 2) * g x 2 =
      3 * x 0 + (t22 1 + t23 2) * x 1 + (t23 1 + t33 2) * x 2 := by
    intro x
    have := tau_iso (LinearEquiv.ofBijective g h.1) (fun x y => h.2 x y) x
    rw [tau_commTable, tau_commTable] at this
    simp only [LinearEquiv.ofBijective_apply] at this
    linear_combination this / 2
  refine ⟨?_, ?_⟩
  · rw [key]; simp
  · rw [key]; simp

/-- The forward direction in coordinates: all equations, including the `τ`-equations. -/
theorem IsIso.coords {t22 t23 t33 t22' t23' t33' : Fin 3 → ℂ}
    (h : IsIso (commTable t22 t23 t33) (commTable t22' t23' t33') g) :
    g (E 0) = E 0 ∧ IsoEqs t22 t23 t33 t22' t23' t33' (g (E 1)) (g (E 2)) ∧
      (3 * g (E 1) 0 + (t22' 1 + t23' 2) * g (E 1) 1 + (t23' 1 + t33' 2) * g (E 1) 2 =
        t22 1 + t23 2 ∧
      3 * g (E 2) 0 + (t22' 1 + t23' 2) * g (E 2) 1 + (t23' 1 + t33' 2) * g (E 2) 2 =
        t23 1 + t33 2) :=
  ⟨((isIso_commTable_iff _ _ _ _ _ _).1 h).1, ((isIso_commTable_iff _ _ _ _ _ _).1 h).2,
    h.tau_coords⟩

/-! ## Linear maps with `g(e₁) = e₁`, given by `g(e₂)` and `g(e₃)` -/

/-- The linear map `g` with `g(e₁) = e₁`, `g(e₂) = u`, `g(e₃) = v`. -/
def mkMap (u v : Fin 3 → ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := E.constr ℂ ![E 0, u, v]

theorem mkMap_E0 (u v : Fin 3 → ℂ) : mkMap u v (E 0) = E 0 := by
  rw [mkMap, Basis.constr_basis]; rfl

theorem mkMap_E1 (u v : Fin 3 → ℂ) : mkMap u v (E 1) = u := by
  rw [mkMap, Basis.constr_basis]; rfl

theorem mkMap_E2 (u v : Fin 3 → ℂ) : mkMap u v (E 2) = v := by
  rw [mkMap, Basis.constr_basis]; rfl

theorem eq_mkMap_iff (u v : Fin 3 → ℂ) :
    g = mkMap u v ↔ g (E 0) = E 0 ∧ g (E 1) = u ∧ g (E 2) = v := by
  constructor
  · rintro rfl; exact ⟨mkMap_E0 u v, mkMap_E1 u v, mkMap_E2 u v⟩
  · rintro ⟨h0, h1, h2⟩
    refine E.ext fun i => ?_
    fin_cases i
    · show g (E 0) = mkMap u v (E 0); rw [h0, mkMap_E0]
    · show g (E 1) = mkMap u v (E 1); rw [h1, mkMap_E1]
    · show g (E 2) = mkMap u v (E 2); rw [h2, mkMap_E2]

/-! ## Lemma 6 -/

/-- **Lemma 6 (A).** `Aut(𝒜₀₁) = GL(⟨e₂, e₃⟩)`. -/
theorem lemma6_A :
    IsIso A01 A01 g ↔ g (E 0) = E 0 ∧ ∃ p q r s : ℂ, p * s - q * r ≠ 0 ∧
      g (E 1) = p • E 1 + q • E 2 ∧ g (E 2) = r • E 1 + s • E 2 := by
  rw [A01]
  constructor
  · intro hiso
    obtain ⟨h0, ⟨hd, h1, h2, h3⟩, hτ1, hτ2⟩ := hiso.coords
    refine ⟨h0, g (E 1) 1, g (E 1) 2, g (E 2) 1, g (E 2) 2, ?_⟩
    generalize g (E 1) = u at *
    generalize g (E 2) = v at *
    simp [vec3_ext, commTable_apply] at hd h1 h2 h3 hτ1 hτ2 ⊢
    grind
  · rintro ⟨h0, p, q, r, s, hd, hu, hv⟩
    rw [isIso_commTable_iff]
    refine ⟨h0, ?_⟩
    rw [hu, hv]
    simp [IsoEqs, commTable_apply]
    grind

/-- **Lemma 6 (B).** `Aut(𝒜₀₂) = {g(e₂) = pe₂, g(e₃) = re₂ + se₃ : p ≠ 0, s = ±1}`,
`det(ḡ) = ps`. -/
theorem lemma6_B :
    IsIso A02 A02 g ↔ ∃ hg : g (E 0) = E 0, ∃ p r s : ℂ, p ≠ 0 ∧ (s = 1 ∨ s = -1) ∧
      g (E 1) = p • E 1 ∧ g (E 2) = r • E 1 + s • E 2 ∧ detBar E g hg = p * s := by
  rw [A02]
  constructor
  · intro hiso
    obtain ⟨h0, ⟨hd, h1, h2, h3⟩, hτ1, hτ2⟩ := hiso.coords
    refine ⟨h0, g (E 1) 1, g (E 2) 1, g (E 2) 2, ?_⟩
    rw [detBar_eq, detBarCoord_E]
    generalize g (E 1) = u at *
    generalize g (E 2) = v at *
    simp [vec3_ext, commTable_apply] at hd h1 h2 h3 hτ1 hτ2 ⊢
    have hs : v 2 * v 2 = 1 := by grind
    have := mul_self_eq_one_iff.1 hs
    grind
  · rintro ⟨h0, p, r, s, hp, hs, hu, hv, -⟩
    rw [isIso_commTable_iff]
    refine ⟨h0, ?_⟩
    rw [hu, hv]
    simp [IsoEqs, vec3_ext, commTable_apply]
    rcases hs with rfl | rfl <;> grind

/-- `g_t`: `g_t(e₂) = te₂`, `g_t(e₃) = ((t - t⁻¹)/2)e₂ + t⁻¹e₃`. -/
def gT (t : ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  mkMap (t • E 1) (((t - t⁻¹) / 2) • E 1 + t⁻¹ • E 2)

/-- `σ`: `σ(e₂) = e₂ - 2e₃`, `σ(e₃) = -e₃`. -/
def sigma : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := mkMap (E 1 - (2 : ℂ) • E 2) (-E 2)

theorem gT_sigma_E1 (t : ℂ) : (gT t ∘ₗ sigma) (E 1) = t⁻¹ • E 1 - (2 * t⁻¹) • E 2 := by
  rw [LinearMap.comp_apply, sigma, mkMap_E1, map_sub, map_smul, gT, mkMap_E1, mkMap_E2]
  rw [vec3_ext]; refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

theorem gT_sigma_E2 (t : ℂ) :
    (gT t ∘ₗ sigma) (E 2) = (-((t - t⁻¹) / 2)) • E 1 - t⁻¹ • E 2 := by
  rw [LinearMap.comp_apply, sigma, mkMap_E2, map_neg, gT, mkMap_E2]
  rw [vec3_ext]; refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

theorem gT_sigma_E0 (t : ℂ) : (gT t ∘ₗ sigma) (E 0) = E 0 := by
  rw [LinearMap.comp_apply, sigma, mkMap_E0, gT, mkMap_E0]

theorem eq_gT_sigma_iff (t : ℂ) :
    g = gT t ∘ₗ sigma ↔ g (E 0) = E 0 ∧ g (E 1) = t⁻¹ • E 1 - (2 * t⁻¹) • E 2 ∧
      g (E 2) = (-((t - t⁻¹) / 2)) • E 1 - t⁻¹ • E 2 := by
  have : gT t ∘ₗ sigma =
      mkMap (t⁻¹ • E 1 - (2 * t⁻¹) • E 2) ((-((t - t⁻¹) / 2)) • E 1 - t⁻¹ • E 2) := by
    rw [eq_mkMap_iff]; exact ⟨gT_sigma_E0 t, gT_sigma_E1 t, gT_sigma_E2 t⟩
  rw [this, eq_mkMap_iff]

/-- **Lemma 6 (C).** `Aut(𝒜₀₃) = {g_t} ∪ {g_t σ}`, `t ∈ ℂ*`. -/
theorem lemma6_C :
    IsIso A03 A03 g ↔ ∃ t : ℂ, t ≠ 0 ∧ (g = gT t ∨ g = gT t ∘ₗ sigma) := by
  rw [A03]
  constructor
  · intro hiso
    obtain ⟨h0, ⟨hd, h1, h2, h3⟩, hτ1, hτ2⟩ := hiso.coords
    simp only [eq_gT_sigma_iff]
    simp only [gT, eq_mkMap_iff]
    generalize g (E 1) = u at *
    generalize g (E 2) = v at *
    simp [vec3_ext, commTable_apply] at hd h1 h2 h3 hτ1 hτ2
    obtain ⟨hu0, hv0⟩ : u 0 = 0 ∧ v 0 = 0 := by grind
    have hφuu : u 2 * (2 * u 1 + u 2) = 0 := by grind
    have hφuv : u 1 * v 2 + u 2 * v 1 + u 2 * v 2 = 1 := by grind
    have hφvv : v 2 * (2 * v 1 + v 2) = 1 := by grind
    rcases mul_eq_zero.1 hφuu with hu2 | hu2
    · have hu1 : u 1 ≠ 0 := by intro h; rw [h, hu2] at hφuv; simp at hφuv
      refine ⟨u 1, hu1, Or.inl ⟨h0, ?_, ?_⟩⟩
      · rw [vec3_ext]; simp [hu0, hu2]
      · rw [vec3_ext]; simp only [Pi.add_apply, Pi.smul_apply, E_apply, smul_eq_mul]
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, add_zero,
          zero_add]
        have hv2 : v 2 = (u 1)⁻¹ := by
          rw [hu2] at hφuv; field_simp; linear_combination hφuv
        refine ⟨hv0, ?_, hv2⟩
        rw [hv2] at hφvv
        field_simp
        field_simp at hφvv
        linear_combination hφvv
    · have hu2' : u 2 = -2 * u 1 := by linear_combination hu2
      have hu1 : u 1 ≠ 0 := by
        intro h; apply hd; rw [hu2', h]; ring
      refine ⟨(u 1)⁻¹, inv_ne_zero hu1, Or.inr ⟨h0, ?_, ?_⟩⟩
      · rw [vec3_ext, inv_inv]; simp [hu0, hu2']
      · rw [inv_inv]
        have hv2 : v 2 = -u 1 := by
          have h' : v 2 + 2 * v 1 = -(u 1)⁻¹ := by
            rw [hu2'] at hφuv; field_simp; linear_combination -hφuv
          have : v 2 * (-(u 1)⁻¹) = 1 := by rw [← h']; linear_combination hφvv
          field_simp at this; linear_combination -this
        have hv1 : v 1 = (u 1 - (u 1)⁻¹) / 2 := by
          rw [hu2', hv2] at hφuv; field_simp; linear_combination -hφuv
        rw [vec3_ext]; simp only [Pi.sub_apply, Pi.smul_apply, E_apply, smul_eq_mul]
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, mul_one, sub_zero,
          zero_sub]
        refine ⟨hv0, ?_, hv2⟩
        rw [hv1]; field_simp; ring
  · rintro ⟨t, ht, rfl | rfl⟩
    · rw [isIso_commTable_iff, gT]
      refine ⟨mkMap_E0 _ _, ?_⟩
      rw [mkMap_E1, mkMap_E2]
      simp [IsoEqs, vec3_ext, commTable_apply]
      and_intros
      all_goals first | trivial | (simp [ht]; done) | (field_simp; ring1) |
        (field_simp; ring_nf; simp [ht]; done) | (ring_nf; simp [ht]; done)
    · rw [isIso_commTable_iff]
      refine ⟨gT_sigma_E0 t, ?_⟩
      rw [gT_sigma_E1, gT_sigma_E2]
      simp [IsoEqs, vec3_ext, commTable_apply]
      and_intros
      all_goals first | trivial | (simp [ht]; done) | (field_simp; ring1) |
        (field_simp; ring_nf; simp [ht]; done) | (ring_nf; simp [ht]; done)

/-- `det(ḡ_t) = 1`. -/
theorem detBar_gT (t : ℂ) (ht : t ≠ 0) : detBar E (gT t) (by rw [gT, mkMap_E0]) = 1 := by
  rw [detBar_eq, detBarCoord_E, gT, mkMap_E1, mkMap_E2]
  simp [ht]

/-- `det(σ̄) = -1`. -/
theorem detBar_sigma : detBar E sigma (by rw [sigma, mkMap_E0]) = -1 := by
  rw [detBar_eq, detBarCoord_E, sigma, mkMap_E1, mkMap_E2]
  simp

/-- **Lemma 6 (D).** `Aut(𝒜₀₄) = {g(e₂) = pe₂ + qe₃, g(e₃) = p²e₃ : p ≠ 0}`, `det(ḡ) = p³`. -/
theorem lemma6_D :
    IsIso A04 A04 g ↔ ∃ hg : g (E 0) = E 0, ∃ p q : ℂ, p ≠ 0 ∧
      g (E 1) = p • E 1 + q • E 2 ∧ g (E 2) = p ^ 2 • E 2 ∧ detBar E g hg = p ^ 3 := by
  rw [A04]
  constructor
  · intro hiso
    obtain ⟨h0, ⟨hd, h1, h2, h3⟩, hτ1, hτ2⟩ := hiso.coords
    refine ⟨h0, g (E 1) 1, g (E 1) 2, ?_⟩
    rw [detBar_eq, detBarCoord_E]
    generalize g (E 1) = u at *
    generalize g (E 2) = v at *
    simp [vec3_ext, commTable_apply] at hd h1 h2 h3 hτ1 hτ2 ⊢
    grind
  · rintro ⟨h0, p, q, hp, hu, hv, -⟩
    rw [isIso_commTable_iff]
    refine ⟨h0, ?_⟩
    rw [hu, hv]
    simp [IsoEqs, vec3_ext, commTable_apply]
    grind

/-- **Lemma 6 (E).** `Aut(𝒜₀₅) = {g(e₂) = pe₂ + qe₃, g(e₃) = e₃ : p = ±1}`, `det(ḡ) = p`. -/
theorem lemma6_E :
    IsIso A05 A05 g ↔ ∃ hg : g (E 0) = E 0, ∃ p q : ℂ, (p = 1 ∨ p = -1) ∧
      g (E 1) = p • E 1 + q • E 2 ∧ g (E 2) = E 2 ∧ detBar E g hg = p := by
  rw [A05]
  constructor
  · intro hiso
    obtain ⟨h0, ⟨hd, h1, h2, h3⟩, hτ1, hτ2⟩ := hiso.coords
    refine ⟨h0, g (E 1) 1, g (E 1) 2, ?_⟩
    rw [detBar_eq, detBarCoord_E]
    generalize g (E 1) = u at *
    generalize g (E 2) = v at *
    simp [vec3_ext, commTable_apply] at hd h1 h2 h3 hτ1 hτ2 ⊢
    have hs : u 1 * u 1 = 1 := by grind
    have := mul_self_eq_one_iff.1 hs
    grind
  · rintro ⟨h0, p, q, hp, hu, hv, -⟩
    rw [isIso_commTable_iff]
    refine ⟨h0, ?_⟩
    rw [hu, hv]
    simp [IsoEqs, vec3_ext, commTable_apply]
    rcases hp with rfl | rfl <;> grind

/-- **Lemma 6 (F).** `Aut(𝒜₀₆) = {g(e₂) = εe₂, g(e₃) = ε²e₃ : ε³ = 1}`, `det(ḡ) = 1`. -/
theorem lemma6_F :
    IsIso A06 A06 g ↔ ∃ hg : g (E 0) = E 0, ∃ ε : ℂ, ε ^ 3 = 1 ∧
      g (E 1) = ε • E 1 ∧ g (E 2) = ε ^ 2 • E 2 ∧ detBar E g hg = 1 := by
  rw [A06]
  constructor
  · intro hiso
    obtain ⟨h0, ⟨hd, h1, h2, h3⟩, hτ1, hτ2⟩ := hiso.coords
    refine ⟨h0, g (E 1) 1, ?_⟩
    rw [detBar_eq, detBarCoord_E]
    generalize g (E 1) = u at *
    generalize g (E 2) = v at *
    simp [vec3_ext, commTable_apply] at hd h1 h2 h3 hτ1 hτ2 ⊢
    grind
  · rintro ⟨h0, ε, hε, hu, hv, -⟩
    rw [isIso_commTable_iff]
    refine ⟨h0, ?_⟩
    rw [hu, hv]
    simp [IsoEqs, vec3_ext, commTable_apply]
    grind

/-- **Lemma 6 (G).** The isomorphisms `𝒜₀₇^α → 𝒜₀₇^{α'}` are the maps `g(e₂) = pe₂`,
`g(e₃) = p²e₃` with `p⁴ = 1` and `α' = p²α`; `det(ḡ) = p³`. -/
theorem lemma6_G (α α' : ℂ) :
    IsIso (A07 α) (A07 α') g ↔ ∃ hg : g (E 0) = E 0, ∃ p : ℂ, p ^ 4 = 1 ∧ α' = p ^ 2 * α ∧
      g (E 1) = p • E 1 ∧ g (E 2) = p ^ 2 • E 2 ∧ detBar E g hg = p ^ 3 := by
  rw [A07, A07]
  constructor
  · intro hiso
    obtain ⟨h0, ⟨hd, h1, h2, h3⟩, hτ1, hτ2⟩ := hiso.coords
    refine ⟨h0, g (E 1) 1, ?_⟩
    rw [detBar_eq, detBarCoord_E]
    generalize g (E 1) = u at *
    generalize g (E 2) = v at *
    simp [vec3_ext, commTable_apply] at hd h1 h2 h3 hτ1 hτ2 ⊢
    grind
  · rintro ⟨h0, p, hp, hα, hu, hv, -⟩
    rw [isIso_commTable_iff]
    refine ⟨h0, ?_⟩
    rw [hu, hv]
    simp [IsoEqs, vec3_ext, commTable_apply]
    grind

/-- **Lemma 6 (H), `𝒜₀₈`.** `Aut(𝒜₀₈^α) = {g(e₂) = e₂, g(e₃) = se₃ : s ≠ 0}` (and there are no
isomorphisms `𝒜₀₈^α → 𝒜₀₈^{α'}` for `α' ≠ α`); `det(ḡ) = s`. -/
theorem lemma6_H_A08 (α α' : ℂ) :
    IsIso (A08 α) (A08 α') g ↔ ∃ hg : g (E 0) = E 0, ∃ s : ℂ, α' = α ∧ s ≠ 0 ∧
      g (E 1) = E 1 ∧ g (E 2) = s • E 2 ∧ detBar E g hg = s := by
  rw [A08, A08]
  constructor
  · intro hiso
    obtain ⟨h0, ⟨hd, h1, h2, h3⟩, hτ1, hτ2⟩ := hiso.coords
    refine ⟨h0, g (E 2) 2, ?_⟩
    rw [detBar_eq, detBarCoord_E]
    generalize g (E 1) = u at *
    generalize g (E 2) = v at *
    simp [vec3_ext, commTable_apply] at hd h1 h2 h3 hτ1 hτ2 ⊢
    grind
  · rintro ⟨h0, s, rfl, hs, hu, hv, -⟩
    rw [isIso_commTable_iff]
    refine ⟨h0, ?_⟩
    rw [hu, hv]
    simp [IsoEqs, commTable_apply]
    grind

/-- **Lemma 6 (H), `𝒜₀₉`.** `Aut(𝒜₀₉^α) = {Id}` (and there are no isomorphisms
`𝒜₀₉^α → 𝒜₀₉^{α'}` for `α' ≠ α`). -/
theorem lemma6_H_A09 (α α' : ℂ) :
    IsIso (A09 α) (A09 α') g ↔ α' = α ∧ g = LinearMap.id := by
  rw [A09, A09]
  have hid : g = LinearMap.id ↔ g (E 0) = E 0 ∧ g (E 1) = E 1 ∧ g (E 2) = E 2 := by
    have : (LinearMap.id : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) = mkMap (E 1) (E 2) := by
      rw [eq_mkMap_iff]; exact ⟨rfl, rfl, rfl⟩
    rw [this, eq_mkMap_iff]
  rw [hid]
  constructor
  · intro hiso
    obtain ⟨h0, ⟨hd, h1, h2, h3⟩, hτ1, hτ2⟩ := hiso.coords
    refine ⟨?_, h0, ?_⟩
    · generalize g (E 1) = u at *
      generalize g (E 2) = v at *
      simp [vec3_ext, commTable_apply] at hd h1 h2 h3 hτ1 hτ2 ⊢
      grind
    · generalize g (E 1) = u at *
      generalize g (E 2) = v at *
      simp [vec3_ext, commTable_apply] at hd h1 h2 h3 hτ1 hτ2 ⊢
      grind
  · rintro ⟨rfl, h0, hu, hv⟩
    rw [isIso_commTable_iff]
    refine ⟨h0, ?_⟩
    rw [hu, hv]
    simp [IsoEqs, commTable_apply]

/-- **Lemma 6 (H), `𝒜₁₀`.** The isomorphisms `𝒜₁₀^{α,β} → 𝒜₁₀^{α',β'}` are the maps
`g(e₂) = e₂`, `g(e₃) = se₃` with `α' = α`, `s = ±1`, `β' = sβ`; `det(ḡ) = s`. -/
theorem lemma6_H_A10 (α β α' β' : ℂ) :
    IsIso (A10 α β) (A10 α' β') g ↔ ∃ hg : g (E 0) = E 0, ∃ s : ℂ, α' = α ∧ (s = 1 ∨ s = -1) ∧
      β' = s * β ∧ g (E 1) = E 1 ∧ g (E 2) = s • E 2 ∧ detBar E g hg = s := by
  rw [A10, A10]
  constructor
  · intro hiso
    obtain ⟨h0, ⟨hd, h1, h2, h3⟩, hτ1, hτ2⟩ := hiso.coords
    refine ⟨h0, g (E 2) 2, ?_⟩
    rw [detBar_eq, detBarCoord_E]
    generalize g (E 1) = u at *
    generalize g (E 2) = v at *
    simp [vec3_ext, commTable_apply] at hd h1 h2 h3 hτ1 hτ2 ⊢
    have hs : v 2 * v 2 = 1 := by grind
    have := mul_self_eq_one_iff.1 hs
    grind
  · rintro ⟨h0, s, rfl, hs, rfl, hu, hv, -⟩
    rw [isIso_commTable_iff]
    refine ⟨h0, ?_⟩
    rw [hu, hv]
    simp [IsoEqs, vec3_ext, commTable_apply]
    rcases hs with rfl | rfl <;> grind

/-- **Lemma 6 (I).** The isomorphisms `𝒜₁₁^{α,β,γ} → 𝒜₁₁^{α',β',γ'}` are the maps
`g(e₂) = ε²e₂`, `g(e₃) = εe₃` with `(α',β',γ') = (ε²α, β, εγ)`, `det(ḡ) = 1`, and
`g(e₂) = ε²e₃`, `g(e₃) = εe₂` with `(α',β',γ') = (εγ, β, ε²α)`, `det(ḡ) = -1`, where `ε³ = 1`. -/
theorem lemma6_I (α β γ α' β' γ' : ℂ) :
    IsIso (A11 α β γ) (A11 α' β' γ') g ↔ ∃ hg : g (E 0) = E 0, ∃ ε : ℂ, ε ^ 3 = 1 ∧
      ((g (E 1) = ε ^ 2 • E 1 ∧ g (E 2) = ε • E 2 ∧
          (α' = ε ^ 2 * α ∧ β' = β ∧ γ' = ε * γ) ∧ detBar E g hg = 1) ∨
        (g (E 1) = ε ^ 2 • E 2 ∧ g (E 2) = ε • E 1 ∧
          (α' = ε * γ ∧ β' = β ∧ γ' = ε ^ 2 * α) ∧ detBar E g hg = -1)) := by
  rw [A11, A11]
  constructor
  · intro hiso
    obtain ⟨h0, ⟨hd, h1, h2, h3⟩, hτ1, hτ2⟩ := hiso.coords
    refine ⟨h0, ?_⟩
    rw [detBar_eq, detBarCoord_E]
    generalize g (E 1) = u at *
    generalize g (E 2) = v at *
    simp [vec3_ext, commTable_apply] at hd h1 h2 h3 hτ1 hτ2
    obtain ⟨hu0, hv0⟩ : u 0 = 0 ∧ v 0 = 0 := by grind
    have e1 : v 1 = u 2 ^ 2 := by grind
    have e2 : v 2 = u 1 ^ 2 := by grind
    have e3 : u 1 = v 2 ^ 2 := by grind
    have e4 : u 2 = v 1 ^ 2 := by grind
    have e5 : u 2 * v 2 = 0 := by grind
    have e6 : u 1 * v 1 = 0 := by grind
    rcases mul_eq_zero.1 e5 with hu2 | hv2
    · refine ⟨v 2, ?_, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
      · grind
      · rw [vec3_ext]; simp; grind
      · rw [vec3_ext]; simp; grind
      · grind
      · grind
    · refine ⟨v 1, ?_, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
      · grind
      · rw [vec3_ext]; simp; grind
      · rw [vec3_ext]; simp; grind
      · grind
      · grind
  · rintro ⟨h0, ε, hε, ⟨hu, hv, ⟨rfl, rfl, rfl⟩, -⟩ | ⟨hu, hv, ⟨rfl, rfl, rfl⟩, -⟩⟩
    · rw [isIso_commTable_iff]
      refine ⟨h0, ?_⟩
      rw [hu, hv]
      simp [IsoEqs, vec3_ext, commTable_apply]
      grind
    · rw [isIso_commTable_iff]
      refine ⟨h0, ?_⟩
      rw [hu, hv]
      simp [IsoEqs, vec3_ext, commTable_apply]
      grind


/-! ## The list of Theorem 5 as data -/

/-- The algebras of the list of Theorem 5 (with their parameters). -/
inductive Thm5Alg
  | a01
  | a02
  | a03
  | a04
  | a05
  | a06
  | a07 (α : ℂ)
  | a08 (α : ℂ)
  | a09 (α : ℂ)
  | a10 (α β : ℂ)
  | a11 (α β γ : ℂ)

namespace Thm5Alg

/-- The multiplication of the algebra. -/
def mult : Thm5Alg → Mult (Fin 3 → ℂ)
  | a01 => A01
  | a02 => A02
  | a03 => A03
  | a04 => A04
  | a05 => A05
  | a06 => A06
  | a07 α => A07 α
  | a08 α => A08 α
  | a09 α => A09 α
  | a10 α β => A10 α β
  | a11 α β γ => A11 α β γ

/-- The row (family) of the table of Theorem 5: `𝒜₀₁, …, 𝒜₁₁`. -/
def family : Thm5Alg → ℕ
  | a01 => 1
  | a02 => 2
  | a03 => 3
  | a04 => 4
  | a05 => 5
  | a06 => 6
  | a07 _ => 7
  | a08 _ => 8
  | a09 _ => 9
  | a10 _ _ => 10
  | a11 _ _ _ => 11

/-- The isomorphisms listed in Theorem 5: `𝒜₀₇^α ≅ 𝒜₀₇^{-α}`, `𝒜₁₀^{α,β} ≅ 𝒜₁₀^{α,-β}`,
`𝒜₁₁^{α,β,γ} ≅ 𝒜₁₁^{εα,β,ε²γ} ≅ 𝒜₁₁^{γ,β,α}` (`ε³ = 1`), and the identity; i.e. the
equivalence relation generated by them. -/
def Rel : Thm5Alg → Thm5Alg → Prop
  | a01, a01 => True
  | a02, a02 => True
  | a03, a03 => True
  | a04, a04 => True
  | a05, a05 => True
  | a06, a06 => True
  | a07 α, a07 α' => α' = α ∨ α' = -α
  | a08 α, a08 α' => α' = α
  | a09 α, a09 α' => α' = α
  | a10 α β, a10 α' β' => α' = α ∧ (β' = β ∨ β' = -β)
  | a11 α β γ, a11 α' β' γ' => β' = β ∧ ∃ ε : ℂ, ε ^ 3 = 1 ∧
      ((α' = ε * α ∧ γ' = ε ^ 2 * γ) ∨ (α' = ε * γ ∧ γ' = ε ^ 2 * α))
  | _, _ => False

theorem inTheorem5List_iff (m : Mult (Fin 3 → ℂ)) : InTheorem5List m ↔ ∃ X : Thm5Alg, m = X.mult := by
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | ⟨α, rfl⟩ | ⟨α, rfl⟩ | ⟨α, rfl⟩ | ⟨α, β, rfl⟩ |
      ⟨α, β, γ, rfl⟩)
    exacts [⟨a01, rfl⟩, ⟨a02, rfl⟩, ⟨a03, rfl⟩, ⟨a04, rfl⟩, ⟨a05, rfl⟩, ⟨a06, rfl⟩,
      ⟨a07 α, rfl⟩, ⟨a08 α, rfl⟩, ⟨a09 α, rfl⟩, ⟨a10 α β, rfl⟩, ⟨a11 α β γ, rfl⟩]
  · rintro ⟨X, rfl⟩
    cases X
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨_, _, rfl⟩))))))))),
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨_, _, _, rfl⟩)))))))))]

end Thm5Alg

open Thm5Alg

set_option maxHeartbeats 8000000 in
/-- **Lemma 6** ("exactly the following maps"): there are no isomorphisms between algebras of
different rows of Theorem 5. -/
theorem lemma6_cross (X Y : Thm5Alg) (h : X.family ≠ Y.family) : ¬ IsIso X.mult Y.mult g := by
  intro hiso
  cases X <;> cases Y <;> simp only [family] at h <;>
    simp only [mult, A01, A02, A03, A04, A05, A06, A07, A08, A09, A10, A11] at hiso <;>
    obtain ⟨-, ⟨hd, h1, h2, h3⟩, hτ1, hτ2⟩ := hiso.coords <;>
    generalize g (E 1) = u at hd h1 h2 h3 hτ1 hτ2 <;>
    generalize g (E 2) = v at hd h1 h2 h3 hτ1 hτ2 <;>
    simp [vec3_ext, commTable_apply] at hd h1 h2 h3 hτ1 hτ2 <;>
    grind

theorem isomorphic_of_isIso {m m' : Mult (Fin 3 → ℂ)} (h : IsIso m m' g) : Isomorphic m m' :=
  ⟨LinearEquiv.ofBijective g h.1, fun x y => h.2 x y⟩

/-- An isomorphism between two algebras of the list relates them by `Thm5Alg.Rel`
(from Lemma 6). -/
theorem rel_of_isIso {X Y : Thm5Alg} (h : IsIso X.mult Y.mult g) : X.Rel Y := by
  by_cases hf : X.family = Y.family
  swap
  · exact absurd h (lemma6_cross X Y hf)
  rcases X with _ | _ | _ | _ | _ | _ | α | α | α | ⟨α, β⟩ | ⟨α, β, γ⟩ <;>
    rcases Y with _ | _ | _ | _ | _ | _ | α' | α' | α' | ⟨α', β'⟩ | ⟨α', β', γ'⟩ <;>
    simp [family] at hf <;> simp only [Thm5Alg.Rel]
  · obtain ⟨-, p, hp, hα, -⟩ := (lemma6_G (g := g) α α').1 h
    have : p ^ 2 * p ^ 2 = 1 := by rw [← hp]; ring
    rcases mul_self_eq_one_iff.1 this with h' | h'
    · left; rw [hα, h', one_mul]
    · right; rw [hα, h', neg_one_mul]
  · exact ((lemma6_H_A08 (g := g) α α').1 h).2.choose_spec.1
  · exact ((lemma6_H_A09 (g := g) α α').1 h).1
  · obtain ⟨-, s, hα, hs, hβ, -⟩ := (lemma6_H_A10 (g := g) α β α' β').1 h
    refine ⟨hα, ?_⟩
    rcases hs with rfl | rfl
    · left; rw [hβ, one_mul]
    · right; rw [hβ, neg_one_mul]
  · obtain ⟨-, ε, hε, ⟨-, -, ⟨hα, hβ, hγ⟩, -⟩ | ⟨-, -, ⟨hα, hβ, hγ⟩, -⟩⟩ :=
      (lemma6_I (g := g) α β γ α' β' γ').1 h
    · refine ⟨hβ, ε ^ 2, by rw [← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, hε, one_pow],
        Or.inl ⟨hα, ?_⟩⟩
      rw [hγ, ← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, hε, one_mul, pow_one]
    · exact ⟨hβ, ε, hε, Or.inr ⟨hα, hγ⟩⟩

/-- The isomorphisms listed in Theorem 5 exist. -/
theorem isomorphic_of_rel {X Y : Thm5Alg} (hR : X.Rel Y) : Isomorphic X.mult Y.mult := by
  rcases X with _ | _ | _ | _ | _ | _ | α | α | α | ⟨α, β⟩ | ⟨α, β, γ⟩ <;>
    rcases Y with _ | _ | _ | _ | _ | _ | α' | α' | α' | ⟨α', β'⟩ | ⟨α', β', γ'⟩ <;>
    (try exact (hR : False).elim) <;> simp only [Thm5Alg.Rel] at hR
  · exact Isomorphic.refl _
  · exact Isomorphic.refl _
  · exact Isomorphic.refl _
  · exact Isomorphic.refl _
  · exact Isomorphic.refl _
  · exact Isomorphic.refl _
  · rcases hR with rfl | rfl
    · exact Isomorphic.refl _
    · refine isomorphic_of_isIso (g := mkMap (Complex.I • E 1) ((-1 : ℂ) • E 2)) ?_
      show IsIso (A07 _) (A07 _) _
      rw [A07, A07, isIso_commTable_iff]
      refine ⟨mkMap_E0 _ _, ?_⟩
      rw [mkMap_E1, mkMap_E2]
      have := Complex.I_mul_I
      simp [IsoEqs, vec3_ext, commTable_apply]
      grind
  · subst hR; exact Isomorphic.refl _
  · subst hR; exact Isomorphic.refl _
  · obtain ⟨rfl, rfl | rfl⟩ := hR
    · exact Isomorphic.refl _
    · refine isomorphic_of_isIso (g := mkMap (E 1) ((-1 : ℂ) • E 2)) ?_
      show IsIso (A10 _ _) (A10 _ _) _
      rw [A10, A10, isIso_commTable_iff]
      refine ⟨mkMap_E0 _ _, ?_⟩
      rw [mkMap_E1, mkMap_E2]
      simp [IsoEqs, commTable_apply]
  · obtain ⟨rfl, ε, hε, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hR
    · refine isomorphic_of_isIso (g := mkMap (ε • E 1) (ε ^ 2 • E 2)) ?_
      show IsIso (A11 _ _ _) (A11 _ _ _) _
      rw [A11, A11, isIso_commTable_iff]
      refine ⟨mkMap_E0 _ _, ?_⟩
      rw [mkMap_E1, mkMap_E2]
      simp [IsoEqs, vec3_ext, commTable_apply]
      grind
    · refine isomorphic_of_isIso (g := mkMap (ε ^ 2 • E 2) (ε • E 1)) ?_
      show IsIso (A11 _ _ _) (A11 _ _ _) _
      rw [A11, A11, isIso_commTable_iff]
      refine ⟨mkMap_E0 _ _, ?_⟩
      rw [mkMap_E1, mkMap_E2]
      simp [IsoEqs, vec3_ext, commTable_apply]
      grind

/-- **Theorem 5**, second statement (proved here from Lemma 6): all listed algebras are
non-isomorphic, except `𝒜₀₇^α ≅ 𝒜₀₇^{-α}`, `𝒜₁₀^{α,β} ≅ 𝒜₁₀^{α,-β}` and
`𝒜₁₁^{α,β,γ} ≅ 𝒜₁₁^{εα,β,ε²γ} ≅ 𝒜₁₁^{γ,β,α}` `(ε³ = 1)`. -/
theorem theorem5_isomorphic_iff (X Y : Thm5Alg) : Isomorphic X.mult Y.mult ↔ X.Rel Y := by
  constructor
  · rintro ⟨ψ, hψ⟩
    exact rel_of_isIso (g := (ψ : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))) ⟨ψ.bijective, hψ⟩
  · exact isomorphic_of_rel

/-- **Theorem 5** (= [EK, Theorem 11]). Every complex 3-dimensional unital commutative algebra
is isomorphic to one of the algebras of the list (the cited existence part, `thm5`), and all
listed algebras are non-isomorphic except the listed isomorphisms (proved here). -/
theorem theorem5 (thm5 : Theorem5Existence.{u}) :
    (∀ (W : Type u) [AddCommGroup W] [Module ℂ W] (m : Mult W), finrank ℂ W = 3 → IsUnital m →
      IsCommutative m → ∃ X : Thm5Alg, Isomorphic m X.mult) ∧
    ∀ X Y : Thm5Alg, Isomorphic X.mult Y.mult ↔ X.Rel Y := by
  refine ⟨fun W _ _ m hdim hu hc => ?_, theorem5_isomorphic_iff⟩
  obtain ⟨m₀, hm₀, hiso⟩ := thm5 W m hdim hu hc
  obtain ⟨X, rfl⟩ := (inTheorem5List_iff m₀).1 hm₀
  exact ⟨X, hiso⟩

/-! ## The canonical complement of the algebras of Theorem 5 -/

theorem canonComp_commTable_of_trace_zero {t22 t23 t33 : Fin 3 → ℂ} (h1 : t22 1 + t23 2 = 0)
    (h2 : t23 1 + t33 2 = 0) :
    canonComp (commTable t22 t23 t33) = Submodule.span ℂ {E 1, E 2} := by
  ext x
  rw [canonComp, LinearMap.mem_ker, tau_commTable, h1, h2, Submodule.mem_span_pair]
  constructor
  · intro hx
    refine ⟨x 1, x 2, ?_⟩
    rw [vec3_ext]; simp; grind
  · rintro ⟨a, b, rfl⟩
    simp

theorem canonComp_commTable_of_trace_one {t22 t23 t33 : Fin 3 → ℂ} (h1 : t22 1 + t23 2 = 1)
    (h2 : t23 1 + t33 2 = 0) :
    canonComp (commTable t22 t23 t33) = Submodule.span ℂ {(3 : ℂ) • E 1 - E 0, E 2} := by
  ext x
  rw [canonComp, LinearMap.mem_ker, tau_commTable, h1, h2, Submodule.mem_span_pair]
  constructor
  · intro hx
    refine ⟨x 1 / 3, x 2, ?_⟩
    rw [vec3_ext]; simp; grind
  · rintro ⟨a, b, rfl⟩
    simp; ring

/-- **1.3a.** For `𝒜₀₁–𝒜₀₇^α` and `𝒜₁₁^{α,β,γ}` the vectors `e₂, e₃` span the canonical
complement `V`. -/
theorem canonComp_eq_span_e2_e3 (X : Thm5Alg) (hX : X.family ≤ 7 ∨ X.family = 11) :
    canonComp X.mult = Submodule.span ℂ {E 1, E 2} := by
  cases X <;> simp only [family] at hX <;> simp only [mult, A01, A02, A03, A04, A05, A06, A07,
    A08, A09, A10, A11] <;> norm_num at hX <;> exact canonComp_commTable_of_trace_zero (by simp)
      (by simp)

/-- **1.3a.** For `𝒜₀₈^α–𝒜₁₀^{α,β}` the canonical complement is spanned by `3e₂ - e₁` and
`e₃`. -/
theorem canonComp_eq_span_D (X : Thm5Alg) (hX : 8 ≤ X.family ∧ X.family ≤ 10) :
    canonComp X.mult = Submodule.span ℂ {(3 : ℂ) • E 1 - E 0, E 2} := by
  cases X <;> simp only [family] at hX <;> simp only [mult, A01, A02, A03, A04, A05, A06, A07,
    A08, A09, A10, A11] <;> norm_num at hX <;> exact canonComp_commTable_of_trace_one (by simp)
      (by simp)


/-! ## The column "canonical kernel" of the table of Theorem 5 -/

theorem symm_eq_self {V : Type*} [AddCommGroup V] [Module ℂ V] {m : Mult V}
    (hc : IsCommutative m) : symm m = m :=
  LinearMap.ext fun x => LinearMap.ext fun y => by rw [symm_apply, hc y x]; module

theorem hasType_of_isCommutative {m : Mult (Fin 3 → ℂ)} (hc : IsCommutative m) {e : Fin 3 → ℂ}
    (h6 : tau (symm m) e = 6) (t : KernelType)
    (h : ∀ h6' : tau m e = 6, Isomorphic (kernelModel t) (mu m e h6')) : HasType m e h6 t := by
  unfold HasType
  revert h6
  rw [symm_eq_self hc]
  intro h6
  exact (h h6).symm

/-- A criterion: `f, f' ∈ V(𝒜)` give an isomorphism of the kernel model `k` onto the canonical
non-unital kernel of `𝒜 = commTable t`, if the products match. -/
theorem kernel_iso {t22 t23 t33 : Fin 3 → ℂ} (h6 : tau (commTable t22 t23 t33) (E 0) = 6)
    {f f' : Fin 3 → ℂ} (hf : f ∈ canonComp (commTable t22 t23 t33))
    (hf' : f' ∈ canonComp (commTable t22 t23 t33)) (hf1 : f 1 ≠ 0) (hf2 : f 2 = 0)
    (hf'1 : f' 1 = 0) (hf'2 : f' 2 = 1) (k : KernelType)
    (hmul : ∀ i j : Fin 2, kernelTable k i j 0 • f + kernelTable k i j 1 • f' =
      commTable t22 t23 t33 (![f, f'] i) (![f, f'] j) -
        ((1 / 6 : ℂ) * tau (commTable t22 t23 t33)
          (commTable t22 t23 t33 (![f, f'] i) (![f, f'] j))) • E 0) :
    Isomorphic (kernelModel k) (mu (commTable t22 t23 t33) (E 0) h6) := by
  let ψ : (Fin 2 → ℂ) →ₗ[ℂ] canonComp (commTable t22 t23 t33) :=
    E2.constr ℂ ![⟨f, hf⟩, ⟨f', hf'⟩]
  have hψ : ∀ c, (ψ c : Fin 3 → ℂ) = c 0 • f + c 1 • f' := by
    intro c
    simp only [ψ, Basis.constr_apply_fintype, Fin.sum_univ_two, Basis.equivFun_apply,
      Pi.basisFun_repr, Submodule.coe_add, Submodule.coe_smul]
    rfl
  have hb : ∀ i, (ψ (E2 i) : Fin 3 → ℂ) = ![f, f'] i := by
    intro i; simp only [ψ, Basis.constr_basis]; fin_cases i <;> rfl
  have hinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h := congrArg (fun z : canonComp (commTable t22 t23 t33) => (z : Fin 3 → ℂ)) hc
    simp only [hψ, Submodule.coe_zero] at h
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hf2, hf'1, hf'2,
      mul_zero, mul_one, zero_add, add_zero] at h1 h2
    have hc0 : c 0 = 0 := (mul_eq_zero.1 h1).resolve_right hf1
    funext i; fin_cases i
    · exact hc0
    · exact h2
  have hdim : finrank ℂ (Fin 2 → ℂ) = finrank ℂ (canonComp (commTable t22 t23 t33)) := by
    rw [Module.finrank_fin_fun ℂ, finrank_canonComp (Module.finrank_fin_fun ℂ) h6]
  have hbij : Function.Bijective ψ :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩
  refine ⟨LinearEquiv.ofBijective ψ hbij, ?_⟩
  have key : (kernelModel k).compr₂ ψ = (mu (commTable t22 t23 t33) (E 0) h6).compl₁₂ ψ ψ := by
    refine LinearMap.ext_basis E2 E2 fun i j => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, kernelModel, ofTable2_basis]
    apply Subtype.ext
    rw [hψ, mu_apply, proj_apply, hb i, hb j]
    exact hmul i j
  intro x y
  exact LinearMap.congr_fun₂ key x y

namespace Thm5Alg

/-- The column "canonical kernel" of the table of Theorem 5. -/
def kernelType : Thm5Alg → KernelType
  | a01 => .N
  | a02 => .N
  | a03 => .N
  | a04 => .A
  | a05 => .A
  | a06 => .A
  | a07 _ => .A
  | a08 _ => .D
  | a09 _ => .D
  | a10 _ _ => .D
  | a11 _ _ _ => .E

theorem isUnitOf (X : Thm5Alg) : IsUnitOf X.mult (E 0) := by
  cases X <;> exact commTable_isUnitOf _ _ _

theorem isCommutative (X : Thm5Alg) : IsCommutative X.mult := by
  cases X <;> exact commTable_isCommutative _ _ _

end Thm5Alg

/-- The canonical non-unital kernel of an algebra of Theorem 5 is isomorphic to its model. -/
theorem theorem5_kernel' (X : Thm5Alg) (h6 : tau X.mult (E 0) = 6) :
    Isomorphic (kernelModel X.kernelType) (mu X.mult (E 0) h6) := by
  cases X with
  | a01 =>
    exact kernel_iso (t22 := 0) (t23 := 0) (t33 := 0) h6 (f := E 1) (f' := E 2)
      (by rw [canonComp, LinearMap.mem_ker, tau_commTable]; simp)
      (by rw [canonComp, LinearMap.mem_ker, tau_commTable]; simp)
      (by simp) (by simp) (by simp) (by simp) .N
      (by intro i j; fin_cases i <;> fin_cases j <;> rw [vec3_ext] <;>
            simp [kernelTable, commTable_apply, tau_commTable])
  | a02 =>
    exact kernel_iso (t22 := 0) (t23 := 0) (t33 := E 0) h6 (f := E 1) (f' := E 2)
      (by rw [canonComp, LinearMap.mem_ker, tau_commTable]; simp)
      (by rw [canonComp, LinearMap.mem_ker, tau_commTable]; simp)
      (by simp) (by simp) (by simp) (by simp) .N
      (by intro i j; fin_cases i <;> fin_cases j <;> rw [vec3_ext] <;>
            simp [kernelTable, commTable_apply, tau_commTable])
  | a03 =>
    exact kernel_iso (t22 := 0) (t23 := E 0) (t33 := E 0) h6 (f := E 1) (f' := E 2)
      (by rw [canonComp, LinearMap.mem_ker, tau_commTable]; simp)
      (by rw [canonComp, LinearMap.mem_ker, tau_commTable]; simp)
      (by simp) (by simp) (by simp) (by simp) .N
      (by intro i j; fin_cases i <;> fin_cases j <;> rw [vec3_ext] <;>
            simp [kernelTable, commTable_apply, tau_commTable])
  | a04 =>
    exact kernel_iso (t22 := E 2) (t23 := 0) (t33 := 0) h6 (f := E 1) (f' := E 2)
      (by rw [canonComp, LinearMap.mem_ker, tau_commTable]; simp)
      (by rw [canonComp, LinearMap.mem_ker, tau_commTable]; simp)
      (by simp) (by simp) (by simp) (by simp) .A
      (by intro i j; fin_cases i <;> fin_cases j <;> rw [vec3_ext] <;>
            simp [kernelTable, commTable_apply, tau_commTable])
  | a05 =>
    exact kernel_iso (t22 := E 0 + E 2) (t23 := 0) (t33 := 0) h6 (f := E 1) (f' := E 2)
      (by rw [canonComp, LinearMap.mem_ker, tau_commTable]; simp)
      (by rw [canonComp, LinearMap.mem_ker, tau_commTable]; simp)
      (by simp) (by simp) (by simp) (by simp) .A
      (by intro i j; fin_cases i <;> fin_cases j <;> rw [vec3_ext] <;>
            simp [kernelTable, commTable_apply, tau_commTable])
  | a06 =>
    exact kernel_iso (t22 := E 2) (t23 := E 0) (t33 := 0) h6 (f := E 1) (f' := E 2)
      (by rw [canonComp, LinearMap.mem_ker, tau_commTable]; simp)
      (by rw [canonComp, LinearMap.mem_ker, tau_commTable]; simp)
      (by simp) (by simp) (by simp) (by simp) .A
      (by intro i j; fin_cases i <;> fin_cases j <;> rw [vec3_ext] <;>
            simp [kernelTable, commTable_apply, tau_commTable])
  | a07 α =>
    exact kernel_iso (t22 := α • E 0 + E 2) (t23 := 0) (t33 := E 0) h6 (f := E 1) (f' := E 2)
      (by rw [canonComp, LinearMap.mem_ker, tau_commTable]; simp)
      (by rw [canonComp, LinearMap.mem_ker, tau_commTable]; simp)
      (by simp) (by simp) (by simp) (by simp) .A
      (by intro i j; fin_cases i <;> fin_cases j <;> rw [vec3_ext] <;>
            simp [kernelTable, commTable_apply, tau_commTable])
  | a08 α =>
    exact kernel_iso (t22 := α • E 0 + E 1) (t23 := 0) (t33 := 0) h6
      (f := (3 : ℂ) • E 1 - E 0) (f' := E 2)
      (by rw [canonComp, LinearMap.mem_ker, tau_commTable]; simp; ring)
      (by rw [canonComp, LinearMap.mem_ker, tau_commTable]; simp)
      (by simp) (by simp) (by simp) (by simp) .D
      (by intro i j; fin_cases i <;> fin_cases j <;> rw [vec3_ext] <;>
            simp [kernelTable, commTable_apply, tau_commTable] <;> (try ring_nf) <;> (try simp))
  | a09 α =>
    exact kernel_iso (t22 := α • E 0 + E 1) (t23 := E 0) (t33 := 0) h6
      (f := (3 : ℂ) • E 1 - E 0) (f' := E 2)
      (by rw [canonComp, LinearMap.mem_ker, tau_commTable]; simp; ring)
      (by rw [canonComp, LinearMap.mem_ker, tau_commTable]; simp)
      (by simp) (by simp) (by simp) (by simp) .D
      (by intro i j; fin_cases i <;> fin_cases j <;> rw [vec3_ext] <;>
            simp [kernelTable, commTable_apply, tau_commTable] <;> (try ring_nf) <;> (try simp))
  | a10 α β =>
    exact kernel_iso (t22 := α • E 0 + E 1) (t23 := β • E 0) (t33 := E 0) h6
      (f := (3 : ℂ) • E 1 - E 0) (f' := E 2)
      (by rw [canonComp, LinearMap.mem_ker, tau_commTable]; simp; ring)
      (by rw [canonComp, LinearMap.mem_ker, tau_commTable]; simp)
      (by simp) (by simp) (by simp) (by simp) .D
      (by intro i j; fin_cases i <;> fin_cases j <;> rw [vec3_ext] <;>
            simp [kernelTable, commTable_apply, tau_commTable] <;> (try ring_nf) <;> (try simp))
  | a11 α β γ =>
    exact kernel_iso (t22 := α • E 0 + E 2) (t23 := β • E 0) (t33 := γ • E 0 + E 1) h6
      (f := E 1) (f' := E 2)
      (by rw [canonComp, LinearMap.mem_ker, tau_commTable]; simp)
      (by rw [canonComp, LinearMap.mem_ker, tau_commTable]; simp)
      (by simp) (by simp) (by simp) (by simp) .E
      (by intro i j; fin_cases i <;> fin_cases j <;> rw [vec3_ext] <;>
            simp [kernelTable, commTable_apply, tau_commTable] <;> (try ring_nf) <;> (try simp))

/-- **Theorem 5**, the column "canonical kernel" of the table: the canonical non-unital kernel
of `𝒜₀₁–𝒜₀₃` is `N`, of `𝒜₀₄–𝒜₀₇^α` is `A`, of `𝒜₀₈^α–𝒜₁₀^{α,β}` is `D`, of
`𝒜₁₁^{α,β,γ}` is `E`. -/
theorem theorem5_kernel (X : Thm5Alg) :
    HasType X.mult (E 0) (tau_symm_unit (Module.finrank_fin_fun ℂ) X.isUnitOf) X.kernelType :=
  hasType_of_isCommutative X.isCommutative _ _ (theorem5_kernel' X)

end UnitalAlgebras3
