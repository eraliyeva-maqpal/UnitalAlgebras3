import UnitalAlgebras3.Section2_1

/-!
# Section 2.2 of *Classification of 3-dimensional unital algebras*: the case `A`

Formalization of **Proposition 8** of the paper by M. Eraliyeva and I. Kaygorodov.

The algebras of the list are `𝒜[ξ] = withXi E 𝒜 ξ` (Definition 1) with `ξ = (ξ₀, ξ₁, ξ₂)` the
coordinates in `e₁, e₂, e₃`; they are collected in the type `PropA`.

* `proposition8_existence`: a 3-dimensional unital algebra whose canonical non-unital kernel has
  type `A` is isomorphic to one of the listed algebras (uses the cited existence part of
  Theorem 5, the hypothesis `Theorem5Existence`).
* `proposition8_type`: the canonical non-unital kernel of every listed algebra has type `A`.
* `proposition8_isomorphic_iff`: the listed algebras are pairwise non-isomorphic except the
  listed isomorphisms (relation `PropA.Rel`); proved, no cited result.
-/

noncomputable section

namespace UnitalAlgebras3

open Module Thm5Alg

/-! ## The kernel `A` -/

/-- If `𝒜 ≅ 𝒜'` and `(xy)z = 0` in `𝒜`, then `(xy)z = 0` in `𝒜'`. -/
theorem nil_of_isomorphic {m m' : Mult (Fin 2 → ℂ)} (h : Isomorphic m m')
    (hn : ∀ x y z, m (m x y) z = 0) : ∀ x y z, m' (m' x y) z = 0 := by
  obtain ⟨ψ, hψ⟩ := h
  intro x y z
  obtain ⟨x', rfl⟩ := ψ.surjective x
  obtain ⟨y', rfl⟩ := ψ.surjective y
  obtain ⟨z', rfl⟩ := ψ.surjective z
  have h1 := hψ x' y'
  have h2 := hψ (m x' y') z'
  simp only [LinearEquiv.coe_coe] at h1 h2
  rw [← h1, ← h2, hn, map_zero]

theorem kernelModel_A_apply (x y : Fin 2 → ℂ) : kernelModel .A x y = (x 0 * y 0) • E2 1 := by
  have hx : x = x 0 • E2 0 + x 1 • E2 1 := by ext i; fin_cases i <;> simp
  have hy : y = y 0 • E2 0 + y 1 • E2 1 := by ext i; fin_cases i <;> simp
  conv_lhs => rw [hx, hy]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, kernelModel,
    ofTable2_basis]
  ext i; fin_cases i <;> simp [kernelTable, mul_comm]

/-- In `A`: `(xy)z = 0`. -/
theorem kernelModel_A_nil (x y z : Fin 2 → ℂ) :
    kernelModel .A (kernelModel .A x y) z = 0 := by
  rw [kernelModel_A_apply, kernelModel_A_apply]
  simp

/-- `A` is not isomorphic to `N`, `D`, `E`. -/
theorem eq_A_of_isomorphic {t : KernelType} (h : Isomorphic (kernelModel .A) (kernelModel t)) :
    t = .A := by
  have hn := nil_of_isomorphic h kernelModel_A_nil
  cases t
  · exact absurd (eq_N_of_isomorphic (Isomorphic.symm h)) (by decide)
  · rfl
  · exfalso
    have h1 := hn (E2 0) (E2 0) (E2 0)
    rw [kernelModel, ofTable2_basis, show kernelTable .D 0 0 = E2 0 from rfl,
      ofTable2_basis] at h1
    have := congrFun h1 0
    simp [kernelTable] at this
  · exfalso
    have h1 := hn (E2 0) (E2 0) (E2 1)
    rw [kernelModel, ofTable2_basis, show kernelTable .E 0 0 = E2 1 from rfl,
      ofTable2_basis] at h1
    have := congrFun h1 0
    simp [kernelTable] at this

/-! ## The list of Proposition 8 -/

/-- The algebras of Proposition 8. -/
inductive PropA
  | a04_0
  | a04_e1
  | a04_a10 (α : ℂ)
  | a04_a01 (α : ℂ)
  | a05_ab0 (α β : ℂ) (hβ : β ≠ 0)
  | a05_a0b (α β : ℂ)
  | a06 (ξ₀ ξ₁ ξ₂ : ℂ)
  | a07 (α ξ₀ ξ₁ ξ₂ : ℂ)

namespace PropA

/-- The commutative algebra `𝒜 = 𝔄⁺`. -/
def alg : PropA → Thm5Alg
  | a04_0 => .a04
  | a04_e1 => .a04
  | a04_a10 _ => .a04
  | a04_a01 _ => .a04
  | a05_ab0 _ _ _ => .a05
  | a05_a0b _ _ => .a05
  | a06 _ _ _ => .a06
  | a07 α _ _ _ => .a07 α

/-- The vector `ξ = (ξ₀, ξ₁, ξ₂)`. -/
def xi : PropA → Fin 3 → ℂ
  | a04_0 => ![0, 0, 0]
  | a04_e1 => ![1, 0, 0]
  | a04_a10 α => ![α, 1, 0]
  | a04_a01 α => ![α, 0, 1]
  | a05_ab0 α β _ => ![α, β, 0]
  | a05_a0b α β => ![α, 0, β]
  | a06 ξ₀ ξ₁ ξ₂ => ![ξ₀, ξ₁, ξ₂]
  | a07 _ ξ₀ ξ₁ ξ₂ => ![ξ₀, ξ₁, ξ₂]

/-- The algebra `𝒜[ξ]`. -/
def mult (Y : PropA) : Mult (Fin 3 → ℂ) := withXi E Y.alg.mult Y.xi

/-- The isomorphisms listed in Proposition 8 (and the identity):
`𝒜₀₄[(α,1,0)] ≅ 𝒜₀₄[(-α,1,0)]`, `𝒜₀₅[(α,β,0)] ≅ 𝒜₀₅[(-α,β,0)]`, `𝒜₀₅[(α,0,β)] ≅ 𝒜₀₅[(-α,0,-β)]`,
`𝒜₀₆[(ξ₀,ξ₁,ξ₂)] ≅ 𝒜₀₆[(ξ₀,εξ₁,ε²ξ₂)]` (`ε³ = 1`),
`𝒜₀₇^α[(ξ₀,ξ₁,ξ₂)] ≅ 𝒜₀₇^{ε²α}[(ε³ξ₀,ε²ξ₁,εξ₂)]` (`ε⁴ = 1`). -/
def Rel : PropA → PropA → Prop
  | a04_0, a04_0 => True
  | a04_e1, a04_e1 => True
  | a04_a10 α, a04_a10 α' => α' = α ∨ α' = -α
  | a04_a01 α, a04_a01 α' => α' = α
  | a05_ab0 α β _, a05_ab0 α' β' _ => β' = β ∧ (α' = α ∨ α' = -α)
  | a05_a0b α β, a05_a0b α' β' => (α' = α ∧ β' = β) ∨ (α' = -α ∧ β' = -β)
  | a06 ξ₀ ξ₁ ξ₂, a06 ξ₀' ξ₁' ξ₂' =>
      ∃ ε : ℂ, ε ^ 3 = 1 ∧ ξ₀' = ξ₀ ∧ ξ₁' = ε * ξ₁ ∧ ξ₂' = ε ^ 2 * ξ₂
  | a07 α ξ₀ ξ₁ ξ₂, a07 α' ξ₀' ξ₁' ξ₂' =>
      ∃ ε : ℂ, ε ^ 4 = 1 ∧ α' = ε ^ 2 * α ∧ ξ₀' = ε ^ 3 * ξ₀ ∧ ξ₁' = ε ^ 2 * ξ₁ ∧ ξ₂' = ε * ξ₂
  | _, _ => False

theorem alg_cases (Y : PropA) :
    Y.alg = .a04 ∨ Y.alg = .a05 ∨ Y.alg = .a06 ∨ ∃ α, Y.alg = .a07 α := by
  cases Y <;> simp [alg]

end PropA

open PropA

/-! ## Isomorphisms given by Lemma 6 (D)–(G) -/

/-- An isomorphism `mkMap u v` of `𝒜` onto `𝒜'` with `det(ḡ) ξ' = g(ξ)` gives `𝒜[ξ] ≅ 𝒜'[ξ']`. -/
theorem iso_mk {t22 t23 t33 t22' t23' t33' : Fin 3 → ℂ} {ξ ξ' : Fin 3 → ℂ} (u v : Fin 3 → ℂ)
    (hiso : IsIso (commTable t22 t23 t33) (commTable t22' t23' t33') (mkMap u v))
    (heq : (u 1 * v 2 - u 2 * v 1) • ξ' = ξ 0 • E 0 + ξ 1 • u + ξ 2 • v) :
    Isomorphic (withXi E (commTable t22 t23 t33) ξ) (withXi E (commTable t22' t23' t33') ξ') :=
  isomorphic_withXi_of_isIso hiso ξ ξ' (by
    rw [map_eq_of_unit (mkMap_E0 _ _), detBarCoord_E, mkMap_E1, mkMap_E2]; exact heq)

theorem iso_A04 {ξ ξ' : Fin 3 → ℂ} (p q : ℂ) (hp : p ≠ 0) (e0 : p ^ 3 * ξ' 0 = ξ 0)
    (e1 : p ^ 3 * ξ' 1 = ξ 1 * p) (e2 : p ^ 3 * ξ' 2 = ξ 1 * q + ξ 2 * p ^ 2) :
    Isomorphic (withXi E A04 ξ) (withXi E A04 ξ') :=
  iso_mk (p • E 1 + q • E 2) (p ^ 2 • E 2)
    (lemma6_D.2 ⟨mkMap_E0 _ _, p, q, hp, mkMap_E1 _ _, mkMap_E2 _ _, by
      rw [detBar_eq, detBarCoord_E, mkMap_E1, mkMap_E2]; simp; ring1⟩)
    (by rw [vec3_ext]; simp; grind)

theorem iso_A05 {ξ ξ' : Fin 3 → ℂ} (p q : ℂ) (hp : p = 1 ∨ p = -1) (e0 : p * ξ' 0 = ξ 0)
    (e1 : p * ξ' 1 = ξ 1 * p) (e2 : p * ξ' 2 = ξ 1 * q + ξ 2) :
    Isomorphic (withXi E A05 ξ) (withXi E A05 ξ') :=
  iso_mk (p • E 1 + q • E 2) (E 2)
    (lemma6_E.2 ⟨mkMap_E0 _ _, p, q, hp, mkMap_E1 _ _, mkMap_E2 _ _, by
      rw [detBar_eq, detBarCoord_E, mkMap_E1, mkMap_E2]; simp⟩)
    (by rw [vec3_ext]; simp; grind)

theorem iso_A06 {ξ ξ' : Fin 3 → ℂ} (ε : ℂ) (hε : ε ^ 3 = 1) (e0 : ξ' 0 = ξ 0)
    (e1 : ξ' 1 = ε * ξ 1) (e2 : ξ' 2 = ε ^ 2 * ξ 2) :
    Isomorphic (withXi E A06 ξ) (withXi E A06 ξ') :=
  iso_mk (ε • E 1) (ε ^ 2 • E 2)
    (lemma6_F.2 ⟨mkMap_E0 _ _, ε, hε, mkMap_E1 _ _, mkMap_E2 _ _, by
      rw [detBar_eq, detBarCoord_E, mkMap_E1, mkMap_E2]; simp; grind⟩)
    (by rw [vec3_ext]; simp; grind)

theorem iso_A07 {ξ ξ' : Fin 3 → ℂ} (α α' p : ℂ) (hp : p ^ 4 = 1) (hα : α' = p ^ 2 * α)
    (e0 : p ^ 3 * ξ' 0 = ξ 0) (e1 : p ^ 3 * ξ' 1 = ξ 1 * p) (e2 : p ^ 3 * ξ' 2 = ξ 2 * p ^ 2) :
    Isomorphic (withXi E (A07 α) ξ) (withXi E (A07 α') ξ') :=
  iso_mk (p • E 1) (p ^ 2 • E 2)
    ((lemma6_G α α').2 ⟨mkMap_E0 _ _, p, hp, hα, mkMap_E1 _ _, mkMap_E2 _ _, by
      rw [detBar_eq, detBarCoord_E, mkMap_E1, mkMap_E2]; simp; ring1⟩)
    (by rw [vec3_ext]; simp; grind)

/-! ## Lemma 6 (D)–(G) in coordinates -/

theorem coords_A04 {ξ ξ' : Fin 3 → ℂ} (h : Isomorphic (withXi E A04 ξ) (withXi E A04 ξ')) :
    ∃ p q : ℂ, p ≠ 0 ∧ p ^ 3 * ξ' 0 = ξ 0 ∧ p ^ 3 * ξ' 1 = ξ 1 * p ∧
      p ^ 3 * ξ' 2 = ξ 1 * q + ξ 2 * p ^ 2 := by
  obtain ⟨g, hiso, heq⟩ := exists_coords_of_isomorphic_withXi h
  obtain ⟨-, p, q, hp, hu, hv, -⟩ := lemma6_D.1 hiso
  rw [hu, hv, vec3_ext] at heq
  simp at heq
  exact ⟨p, q, hp, by grind, by grind, by grind⟩

theorem coords_A05 {ξ ξ' : Fin 3 → ℂ} (h : Isomorphic (withXi E A05 ξ) (withXi E A05 ξ')) :
    ∃ p q : ℂ, (p = 1 ∨ p = -1) ∧ p * ξ' 0 = ξ 0 ∧ p * ξ' 1 = ξ 1 * p ∧
      p * ξ' 2 = ξ 1 * q + ξ 2 := by
  obtain ⟨g, hiso, heq⟩ := exists_coords_of_isomorphic_withXi h
  obtain ⟨-, p, q, hp, hu, hv, -⟩ := lemma6_E.1 hiso
  rw [hu, hv, vec3_ext] at heq
  simp at heq
  exact ⟨p, q, hp, by grind, by grind, by grind⟩

theorem coords_A06 {ξ ξ' : Fin 3 → ℂ} (h : Isomorphic (withXi E A06 ξ) (withXi E A06 ξ')) :
    ∃ ε : ℂ, ε ^ 3 = 1 ∧ ξ' 0 = ξ 0 ∧ ξ' 1 = ε * ξ 1 ∧ ξ' 2 = ε ^ 2 * ξ 2 := by
  obtain ⟨g, hiso, heq⟩ := exists_coords_of_isomorphic_withXi h
  obtain ⟨-, ε, hε, hu, hv, -⟩ := lemma6_F.1 hiso
  rw [hu, hv, vec3_ext] at heq
  simp at heq
  exact ⟨ε, hε, by grind, by grind, by grind⟩

theorem coords_A07 {α α' : ℂ} {ξ ξ' : Fin 3 → ℂ}
    (h : Isomorphic (withXi E (A07 α) ξ) (withXi E (A07 α') ξ')) :
    ∃ p : ℂ, p ^ 4 = 1 ∧ α' = p ^ 2 * α ∧ p ^ 3 * ξ' 0 = ξ 0 ∧ p ^ 3 * ξ' 1 = ξ 1 * p ∧
      p ^ 3 * ξ' 2 = ξ 2 * p ^ 2 := by
  obtain ⟨g, hiso, heq⟩ := exists_coords_of_isomorphic_withXi h
  obtain ⟨-, p, hp, hα, hu, hv, -⟩ := (lemma6_G α α').1 hiso
  rw [hu, hv, vec3_ext] at heq
  simp at heq
  exact ⟨p, hp, hα, by grind, by grind, by grind⟩

/-! ## Normal forms -/

theorem normal_A04 (ξ : Fin 3 → ℂ) : ∃ Y : PropA, Isomorphic (withXi E A04 ξ) Y.mult := by
  by_cases h1 : ξ 1 = 0
  · by_cases h2 : ξ 2 = 0
    · by_cases h0 : ξ 0 = 0
      · exact ⟨a04_0, iso_A04 1 0 one_ne_zero (by simp [xi, h0]) (by simp [xi, h1])
          (by simp [xi, h1, h2])⟩
      · -- `p³ = ξ₀`
        set p : ℂ := ξ 0 ^ ((3 : ℕ)⁻¹ : ℂ)
        have hp3 : p ^ 3 = ξ 0 := Complex.cpow_nat_inv_pow _ (by norm_num)
        have hp : p ≠ 0 := by intro h; rw [h] at hp3; exact h0 (by rw [← hp3]; ring)
        exact ⟨a04_e1, iso_A04 p 0 hp (by simp [xi, hp3]) (by simp [xi, h1])
          (by simp [xi, h1, h2])⟩
    · exact ⟨a04_a01 (ξ 0 / ξ 2 ^ 3), iso_A04 (ξ 2) 0 h2 (by simp [xi]; field_simp)
        (by simp [xi, h1]) (by simp [xi, h1]; ring)⟩
  · -- `p² = ξ₁`, `q = -ξ₂`
    set p : ℂ := ξ 1 ^ ((2 : ℕ)⁻¹ : ℂ)
    have hp2 : p ^ 2 = ξ 1 := Complex.cpow_nat_inv_pow _ (by norm_num)
    have hp : p ≠ 0 := by intro h; rw [h] at hp2; exact h1 (by rw [← hp2]; ring)
    exact ⟨a04_a10 (ξ 0 / p ^ 3), iso_A04 p (-ξ 2) hp (by simp [xi]; field_simp)
      (by simp [xi]; rw [← hp2]; ring) (by simp [xi]; rw [← hp2]; ring)⟩

theorem normal_A05 (ξ : Fin 3 → ℂ) : ∃ Y : PropA, Isomorphic (withXi E A05 ξ) Y.mult := by
  by_cases h1 : ξ 1 = 0
  · exact ⟨a05_a0b (ξ 0) (ξ 2), iso_A05 1 0 (Or.inl rfl) (by simp [xi]) (by simp [xi, h1])
      (by simp [xi])⟩
  · exact ⟨a05_ab0 (ξ 0) (ξ 1) h1, iso_A05 1 (-ξ 2 / ξ 1) (Or.inl rfl) (by simp [xi])
      (by simp [xi]) (by simp [xi]; field_simp; ring)⟩

theorem normal_A06 (ξ : Fin 3 → ℂ) : ∃ Y : PropA, Isomorphic (withXi E A06 ξ) Y.mult :=
  ⟨a06 (ξ 0) (ξ 1) (ξ 2), iso_A06 1 (by norm_num) (by simp [xi]) (by simp [xi]) (by simp [xi])⟩

theorem normal_A07 (α : ℂ) (ξ : Fin 3 → ℂ) :
    ∃ Y : PropA, Isomorphic (withXi E (A07 α) ξ) Y.mult :=
  ⟨a07 α (ξ 0) (ξ 1) (ξ 2), iso_A07 α α 1 (by norm_num) (by ring) (by simp [xi])
    (by simp [xi]) (by simp [xi])⟩

/-! ## Proposition 8 -/

/-- **Proposition 8**, existence. Let `𝔄` be a complex 3-dimensional unital algebra with the
canonical non-unital kernel of type `A`. Then `𝔄` is isomorphic to one of the algebras
`𝒜₀₄[ξ]`, `ξ ∈ {0, e₁, (α,1,0), (α,0,1)}`; `𝒜₀₅[ξ]`, `ξ ∈ {(α,β,0), (α,0,β)}`, `β ≠ 0` in the
first case; `𝒜₀₆[ξ]`, `ξ` arbitrary; `𝒜₀₇^α[ξ]`, `ξ` arbitrary.
(Uses the cited existence part of Theorem 5.) -/
theorem proposition8_existence (thm5 : Theorem5Existence.{u}) {V : Type u} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] {m : Mult V} {e : V} (hdim : finrank ℂ V = 3)
    (he : IsUnitOf m e) (hA : HasType m e (tau_symm_unit hdim he) .A) :
    ∃ Y : PropA, Isomorphic m Y.mult := by
  obtain ⟨A, ξ, hA5, hsA, hmA⟩ := corollary4_i thm5 V m hdim ⟨e, he⟩
  obtain ⟨X, rfl⟩ := (inTheorem5List_iff A).1 hA5
  obtain ⟨ψ, hψ⟩ := hsA
  have hψe : ψ e = E 0 :=
    IsIso.map_unit (g := (ψ : V →ₗ[ℂ] (Fin 3 → ℂ))) ⟨ψ.bijective, hψ⟩ (symm_isUnitOf he)
      X.isUnitOf
  have h6X : tau X.mult (E 0) = 6 := tau_unit (Module.finrank_fin_fun ℂ) X.isUnitOf
  have hmu := mu_isomorphic (tau_symm_unit hdim he) h6X ψ hψ hψe
  have hAX : X.kernelType = .A :=
    eq_A_of_isomorphic ((Isomorphic.symm hA).trans (hmu.trans (theorem5_kernel' X h6X).symm))
  cases X <;> simp [Thm5Alg.kernelType] at hAX
  · obtain ⟨Y, hY⟩ := normal_A04 ξ; exact ⟨Y, hmA.trans hY⟩
  · obtain ⟨Y, hY⟩ := normal_A05 ξ; exact ⟨Y, hmA.trans hY⟩
  · obtain ⟨Y, hY⟩ := normal_A06 ξ; exact ⟨Y, hmA.trans hY⟩
  · obtain ⟨Y, hY⟩ := normal_A07 _ ξ; exact ⟨Y, hmA.trans hY⟩

/-- The canonical non-unital kernel of every algebra of the list has type `A`. -/
theorem proposition8_type (Y : PropA) :
    HasType Y.mult (E 0) (tau_symm_unit (Module.finrank_fin_fun ℂ)
      (withXi_isUnitOf Y.alg.isCommutative Y.alg.isUnitOf Y.xi)) .A := by
  have hk : Y.alg.kernelType = .A := by cases Y <;> rfl
  have key : ∀ (m : Mult (Fin 3 → ℂ)) (_ : m = Y.alg.mult) (h6 : tau m (E 0) = 6),
      Isomorphic (mu m (E 0) h6) (kernelModel .A) := by
    rintro m rfl h6
    rw [← hk]
    exact (theorem5_kernel' Y.alg h6).symm
  exact key _ (symm_withXi Y.alg.isCommutative Y.xi) _

theorem PropA.rel_A04 (Y Y' : PropA) (hY : Y.alg = .a04) (hY' : Y'.alg = .a04)
    (h : ∃ p q : ℂ, p ≠ 0 ∧ p ^ 3 * Y'.xi 0 = Y.xi 0 ∧ p ^ 3 * Y'.xi 1 = Y.xi 1 * p ∧
      p ^ 3 * Y'.xi 2 = Y.xi 1 * q + Y.xi 2 * p ^ 2) : Y.Rel Y' := by
  obtain ⟨p, q, hp, e0, e1, e2⟩ := h
  cases Y <;> simp [PropA.alg] at hY <;> cases Y' <;> simp [PropA.alg] at hY' <;>
    simp [PropA.xi] at e0 e1 e2 <;> simp only [PropA.Rel] <;> grind

theorem PropA.rel_A05 (Y Y' : PropA) (hY : Y.alg = .a05) (hY' : Y'.alg = .a05)
    (h : ∃ p q : ℂ, (p = 1 ∨ p = -1) ∧ p * Y'.xi 0 = Y.xi 0 ∧ p * Y'.xi 1 = Y.xi 1 * p ∧
      p * Y'.xi 2 = Y.xi 1 * q + Y.xi 2) : Y.Rel Y' := by
  obtain ⟨p, q, hp, e0, e1, e2⟩ := h
  cases Y <;> simp [PropA.alg] at hY <;> cases Y' <;> simp [PropA.alg] at hY' <;>
    simp [PropA.xi] at e0 e1 e2 <;> simp only [PropA.Rel] <;> grind

theorem PropA.rel_A06 (Y Y' : PropA) (hY : Y.alg = .a06) (hY' : Y'.alg = .a06)
    (h : ∃ ε : ℂ, ε ^ 3 = 1 ∧ Y'.xi 0 = Y.xi 0 ∧ Y'.xi 1 = ε * Y.xi 1 ∧
      Y'.xi 2 = ε ^ 2 * Y.xi 2) : Y.Rel Y' := by
  obtain ⟨ε, hε, e0, e1, e2⟩ := h
  cases Y <;> simp [PropA.alg] at hY <;> cases Y' <;> simp [PropA.alg] at hY' <;>
    simp [PropA.xi] at e0 e1 e2 <;> simp only [PropA.Rel] <;>
    exact ⟨ε, hε, by grind, by grind, by grind⟩

theorem PropA.rel_A07 (Y Y' : PropA) (α α' : ℂ) (hY : Y.alg = .a07 α) (hY' : Y'.alg = .a07 α')
    (h : ∃ p : ℂ, p ^ 4 = 1 ∧ α' = p ^ 2 * α ∧ p ^ 3 * Y'.xi 0 = Y.xi 0 ∧
      p ^ 3 * Y'.xi 1 = Y.xi 1 * p ∧ p ^ 3 * Y'.xi 2 = Y.xi 2 * p ^ 2) : Y.Rel Y' := by
  obtain ⟨p, hp, hα, e0, e1, e2⟩ := h
  -- `ε = p⁻¹ = p³`
  cases Y <;> simp [PropA.alg] at hY <;> cases Y' <;> simp [PropA.alg] at hY' <;>
    simp [PropA.xi] at e0 e1 e2 <;> simp only [PropA.Rel] <;>
    exact ⟨p ^ 3, by grind, by grind, by grind, by grind, by grind⟩

/-- **Proposition 8**, second statement: all listed algebras are non-isomorphic, except
`𝒜₀₄[(α,1,0)] ≅ 𝒜₀₄[(-α,1,0)]`, `𝒜₀₅[(α,β,0)] ≅ 𝒜₀₅[(-α,β,0)]`,
`𝒜₀₅[(α,0,β)] ≅ 𝒜₀₅[(-α,0,-β)]`, `𝒜₀₆[(ξ₀,ξ₁,ξ₂)] ≅ 𝒜₀₆[(ξ₀,εξ₁,ε²ξ₂)]` (`ε³ = 1`),
`𝒜₀₇^α[(ξ₀,ξ₁,ξ₂)] ≅ 𝒜₀₇^{ε²α}[(ε³ξ₀,ε²ξ₁,εξ₂)]` (`ε⁴ = 1`). -/
theorem PropA.rel_of_isomorphic {Y Y' : PropA} (h : Isomorphic Y.mult Y'.mult) : Y.Rel Y' := by
  have hb : Y.alg.Rel Y'.alg := by
    have := Isomorphic.symm_mult h
    rw [PropA.mult, PropA.mult, symm_withXi Y.alg.isCommutative,
      symm_withXi Y'.alg.isCommutative] at this
    exact (theorem5_isomorphic_iff _ _).1 this
  rw [PropA.mult, PropA.mult] at h
  rcases Y.alg_cases with h1 | h1 | h1 | ⟨α, h1⟩ <;>
    rcases Y'.alg_cases with h2 | h2 | h2 | ⟨α', h2⟩ <;>
    rw [h1, h2] at hb <;> (try exact (hb : False).elim) <;> rw [h1, h2] at h
  · exact PropA.rel_A04 Y Y' h1 h2 (coords_A04 h)
  · exact PropA.rel_A05 Y Y' h1 h2 (coords_A05 h)
  · exact PropA.rel_A06 Y Y' h1 h2 (coords_A06 h)
  · exact PropA.rel_A07 Y Y' α α' h1 h2 (coords_A07 h)

/-- The isomorphisms listed in Proposition 8 exist. -/
theorem PropA.isomorphic_of_rel {Y Y' : PropA} (hR : Y.Rel Y') : Isomorphic Y.mult Y'.mult := by
  rcases Y with _ | _ | α | α | ⟨α, β, hβ⟩ | ⟨α, β⟩ | ⟨a, b, c⟩ | ⟨α, a, b, c⟩ <;>
    rcases Y' with _ | _ | α' | α' | ⟨α', β', hβ'⟩ | ⟨α', β'⟩ | ⟨a', b', c'⟩ | ⟨α', a', b', c'⟩ <;>
    (try exact (hR : False).elim) <;> simp only [PropA.Rel] at hR <;>
    simp only [PropA.mult, PropA.alg, PropA.xi, Thm5Alg.mult]
  · exact Isomorphic.refl _
  · exact Isomorphic.refl _
  · rcases hR with rfl | rfl
    · exact Isomorphic.refl _
    · exact iso_A04 (-1) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rcases hR with rfl
    exact Isomorphic.refl _
  · obtain ⟨rfl, rfl | rfl⟩ := hR
    · exact Isomorphic.refl _
    · exact iso_A05 (-1) 0 (Or.inr rfl) (by simp) (by simp) (by simp)
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hR
    · exact Isomorphic.refl _
    · exact iso_A05 (-1) 0 (Or.inr rfl) (by simp) (by simp) (by simp)
  · obtain ⟨ε, hε, rfl, rfl, rfl⟩ := hR
    exact iso_A06 ε hε (by simp) (by simp) (by simp)
  · obtain ⟨ε, hε, rfl, rfl, rfl, rfl⟩ := hR
    exact iso_A07 α (ε ^ 2 * α) (ε ^ 3) (by grind) (by grind) (by simp; grind) (by simp; grind)
      (by simp; grind)

/-- **Proposition 8**, second statement, as an equivalence. -/
theorem proposition8_isomorphic_iff (Y Y' : PropA) : Isomorphic Y.mult Y'.mult ↔ Y.Rel Y' :=
  ⟨PropA.rel_of_isomorphic, PropA.isomorphic_of_rel⟩

end UnitalAlgebras3
