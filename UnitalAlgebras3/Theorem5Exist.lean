import UnitalAlgebras3.Section1_3
import UnitalAlgebras3.Lemma3

/-!
# The existence part of Theorem 5 (= [EK, Theorem 11]), proved

`theorem5Existence : Theorem5Existence`: every complex `3`-dimensional unital commutative algebra
is isomorphic to one of `𝒜₀₁, …, 𝒜₁₁^{α,β,γ}`.

Proof.
1. Choose a basis `e₁ = 1, e₂, e₃`; the algebra becomes `commTable t₂₂ t₂₃ t₃₃` on `ℂ³`
   (`eq_commTable_of_unit`).
2. Replace `e₂, e₃` by `e₂ - (tr L_{e₂}/3)e₁`, `e₃ - (tr L_{e₃}/3)e₁` (`step_traceless`); now
   `xy = φ(x,y)e₁ + μ(x,y)` on `⟨e₂, e₃⟩` with `μ` commutative and traceless (`CT`).
3. By [EK, Lemma 3] (proved in `Lemma3.lean`, `exists_kernel`), `μ ≅ N, A, D` or `E`; the
   isomorphism lifts to `𝔄` (`lift_kernel`).
4. Normalize `φ` with the automorphisms of the kernel (`normal_N`, `normal_A`, `normal_D`,
   `normal_E`).
-/

noncomputable section

set_option maxHeartbeats 8000000

namespace UnitalAlgebras3

open Module

/-- The table `e₂e₂ = φ₁₁e₁ + a e₂ + b e₃`, `e₂e₃ = φ₁₂e₁ + c e₂ - a e₃`,
`e₃e₃ = φ₂₂e₁ + f e₂ - c e₃`. -/
def CT (φ11 φ12 φ22 a b c f : ℂ) : Mult (Fin 3 → ℂ) :=
  commTable ![φ11, a, b] ![φ12, c, -a] ![φ22, f, -c]

theorem E0_eq : E 0 = ![1, 0, 0] := by ext i; fin_cases i <;> simp
theorem E1_eq : E 1 = ![0, 1, 0] := by ext i; fin_cases i <;> simp
theorem E2_eq : E 2 = ![0, 0, 1] := by ext i; fin_cases i <;> simp

theorem isomorphic_of_isoEqs {t22 t23 t33 t22' t23' t33' : Fin 3 → ℂ} (u v : Fin 3 → ℂ)
    (h : IsoEqs t22 t23 t33 t22' t23' t33' u v) :
    Isomorphic (commTable t22 t23 t33) (commTable t22' t23' t33') :=
  isomorphic_of_isIso (g := mkMap u v) ((isIso_commTable_iff _ _ _ _ _ _).2
    ⟨mkMap_E0 u v, by rw [mkMap_E1, mkMap_E2]; exact h⟩)

/-! ## Step 2: the traceless basis -/

theorem step_traceless (p q r : Fin 3 → ℂ) :
    Isomorphic
      (CT (p 0 + p 1 * ((p 1 + q 2) / 3) + p 2 * ((q 1 + r 2) / 3) - ((p 1 + q 2) / 3) ^ 2)
        (q 0 + q 1 * ((p 1 + q 2) / 3) + q 2 * ((q 1 + r 2) / 3) -
          (p 1 + q 2) / 3 * ((q 1 + r 2) / 3))
        (r 0 + r 1 * ((p 1 + q 2) / 3) + r 2 * ((q 1 + r 2) / 3) - ((q 1 + r 2) / 3) ^ 2)
        (p 1 - 2 * ((p 1 + q 2) / 3)) (p 2) (q 1 - (q 1 + r 2) / 3) (r 1))
      (commTable p q r) := by
  refine isomorphic_of_isoEqs ![-((p 1 + q 2) / 3), 1, 0] ![-((q 1 + r 2) / 3), 0, 1]
    ⟨by simp, ?_, ?_, ?_⟩ <;>
  refine vec3_ext.2 ⟨?_, ?_, ?_⟩ <;> (simp only [commTable_apply, E0_eq, E1_eq, E2_eq]; try simp) <;>
    (try simp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]) <;> ring1

/-! ## Step 3: lifting an isomorphism of the kernels -/

theorem lift_kernel {a b c f a' b' c' f' : ℂ} (g2 : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ))
    (hg : IsMultiplicative (kM a' b' c' f') (kM a b c f) g2) (φ11 φ12 φ22 : ℂ) :
    ∃ ψ11 ψ12 ψ22 : ℂ, Isomorphic (CT ψ11 ψ12 ψ22 a' b' c' f') (CT φ11 φ12 φ22 a b c f) := by
  obtain ⟨u, hu⟩ : ∃ u, g2 (E2 0) = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, g2 (E2 1) = v := ⟨_, rfl⟩
  have hx : ∀ x : Fin 2 → ℂ, g2 x = x 0 • u + x 1 • v := by
    intro x
    conv_lhs => rw [vec2_decomp x]
    rw [map_add, map_smul, map_smul, hu, hv]
  have k : ∀ x y : Fin 2 → ℂ, g2 (kM a' b' c' f' x y) = kM a b c f (g2 x) (g2 y) :=
    fun x y => hg x y
  have e00 := k (E2 0) (E2 0)
  have e01 := k (E2 0) (E2 1)
  have e11 := k (E2 1) (E2 1)
  rw [hx (kM a' b' c' f' _ _), hu] at e00
  rw [hx (kM a' b' c' f' _ _), hu, hv] at e01
  rw [hx (kM a' b' c' f' _ _), hv] at e11
  have a0 := congrFun e00 0
  have a1 := congrFun e00 1
  have b0 := congrFun e01 0
  have b1 := congrFun e01 1
  have c0 := congrFun e11 0
  have c1 := congrFun e11 1
  simp at a0 a1 b0 b1 c0 c1
  have hdet : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
    intro h0
    have i0 : g2 (g2.symm (E2 0)) = E2 0 := g2.apply_symm_apply _
    have i1 : g2 (g2.symm (E2 1)) = E2 1 := g2.apply_symm_apply _
    rw [hx] at i0 i1
    generalize g2.symm (E2 0) = m0 at i0
    generalize g2.symm (E2 1) = m1 at i1
    have p00 := congrFun i0 0
    have p01 := congrFun i0 1
    have p10 := congrFun i1 0
    have p11 := congrFun i1 1
    simp at p00 p01 p10 p11
    apply one_ne_zero (α := ℂ)
    linear_combination (-(m1 0 * u 1 + m1 1 * v 1)) * p00 - p11 + (m1 0 * u 0 + m1 1 * v 0) * p01 +
      (m0 0 * m1 1 - m0 1 * m1 0) * h0
  refine ⟨φ11 * (u 0 * u 0) + φ12 * (u 0 * u 1 + u 1 * u 0) + φ22 * (u 1 * u 1),
    φ11 * (u 0 * v 0) + φ12 * (u 0 * v 1 + u 1 * v 0) + φ22 * (u 1 * v 1),
    φ11 * (v 0 * v 0) + φ12 * (v 0 * v 1 + v 1 * v 0) + φ22 * (v 1 * v 1),
    isomorphic_of_isoEqs ![0, u 0, u 1] ![0, v 0, v 1] ⟨by simpa using hdet, ?_, ?_, ?_⟩⟩ <;>
  refine vec3_ext.2 ⟨?_, ?_, ?_⟩ <;> (simp only [commTable_apply, E0_eq, E1_eq, E2_eq]; try simp) <;>
    first
    | ring1
    | linear_combination a0 | linear_combination a1 | linear_combination b0
    | linear_combination b1 | linear_combination c0 | linear_combination c1

/-! ## Step 4: normal forms -/

theorem kernelModel_N : kernelModel .N = kM 0 0 0 0 :=
  LinearMap.ext fun x => LinearMap.ext fun y => vec2_ext.2 ⟨by simp, by simp⟩
theorem kernelModel_A : kernelModel .A = kM 0 1 0 0 :=
  LinearMap.ext fun x => LinearMap.ext fun y => vec2_ext.2 ⟨by simp, by simp⟩
theorem kernelModel_D : kernelModel .D = kM 1 0 0 0 :=
  LinearMap.ext fun x => LinearMap.ext fun y => vec2_ext.2 ⟨by simp, by simp⟩
theorem kernelModel_E : kernelModel .E = kM 0 1 0 1 :=
  LinearMap.ext fun x => LinearMap.ext fun y => vec2_ext.2 ⟨by simp, by simp⟩

/-- Kernel `N`: `𝒜₀₁, 𝒜₀₂, 𝒜₀₃` (the rank of `φ`). -/
theorem normal_N (x y z : ℂ) : ∃ X : Thm5Alg, Isomorphic X.mult (CT x y z 0 0 0 0) := by
  by_cases hD : x * z - y ^ 2 = 0
  · by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := by simpa using hD
      subst hy
      by_cases hz : z = 0
      · subst hz
        refine ⟨.a01, isomorphic_of_isoEqs ![0, 1, 0] ![0, 0, 1] ⟨by simp, ?_, ?_, ?_⟩⟩ <;>
          refine vec3_ext.2 ⟨?_, ?_, ?_⟩ <;> (simp only [commTable_apply, E0_eq, E1_eq, E2_eq]; try simp)
      · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
        have hs0 : s ≠ 0 := by rintro rfl; exact hz (by rw [← hs]; ring)
        refine ⟨.a02, isomorphic_of_isoEqs ![0, 1, 0] ![0, 0, 1 / s] ⟨by simp [hs0], ?_, ?_, ?_⟩⟩ <;>
          refine vec3_ext.2 ⟨?_, ?_, ?_⟩ <;> (simp only [commTable_apply, E0_eq, E1_eq, E2_eq]; try simp) <;> field_simp <;>
          linear_combination hs
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq x two_pos
      have hs0 : s ≠ 0 := by rintro rfl; exact hx (by rw [← hs]; ring)
      have hz : z = y ^ 2 / x := by rw [eq_div_iff hx]; linear_combination hD
      subst hz
      refine ⟨.a02, isomorphic_of_isoEqs ![0, -y / x, 1] ![0, 1 / s, 0] ⟨by simp [hs0], ?_, ?_, ?_⟩⟩ <;>
        refine vec3_ext.2 ⟨?_, ?_, ?_⟩ <;> (simp only [commTable_apply, E0_eq, E1_eq, E2_eq]; try simp) <;> field_simp <;>
        first | ring1 | linear_combination hs | linear_combination -hs
  · by_cases hx : x = 0
    · subst hx
      have hy : y ≠ 0 := by rintro rfl; exact hD (by ring)
      refine ⟨.a03, isomorphic_of_isoEqs ![0, 1 / y, 0] ![0, (1 - z) / (2 * y), 1]
        ⟨by simp [hy], ?_, ?_, ?_⟩⟩ <;>
        refine vec3_ext.2 ⟨?_, ?_, ?_⟩ <;> (simp only [commTable_apply, E0_eq, E1_eq, E2_eq]; try simp) <;> field_simp <;> ring
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq x two_pos
      have hs0 : s ≠ 0 := by rintro rfl; exact hx (by rw [← hs]; ring)
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((x * z - y ^ 2) / x) two_pos
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact hD (by have := hw; field_simp at this; linear_combination -this)
      have hz : z = (w ^ 2 * x + y ^ 2) / x := by
        rw [eq_div_iff hx, hw]; field_simp; ring
      subst hz
      have hI := Complex.I_sq
      refine ⟨.a03, isomorphic_of_isoEqs ![0, 1 / s - Complex.I * y / (x * w), Complex.I / w]
        ![0, 1 / s, 0] ⟨?_, ?_, ?_, ?_⟩⟩
      · simp [hs0, hw0, Complex.I_ne_zero]
      all_goals refine vec3_ext.2 ⟨?_, ?_, ?_⟩ <;> (simp only [commTable_apply, E0_eq, E1_eq, E2_eq]; try simp) <;> field_simp <;>
        first | ring1 | linear_combination hs | linear_combination (exp := 1) hs * hI |
          linear_combination (-(x * w ^ 2 * s ^ 2)) * hI + (x * w ^ 2) * hs |
          linear_combination (x * w ^ 2 * s ^ 2) * hI - (x * w ^ 2) * hs |
          linear_combination w * hs | linear_combination (-w) * hs |
          linear_combination (w + w ^ 2 * x) * hs - (s ^ 2 * w ^ 2 * x) * hI | grind

/-- Kernel `A`: `𝒜₀₄, 𝒜₀₅, 𝒜₀₆, 𝒜₀₇^α`. -/
theorem normal_A (x y z : ℂ) : ∃ X : Thm5Alg, Isomorphic X.mult (CT x y z 0 1 0 0) := by
  by_cases hz : z = 0
  · subst hz
    by_cases hy : y = 0
    · subst hy
      by_cases hx : x = 0
      · subst hx
        refine ⟨.a04, isomorphic_of_isoEqs ![0, 1, 0] ![0, 0, 1] ⟨by simp, ?_, ?_, ?_⟩⟩ <;>
          refine vec3_ext.2 ⟨?_, ?_, ?_⟩ <;> (simp only [commTable_apply, E0_eq, E1_eq, E2_eq]; try simp)
      · obtain ⟨p, hp⟩ := IsAlgClosed.exists_pow_nat_eq x⁻¹ two_pos
        have hp0 : p ≠ 0 := by rintro rfl; simp at hp; simp_all
        have hp' : p ^ 2 * x = 1 := by rw [hp]; field_simp
        refine ⟨.a05, isomorphic_of_isoEqs ![0, p, 0] ![0, 0, p ^ 2] ⟨by simp [hp0], ?_, ?_, ?_⟩⟩ <;>
          refine vec3_ext.2 ⟨?_, ?_, ?_⟩ <;> (simp only [commTable_apply, E0_eq, E1_eq, E2_eq]; try simp) <;>
          first | ring1 | linear_combination -hp'
    · obtain ⟨p, hp⟩ := IsAlgClosed.exists_pow_nat_eq y⁻¹ (by norm_num : 0 < 3)
      have hp0 : p ≠ 0 := by rintro rfl; simp at hp; simp_all
      have hp' : p ^ 3 * y = 1 := by rw [hp]; field_simp
      refine ⟨.a06, isomorphic_of_isoEqs ![0, p, -p * x / (2 * y)] ![0, 0, p ^ 2]
        ⟨by simp [hp0], ?_, ?_, ?_⟩⟩ <;>
        refine vec3_ext.2 ⟨?_, ?_, ?_⟩ <;> (simp only [commTable_apply, E0_eq, E1_eq, E2_eq]; try simp) <;> field_simp <;>
        first | ring1 | linear_combination -hp' | linear_combination hp'
  · obtain ⟨p, hp⟩ := IsAlgClosed.exists_pow_nat_eq z⁻¹ (by norm_num : 0 < 4)
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp; simp_all
    have hp' : p ^ 4 * z = 1 := by rw [hp]; field_simp
    refine ⟨.a07 (x * p ^ 2 + 2 * y * p * (-p * y / z) + z * (-p * y / z) ^ 2),
      isomorphic_of_isoEqs ![0, p, -p * y / z] ![0, 0, p ^ 2] ⟨by simp [hp0], ?_, ?_, ?_⟩⟩ <;>
      refine vec3_ext.2 ⟨?_, ?_, ?_⟩ <;> (simp only [commTable_apply, E0_eq, E1_eq, E2_eq]; try simp) <;> field_simp <;>
      first | ring1 | linear_combination -hp' | linear_combination hp'

/-- Kernel `D`: `𝒜₀₈^α, 𝒜₀₉^α, 𝒜₁₀^{α,β}`. -/
theorem normal_D (x y z : ℂ) : ∃ X : Thm5Alg, Isomorphic X.mult (CT x y z 1 0 0 0) := by
  by_cases hz : z = 0
  · subst hz
    by_cases hy : y = 0
    · subst hy
      refine ⟨.a08 ((x - 2) / 9), isomorphic_of_isoEqs ![1 / 3, 1 / 3, 0] ![0, 0, 1]
        ⟨by norm_num, ?_, ?_, ?_⟩⟩ <;>
        refine vec3_ext.2 ⟨?_, ?_, ?_⟩ <;> (simp only [commTable_apply, E0_eq, E1_eq, E2_eq]; try simp) <;> ring
    · refine ⟨.a09 ((x - 2) / 9), isomorphic_of_isoEqs ![1 / 3, 1 / 3, 0] ![0, 0, 3 / y]
        ⟨by simp [hy], ?_, ?_, ?_⟩⟩ <;>
        refine vec3_ext.2 ⟨?_, ?_, ?_⟩ <;> (simp only [commTable_apply, E0_eq, E1_eq, E2_eq]; try simp) <;> field_simp <;> ring
  · obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq z⁻¹ two_pos
    have hl0 : l ≠ 0 := by rintro rfl; simp at hl; simp_all
    have hl' : l ^ 2 * z = 1 := by rw [hl]; field_simp
    refine ⟨.a10 ((x - 2) / 9) (l * y / 3), isomorphic_of_isoEqs ![1 / 3, 1 / 3, 0] ![0, 0, l]
      ⟨by simp [hl0], ?_, ?_, ?_⟩⟩ <;>
      refine vec3_ext.2 ⟨?_, ?_, ?_⟩ <;> (simp only [commTable_apply, E0_eq, E1_eq, E2_eq]; try simp) <;>
      first | ring1 | linear_combination -hl' | linear_combination hl'

/-- Kernel `E`: `𝒜₁₁^{α,β,γ}`. -/
theorem normal_E (x y z : ℂ) : ∃ X : Thm5Alg, Isomorphic X.mult (CT x y z 0 1 0 1) := by
  refine ⟨.a11 x y z, isomorphic_of_isoEqs ![0, 1, 0] ![0, 0, 1] ⟨by simp, ?_, ?_, ?_⟩⟩ <;>
    refine vec3_ext.2 ⟨?_, ?_, ?_⟩ <;> (simp only [commTable_apply, E0_eq, E1_eq, E2_eq]; try simp)

theorem ct_classify (φ11 φ12 φ22 a b c f : ℂ) :
    ∃ X : Thm5Alg, Isomorphic X.mult (CT φ11 φ12 φ22 a b c f) := by
  obtain ⟨t, g2, hg2⟩ := exists_kernel a b c f
  cases t
  · rw [kernelModel_N] at hg2
    obtain ⟨ψ11, ψ12, ψ22, h⟩ := lift_kernel g2 hg2 φ11 φ12 φ22
    obtain ⟨X, hX⟩ := normal_N ψ11 ψ12 ψ22
    exact ⟨X, hX.trans h⟩
  · rw [kernelModel_A] at hg2
    obtain ⟨ψ11, ψ12, ψ22, h⟩ := lift_kernel g2 hg2 φ11 φ12 φ22
    obtain ⟨X, hX⟩ := normal_A ψ11 ψ12 ψ22
    exact ⟨X, hX.trans h⟩
  · rw [kernelModel_D] at hg2
    obtain ⟨ψ11, ψ12, ψ22, h⟩ := lift_kernel g2 hg2 φ11 φ12 φ22
    obtain ⟨X, hX⟩ := normal_D ψ11 ψ12 ψ22
    exact ⟨X, hX.trans h⟩
  · rw [kernelModel_E] at hg2
    obtain ⟨ψ11, ψ12, ψ22, h⟩ := lift_kernel g2 hg2 φ11 φ12 φ22
    obtain ⟨X, hX⟩ := normal_E ψ11 ψ12 ψ22
    exact ⟨X, hX.trans h⟩

/-- Every unital commutative table on `ℂ³` is isomorphic to an algebra of Theorem 5. -/
theorem commTable_classify (p q r : Fin 3 → ℂ) :
    ∃ X : Thm5Alg, Isomorphic (commTable p q r) X.mult := by
  obtain ⟨X, hX⟩ := ct_classify
    (p 0 + p 1 * ((p 1 + q 2) / 3) + p 2 * ((q 1 + r 2) / 3) - ((p 1 + q 2) / 3) ^ 2)
    (q 0 + q 1 * ((p 1 + q 2) / 3) + q 2 * ((q 1 + r 2) / 3) - (p 1 + q 2) / 3 * ((q 1 + r 2) / 3))
    (r 0 + r 1 * ((p 1 + q 2) / 3) + r 2 * ((q 1 + r 2) / 3) - ((q 1 + r 2) / 3) ^ 2)
    (p 1 - 2 * ((p 1 + q 2) / 3)) (p 2) (q 1 - (q 1 + r 2) / 3) (r 1)
  exact ⟨X, (hX.trans (step_traceless p q r)).symm⟩

/-! ## Step 1: coordinates -/

/-- A unital commutative multiplication on `ℂ³` with unit `e₁` is a `commTable`. -/
theorem eq_commTable_of_unit (m : Mult (Fin 3 → ℂ)) (hu : IsUnitOf m (E 0))
    (hc : IsCommutative m) :
    m = commTable (m (E 1) (E 1)) (m (E 1) (E 2)) (m (E 2) (E 2)) := by
  have hu' := commTable_isUnitOf (m (E 1) (E 1)) (m (E 1) (E 2)) (m (E 2) (E 2))
  obtain ⟨b11, b12, b22⟩ := commTable_basis (m (E 1) (E 1)) (m (E 1) (E 2)) (m (E 2) (E 2))
  have hc' := commTable_isCommutative (m (E 1) (E 1)) (m (E 1) (E 2)) (m (E 2) (E 2))
  refine LinearMap.ext_basis E E fun i j => ?_
  fin_cases i
  · show m (E 0) (E j) = commTable _ _ _ (E 0) (E j)
    rw [(hu _).1, (hu' _).1]
  · fin_cases j
    · show m (E 1) (E 0) = commTable _ _ _ (E 1) (E 0)
      rw [(hu _).2, (hu' _).2]
    · show m (E 1) (E 1) = commTable _ _ _ (E 1) (E 1)
      rw [b11]
    · show m (E 1) (E 2) = commTable _ _ _ (E 1) (E 2)
      rw [b12]
  · fin_cases j
    · show m (E 2) (E 0) = commTable _ _ _ (E 2) (E 0)
      rw [(hu _).2, (hu' _).2]
    · show m (E 2) (E 1) = commTable _ _ _ (E 2) (E 1)
      rw [hc, hc', b12]
    · show m (E 2) (E 2) = commTable _ _ _ (E 2) (E 2)
      rw [b22]

/-- The linear map `e₁ ↦ a`, `e₂ ↦ u`, `e₃ ↦ v`. -/
def mk3 (a u v : Fin 3 → ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := E.constr ℂ ![a, u, v]

theorem mk3_apply (a u v x : Fin 3 → ℂ) : mk3 a u v x = x 0 • a + x 1 • u + x 2 • v := by
  simp [mk3, Basis.constr_apply, Fin.sum_univ_three]

theorem mk3_E0 (a u v : Fin 3 → ℂ) : mk3 a u v (E 0) = a := by
  rw [mk3, Basis.constr_basis]; rfl

theorem exists_equiv_E0 (w : Fin 3 → ℂ) (hw : w ≠ 0) :
    ∃ χ : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ), χ (E 0) = w := by
  have key : ∀ u v : Fin 3 → ℂ, Function.Injective (mk3 w u v) →
      ∃ χ : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ), χ (E 0) = w := fun u v hinj =>
    ⟨LinearEquiv.ofBijective _ ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩, mk3_E0 w u v⟩
  by_cases h0 : w 0 = 0
  · by_cases h1 : w 1 = 0
    · have h2 : w 2 ≠ 0 := fun h2 => hw (vec3_ext.2 ⟨h0, h1, h2⟩)
      refine key (E 0) (E 1) ?_
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      rw [mk3_apply, vec3_ext] at hx
      simp at hx
      rw [vec3_ext]; simp; grind
    · refine key (E 0) (E 2) ?_
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      rw [mk3_apply, vec3_ext] at hx
      simp at hx
      rw [vec3_ext]; simp; grind
  · refine key (E 1) (E 2) ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [mk3_apply, vec3_ext] at hx
    simp at hx
    rw [vec3_ext]; simp; grind

/-- **Theorem 5, existence** (= [EK, Theorem 11]), proved: every complex `3`-dimensional unital
commutative algebra is isomorphic to one of the algebras `𝒜₀₁, …, 𝒜₁₁^{α,β,γ}`. -/
theorem theorem5Existence : Theorem5Existence.{u} := by
  intro W _ _ m hdim hu hc
  haveI : FiniteDimensional ℂ W := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  obtain ⟨e, he⟩ := hu
  have he0 : e ≠ 0 := by
    rintro rfl
    have hall : ∀ x : W, x = 0 := fun x => by
      rw [← (he x).1, map_zero, LinearMap.zero_apply]
    haveI : Subsingleton W := ⟨fun x y => by rw [hall x, hall y]⟩
    rw [finrank_zero_of_subsingleton] at hdim
    exact absurd hdim (by norm_num)
  let b : Basis (Fin 3) ℂ W := Module.finBasisOfFinrankEq ℂ W hdim
  let ψ : W ≃ₗ[ℂ] (Fin 3 → ℂ) := b.equivFun
  obtain ⟨χ, hχ⟩ := exists_equiv_E0 (ψ e) (by simpa using he0)
  let Φ : (Fin 3 → ℂ) ≃ₗ[ℂ] W := χ.trans ψ.symm
  have hΦ : Φ (E 0) = e := by
    simp only [Φ, LinearEquiv.trans_apply, hχ, LinearEquiv.symm_apply_apply]
  let m' : Mult (Fin 3 → ℂ) :=
    (m.compl₁₂ (Φ : (Fin 3 → ℂ) →ₗ[ℂ] W) (Φ : (Fin 3 → ℂ) →ₗ[ℂ] W)).compr₂
      (Φ.symm : W →ₗ[ℂ] (Fin 3 → ℂ))
  have hm' : ∀ x y, m' x y = Φ.symm (m (Φ x) (Φ y)) := fun x y => rfl
  have hiso : Isomorphic m' m := ⟨Φ, fun x y => by simp [hm']⟩
  have hu' : IsUnitOf m' (E 0) := fun x => by
    rw [hm', hm', hΦ, (he _).1, (he _).2, LinearEquiv.symm_apply_apply]; exact ⟨rfl, rfl⟩
  have hc' : IsCommutative m' := fun x y => by rw [hm', hm', hc]
  obtain ⟨X, hX⟩ := commTable_classify (m' (E 1) (E 1)) (m' (E 1) (E 2)) (m' (E 2) (E 2))
  rw [← eq_commTable_of_unit m' hu' hc'] at hX
  exact ⟨X.mult, (Thm5Alg.inTheorem5List_iff _).2 ⟨X, rfl⟩, hiso.symm.trans hX⟩

end UnitalAlgebras3
