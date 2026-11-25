/-
Copyright (c) 2021 Anne Baanen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anne Baanen
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate

import Mathlib.Algebra.Star.Pi

/-!
# Matrices associated with non-degenerate bilinear forms

Note that while the definitions in this file could be made for `NonUnitalNonAssocSemiring`,
we require associativity to avoid having to distinguish `v ⬝ᵥ M *ᵥ w` and `v ᵥ* M ⬝ᵥ w`.

## Main definitions

* `Matrix.Nondegenerate A`: the proposition that when interpreted as a bilinear form, the matrix `A`
  is nondegenerate.
-/

@[expose] public section


namespace Matrix

section Finite

variable {m n R A : Type*} [NonUnitalSemiring R] [Finite m] [Finite n] (M : Matrix m n R)

attribute [local instance] Fintype.ofFinite

/-- A matrix `M` is right-separating if for all `w₁ ≠ w₂`, there is a `v` with
`v * M * w₁ ≠ v * M * w₂`. -/
def SeparatingRight : Prop :=
  ∀ w₁ w₂, (∀ v, v ⬝ᵥ M *ᵥ w₁ = v ⬝ᵥ M *ᵥ w₂) → w₁ = w₂

/-- A matrix `M` is left-separating if for all `v₁ ≠ v₂`, there is a `w` with
`v₁ * M * w ≠ v₂ * M * w`. -/
def SeparatingLeft : Prop :=
  ∀ v₁ v₂, (∀ w, v₁ ⬝ᵥ M *ᵥ w = v₂ ⬝ᵥ M *ᵥ w) → v₁ = v₂

/-- A matrix `M` is nondegenerate if it is both left-separating and right-separating.

See also `Matrix.Nonsingular`. -/
@[mk_iff]
structure Nondegenerate (M : Matrix m n R) : Prop where
  separatingLeft : SeparatingLeft M
  separatingRight : SeparatingRight M

end Finite

section NonUnitalSemiring
variable {k l m n R : Type*} [NonUnitalSemiring R] {M : Matrix m n R}

section Fintype
variable [Fintype m] [Fintype n]

lemma separatingRight_def :
    M.SeparatingRight ↔ ∀ w₁ w₂, (∀ v, v ⬝ᵥ M *ᵥ w₁ = v ⬝ᵥ M *ᵥ w₂) → w₁ = w₂ := by
  refine forall₂_congr fun w₁ w₂ ↦ ⟨fun hM hw ↦ hM ?_, fun hM hw ↦ hM ?_⟩ <;>
  convert hw

lemma separatingLeft_def :
    M.SeparatingLeft ↔ ∀ v₁ v₂, (∀ w, v₁ ⬝ᵥ M *ᵥ w = v₂ ⬝ᵥ M *ᵥ w) → v₁ = v₂ := by
  refine forall₂_congr fun v₁ v₂ ↦ ⟨fun hM hv ↦ hM ?_, fun hM hv ↦ hM ?_⟩ <;>
  convert hv

lemma nondegenerate_def :
    M.Nondegenerate ↔
      (∀ v₁ v₂, (∀ w, v₁ ⬝ᵥ M *ᵥ w = v₂ ⬝ᵥ M *ᵥ w) → v₁ = v₂) ∧
      (∀ w₁ w₂, (∀ v, v ⬝ᵥ M *ᵥ w₁ = v ⬝ᵥ M *ᵥ w₂) → w₁ = w₂) := by
  rw [nondegenerate_iff, separatingLeft_def, separatingRight_def]

/-- If `M` is nondegenerate and `v * M * w = 0` for all `w`, then `v = 0`. -/
theorem Nondegenerate.eq_zero_of_ortho (hM : Nondegenerate M) {v : m → R}
    (hv : ∀ w, v ⬝ᵥ M *ᵥ w = 0) : v = 0 :=
  (nondegenerate_def.mp hM).1 v 0 fun w ↦ by simp [hv w]

/-- If `M` is nondegenerate and `v ≠ 0`, then there is some `w` such that `v * M * w ≠ 0`. -/
theorem Nondegenerate.exists_not_ortho_of_ne_zero (hM : Nondegenerate M)
    {v : m → R} (hv : v ≠ 0) : ∃ w, v ⬝ᵥ M *ᵥ w ≠ 0 :=
  not_forall.mp (mt hM.eq_zero_of_ortho hv)

/-- If `M` is nondegenerate and `v * M * w = 0` for all `v`, then `w = 0`. -/
theorem Nondegenerate.eq_zero_of_ortho' (hM : Nondegenerate M) {w : n → R}
    (hw : ∀ v, v ⬝ᵥ M *ᵥ w = 0) : w = 0 :=
  (nondegenerate_def.mp hM).2 w 0 fun v ↦ by simp [hw v]

/-- If `M` is nondegenerate and `w ≠ 0`, then there is some `v` such that `v * M * w ≠ 0`. -/
theorem Nondegenerate.exists_not_ortho_of_ne_zero' (hM : Nondegenerate M) {w : n → R} (hw : w ≠ 0) :
    ∃ v, v ⬝ᵥ M *ᵥ w ≠ 0 :=
  not_forall.mp (mt hM.eq_zero_of_ortho' hw)

end Fintype

theorem SeparatingLeft.eq_zero_of_vecMul_eq_zero [Fintype m] [Finite n] (hM : M.SeparatingLeft)
    {v : m → R} (hv : v ᵥ* M = 0) : v = 0 :=
  have := Fintype.ofFinite n
  separatingLeft_def.mp hM v 0 fun _ ↦ by simp [dotProduct_mulVec, hv]

theorem SeparatingRight.eq_zero_of_mulVec_eq_zero [Finite m] [Fintype n] (hM : M.SeparatingRight)
    {v : n → R} (hv : M *ᵥ v = 0) : v = 0 :=
  have := Fintype.ofFinite m
  separatingRight_def.mp hM v 0 fun _ ↦ by simp [hv]

section Finite
variable [Finite k] [Finite l] [Finite m] [Finite n] {r : k → m} {c : l → n}

@[simp]
theorem separatingLeft_conjTranspose_iff [StarRing R] :
    Mᴴ.SeparatingLeft ↔ M.SeparatingRight := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  simp_rw [separatingLeft_def, separatingRight_def]
  rw [star_involutive.surjective.forall]
  congr! 1 with v₁
  rw [star_involutive.surjective.forall]
  congr! 1 with v₂
  rw [star_involutive.surjective.forall]
  simp [star_inj, ← star_vecMul, star_dotProduct_star, dotProduct_mulVec]

alias ⟨_, SeparatingRight.separatingLeft_conjTranspose⟩ := separatingLeft_conjTranspose_iff

@[simp]
theorem separatingRight_conjTranspose_iff [StarRing R] :
    Mᴴ.SeparatingRight ↔ M.SeparatingLeft := by
  rw [← separatingLeft_conjTranspose_iff, conjTranspose_conjTranspose]

alias ⟨_, SeparatingLeft.separatingRight_conjTranspose⟩ := separatingRight_conjTranspose_iff

@[simp]
theorem nondegenerate_conjTranspose_iff [StarRing R] :
    Mᴴ.Nondegenerate ↔ M.Nondegenerate := by
  simp [nondegenerate_iff, and_comm]

alias ⟨_, Nondegenerate.conjTranspose⟩ := nondegenerate_conjTranspose_iff

theorem separatingLeft_map_op_iff :
    (M.map MulOpposite.op).SeparatingLeft ↔ Mᵀ.SeparatingRight := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  rw [separatingLeft_def, separatingRight_def]
  let em : (m → Rᵐᵒᵖ) ≃ (m → R) := Equiv.piCongrRight fun _ ↦ MulOpposite.opEquiv.symm
  let en : (n → Rᵐᵒᵖ) ≃ (n → R) := Equiv.piCongrRight fun _ ↦ MulOpposite.opEquiv.symm
  refine em.forall_congr_left.trans <| forall_congr' fun w₁ ↦ ?_
  refine em.forall_congr_left.trans <| forall_congr' fun w₂ ↦ ?_
  rw [en.forall_congr_left]
  refine imp_congr (forall_congr' fun v ↦ ?_) (by simp [em, funext_iff])
  rw [← MulOpposite.op_inj (x := v ⬝ᵥ Mᵀ *ᵥ w₁), dotProduct_mulVec, dotProduct_mulVec]
  simp [em, en, dotProduct, mulVec, vecMul]

theorem separatingRight_map_op_iff :
    (M.map MulOpposite.op).SeparatingRight ↔ Mᵀ.SeparatingLeft := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  rw [separatingRight_def, separatingLeft_def]
  let em : (m → Rᵐᵒᵖ) ≃ (m → R) := Equiv.piCongrRight fun _ ↦ MulOpposite.opEquiv.symm
  let en : (n → Rᵐᵒᵖ) ≃ (n → R) := Equiv.piCongrRight fun _ ↦ MulOpposite.opEquiv.symm
  refine en.forall_congr_left.trans <| forall_congr' fun w₁ ↦ ?_
  refine en.forall_congr_left.trans <| forall_congr' fun w₂ ↦ ?_
  rw [em.forall_congr_left]
  refine imp_congr (forall_congr' fun v ↦ ?_) (by simp [en, funext_iff])
  rw [← MulOpposite.op_inj (x := w₁ ⬝ᵥ Mᵀ *ᵥ v), dotProduct_mulVec, dotProduct_mulVec]
  simp [em, en, dotProduct, mulVec, vecMul]

theorem nondegenerate_map_op_iff :
    (M.map MulOpposite.op).Nondegenerate ↔ Mᵀ.Nondegenerate := by
  simp [nondegenerate_iff, separatingLeft_map_op_iff, separatingRight_map_op_iff, and_comm]

/-- If, up to reindexing, `A` has a subset of `B`'s rows (allowing repeats) and a superset of
`B`'s columns, then `B` is right-separating whenever `A` is. -/
private lemma SeparatingRight.of_submatrix_eq {A : Matrix k l R} {B : Matrix m n R}
    (r : k → m) {s : n → l} (hs : Function.Injective s) (hAB : A.submatrix id s = B.submatrix r id)
    (hA : A.SeparatingRight) : B.SeparatingRight := by
  classical
  have := Fintype.ofFinite k; have := Fintype.ofFinite l
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  rw [separatingRight_def] at hA ⊢
  intro w₁ w₂ hw
  rw [← Function.extend_comp hs w₁ 0, ← Function.extend_comp hs w₂ 0,
    hA (s.extend w₁ 0) (s.extend w₂ 0) fun v ↦ ?_]
  have : v ᵥ* B.submatrix r id = (∑ i, Pi.single (r i) (v i)) ᵥ* B := by
    simp [sum_vecMul, funext_iff, vecMul_apply_eq_sum]
  rw [mulVec_extend_zero hs, mulVec_extend_zero hs, hAB, dotProduct_mulVec, dotProduct_mulVec,
    this, ← dotProduct_mulVec, ← dotProduct_mulVec, hw]

theorem SeparatingRight.of_submatrix (hc : Function.Surjective c)
    (h : (M.submatrix r c).SeparatingRight) : M.SeparatingRight :=
  h.of_submatrix_eq r (Function.injective_surjInv hc) (by ext; simp [Function.surjInv_eq hc])

theorem SeparatingRight.submatrix (hr : Function.Surjective r) (hc : Function.Injective c)
    (h : M.SeparatingRight) : (M.submatrix r c).SeparatingRight :=
  h.of_submatrix_eq (Function.surjInv hr) hc (by ext; simp [Function.surjInv_eq hr])

theorem separatingRight_submatrix_iff (hr : Function.Surjective r) (hc : Function.Bijective c) :
    (M.submatrix r c).SeparatingRight ↔ M.SeparatingRight :=
  ⟨.of_submatrix hc.surjective, .submatrix hr hc.injective⟩

theorem SeparatingLeft.of_submatrix (hr : Function.Surjective r)
    (h : (M.submatrix r c).SeparatingLeft) : M.SeparatingLeft :=
  separatingRight_map_op_iff.mp <|
    SeparatingRight.of_submatrix (M := Mᵀ.map MulOpposite.op) (r := c) (c := r) hr
      (separatingRight_map_op_iff.mpr h)

theorem SeparatingLeft.submatrix (hr : Function.Injective r) (hc : Function.Surjective c)
    (h : M.SeparatingLeft) : (M.submatrix r c).SeparatingLeft :=
  separatingRight_map_op_iff.mp <|
    SeparatingRight.submatrix (M := Mᵀ.map MulOpposite.op) (r := c) (c := r) hc hr
      (separatingRight_map_op_iff.mpr h)

theorem separatingLeft_submatrix_iff (hr : Function.Bijective r) (hc : Function.Surjective c) :
    (M.submatrix r c).SeparatingLeft ↔ M.SeparatingLeft :=
  ⟨.of_submatrix hr.surjective, .submatrix hr.injective hc⟩

theorem Nondegenerate.of_submatrix (hr : Function.Surjective r) (hc : Function.Surjective c)
    (h : (M.submatrix r c).Nondegenerate) : M.Nondegenerate :=
  ⟨h.separatingLeft.of_submatrix hr, h.separatingRight.of_submatrix hc⟩

theorem Nondegenerate.submatrix (hr : Function.Bijective r) (hc : Function.Bijective c)
    (h : M.Nondegenerate) : (M.submatrix r c).Nondegenerate :=
  ⟨h.separatingLeft.submatrix hr.injective hc.surjective,
    h.separatingRight.submatrix hr.surjective hc.injective⟩

theorem nondegenerate_submatrix_iff (hr : Function.Bijective r) (hc : Function.Bijective c) :
    (M.submatrix r c).Nondegenerate ↔ M.Nondegenerate :=
  ⟨.of_submatrix hr.surjective hc.surjective, .submatrix hr hc⟩

end Finite

theorem SeparatingLeft.vecMul_injective [Fintype m] [Finite n] (hM : M.SeparatingLeft) :
    Function.Injective M.vecMul :=
  have := Fintype.ofFinite n
  fun v₁ v₂ hv ↦ separatingLeft_def.mp hM v₁ v₂ fun w ↦ by simp [dotProduct_mulVec, hv]

theorem SeparatingRight.mulVec_injective [Finite m] [Fintype n] (hM : M.SeparatingRight) :
    Function.Injective M.mulVec :=
  have := Fintype.ofFinite m
  fun w₁ w₂ hw ↦ separatingRight_def.mp hM w₁ w₂ fun v ↦ by simp [hw]

theorem SeparatingLeft.of_vecMul_injective [Fintype m] [Finite n]
    (hM : Function.Injective M.vecMul) : M.SeparatingLeft := by
  classical
  have := Fintype.ofFinite n
  refine separatingLeft_def.2 fun v₁ v₂ hv ↦ funext fun i₀ ↦ congr($(hM ?_) i₀)
  simp_rw [dotProduct_mulVec] at hv
  ext j
  refine Pi.single_injective (M := fun _ ↦ R) i₀ (hM ?_)
  ext k
  simpa using hv (Pi.single j (M i₀ k))

theorem SeparatingRight.of_mulVec_injective [Finite m] [Fintype n]
    (hM : Function.Injective M.mulVec) : M.SeparatingRight := by
  classical
  have := Fintype.ofFinite m
  refine separatingRight_def.2 fun w₁ w₂ hw ↦ funext fun j₀ ↦ congr($(hM ?_) j₀)
  ext i
  refine Pi.single_injective (M := fun _ ↦ R) j₀ (hM ?_)
  ext k
  simpa using hw (Pi.single i (M k j₀))

theorem separatingLeft_iff_vecMul_injective [Fintype m] [Finite n] :
    M.SeparatingLeft ↔ Function.Injective M.vecMul :=
  ⟨(·.vecMul_injective), .of_vecMul_injective⟩

theorem separatingRight_iff_mulVec_injective [Finite m] [Fintype n] :
    M.SeparatingRight ↔ Function.Injective M.mulVec :=
  ⟨(·.mulVec_injective), .of_mulVec_injective⟩

end NonUnitalSemiring

section NonUnitalRing
variable {m n R : Type*} [NonUnitalRing R] {M : Matrix m n R}

theorem separatingLeft_iff_forall_vecMul_eq_zero [Fintype m] [Finite n] :
    M.SeparatingLeft ↔ ∀ v, v ᵥ* M = 0 → v = 0 := by
  rw [separatingLeft_iff_vecMul_injective]
  refine ⟨fun h v hv ↦ h (by simpa using hv), fun h v₁ v₂ hv ↦ sub_eq_zero.1 <| h _ ?_⟩
  rw [sub_vecMul, sub_eq_zero]
  exact hv

theorem separatingRight_iff_forall_mulVec_eq_zero [Finite m] [Fintype n] :
    M.SeparatingRight ↔ ∀ v, M *ᵥ v = 0 → v = 0 := by
  rw [separatingRight_iff_mulVec_injective]
  refine ⟨fun h v hv ↦ h (by simpa using hv), fun h v₁ v₂ hv ↦ sub_eq_zero.1 <| h _ ?_⟩
  rw [mulVec_sub, sub_eq_zero]
  exact hv

theorem nondegenerate_iff_forall_vecMul_and_mulVec_eq_zero [Fintype m] [Fintype n] :
    M.Nondegenerate ↔ (∀ v, v ᵥ* M = 0 → v = 0) ∧ (∀ v, M *ᵥ v = 0 → v = 0) := by
  rw [nondegenerate_iff, separatingLeft_iff_forall_vecMul_eq_zero,
    separatingRight_iff_forall_mulVec_eq_zero]

end NonUnitalRing

section NonUnitalCommSemiring
variable {m n R : Type*} [NonUnitalCommSemiring R] {M : Matrix m n R}

@[simp]
theorem separatingLeft_transpose_iff [Finite m] [Finite n] :
    Mᵀ.SeparatingLeft ↔ M.SeparatingRight := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  simp_rw [separatingLeft_def, separatingRight_def, dotProduct_transpose_mulVec]

alias ⟨_, SeparatingRight.separatingLeft_transpose⟩ := separatingLeft_transpose_iff

@[simp]
theorem separatingRight_transpose_iff [Finite m] [Finite n] :
    Mᵀ.SeparatingRight ↔ M.SeparatingLeft := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  simp_rw [separatingRight_def, separatingLeft_def, dotProduct_transpose_mulVec]

alias ⟨_, SeparatingLeft.separatingRight_transpose⟩ := separatingRight_transpose_iff

@[simp]
theorem nondegenerate_transpose_iff [Finite m] [Finite n] : Mᵀ.Nondegenerate ↔ M.Nondegenerate := by
  simp [nondegenerate_iff, and_comm]

alias ⟨_, Nondegenerate.transpose⟩ := nondegenerate_transpose_iff

end NonUnitalCommSemiring

section Determinant
variable {m R : Type*} [CommRing R] [Fintype m] [DecidableEq m] {M : Matrix m m R}

open scoped nonZeroDivisors

private theorem SeparatingLeft.of_det_mem_nonZeroDivisors (hM : M.det ∈ R⁰) : M.SeparatingLeft := by
  refine separatingLeft_iff_forall_vecMul_eq_zero.mpr fun v hv ↦ funext fun i ↦
    mem_nonZeroDivisors_iff_left.mp hM _ ?_
  have := congr($hv ⬝ᵥ M.cramer (Pi.single i 1))
  rw [← dotProduct_mulVec] at this
  simpa using this

theorem Nondegenerate.of_det_mem_nonZeroDivisors (hM : M.det ∈ R⁰) : M.Nondegenerate where
  separatingLeft := .of_det_mem_nonZeroDivisors hM
  separatingRight := separatingLeft_transpose_iff.mp <| .of_det_mem_nonZeroDivisors <| by simpa

/-- If `M` is square and has nonzero determinant, then `M` as a bilinear form on `n → R` is
nondegenerate. The "iff" implication, `nondegenerate_iff_det_ne_zero`, is proved in a later file.

See also `LinearMap.BilinForm.Nondegenerate.of_det_ne_zero`.
-/
theorem Nondegenerate.of_det_ne_zero [NoZeroDivisors R] (hM : M.det ≠ 0) : M.Nondegenerate :=
  .of_det_mem_nonZeroDivisors <| mem_nonZeroDivisors_of_ne_zero hM

@[deprecated (since := "2026-11-13")] alias nondegenerate_of_det_ne_zero :=
  Nondegenerate.of_det_ne_zero

theorem eq_zero_of_det_mem_nonZeroDivisors_of_vecMul_eq_zero (hM : M.det ∈ R⁰)
    {v : m → R} (hv : v ᵥ* M = 0) : v = 0 :=
  Nondegenerate.of_det_mem_nonZeroDivisors hM |>.separatingLeft.eq_zero_of_vecMul_eq_zero hv

theorem eq_zero_of_vecMul_eq_zero [NoZeroDivisors R] (hM : M.det ≠ 0) {v : m → R}
    (hv : v ᵥ* M = 0) : v = 0 :=
  Nondegenerate.of_det_ne_zero hM |>.separatingLeft.eq_zero_of_vecMul_eq_zero hv

theorem eq_zero_of_det_mem_nonZeroDivisors_of_mulVec_eq_zero (hM : M.det ∈ R⁰)
    {v : m → R} (hv : M *ᵥ v = 0) : v = 0 :=
  Nondegenerate.of_det_mem_nonZeroDivisors hM |>.separatingRight.eq_zero_of_mulVec_eq_zero hv

theorem eq_zero_of_mulVec_eq_zero [NoZeroDivisors R] (hM : M.det ≠ 0) {v : m → R}
    (hv : M *ᵥ v = 0) : v = 0 :=
  Nondegenerate.of_det_ne_zero hM |>.separatingRight.eq_zero_of_mulVec_eq_zero hv

/-- See also `Matrix.mulVec_injective_iff_isUnit` when working over a field. -/
theorem mulVec_injective_of_det_mem_nonZeroDivisors (hM : M.det ∈ R⁰) :
    Function.Injective M.mulVec :=
  fun _ _ hxy => sub_eq_zero.mp
    (eq_zero_of_det_mem_nonZeroDivisors_of_mulVec_eq_zero hM (by rw [mulVec_sub, hxy, sub_self]))

theorem mulVec_injective_of_det_ne_zero [NoZeroDivisors R] (hM : M.det ≠ 0) :
    Function.Injective M.mulVec :=
  mulVec_injective_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hM)

end Determinant

end Matrix

open scoped Matrix in
lemma LinearIndependent.sum_smul_of_nondegenerate
    {ι κ R M : Type*} [Fintype ι] [Finite κ] [CommRing R] [AddCommGroup M] [Module R M]
    {v : ι → M} (hv : LinearIndependent R v)
    {A : Matrix κ ι R} (hA : A.Nondegenerate) :
    LinearIndependent R fun i ↦ ∑ j, A i j • v j := by
  have : Fintype κ := Fintype.ofFinite _
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro w hw
  suffices w = 0 by aesop
  simp_rw [Finset.smul_sum, ← smul_assoc] at hw
  rw [Finset.sum_comm] at hw
  simp_rw [← Finset.sum_smul] at hw
  replace hv : w ᵥ* A = 0 := funext <| hv _ hw
  replace hv (w' : ι → R) : w ⬝ᵥ A *ᵥ w' = 0 := by
    simpa [Matrix.dotProduct_mulVec] using congr(dotProduct $hv w')
  exact hA.eq_zero_of_ortho hv
