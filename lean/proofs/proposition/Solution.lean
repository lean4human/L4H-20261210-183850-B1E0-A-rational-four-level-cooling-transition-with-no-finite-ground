import Target

open Finset Matrix Complex
open scoped ComplexOrder

private lemma kraus_id : star ngK0 * ngK0 + star ngK1 * ngK1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ngK0, ngK1, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.diagonal_apply, Matrix.one_apply, Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

private lemma kraus_value :
    ngK0 * ngRho * star ngK0 + ngK1 * ngRho * star ngK1 = (1 / 4 : ℂ) • ngC := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [ngK0, ngK1, ngRho, ngC, ngB, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_two, Matrix.diagonal_apply, Complex.ext_iff, Complex.mul_re,
      Complex.mul_im, map_ofNat, Matrix.vecMul, dotProduct]

private lemma gram_trace {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (V : Fin 4 → Matrix ι ι ℂ)
    (hunit : ∀ j, V j * (V j)ᴴ = 1 ∧ (V j)ᴴ * V j = 1)
    (hgram : ∀ j k, Matrix.trace (V j * (V k)ᴴ) =
      (Fintype.card ι : ℂ) * ngC j k) : False := by
  let a : ℂ := 3/5
  let b : ℂ := 4/5
  have hrel2 : V 2 = a • V 0 + b • V 1 := by
    apply sub_eq_zero.mp
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_smul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, hgram]
    norm_num [a, b, ngC, ngB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, map_ofNat]
    ring
  have hrel3 : V 3 = a • V 0 + (b * I) • V 1 := by
    apply sub_eq_zero.mp
    apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
    simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_smul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, hgram]
    norm_num [a, b, ngC, ngB, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_mul_I, Complex.conj_I, Matrix.vecMul, dotProduct, map_ofNat]
    ring_nf
  have h2 := (hunit 2).1
  have h3 := (hunit 3).1
  rw [hrel2] at h2
  rw [hrel3] at h3
  simp only [conjTranspose_add, conjTranspose_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_smul, Matrix.smul_mul, (hunit 0).1, (hunit 1).1] at h2 h3
  have hxsum : (12/25 : ℂ) • (V 0 * (V 1)ᴴ + V 1 * (V 0)ᴴ) = 0 := by
    apply add_left_cancel (a := (1 : Matrix ι ι ℂ))
    calc
      _ = star a • (a • 1 + b • (V 1 * (V 0)ᴴ)) +
          star b • (a • (V 0 * (V 1)ᴴ) + b • 1) := by
        norm_num [a, b, smul_add, smul_smul, map_ofNat]
        module
      _ = 1 := h2
      _ = _ := (add_zero _).symm
  have hxdiff : (12/25 * I : ℂ) • (V 1 * (V 0)ᴴ - V 0 * (V 1)ᴴ) = 0 := by
    apply add_left_cancel (a := (1 : Matrix ι ι ℂ))
    calc
      _ = star a • (a • 1 + (b * I) • (V 1 * (V 0)ᴴ)) +
          star (b * I) • (a • (V 0 * (V 1)ᴴ) + (b * I) • 1) := by
        have ha : star a = a := by
          change (starRingEnd ℂ) (3/5) = (3/5 : ℂ)
          norm_num [map_ofNat]
        have hb : star (b * I) = -(b * I) := by
          change (starRingEnd ℂ) ((4/5) * I) = -((4/5 : ℂ) * I)
          rw [map_mul, Complex.conj_I, mul_neg]
          norm_num [map_ofNat]
        have hbprod : -(b * I) * (b * I) = (16/25 : ℂ) := by
          calc
            _ = -(b^2) * (I * I) := by ring
            _ = _ := by rw [Complex.I_mul_I]; norm_num [b]
        simp only [ha, hb, smul_add, smul_smul, smul_sub, hbprod]
        dsimp only [a,b]
        module
      _ = 1 := h3
      _ = _ := (add_zero _).symm
  have hsum := (smul_eq_zero.mp hxsum).resolve_left (by norm_num)
  have hdiff := (smul_eq_zero.mp hxdiff).resolve_left (by simp)
  have hx : V 0 * (V 1)ᴴ = 0 := by
    have h := congrArg₂ (· - ·) hsum hdiff
    have hd : (2 : ℂ) • (V 0 * (V 1)ᴴ) = 0 := by
      calc
        _ = _ - _ := by module
        _ = 0 - 0 := h
        _ = _ := by simp
    exact (smul_eq_zero.mp hd).resolve_left (by norm_num)
  have h := congrArg (fun X : Matrix ι ι ℂ => (V 0)ᴴ * X * V 1) hx
  change (V 0)ᴴ * (V 0 * (V 1)ᴴ) * V 1 = (V 0)ᴴ * 0 * V 1 at h
  rw [← Matrix.mul_assoc, (hunit 0).2, one_mul, (hunit 1).2, mul_zero, zero_mul] at h
  exact one_ne_zero h


private def E4 : Fin 4 → ℝ := ![0,1,3,7]

private lemma energies_increase : StrictMono E4 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [E4] at *

private noncomputable def groundSet {m : ℕ} (e : Fin m → ℝ) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (ngGround e)

private lemma groundSet_mem {m : ℕ} (e : Fin m → ℝ) (a : Fin m) :
    a ∈ groundSet e ↔ ngGround e a := by simp [groundSet]

private lemma groundSet_nonempty {m : ℕ} (hm : 0 < m) (e : Fin m → ℝ) :
    (groundSet e).Nonempty := by
  have hun : (univ : Finset (Fin m)).Nonempty :=
    univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  obtain ⟨a, _, hmin⟩ := exists_min_image univ e hun
  exact ⟨a, (groundSet_mem e a).2 fun b => hmin b (mem_univ b)⟩

private lemma diagonal_energy {m : ℕ} (e : Fin m → ℝ) :
    ngTotalH E4 e = diagonal (fun x : Fin 4 × Fin m => ((E4 x.1 + e x.2 : ℝ) : ℂ)) := by
  ext ⟨j,b⟩ ⟨k,a⟩
  by_cases hj : j = k <;> by_cases hb : b = a <;>
    simp [ngTotalH, Matrix.kroneckerMap_apply, hj, hb]

private lemma conserved_energy {m : ℕ} {e : Fin m → ℝ}
    {U : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℂ}
    (h : ngEnergyConserving E4 e U) {j k : Fin 4} {b a : Fin m}
    (hnz : U (j,b) (k,a) ≠ 0) : E4 j + e b = E4 k + e a := by
  have hc := congrArg (fun M : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℂ =>
    M (j,b) (k,a)) h.2
  simp only [diagonal_energy, Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
  rw [mul_comm _ (U (j,b) (k,a))] at hc
  exact_mod_cast mul_left_cancel₀ hnz hc.symm

private lemma ground_support {m : ℕ} {e : Fin m → ℝ}
    {U : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℂ}
    (h : ngEnergyConserving E4 e U) {j k : Fin 4} {b a : Fin m}
    (ha : ngGround e a) (hj : k < j) : U (j,b) (k,a) = 0 := by
  by_contra! hnz
  have hc := conserved_energy h hnz
  have hE := energies_increase hj
  have hb := ha b
  linarith

private lemma ground_equal_energy {m : ℕ} {e : Fin m → ℝ}
    {U : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℂ}
    (h : ngEnergyConserving E4 e U) {j : Fin 4} {b a : Fin m}
    (ha : ngGround e a) (hnz : U (j,b) (j,a) ≠ 0) : ngGround e b := by
  have hc := conserved_energy h hnz
  have he : e b = e a := by linarith
  intro c
  rw [he]
  exact ha c

private lemma ground_count {m : ℕ} (e : Fin m → ℝ) :
    ngGroundDeg e = (groundSet e).card := rfl

private lemma thermal_entries {m : ℕ} (e : Fin m → ℝ)
    (U : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℂ) (j k : Fin 4) :
    ngThermalOut U e ngRho j k =
      (4 * (ngGroundDeg e : ℂ))⁻¹ *
        ∑ b, ∑ a ∈ groundSet e, (∑ i, U (j,b) (i,a)) *
          star (∑ i, U (k,b) (i,a)) := by
  classical
  let S := kroneckerMap (· * ·) ngRho (((ngGroundDeg e : ℂ))⁻¹ • ngGroundProj e)
  let c : ℂ := (4 * (ngGroundDeg e : ℂ))⁻¹
  have hS (i l : Fin 4) (a x : Fin m) :
      S (i,a) (l,x) = if a = x ∧ ngGround e x then c else 0 := by
    by_cases h : a = x
    · subst a
      by_cases hg : ngGround e x <;>
        simp [S, ngRho, ngGroundProj, hg, c, _root_.mul_inv_rev, div_eq_mul_inv, mul_comm]
    · simp [S, ngRho, ngGroundProj, h]
  have hLeft (j l : Fin 4) (b x : Fin m) :
      (U * S) (j,b) (l,x) =
        if ngGround e x then c * ∑ i, U (j,b) (i,x) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [hS]
    by_cases hx : ngGround e x
    · rw [ite_eq_left hx, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_eq_single x]
      · simp [hx, mul_comm]
      · intro a _ ha
        simp [ha]
      · simp
    · simp [hx]
  change (∑ b, (U * S * star U) (j,b) (k,b)) = _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [hLeft, Matrix.star_eq_conjTranspose, conjTranspose_apply]
  rw [sum_comm]
  have hrow (a : Fin m) :
      (∑ x, (if ngGround e a then c * ∑ i, U (j,b) (i,a) else 0) *
        star (U (k,b) (x,a))) =
      if ngGround e a then c * ((∑ i, U (j,b) (i,a)) *
        star (∑ i, U (k,b) (i,a))) else 0 := by
    by_cases ha : ngGround e a
    · rw [ite_eq_left ha, ite_eq_left ha, star_sum, ← mul_sum, mul_assoc]
    · simp [ha]
  simp_rw [hrow]
  rw [← sum_filter]
  have hf : univ.filter (ngGround e) = groundSet e := rfl
  rw [hf, ← mul_sum]

private lemma unique_system_energy {m : ℕ} {e : Fin m → ℝ}
    {U : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℂ}
    (h : ngEnergyConserving E4 e U) {j i k : Fin 4} {b a : Fin m}
    (hi : U (j,b) (i,a) ≠ 0) (hk : U (j,b) (k,a) ≠ 0) : i = k := by
  have h₁ := conserved_energy h hi
  have h₂ := conserved_energy h hk
  exact energies_increase.injective (by linarith)

private lemma collapse_norm {m : ℕ} {e : Fin m → ℝ}
    {U : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℂ}
    (h : ngEnergyConserving E4 e U) (j : Fin 4) (b a : Fin m) :
    normSq (∑ i, U (j,b) (i,a)) = ∑ i, normSq (U (j,b) (i,a)) := by
  classical
  by_cases H : ∃ i, U (j,b) (i,a) ≠ 0
  · obtain ⟨k, hk⟩ := H
    have h0 : ∀ i, i ≠ k → U (j,b) (i,a) = 0 := by
      intro i hi
      by_contra! he
      exact hi (unique_system_energy h he hk)
    rw [sum_eq_single k (fun i _ hi => h0 i hi) (by simp)]
    rw [sum_eq_single k (fun i _ hi => by rw [h0 i hi]; simp) (by simp)]
  · push Not at H
    simp [H]

private lemma norm_product (z : ℂ) : z * star z = (normSq z : ℂ) := by
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

private lemma ngC_diag (j : Fin 4) : ngC j j = 1 := by
  fin_cases j <;>
    norm_num [ngC, ngB, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
      Complex.ext_iff, Complex.mul_re, Complex.mul_im, map_ofNat]

private noncomputable def population {m : ℕ} (e : Fin m → ℝ)
    (U : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℂ) (j k : Fin 4) : ℝ :=
  ∑ a ∈ groundSet e, ∑ b, normSq (U (j,b) (k,a))

private lemma row_population {m : ℕ} {e : Fin m → ℝ}
    {U : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℂ}
    (hU : ngEnergyConserving E4 e U)
    (hout : ngThermalOut U e ngRho = (1/4 : ℂ) • ngC)
    (j : Fin 4) :
    ∑ k, population e U j k = (ngGroundDeg e : ℝ) := by
  have hj := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M j j) hout
  change ngThermalOut U e ngRho j j = (1/4 : ℂ) * ngC j j at hj
  rw [thermal_entries, ngC_diag, mul_one] at hj
  simp_rw [norm_product, collapse_norm hU, ← Complex.ofReal_sum] at hj
  have he : (∑ b, ∑ a ∈ groundSet e, ∑ k, normSq (U (j,b) (k,a))) =
      (ngGroundDeg e : ℝ) := by
    have hg : (ngGroundDeg e : ℂ) ≠ 0 := by
      intro he
      simp [he] at hj
    have hcomplex :
        ((∑ b, ∑ a ∈ groundSet e, ∑ k, normSq (U (j,b) (k,a)) : ℝ) : ℂ) =
          (ngGroundDeg e : ℂ) := by
      rw [inv_mul_eq_div, (div_eq_iff (by exact mul_ne_zero (by norm_num) hg))] at hj
      calc
        _ = (1/4 : ℂ) * (4 * (ngGroundDeg e : ℂ)) := hj
        _ = _ := by ring
    exact_mod_cast hcomplex
  unfold population
  rw [sum_comm]
  simp_rw [show ∀ a : Fin m, (∑ k, ∑ b, normSq (U (j,b) (k,a))) =
    ∑ b, ∑ k, normSq (U (j,b) (k,a)) from fun _ => sum_comm]
  exact sum_comm.trans he

private lemma column_population {m : ℕ} {e : Fin m → ℝ}
    {U : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℂ}
    (hU : ngEnergyConserving E4 e U) (k : Fin 4) :
    ∑ j, population e U j k = (ngGroundDeg e : ℝ) := by
  have hnorm (a : Fin m) : ∑ j, ∑ b, normSq (U (j,b) (k,a)) = 1 := by
    have h := congrArg (fun M : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℂ =>
        M (k,a) (k,a)) (Unitary.star_mul_self_of_mem hU.1)
    change ((star U * U) (k,a) (k,a)) = _ at h
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
    simp_rw [Matrix.star_eq_conjTranspose, conjTranspose_apply] at h
    have hprod (j : Fin 4) (b : Fin m) :
        star (U (j,b) (k,a)) * U (j,b) (k,a) = (normSq (U (j,b) (k,a)) : ℂ) := by
      rw [mul_comm, norm_product]
    simp_rw [hprod, ← Complex.ofReal_sum, Matrix.one_apply_eq] at h
    exact_mod_cast h
  unfold population
  rw [sum_comm]
  simp [hnorm, ground_count]

private lemma offdiagonal_ground {m : ℕ} {e : Fin m → ℝ}
    {U : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℂ}
    (hU : ngEnergyConserving E4 e U)
    (hout : ngThermalOut U e ngRho = (1/4 : ℂ) • ngC)
    {j k : Fin 4} {b a : Fin m} (ha : ngGround e a) (hjk : j ≠ k) :
    U (j,b) (k,a) = 0 := by
  rcases lt_or_gt_of_ne hjk with hlt | hlt
  · have hpop : ∀ j k, 0 ≤ population e U j k := by
      intro j k
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => normSq_nonneg _
    have htri (j k : Fin 4) (h : k < j) : population e U j k = 0 := by
      unfold population
      exact sum_eq_zero fun a ha => sum_eq_zero fun b _ => by
        rw [ground_support hU ((groundSet_mem e a).1 ha) h]
        simp
    have hnonneg (j k : Fin 4) : 0 ≤ (E4 k - E4 j) * population e U j k := by
      by_cases h : k < j
      · simp [htri j k h]
      · exact mul_nonneg (sub_nonneg.mpr (energies_increase.monotone (le_of_not_gt h)))
          (hpop j k)
    have hweighted : ∑ j, ∑ k, (E4 k - E4 j) * population e U j k = 0 := by
      simp_rw [sub_mul, sum_sub_distrib, ← mul_sum]
      have hm : (∑ j, ∑ k, E4 k * population e U j k) =
          ∑ k, E4 k * (ngGroundDeg e : ℝ) := by
        rw [sum_comm]
        simp_rw [← mul_sum, column_population hU]
      rw [hm]
      simp_rw [row_population hU hout, sub_self]
    have hrow0 := (sum_eq_zero_iff_of_nonneg
      (fun j _ => sum_nonneg (fun k _ => hnonneg j k))).mp hweighted j (mem_univ j)
    have hterm := (sum_eq_zero_iff_of_nonneg
      (fun k _ => hnonneg j k)).mp hrow0 k (mem_univ k)
    have hpop0 := (mul_eq_zero.mp hterm).resolve_left (sub_ne_zero.mpr (energies_increase hlt).ne')
    unfold population at hpop0
    have hfirst := (sum_eq_zero_iff_of_nonneg (fun a _ =>
      sum_nonneg (fun b _ => normSq_nonneg (U (j,b) (k,a))))).mp hpop0 a
      ((groundSet_mem e a).2 ha)
    exact normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun b _ =>
      normSq_nonneg (U (j,b) (k,a)))).mp hfirst b (mem_univ b))
  · exact ground_support hU ha hlt

private def groundBlock {m : ℕ} (e : Fin m → ℝ)
    (U : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℂ) (j : Fin 4) :
    Matrix (groundSet e) (groundSet e) ℂ :=
  fun b a => U (j,b) (j,a)

private lemma fixed_block_sum {m : ℕ} {e : Fin m → ℝ}
    {U : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℂ}
    (hU : ngEnergyConserving E4 e U)
    (hout : ngThermalOut U e ngRho = (1/4 : ℂ) • ngC)
    (j : Fin 4) (b a : Fin m) (ha : ngGround e a) :
    ∑ i, U (j,b) (i,a) = U (j,b) (j,a) :=
  sum_eq_single j (fun i _ hi => offdiagonal_ground hU hout ha hi.symm) (by simp)

private lemma block_orthogonal {m : ℕ} {e : Fin m → ℝ}
    {U : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℂ}
    (hU : ngEnergyConserving E4 e U)
    (hout : ngThermalOut U e ngRho = (1/4 : ℂ) • ngC)
    (j : Fin 4) :
    (groundBlock e U j)ᴴ * groundBlock e U j = 1 := by
  classical
  ext a a'
  have ha := (groundSet_mem e a).1 a.property
  have h := congrArg (fun M : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℂ =>
      M (j,(a : Fin m)) (j,(a' : Fin m))) (Unitary.star_mul_self_of_mem hU.1)
  change ((star U * U) (j,(a : Fin m)) (j,(a' : Fin m))) = _ at h
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
  simp_rw [Matrix.star_eq_conjTranspose, conjTranspose_apply] at h
  rw [sum_eq_single j] at h
  · rw [Matrix.mul_apply]
    simp only [groundBlock, conjTranspose_apply]
    rw [Finset.sum_coe_sort (groundSet e)
      (fun b : Fin m => star (U (j,b) (j,a)) * U (j,b) (j,a'))]
    rw [sum_subset (subset_univ (groundSet e)) (fun b _ hb => ?_), h]
    · by_cases he : a = a'
      · subst a'
        rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
      · rw [Matrix.one_apply_ne he, Matrix.one_apply_ne]
        intro hp
        exact he (Subtype.ext (congrArg Prod.snd hp))
    have hz : U (j,b) (j,a) = 0 := by
      by_contra! hne
      exact hb ((groundSet_mem e b).2 (ground_equal_energy hU ha hne))
    simp [hz]
  · intro i _ hi
    exact sum_eq_zero fun b _ => by
      rw [offdiagonal_ground hU hout ha hi]
      simp
  · simp

private lemma block_gram {m : ℕ} {e : Fin m → ℝ}
    {U : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℂ}
    (hU : ngEnergyConserving E4 e U)
    (hout : ngThermalOut U e ngRho = (1/4 : ℂ) • ngC)
    (j k : Fin 4) :
    trace (groundBlock e U j * (groundBlock e U k)ᴴ) =
      (Fintype.card (groundSet e) : ℂ) * ngC j k := by
  classical
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M j k) hout
  change ngThermalOut U e ngRho j k = (1/4 : ℂ) * ngC j k at h
  rw [thermal_entries] at h
  have hg : (ngGroundDeg e : ℂ) ≠ 0 := by
    have hdiag := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ => M j j) hout
    change ngThermalOut U e ngRho j j = (1/4 : ℂ) * ngC j j at hdiag
    rw [thermal_entries, ngC_diag, mul_one] at hdiag
    intro he
    simp [he] at hdiag
  have hc : (4 * (ngGroundDeg e : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hg
  rw [inv_mul_eq_div, div_eq_iff hc] at h
  have hsum (j' : Fin 4) (b a : Fin m) (ha : a ∈ groundSet e) :
      ∑ i, U (j',b) (i,a) = U (j',b) (j',a) :=
    fixed_block_sum hU hout j' b a ((groundSet_mem e a).1 ha)
  have hreduce :
      (∑ b, ∑ a ∈ groundSet e, (∑ i, U (j,b) (i,a)) *
          star (∑ i, U (k,b) (i,a))) =
      ∑ b ∈ groundSet e, ∑ a ∈ groundSet e, U (j,b) (j,a) * star (U (k,b) (k,a)) := by
    calc
      _ = ∑ b, ∑ a ∈ groundSet e, U (j,b) (j,a) * star (U (k,b) (k,a)) := by
        refine sum_congr rfl fun b _ => sum_congr rfl fun a ha => ?_
        rw [hsum j b a ha, hsum k b a ha]
      _ = _ := by
        refine (sum_subset (subset_univ (groundSet e)) (fun b _ hb => ?_)).symm
        refine sum_eq_zero fun a ha => ?_
        have hz : U (j,b) (j,a) = 0 := by
          by_contra! hnz
          exact hb ((groundSet_mem e b).2 (ground_equal_energy hU ((groundSet_mem e a).1 ha) hnz))
        rw [hz, zero_mul]
  rw [hreduce] at h
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, groundBlock,
    Fintype.card_coe, ← ground_count]
  have hinner (b : groundSet e) :
      (∑ a : groundSet e, U (j,b) (j,a) * star (U (k,b) (k,a))) =
        ∑ a ∈ groundSet e, U (j,b) (j,a) * star (U (k,b) (k,a)) :=
    Finset.sum_coe_sort (groundSet e) (fun a : Fin m => U (j,b) (j,a) * star (U (k,b) (k,a)))
  simp_rw [hinner]
  rw [Finset.sum_coe_sort (groundSet e)
    (fun b : Fin m => ∑ a ∈ groundSet e, U (j,b) (j,a) * star (U (k,b) (k,a))), h]
  ring

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨kraus_id, kraus_value, ?_⟩
  rintro ⟨m, hm, e, U, hU, hout⟩
  classical
  have hG : Nonempty (groundSet e) := by
    obtain ⟨a, ha⟩ := groundSet_nonempty hm e
    exact ⟨⟨a, ha⟩⟩
  apply gram_trace (groundBlock e U)
  · intro j
    have ho := block_orthogonal hU hout j
    exact ⟨mul_eq_one_comm.mp ho, ho⟩
  · exact block_gram hU hout
