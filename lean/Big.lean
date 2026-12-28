/-
The inequality between the constants of `sampler-distance.md`.

`big_num`: the bound of `pair_join` with V = 2, η = 1/10, ρ = h, 11/h and 2/h pieces for the
cell 0, H_M ≤ 38, H_N ≤ 90, 4095 ≤ w, 100 ≤ M, M² ≤ 400·w, δ ≤ h ≤ 10^-6 and |ε| ≤ 11·h is at
most 2^35·w·h². the pieces are bounded by 1.5·10^6, 1, 1.76·10^10, 1.7·10^9, 2.5·10^7 and 1
times w·h², and the factor 2/(π·(1 − |ε|)²) by 0.65.
-/
import Mathlib

noncomputable section

theorem big_c0 {ε h : ℝ} (hh : 0 < h) (hh6 : h ≤ 1 / 1000000) (hε : |ε| ≤ 11 * h) :
    0 ≤ 2 / (Real.pi * (1 - |ε|) ^ 2) ∧ 2 / (Real.pi * (1 - |ε|) ^ 2) ≤ 65 / 100 := by
  have hpi := Real.pi_gt_d2
  have h0 := abs_nonneg ε
  have h1 : 999 / 1000 ≤ 1 - |ε| := by linarith
  have h2 : (999 / 1000 : ℝ) ^ 2 ≤ (1 - |ε|) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
  have hpos : 0 < Real.pi * (1 - |ε|) ^ 2 := by positivity
  have h3 : (3.14 : ℝ) * (999 / 1000) ^ 2 ≤ Real.pi * (1 - |ε|) ^ 2 :=
    mul_le_mul hpi.le h2 (by norm_num) Real.pi_pos.le
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hpos]
  norm_num at h3
  linarith

theorem big_p1 {h w δ a0 a' E0 E1 : ℝ} (hh : 0 < h) (hh6 : h ≤ 1 / 1000000) (hw : 4095 ≤ w)
    (hδ0 : 0 < δ) (hδ : δ ≤ h) (ha0 : a0 * h = 11) (ha' : a' * h = 2)
    (hE0 : 0 ≤ E0) (hE0' : E0 ≤ 1) (hE1 : 0 ≤ E1) (hE1' : E1 ≤ 2) :
    (h ^ 2 * (16 * a0 + 16 * a' + 1) + E0 / (2 * w) * (8 * δ)) ^ 2 * (16 * w * E1)
      ≤ 1500000 * (w * h ^ 2) := by
  have hw0 : 0 < w := by linarith
  have z1 : h ^ 2 * (16 * a0 + 16 * a' + 1) = 208 * h + h ^ 2 := by
    have : h ^ 2 * (16 * a0 + 16 * a' + 1) = 16 * h * (a0 * h) + 16 * h * (a' * h) + h ^ 2 := by
      ring
    rw [this, ha0, ha']
    ring
  have hE : 0 ≤ E0 / (2 * w) := by positivity
  have hE' : E0 / (2 * w) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have z2 : E0 / (2 * w) * (8 * δ) ≤ h := by
    have := mul_le_mul_of_nonneg_right hE' (by positivity : (0 : ℝ) ≤ 8 * δ)
    linarith
  have z2' : 0 ≤ E0 / (2 * w) * (8 * δ) := by positivity
  have hsq : h ^ 2 ≤ h := by nlinarith
  rw [z1]
  have zz0 : 0 ≤ 208 * h + h ^ 2 + E0 / (2 * w) * (8 * δ) := by positivity
  have zz : 208 * h + h ^ 2 + E0 / (2 * w) * (8 * δ) ≤ 210 * h := by linarith
  have s := pow_le_pow_left₀ zz0 zz 2
  have t : 16 * w * E1 ≤ 32 * w := by nlinarith
  have q : 0 ≤ w * h ^ 2 := by positivity
  calc (208 * h + h ^ 2 + E0 / (2 * w) * (8 * δ)) ^ 2 * (16 * w * E1)
      ≤ (210 * h) ^ 2 * (32 * w) := mul_le_mul s t (by positivity) (by positivity)
    _ = 1411200 * (w * h ^ 2) := by ring
    _ ≤ 1500000 * (w * h ^ 2) := by linarith

theorem big_p2 {ε h w : ℝ} (hh : 0 < h) (hw : 4095 ≤ w) (hε : |ε| ≤ 11 * h) :
    ε ^ 2 * Real.pi ≤ 1 * (w * h ^ 2) := by
  have hpi := Real.pi_le_four
  have hpi0 := Real.pi_pos
  have h1 : ε ^ 2 ≤ (11 * h) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hε 2
  have h2 : ε ^ 2 * Real.pi ≤ (11 * h) ^ 2 * 4 := mul_le_mul h1 hpi hpi0.le (by positivity)
  have h3 : 484 * h ^ 2 ≤ w * h ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h)
  nlinarith

/-- The two squares of the box against w. -/
theorem big_uv {w δ Mr : ℝ} (hδ0 : 0 < δ) (hδ6 : δ ≤ 1 / 1000000) (hM : 100 ≤ Mr)
    (hM2 : Mr ^ 2 ≤ 400 * w) :
    (2 * Mr + 1) ^ 2 ≤ 1620 * w ∧ (Mr + (1 / 2 + δ)) ^ 2 ≤ 4052 / 10 * w := by
  constructor
  · nlinarith
  · have h1 : Mr + (1 / 2 + δ) ≤ 1006 / 1000 * Mr := by linarith
    have h2 := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ Mr + (1 / 2 + δ)) h1 2
    nlinarith

theorem big_SG {w δ Mr HM : ℝ} (hw : 4095 ≤ w) (hδ0 : 0 < δ) (hδ6 : δ ≤ 1 / 1000000)
    (hM : 100 ≤ Mr) (hM2 : Mr ^ 2 ≤ 400 * w) (hH0 : 0 ≤ HM) (hH : HM ≤ 38) :
    0 ≤ (1 + 1811 / 100) ^ 2 * (804 / 100) * (4 * HM + 2 * HM ^ 2)
        + (2 * Mr + 1) ^ 2 * ((1 + 1811 / 100) * (1811 / 100) / w
          + 1811 / 100 * (Mr + (1 / 2 + δ)) ^ 2 / (2 * w ^ 2)) ∧
      (1 + 1811 / 100) ^ 2 * (804 / 100) * (4 * HM + 2 * HM ^ 2)
        + (2 * Mr + 1) ^ 2 * ((1 + 1811 / 100) * (1811 / 100) / w
          + 1811 / 100 * (Mr + (1 / 2 + δ)) ^ 2 / (2 * w ^ 2)) ≤ 15500000 := by
  have hw0 : 0 < w := by linarith
  obtain ⟨hu, hv⟩ := big_uv hδ0 hδ6 hM hM2
  set u := (2 * Mr + 1) ^ 2 with hud
  set v := (Mr + (1 / 2 + δ)) ^ 2 with hvd
  have hu0 : 0 ≤ u := sq_nonneg _
  have hv0 : 0 ≤ v := sq_nonneg _
  have hU : u / w ≤ 1620 := by rw [div_le_iff₀ hw0]; exact hu
  have hV : v / w ≤ 4052 / 10 := by rw [div_le_iff₀ hw0]; exact hv
  have hU0 : 0 ≤ u / w := by positivity
  have hV0 : 0 ≤ v / w := by positivity
  have e : u * ((1 + 1811 / 100) * (1811 / 100) / w + 1811 / 100 * v / (2 * w ^ 2))
      = (1 + 1811 / 100) * (1811 / 100) * (u / w) + 1811 / 200 * ((u / w) * (v / w)) := by
    field_simp
    ring
  have hUV : u / w * (v / w) ≤ 1620 * (4052 / 10) := mul_le_mul hU hV hV0 (by norm_num)
  have hUV0 : 0 ≤ u / w * (v / w) := by positivity
  have s1 : 4 * HM + 2 * HM ^ 2 ≤ 3040 := by nlinarith
  have s10 : 0 ≤ 4 * HM + 2 * HM ^ 2 := by positivity
  rw [e]
  constructor
  · positivity
  · nlinarith

theorem big_p3 {h w δ Mr HM : ℝ} (hh : 0 < h) (hw : 4095 ≤ w) (hδ0 : 0 < δ)
    (hδ6 : δ ≤ 1 / 1000000) (hM : 100 ≤ Mr) (hM2 : Mr ^ 2 ≤ 400 * w) (hH0 : 0 ≤ HM)
    (hH : HM ≤ 38) :
    (1 + 1 / 10) * ((16 * (1 + 2 * δ) * h) ^ 2 * (2 * w * 2))
        * ((1 + 1811 / 100) ^ 2 * (804 / 100) * (4 * HM + 2 * HM ^ 2)
          + (2 * Mr + 1) ^ 2 * ((1 + 1811 / 100) * (1811 / 100) / w
            + 1811 / 100 * (Mr + (1 / 2 + δ)) ^ 2 / (2 * w ^ 2)))
      ≤ 17600000000 * (w * h ^ 2) := by
  have hw0 : 0 < w := by linarith
  obtain ⟨g0, g1⟩ := big_SG hw hδ0 hδ6 hM hM2 hH0 hH
  have hd : (1 + 2 * δ) ^ 2 ≤ 257 / 256 := by nlinarith
  have q : 0 ≤ w * h ^ 2 := by positivity
  have k : (1 + 1 / 10) * ((16 * (1 + 2 * δ) * h) ^ 2 * (2 * w * 2))
      = 5632 / 5 * (1 + 2 * δ) ^ 2 * (w * h ^ 2) := by ring
  have k1 : (1 + 1 / 10) * ((16 * (1 + 2 * δ) * h) ^ 2 * (2 * w * 2))
      ≤ 5632 / 5 * (257 / 256) * (w * h ^ 2) := by
    rw [k]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num)) q
  calc (1 + 1 / 10) * ((16 * (1 + 2 * δ) * h) ^ 2 * (2 * w * 2))
        * ((1 + 1811 / 100) ^ 2 * (804 / 100) * (4 * HM + 2 * HM ^ 2)
          + (2 * Mr + 1) ^ 2 * ((1 + 1811 / 100) * (1811 / 100) / w
            + 1811 / 100 * (Mr + (1 / 2 + δ)) ^ 2 / (2 * w ^ 2)))
      ≤ 5632 / 5 * (257 / 256) * (w * h ^ 2) * 15500000 :=
        mul_le_mul k1 g1 g0 (by positivity)
    _ ≤ 17600000000 * (w * h ^ 2) := by nlinarith

theorem big_p4 {h w δ HN : ℝ} (hh : 0 < h) (hw : 4095 ≤ w) (hδ0 : 0 < δ) (hδ : δ ≤ h)
    (hH0 : 0 ≤ HN) (hH : HN ≤ 90) :
    2 * (1 + 1 / (1 / 10 : ℝ))
        * (4 * (578 * w * 2 * h ^ 2) * (4 * HN + 2 * HN ^ 2) + 64 * δ ^ 2 * 2 ^ 2 * Real.pi)
      ≤ 1700000000 * (w * h ^ 2) := by
  have hw0 : 0 < w := by linarith
  have hpi := Real.pi_le_four
  have s1 : 4 * HN + 2 * HN ^ 2 ≤ 16560 := by nlinarith
  have q : 0 ≤ w * h ^ 2 := by positivity
  have d2 : δ ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ hδ0.le hδ 2
  have t1 : 4 * (578 * w * 2 * h ^ 2) * (4 * HN + 2 * HN ^ 2) ≤ 4624 * 16560 * (w * h ^ 2) := by
    have : 4 * (578 * w * 2 * h ^ 2) * (4 * HN + 2 * HN ^ 2)
        = 4624 * (w * h ^ 2) * (4 * HN + 2 * HN ^ 2) := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ 4624 * (w * h ^ 2))]
  have t2 : 64 * δ ^ 2 * 2 ^ 2 * Real.pi ≤ 1 * (w * h ^ 2) := by
    have a : 64 * δ ^ 2 * 2 ^ 2 * Real.pi ≤ 64 * h ^ 2 * 2 ^ 2 * 4 :=
      mul_le_mul (by nlinarith) hpi Real.pi_pos.le (by positivity)
    have b : 1024 * h ^ 2 ≤ w * h ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg h)
    linarith
  have e : 2 * (1 + 1 / (1 / 10 : ℝ)) = 22 := by norm_num
  rw [e]
  linarith

theorem big_p5 {h w δ Mr : ℝ} (hh : 0 < h) (hw : 4095 ≤ w) (hδ0 : 0 < δ)
    (hδ6 : δ ≤ 1 / 1000000) (hM : 100 ≤ Mr) (hM2 : Mr ^ 2 ≤ 400 * w) :
    1 / Real.pi * (57 * h ^ 2 / w) * ((2 * Mr + 1) ^ 2 * (2 * (Mr + (1 / 2 + δ)) ^ 2))
      ≤ 25000000 * (w * h ^ 2) := by
  have hw0 : 0 < w := by linarith
  have hpi := Real.pi_gt_three
  have hpi0 := Real.pi_pos
  obtain ⟨hu, hv⟩ := big_uv hδ0 hδ6 hM hM2
  set u := (2 * Mr + 1) ^ 2 with hud
  set v := (Mr + (1 / 2 + δ)) ^ 2 with hvd
  have hu0 : 0 ≤ u := sq_nonneg _
  have hv0 : 0 ≤ v := sq_nonneg _
  have hU : u / w ≤ 1620 := by rw [div_le_iff₀ hw0]; exact hu
  have hU0 : 0 ≤ u / w := by positivity
  have e : 1 / Real.pi * (57 * h ^ 2 / w) * (u * (2 * v))
      = 114 / Real.pi * (h ^ 2 * ((u / w) * v)) := by
    field_simp
    ring
  have c : 114 / Real.pi ≤ 38 := by
    rw [div_le_iff₀ hpi0]
    linarith
  have hUv : u / w * v ≤ 1620 * (4052 / 10 * w) := mul_le_mul hU hv hv0 (by norm_num)
  have hx : 0 ≤ h ^ 2 * ((u / w) * v) := by positivity
  have q : 0 ≤ w * h ^ 2 := by positivity
  rw [e]
  calc 114 / Real.pi * (h ^ 2 * ((u / w) * v)) ≤ 38 * (h ^ 2 * ((u / w) * v)) :=
        mul_le_mul_of_nonneg_right c hx
    _ ≤ 38 * (h ^ 2 * (1620 * (4052 / 10 * w))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUv (sq_nonneg h)) (by norm_num)
    _ ≤ 25000000 * (w * h ^ 2) := by nlinarith

theorem big_p6 {h w : ℝ} (hw : 4095 ≤ w) : 4 * h ^ 2 / Real.pi ≤ 1 * (w * h ^ 2) := by
  have hpi := Real.pi_gt_three
  rw [div_le_iff₀ Real.pi_pos]
  have : 0 ≤ h ^ 2 := sq_nonneg h
  nlinarith [mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ w * 3) this,
    mul_le_mul_of_nonneg_left hpi.le (mul_nonneg (by linarith : (0 : ℝ) ≤ w) this)]

theorem big_num {h w δ ε a0 a' E0 E1 Mr HM HN : ℝ} (hh : 0 < h) (hh6 : h ≤ 1 / 1000000)
    (hw : 4095 ≤ w) (hδ0 : 0 < δ) (hδ : δ ≤ h) (hε : |ε| ≤ 11 * h)
    (ha0 : a0 * h = 11) (ha' : a' * h = 2)
    (hE0 : 0 ≤ E0) (hE0' : E0 ≤ 1) (hE1 : 0 ≤ E1) (hE1' : E1 ≤ 2)
    (hM : 100 ≤ Mr) (hM2 : Mr ^ 2 ≤ 400 * w) (hHM0 : 0 ≤ HM) (hHM : HM ≤ 38)
    (hHN0 : 0 ≤ HN) (hHN : HN ≤ 90) :
    (2 / (Real.pi * (1 - |ε|) ^ 2)
        * ((h ^ 2 * (16 * a0 + 16 * a' + 1) + E0 / (2 * w) * (8 * δ)) ^ 2
            * (16 * w * E1) + ε ^ 2 * Real.pi))
      + (2 / (Real.pi * (1 - |ε|) ^ 2)
          * ((1 + 1 / 10) * ((16 * (1 + 2 * δ) * h) ^ 2 * (2 * w * 2))
                * ((1 + 1811 / 100) ^ 2 * (804 / 100) * (4 * HM + 2 * HM ^ 2)
                  + (2 * Mr + 1) ^ 2 * ((1 + 1811 / 100) * (1811 / 100) / w
                    + 1811 / 100 * (Mr + (1 / 2 + δ)) ^ 2 / (2 * w ^ 2)))
              + 2 * (1 + 1 / (1 / 10 : ℝ))
                * (4 * (578 * w * 2 * h ^ 2) * (4 * HN + 2 * HN ^ 2)
                  + 64 * δ ^ 2 * 2 ^ 2 * Real.pi)
              + ε ^ 2 * Real.pi)
          + 1 / Real.pi * (57 * h ^ 2 / w)
            * ((2 * Mr + 1) ^ 2 * (2 * (Mr + (1 / 2 + δ)) ^ 2)))
      + 4 * h ^ 2 / Real.pi
      ≤ 2 ^ 35 * (w * h ^ 2) := by
  have hδ6 : δ ≤ 1 / 1000000 := hδ.trans hh6
  obtain ⟨c0, c1⟩ := big_c0 hh hh6 hε
  have p1 := big_p1 hh hh6 hw hδ0 hδ ha0 ha' hE0 hE0' hE1 hE1'
  have p2 := big_p2 hh hw hε
  have p3 := big_p3 hh hw hδ0 hδ6 hM hM2 hHM0 hHM
  have p4 := big_p4 hh hw hδ0 hδ hHN0 hHN
  have p5 := big_p5 hh hw hδ0 hδ6 hM hM2
  have p6 := big_p6 (h := h) hw
  have q : 0 ≤ w * h ^ 2 := by
    have : 0 < w := by linarith
    positivity
  set c := 2 / (Real.pi * (1 - |ε|) ^ 2) with hc
  set X1 := (h ^ 2 * (16 * a0 + 16 * a' + 1) + E0 / (2 * w) * (8 * δ)) ^ 2 * (16 * w * E1)
  set X2 := ε ^ 2 * Real.pi
  set X3 := (1 + 1 / 10) * ((16 * (1 + 2 * δ) * h) ^ 2 * (2 * w * 2))
    * ((1 + 1811 / 100) ^ 2 * (804 / 100) * (4 * HM + 2 * HM ^ 2)
      + (2 * Mr + 1) ^ 2 * ((1 + 1811 / 100) * (1811 / 100) / w
        + 1811 / 100 * (Mr + (1 / 2 + δ)) ^ 2 / (2 * w ^ 2)))
  set X4 := 2 * (1 + 1 / (1 / 10 : ℝ))
    * (4 * (578 * w * 2 * h ^ 2) * (4 * HN + 2 * HN ^ 2) + 64 * δ ^ 2 * 2 ^ 2 * Real.pi)
  set X5 := 1 / Real.pi * (57 * h ^ 2 / w)
    * ((2 * Mr + 1) ^ 2 * (2 * (Mr + (1 / 2 + δ)) ^ 2))
  have a1 : c * (X1 + X2) ≤ 65 / 100 * (1500001 * (w * h ^ 2)) := by
    have hs : X1 + X2 ≤ 1500001 * (w * h ^ 2) := by linarith
    have h0 : 0 ≤ 1500001 * (w * h ^ 2) := by positivity
    calc c * (X1 + X2) ≤ c * (1500001 * (w * h ^ 2)) := mul_le_mul_of_nonneg_left hs c0
      _ ≤ 65 / 100 * (1500001 * (w * h ^ 2)) := mul_le_mul_of_nonneg_right c1 h0
  have a2 : c * (X3 + X4 + X2) ≤ 65 / 100 * (19300000001 * (w * h ^ 2)) := by
    have hs : X3 + X4 + X2 ≤ 19300000001 * (w * h ^ 2) := by linarith
    have h0 : 0 ≤ 19300000001 * (w * h ^ 2) := by positivity
    calc c * (X3 + X4 + X2) ≤ c * (19300000001 * (w * h ^ 2)) :=
          mul_le_mul_of_nonneg_left hs c0
      _ ≤ 65 / 100 * (19300000001 * (w * h ^ 2)) := mul_le_mul_of_nonneg_right c1 h0
  have e35 : (2 : ℝ) ^ 35 = 34359738368 := by norm_num
  rw [e35]
  linarith

end

#print axioms big_num
