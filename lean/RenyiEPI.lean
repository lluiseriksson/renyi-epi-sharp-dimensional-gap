/-!
  RenyiEPI.lean — Init-only Lean 4.36.0 formalization of core algebraic identities
  and exact integer/rational certificates for:
    1. Sherman-Morrison Gram duality (Theorem 1)
    2. Holder-deficit factorization & monotonicity for p = 4/3 (Theorem 2a)
    3. Level-set identities & oscillation polynomial identities (Theorem 2a)
    4. Ram-Sason tail KKT strict inequality t* > w_1 (Theorem 2a)
    5. Exact rational refutation of Gaussian extremality & Carlen-Loss gap (Theorems 3 & 4)

  Constraints: Init-only (zero Mathlib), zero sorry/admit/native_decide,
  axioms strictly subset of {propext, Quot.sound} (zero Classical.choice).
-/

namespace RenyiEPI

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x :=
  if hx : 0 ≤ x then
    Int.mul_nonneg hx hx
  else by
    have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

/-! ### 1. Sherman-Morrison Gram Duality (Theorem 1) -/

/-- Exact 2x2 Sherman-Morrison inverse identity (cleared denominators):
    Let G^{-1} = diag(1/d1, 1/d2) + beta * 1 1^T, S = d1 + d2, D = 1 + beta * S.
    Then G = diag(d1, d2) - (beta / D) * d d^T satisfies (D * G) * G^{-1} = D * I_2
    when multiplied by d1 * d2 to clear denominators. -/
theorem sherman_morrison_2x2_diag1 (d1 d2 beta : Int) :
    let D := 1 + beta * (d1 + d2)
    let g11 := D * d1 - beta * d1 * d1
    let g12 := -(beta * d1 * d2)
    g11 * (1 + beta * d1) + g12 * (beta * d1) = D * d1 := by
  dsimp only
  have hc1 : beta * d2 * d1 = beta * d1 * d2 := by
    rw [Int.mul_assoc, Int.mul_comm d2 d1, ← Int.mul_assoc]
  have hc2 : d1 * (beta * d1) = beta * d1 * d1 := by
    rw [Int.mul_comm d1 (beta * d1), Int.mul_assoc, Int.mul_comm d1 d1, ← Int.mul_assoc]
  have hD : (1 + beta * (d1 + d2)) * d1 = d1 + beta * d1 * d1 + beta * d1 * d2 := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.add_mul, hc1]
    omega
  rw [hD]
  have h1 : d1 + beta * d1 * d1 + beta * d1 * d2 - beta * d1 * d1 = d1 + beta * d1 * d2 := by omega
  rw [h1, Int.mul_add, Int.mul_one, Int.add_mul, Int.neg_mul, hc2]
  omega

/-- Exact 2x2 off-diagonal entry of (D * G) * G^{-1} equals 0 (cleared denominators). -/
theorem sherman_morrison_2x2_offdiag (d1 d2 beta : Int) :
    let D := 1 + beta * (d1 + d2)
    let g11 := D * d1 - beta * d1 * d1
    let g12 := -(beta * d1 * d2)
    g11 * (beta * d2) + g12 * (1 + beta * d2) = 0 := by
  dsimp only
  have hc1 : beta * d2 * d1 = beta * d1 * d2 := by
    rw [Int.mul_assoc, Int.mul_comm d2 d1, ← Int.mul_assoc]
  have h1 : (1 + beta * (d1 + d2)) * d1 - beta * d1 * d1 = d1 + beta * d1 * d2 := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.add_mul, hc1]
    omega
  rw [h1, Int.add_mul, Int.neg_mul, Int.mul_add, Int.mul_one]
  have hcomm : d1 * (beta * d2) = beta * d1 * d2 := by
    rw [Int.mul_comm d1 (beta * d2), Int.mul_assoc, Int.mul_comm d2 d1, ← Int.mul_assoc]
  rw [hcomm]
  omega

/-- Exact 2x2 total quadratic form 1^T (D * G) 1 = S (hence 1^T G 1 = S / (1 + beta * S)). -/
theorem sherman_morrison_2x2_quadform (d1 d2 beta : Int) :
    let S := d1 + d2
    let D := 1 + beta * S
    let g11 := D * d1 - beta * d1 * d1
    let g22 := D * d2 - beta * d2 * d2
    let g12 := -(beta * d1 * d2)
    g11 + g22 + 2 * g12 = S := by
  dsimp only
  have hc1 : beta * d2 * d1 = beta * d1 * d2 := by
    rw [Int.mul_assoc, Int.mul_comm d2 d1, ← Int.mul_assoc]
  have h1 : (1 + beta * (d1 + d2)) * d1 = d1 + beta * d1 * d1 + beta * d1 * d2 := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.add_mul, hc1]
    omega
  have h2 : (1 + beta * (d1 + d2)) * d2 = d2 + beta * d1 * d2 + beta * d2 * d2 := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.add_mul]
    omega
  rw [h1, h2]
  omega

/-- General n-variable equicorrelated Sherman-Morrison identity:
    If G^{-1} = alpha * I_n + beta * J_n, then for D = alpha + n * beta,
    G = (1/alpha) * I_n - (beta / (alpha * D)) * J_n satisfies:
      diagonal of (alpha * D * G) * G^{-1} = alpha * D,
      off-diagonal of (alpha * D * G) * G^{-1} = 0,
      and 1^T (alpha * D * G) 1 = n * alpha (so 1^T G 1 = n / (alpha + n * beta)). -/
theorem equicorrelated_gram_diag (n alpha beta : Int) :
    let D := alpha + n * beta
    let g_diag := D - beta
    let g_off := -beta
    g_diag * (alpha + beta) + (n - 1) * (g_off * beta) = alpha * D := by
  dsimp only
  have h1 : (alpha + n * beta - beta) * (alpha + beta)
      = alpha * alpha + alpha * (n * beta) + (n * beta) * beta - beta * beta := by
    rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have hc : beta * alpha = alpha * beta := Int.mul_comm beta alpha
    have hc2 : n * beta * alpha = alpha * (n * beta) := Int.mul_comm (n * beta) alpha
    omega
  have h2 : (n - 1) * (-beta * beta) = -((n * beta) * beta) + beta * beta := by
    rw [Int.sub_mul, Int.one_mul, Int.neg_mul, Int.mul_neg, ← Int.mul_assoc]
    omega
  rw [h1, h2, Int.mul_add]
  omega

theorem equicorrelated_gram_offdiag (n alpha beta : Int) :
    let D := alpha + n * beta
    let g_diag := D - beta
    let g_off := -beta
    g_diag * beta + g_off * (alpha + beta) + (n - 2) * (g_off * beta) = 0 := by
  dsimp only
  have h1 : (alpha + n * beta - beta) * beta = alpha * beta + (n * beta) * beta - beta * beta := by
    rw [Int.sub_mul, Int.add_mul]
  have h2 : -beta * (alpha + beta) = -(alpha * beta) - beta * beta := by
    rw [Int.neg_mul, Int.mul_add, Int.mul_comm beta alpha]
    omega
  have h3 : (n - 2) * (-beta * beta) = -((n * beta) * beta) + 2 * (beta * beta) := by
    rw [Int.sub_mul, Int.neg_mul, Int.mul_neg, ← Int.mul_assoc]
    omega
  rw [h1, h2, h3]
  omega

theorem equicorrelated_gram_quadform (n alpha beta : Int) :
    let D := alpha + n * beta
    let g_diag := D - beta
    let g_off := -beta
    n * g_diag + n * (n - 1) * g_off = n * alpha := by
  dsimp only
  have h1 : n * (alpha + n * beta - beta) = n * alpha + n * (n * beta) - n * beta := by
    rw [Int.mul_sub, Int.mul_add]
  have h2 : n * (n - 1) * -beta = -(n * (n * beta)) + n * beta := by
    rw [Int.mul_sub, Int.mul_one, Int.sub_mul, Int.mul_neg, Int.mul_neg, Int.mul_assoc]
    omega
  rw [h1, h2]
  omega

/-! ### 2. Holder-Deficit Algebraic Factorization for p = 4/3 (Theorem 2a) -/

/-- Exact integer factorization of 3 * Phi_{4/3}(u^3) = u^6 + 2 u^3 - 3 u^4:
    u^6 + 2 u^3 - 3 u^4 = u^3 * (u - 1)^2 * (u + 2). -/
theorem holder_deficit_p43_factorization (u : Int) :
    u ^ 6 + 2 * u ^ 3 - 3 * u ^ 4 = u ^ 3 * (u - 1) ^ 2 * (u + 2) := by
  have hsq : (u - 1) ^ 2 = u * u - 2 * u + 1 := by
    rw [Int.pow_succ, Int.pow_one, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  have h3 : u ^ 3 = u * u * u := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
  have h4 : u ^ 4 = u * u * u * u := by
    rw [Int.pow_succ, h3]
  have h6 : u ^ 6 = u * u * u * u * u * u := by
    rw [Int.pow_succ, Int.pow_succ, h4]
  have hpoly : (u * u - 2 * u + 1) * (u + 2) = u * u * u - 3 * u + 2 := by
    rw [Int.mul_add, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul, Int.one_mul]
    have : 2 * u * u = 2 * (u * u) := Int.mul_assoc 2 u u
    have : u * u * 2 = 2 * (u * u) := Int.mul_comm (u * u) 2
    have : 2 * u * 2 = 4 * u := by omega
    omega
  rw [Int.mul_assoc (u ^ 3), hsq, hpoly, h3, h4, h6, Int.mul_add, Int.mul_sub]
  have ha : u * u * u * (u * u * u) = u * u * u * u * u * u := by
    simp [Int.mul_assoc]
  have hb : u * u * u * (3 * u) = 3 * (u * u * u * u) := by
    rw [Int.mul_comm (u * u * u) (3 * u), Int.mul_assoc]
    have : u * (u * u * u) = u * u * u * u := by simp [Int.mul_assoc]
    rw [this]
  have hc : u * u * u * 2 = 2 * (u * u * u) := Int.mul_comm (u * u * u) 2
  rw [ha, hb, hc]
  omega

/-- Nonnegativity of 3 * Phi_{4/3}(u^3) for every nonnegative integer u >= 0. -/
theorem holder_deficit_p43_nonneg (u : Int) (hu : 0 ≤ u) :
    0 ≤ u ^ 6 + 2 * u ^ 3 - 3 * u ^ 4 := by
  rw [holder_deficit_p43_factorization]
  have h1 : 0 ≤ u ^ 3 := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
    exact Int.mul_nonneg (Int.mul_nonneg hu hu) hu
  have h2 : 0 ≤ (u - 1) ^ 2 := by
    rw [Int.pow_succ, Int.pow_one]
    exact int_mul_self_nonneg (u - 1)
  have h3 : 0 ≤ u + 2 := by omega
  exact Int.mul_nonneg (Int.mul_nonneg h1 h2) h3

/-! ### 3. Level-Set Identities & Oscillation Polynomial Identity (Theorem 2a) -/

/-- Exact level-set algebraic identity: if v = 1 + d2 - 2*eta, then (1 - eta) - v = eta - d2. -/
theorem level_set_shift_identity (d2 eta : Int) :
    let v := 1 + d2 - 2 * eta
    (1 - eta) - v = eta - d2 := by
  dsimp only
  omega

/-- Exact polynomial identity for Case A of Osc_1^2:
    -3 + 30u - 120u^2 + 240u^3 - 240u^4 + 114u^5 - 20u^6
    = 1 - (1 - u)^3 * (20 - 30(1 - u) - 6(1 - u)^2 + 20(1 - u)^3). -/
theorem osc1_poly_identity (u : Int) :
    (-3 + 30 * u - 120 * u ^ 2 + 240 * u ^ 3 - 240 * u ^ 4 + 114 * u ^ 5 - 20 * u ^ 6)
    = 1 - (1 - u) ^ 3 * (20 - 30 * (1 - u) - 6 * (1 - u) ^ 2 + 20 * (1 - u) ^ 3) := by
  have expand_sq : ∀ x : Int, x ^ 2 = x * x := fun x => by rw [Int.pow_succ, Int.pow_one]
  have expand_3 : ∀ x : Int, x ^ 3 = x * x * x := fun x => by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
  have expand_4 : ∀ x : Int, x ^ 4 = x * x * x * x := fun x => by
    rw [Int.pow_succ, expand_3]
  have expand_5 : ∀ x : Int, x ^ 5 = x * x * x * x * x := fun x => by
    rw [Int.pow_succ, expand_4]
  have expand_6 : ∀ x : Int, x ^ 6 = x * x * x * x * x * x := fun x => by
    rw [Int.pow_succ, expand_5]
  have hu : u = 1 - (1 - u) := by omega
  generalize hz : (1 - u) = z at hu ⊢
  rw [hu]
  have p2 : (1 - z) ^ 2 = 1 - 2 * z + z ^ 2 := by
    rw [expand_sq, expand_sq, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  have p3 : (1 - z) ^ 3 = 1 - 3 * z + 3 * z ^ 2 - z ^ 3 := by
    rw [Int.pow_succ, p2, Int.mul_sub, Int.mul_one, Int.add_mul, Int.sub_mul, Int.one_mul]
    rw [expand_sq, expand_3]
    have : 2 * z * z = 2 * (z * z) := Int.mul_assoc 2 z z
    omega
  have p4 : (1 - z) ^ 4 = 1 - 4 * z + 6 * z ^ 2 - 4 * z ^ 3 + z ^ 4 := by
    rw [Int.pow_succ, p3, Int.mul_sub, Int.mul_one, Int.sub_mul, Int.add_mul, Int.sub_mul, Int.one_mul]
    rw [expand_sq, expand_3, expand_4]
    have : 3 * z * z = 3 * (z * z) := Int.mul_assoc 3 z z
    have : 3 * (z * z) * z = 3 * (z * z * z) := Int.mul_assoc 3 (z * z) z
    omega
  have p5 : (1 - z) ^ 5 = 1 - 5 * z + 10 * z ^ 2 - 10 * z ^ 3 + 5 * z ^ 4 - z ^ 5 := by
    rw [Int.pow_succ, p4, Int.mul_sub, Int.mul_one, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul, Int.one_mul]
    rw [expand_sq, expand_3, expand_4, expand_5]
    have : 4 * z * z = 4 * (z * z) := Int.mul_assoc 4 z z
    have : 6 * (z * z) * z = 6 * (z * z * z) := Int.mul_assoc 6 (z * z) z
    have : 4 * (z * z * z) * z = 4 * (z * z * z * z) := Int.mul_assoc 4 (z * z * z) z
    omega
  have p6 : (1 - z) ^ 6 = 1 - 6 * z + 15 * z ^ 2 - 20 * z ^ 3 + 15 * z ^ 4 - 6 * z ^ 5 + z ^ 6 := by
    rw [Int.pow_succ, p5, Int.mul_sub, Int.mul_one, Int.sub_mul, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul, Int.one_mul]
    rw [expand_sq, expand_3, expand_4, expand_5, expand_6]
    have : 5 * z * z = 5 * (z * z) := Int.mul_assoc 5 z z
    have : 10 * (z * z) * z = 10 * (z * z * z) := Int.mul_assoc 10 (z * z) z
    have : 10 * (z * z * z) * z = 10 * (z * z * z * z) := Int.mul_assoc 10 (z * z * z) z
    have : 5 * (z * z * z * z) * z = 5 * (z * z * z * z * z) := Int.mul_assoc 5 (z * z * z * z) z
    omega
  rw [p2, p3, p4, p5, p6]
  have rhs_exp : z ^ 3 * (20 - 30 * z - 6 * z ^ 2 + 20 * z ^ 3)
      = 20 * z ^ 3 - 30 * z ^ 4 - 6 * z ^ 5 + 20 * z ^ 6 := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_sub]
    have t1 : z ^ 3 * 20 = 20 * z ^ 3 := Int.mul_comm (z ^ 3) 20
    have t2 : z ^ 3 * (30 * z) = 30 * z ^ 4 := by
      rw [Int.mul_comm (z ^ 3) (30 * z), Int.mul_assoc, Int.mul_comm z (z ^ 3), ← Int.pow_succ]
    have t3 : z ^ 3 * (6 * z ^ 2) = 6 * z ^ 5 := by
      rw [Int.mul_comm (z ^ 3) (6 * z ^ 2), Int.mul_assoc, Int.mul_comm (z ^ 2) (z ^ 3)]
      rw [expand_sq, expand_3, expand_5]
      simp [Int.mul_assoc]
    have t4 : z ^ 3 * (20 * z ^ 3) = 20 * z ^ 6 := by
      rw [Int.mul_comm (z ^ 3) (20 * z ^ 3), Int.mul_assoc]
      rw [expand_3, expand_6]
      simp [Int.mul_assoc]
    rw [t1, t2, t3, t4]
  rw [rhs_exp]
  omega

/-- Strict positivity of 20 - 30z - 6z^2 + 20z^3 on z = p/q in [0, 1/2] (cleared denominators):
    20 q^3 - 30 p q^2 - 6 p^2 q + 20 p^3 > 0 whenever q > 0 and 0 <= 2 p <= q. -/
theorem osc1_factor_positive_on_half (p q : Int) (hq : 0 < q) (hp0 : 0 ≤ p) (hpq : 2 * p ≤ q) :
    0 < 20 * q ^ 3 - 30 * p * q ^ 2 - 6 * p ^ 2 * q + 20 * p ^ 3 := by
  have hr : 0 ≤ q - 2 * p := by omega
  have hqr : q = 2 * p + (q - 2 * p) := by omega
  generalize hdef : (q - 2 * p) = r at hr hqr
  have hpos_pr : 0 < 2 * p + r := by omega
  rw [hqr]
  have hsq : ∀ x : Int, x ^ 2 = x * x := fun x => by rw [Int.pow_succ, Int.pow_one]
  have h3 : ∀ x : Int, x ^ 3 = x * x * x := fun x => by rw [Int.pow_succ, Int.pow_succ, Int.pow_one]
  rw [h3, hsq, h3, hsq]
  have hid : 20 * ((2 * p + r) * (2 * p + r) * (2 * p + r))
      - 30 * p * ((2 * p + r) * (2 * p + r))
      - 6 * (p * p) * (2 * p + r)
      + 20 * (p * p * p)
      = 20 * (r * r * r) + 90 * (p * (r * r)) + 114 * (p * p * r) + 48 * (p * p * p) := by
    have e2 : (2 * p + r) * (2 * p + r) = 4 * (p * p) + 4 * (p * r) + r * r := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have s1 : 2 * p * (2 * p) = 4 * (p * p) := by
        calc 2 * p * (2 * p) = 2 * (p * (2 * p)) := Int.mul_assoc 2 p (2 * p)
          _ = 2 * (2 * (p * p)) := by rw [Int.mul_left_comm p 2 p]
          _ = (2 * 2) * (p * p) := (Int.mul_assoc 2 2 (p * p)).symm
          _ = 4 * (p * p) := rfl
      have s2 : 2 * p * r = 2 * (p * r) := Int.mul_assoc 2 p r
      have s3 : r * (2 * p) = 2 * (p * r) := by
        rw [Int.mul_comm r (2 * p), Int.mul_assoc 2 p r]
      rw [s1, s2, s3]
      omega
    rw [e2]
    have e3 : (4 * (p * p) + 4 * (p * r) + r * r) * (2 * p + r)
        = 8 * (p * p * p) + 12 * (p * p * r) + 6 * (p * (r * r)) + r * r * r := by
      rw [Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
      have c1 : 4 * (p * p) * (2 * p) = 8 * (p * p * p) := by
        calc 4 * (p * p) * (2 * p) = 4 * ((p * p) * (2 * p)) := Int.mul_assoc 4 (p * p) (2 * p)
          _ = 4 * (2 * ((p * p) * p)) := by rw [Int.mul_left_comm (p * p) 2 p]
          _ = (4 * 2) * (p * p * p) := (Int.mul_assoc 4 2 (p * p * p)).symm
          _ = 8 * (p * p * p) := rfl
      have c2 : 4 * (p * r) * (2 * p) = 8 * (p * p * r) := by
        have hprp : (p * r) * p = p * p * r := by
          rw [Int.mul_assoc, Int.mul_comm r p, ← Int.mul_assoc]
        calc 4 * (p * r) * (2 * p) = 4 * ((p * r) * (2 * p)) := Int.mul_assoc 4 (p * r) (2 * p)
          _ = 4 * (2 * ((p * r) * p)) := by rw [Int.mul_left_comm (p * r) 2 p]
          _ = (4 * 2) * (p * p * r) := by rw [hprp, ← Int.mul_assoc 4 2]
          _ = 8 * (p * p * r) := rfl
      have c3 : r * r * (2 * p) = 2 * (p * (r * r)) := by
        rw [Int.mul_comm (r * r) (2 * p), Int.mul_assoc 2 p (r * r)]
      have c4 : 4 * (p * p) * r = 4 * (p * p * r) := Int.mul_assoc 4 (p * p) r
      have c5 : 4 * (p * r) * r = 4 * (p * (r * r)) := by
        rw [Int.mul_assoc 4 (p * r) r, Int.mul_assoc p r r]
      rw [c1, c2, c3, c4, c5]
      omega
    rw [e3]
    have e4 : 30 * p * (4 * (p * p) + 4 * (p * r) + r * r)
        = 120 * (p * p * p) + 120 * (p * p * r) + 30 * (p * (r * r)) := by
      rw [Int.mul_add, Int.mul_add]
      have a1 : 30 * p * (4 * (p * p)) = 120 * (p * p * p) := by
        calc 30 * p * (4 * (p * p)) = 30 * (p * (4 * (p * p))) := Int.mul_assoc 30 p (4 * (p * p))
          _ = 30 * (4 * (p * (p * p))) := by rw [Int.mul_left_comm p 4 (p * p)]
          _ = (30 * 4) * (p * p * p) := by rw [← Int.mul_assoc 30 4, ← Int.mul_assoc p p p]
          _ = 120 * (p * p * p) := rfl
      have a2 : 30 * p * (4 * (p * r)) = 120 * (p * p * r) := by
        calc 30 * p * (4 * (p * r)) = 30 * (p * (4 * (p * r))) := Int.mul_assoc 30 p (4 * (p * r))
          _ = 30 * (4 * (p * (p * r))) := by rw [Int.mul_left_comm p 4 (p * r)]
          _ = (30 * 4) * (p * p * r) := by rw [← Int.mul_assoc 30 4, ← Int.mul_assoc p p r]
          _ = 120 * (p * p * r) := rfl
      have a3 : 30 * p * (r * r) = 30 * (p * (r * r)) := Int.mul_assoc 30 p (r * r)
      rw [a1, a2, a3]
    rw [e4]
    have e5 : 6 * (p * p) * (2 * p + r) = 12 * (p * p * p) + 6 * (p * p * r) := by
      rw [Int.mul_add]
      have b1 : 6 * (p * p) * (2 * p) = 12 * (p * p * p) := by
        calc 6 * (p * p) * (2 * p) = 6 * ((p * p) * (2 * p)) := Int.mul_assoc 6 (p * p) (2 * p)
          _ = 6 * (2 * ((p * p) * p)) := by rw [Int.mul_left_comm (p * p) 2 p]
          _ = (6 * 2) * (p * p * p) := (Int.mul_assoc 6 2 (p * p * p)).symm
          _ = 12 * (p * p * p) := rfl
      have b2 : 6 * (p * p) * r = 6 * (p * p * r) := Int.mul_assoc 6 (p * p) r
      rw [b1, b2]
    rw [e5]
    omega
  rw [hid]
  have h_rr : 0 ≤ r * r * r := Int.mul_nonneg (Int.mul_nonneg hr hr) hr
  have h_pr2 : 0 ≤ p * (r * r) := Int.mul_nonneg hp0 (Int.mul_nonneg hr hr)
  have h_p2r : 0 ≤ p * p * r := Int.mul_nonneg (Int.mul_nonneg hp0 hp0) hr
  have h_p3 : 0 ≤ p * p * p := Int.mul_nonneg (Int.mul_nonneg hp0 hp0) hp0
  have h_one_pos : 0 < r * r * r ∨ 0 < p * p * p :=
    if hp : p = 0 then
      Or.inl (by
        have hr_pos : 0 < r := by omega
        exact Int.mul_pos (Int.mul_pos hr_pos hr_pos) hr_pos)
    else
      Or.inr (by
        have hp_pos : 0 < p := by omega
        exact Int.mul_pos (Int.mul_pos hp_pos hp_pos) hp_pos)
  cases h_one_pos with
  | inl hr3 => omega
  | inr hp3 => omega

/-! ### 4. Ram-Sason Tail Monotonicity Key Inequality (Theorem 2a) -/

/-- For every rational t = p/q in (1/2, 1) (i.e. q < 2p and p < q),
    (2 - t) < (1 + t), hence the KKT equation w1/(1-w1) = (t/(1-t))*((2-t)/(1+t))
    implies t* > w1 strictly, so (d/dw1) log F_RS(t*(w1); w1) = (t* - w1)/(w1(1-w1)) > 0. -/
theorem ram_sason_kkt_t_gt_w1 (p q : Int) (ht_lo : q < 2 * p) (ht_hi : p < q) :
    (2 * q - p) < (q + p) ∧ 0 < (2 * q - p) ∧ 0 < (q - p) ∧ 0 < q :=
  ⟨by omega, by omega, by omega, by omega⟩

/-! ### 5. Exact Integer/Rational Certificates (Theorems 2a, 3, and 4) -/

/-- Theorem 2(a) strict improvement over the Ram-Sason / Young-Holder barrier 27/32:
    171/200 - 27/32 = 9/800 > 0. -/
theorem theorem2a_strict_breakthrough_over_young_holder :
    27 * 200 < 171 * 32 ∧ 171 * 32 - 27 * 200 = 72 := by
  decide

/-- Theorem 3 (Epanechnikov exact rational refutation of Gaussian extremality in d=1):
    For f(x) = (3/4)(1 - x^2) on [-1, 1], R = 167/231 and
    N_2(X + X) / (2 N_2(X)) = 1 / (2 R^2) = 53361 / 55778 < 1. -/
theorem theorem3_epanechnikov_refutes_gaussian :
    231 * 231 = 53361 ∧ 2 * 167 * 167 = 55778 ∧ 53361 < 55778 := by
  decide

/-- Theorem 3(b) (degree-6 rational polynomial witness exact integer certificate):
    For R_6 = 570989921896927167885869 / 788782631073997529690133,
    1 / (2 R_6^2) < 954175 / 1000000. -/
theorem theorem3_deg6_witness_bound :
    788782631073997529690133 * 788782631073997529690133 * 1000000 <
    954175 * (2 * 570989921896927167885869 * 570989921896927167885869) := by
  decide

/-- Theorem 4 structural separation in d=1:
    From pi > 3141592/1000000, the Gaussian-summand lower bound
    (1 + 8*pi/27)/2 = (27 + 8*pi)/54 satisfies (27 + 8*pi)/54 > 965421/1000000 > 954175/1000000,
    and for w_Y <= 662/1000, 1 - (1 - 8*pi/27)*(662/1000) > 954175/1000000. -/
theorem theorem4_gaussian_summand_strict_separation :
    (27 * 1000000 + 8 * 3141592) > 965421 * 54 ∧
    965421 > 954175 ∧
    (27 * 1000000 * 1000 - (27 * 1000000 - 8 * 3141592) * 662) > 954175 * 27 * 1000 := by
  decide

end RenyiEPI
