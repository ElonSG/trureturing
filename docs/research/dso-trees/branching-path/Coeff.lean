import Higher

namespace NoLeafThirdLayer

theorem scaleChecks :
    1-2*(13/125:ℚ)=99/125 ∧
    1-(9/100:ℚ)/(99/125)=39/44 ∧
    1-2*(9/100:ℚ)/(99/125)=34/44 ∧
    (110:ℚ)*(34/44)=85 ∧ (220/3:ℚ)*(39/44)=65 ∧
    (9/100:ℚ)*110*(220/3)=726 ∧
    (9/100:ℚ)*(220/3)^2=484 ∧
    (65:ℤ)*85-726=4799 := by norm_num

theorem step9 : step (ZMod 9) ^ 18 = 1 := by decide +kernel
theorem step5 : step (ZMod 5) ^ 2 = 1 := by decide +kernel
theorem step25 : step (ZMod 25) ^ 10 = 1 := by decide +kernel
theorem step125 : step (ZMod 125) ^ 50 = 1 := by decide +kernel

theorem zero5 (n : ℕ) : loadPath (ZMod 5) n = 0 := by
  rw [reduced _ 1 n 1 (by simpa using step5) isUnit_one, Nat.mod_one]
  decide

theorem zero25 (n : ℕ) : loadPath (ZMod 25) n = 0 ↔ n%5 = 3 := by
  rw [reduced _ 5 n 1 (by simpa using step25) isUnit_one]
  have h : ∀ i : Fin 5, loadPath (ZMod 25) i = 0 ↔ i.val = 3 := by decide +kernel
  exact h ⟨n%5, Nat.mod_lt _ (by decide)⟩

theorem zero125 (n : ℕ) : loadPath (ZMod 125) n = 0 ↔ n%25 = 13 := by
  rw [reduced _ 25 n 1 (by simpa using step125) isUnit_one]
  have h : ∀ i : Fin 25, loadPath (ZMod 125) i = 0 ↔ i.val = 13 := by decide +kernel
  exact h ⟨n%25, Nat.mod_lt _ (by decide)⟩

theorem secondLayer (n : ℕ) (h5 : n%5=3) (h : loadPath (ZMod 25) n = 0 → loadPath (ZMod 125) n = 0) :
    (n+2)%25=15 := by
  have h125 := (zero125 n).mp (h ((zero25 n).mpr h5))
  omega
theorem step19 : step (ZMod 19) ^ 18 = 1 := by decide +kernel
theorem step361 : step (ZMod 361) ^ 342 = 1 := by decide +kernel

private theorem zero9Aux (i : Fin 9) : loadPath (ZMod 9) i = 0 ↔ i.val = 5 := by
  revert i
  decide +kernel

private theorem zero19Aux (i : Fin 9) : loadPath (ZMod 19) i = 0 ↔ i.val = 5 := by
  revert i
  decide +kernel

private theorem zero361Aux (i : Fin 171) : loadPath (ZMod 361) i = 0 ↔ i.val = 77 := by
  revert i
  decide +kernel

theorem zero9 (n : ℕ) : loadPath (ZMod 9) n = 0 ↔ n%9 = 5 := by
  rw [reduced _ 9 n 1 (by simpa using step9) isUnit_one]
  exact zero9Aux ⟨n%9, Nat.mod_lt _ (by decide)⟩

theorem zero19 (n : ℕ) : loadPath (ZMod 19) n = 0 ↔ n%9 = 5 := by
  rw [reduced _ 9 n 1 (by simpa using step19) isUnit_one]
  exact zero19Aux ⟨n%9, Nat.mod_lt _ (by decide)⟩

theorem zero361 (n : ℕ) : loadPath (ZMod 361) n = 0 ↔ n%171 = 77 := by
  rw [reduced _ 171 n 1 (by simpa using step361) isUnit_one]
  exact zero361Aux ⟨n%171, Nat.mod_lt _ (by decide)⟩

theorem necessityWithTernaryRoot (n : ℕ) (h : (n+2)%25=15)
    (h₃ : loadPath (ZMod 3) n = 0)
    (h₉ : loadPath (ZMod 9) n = 0)
    (h₁₉ : loadPath (ZMod 19) n = 0 → loadPath (ZMod 361) n = 0)
    (h₂₉ : loadPath (ZMod 29) n = 0 → loadPath (ZMod 841) n = 0) :
    (n+2)%123975=41290 := by
  have h3 := (zero3 n).mp h₃
  have h9 := (zero9 n).mp h₉
  have h19 := (zero361 n).mp (h₁₉ ((zero19 n).mpr h9))
  have h29 := (zero841 n).mp (h₂₉ ((zero29 n).mpr h3))
  clear h₃ h₉ h₁₉ h₂₉ h3
  have a : (n+2)%9=7 := by clear h h19 h29; omega
  have b : (n+2)%87=52 := by clear h h19 h9; omega
  have hc := chinese (n+2) h a b
  clear h h9 h29 a b
  have d : (n+2)%171=79 := by clear hc; omega
  clear h19
  omega

theorem necessity (n : ℕ) (h : (n+2)%25=15)
    (h₃ : loadPath (ZMod 3) n = 0)
    (h₂₉ : loadPath (ZMod 29) n = 0 → loadPath (ZMod 841) n = 0) :
    (n+2)%2175=2140 := by
  have h3 := (zero3 n).mp h₃
  have h29 := (zero841 n).mp (h₂₉ ((zero29 n).mpr h3))
  clear h₃ h₂₉ h3
  omega

theorem ternaryLift (n : ℕ) (h : loadPath (ZMod 9) n = 0)
    (he : loadPath (ZMod 9) n = 0 → loadPath (ZMod 27) n = 0) :
    (n+2)%27=16 := by
  have h27 := (zero27 n).mp (he h)
  omega

theorem quinaryLift (n : ℕ) (h : (n+2)%125=90)
    (he : loadPath (ZMod 625) n = 0 → loadPath (ZMod 3125) n = 0) :
    (n+2)%625=90 := by
  have h3125 := (zero3125 n).mp (he ((zero625 n).mpr (by clear he; omega)))
  clear h he
  omega
end NoLeafThirdLayer
#print axioms NoLeafThirdLayer.necessity
