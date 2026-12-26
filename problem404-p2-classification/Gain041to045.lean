import GainKernel

/-! Exact extra exponents 41 through 45. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_041 : ∀ a, a % 2^42 = 10838 → ExactGain a 41 :=
  certify 10838 41 42
    [1, 2, 4, 5, 8, 9, 10, 13, 16, 19, 25, 26, 27, 28, 31, 33, 37, 39]
    (by decide +kernel) (by decide +kernel)

theorem realizes_041 : Column 41 :=
  ⟨10838, by decide +kernel, class_041⟩

theorem class_042 : ∀ a, a % 2^43 = 21046 → ExactGain a 42 :=
  certify 21046 42 42
    [1, 2, 6, 8, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 26, 28, 30, 32, 37, 38, 39, 40]
    (by decide +kernel) (by decide +kernel)

theorem realizes_042 : Column 42 :=
  ⟨21046, by decide +kernel, class_042⟩

theorem class_043 : ∀ a, a % 2^44 = 10882 → ExactGain a 43 :=
  certify 10882 43 46
    [1, 3, 4, 5, 9, 10, 14, 15, 16, 19, 20, 21, 25, 26, 29, 30, 33, 34, 35, 36, 37, 41, 42]
    (by decide +kernel) (by decide +kernel)

theorem realizes_043 : Column 43 :=
  ⟨10882, by decide +kernel, class_043⟩

theorem class_044 : ∀ a, a % 2^45 = 1856 → ExactGain a 44 :=
  certify 1856 44 48
    [1, 3, 5, 8, 9, 10, 12, 13, 15, 17, 19, 20, 21, 22, 25, 26, 30, 33, 35, 36, 37, 38, 40, 41, 42, 44]
    (by decide +kernel) (by decide +kernel)

theorem realizes_044 : Column 44 :=
  ⟨1856, by decide +kernel, class_044⟩

theorem class_045 : ∀ a, a % 2^46 = 70368744174898 → ExactGain a 45 :=
  certify 70368744174898 45 46
    [1, 3, 7, 8, 11, 13, 17, 19, 20, 21, 25, 29, 31, 32, 35, 37, 38, 40]
    (by decide +kernel) (by decide +kernel)

theorem realizes_045 : Column 45 :=
  ⟨70368744174898, by decide +kernel, class_045⟩

theorem band_041 (g : Nat) (lo : 41 ≤ g) (hi : g ≤ 45) : Column g := by
  have hs : g = 41 ∨ g = 42 ∨ g = 43 ∨ g = 44 ∨ g = 45 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_041
  · exact realizes_042
  · exact realizes_043
  · exact realizes_044
  · exact realizes_045

#print axioms band_041
end Gain404
