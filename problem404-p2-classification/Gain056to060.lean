import GainKernel

/-! Exact extra exponents 56 through 60. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_056 : ∀ a, a % 2^57 = 25094 → ExactGain a 56 :=
  certify 25094 56 58
    [1, 2, 4, 5, 9, 10, 12, 15, 20, 21, 23, 25, 27, 29, 30, 32, 36, 38, 39, 40, 41, 45, 49, 50, 53, 55, 56]
    (by decide +kernel) (by decide +kernel)

theorem realizes_056 : Column 56 :=
  ⟨25094, by decide +kernel, class_056⟩

theorem class_057 : ∀ a, a % 2^58 = 5714 → ExactGain a 57 :=
  certify 5714 57 58
    [1, 3, 4, 5, 8, 9, 11, 13, 15, 17, 20, 21, 24, 25, 28, 34, 37, 38, 40, 44, 46, 47, 48, 50, 51, 52, 54]
    (by decide +kernel) (by decide +kernel)

theorem realizes_057 : Column 57 :=
  ⟨5714, by decide +kernel, class_057⟩

theorem class_058 : ∀ a, a % 2^59 = 6838 → ExactGain a 58 :=
  certify 6838 58 58
    [1, 2, 7, 9, 10, 13, 14, 17, 18, 21, 22, 25, 27, 28, 30, 31, 32, 34, 37, 39, 42, 43, 44, 47, 48, 53]
    (by decide +kernel) (by decide +kernel)

theorem realizes_058 : Column 58 :=
  ⟨6838, by decide +kernel, class_058⟩

theorem class_059 : ∀ a, a % 2^60 = 10946 → ExactGain a 59 :=
  certify 10946 59 62
    [1, 3, 4, 5, 9, 10, 11, 13, 14, 15, 16, 21, 23, 24, 25, 29, 33, 34, 35, 36, 37, 39, 41, 42, 43, 44, 45, 49, 50, 52, 57]
    (by decide +kernel) (by decide +kernel)

theorem realizes_059 : Column 59 :=
  ⟨10946, by decide +kernel, class_059⟩

theorem class_060 : ∀ a, a % 2^61 = 7382 → ExactGain a 60 :=
  certify 7382 60 58
    [1, 2, 7, 8, 11, 13, 17, 18, 20, 26, 27, 28, 30, 31, 32, 34, 35, 40, 45, 46, 50, 51, 52, 54, 56]
    (by decide +kernel) (by decide +kernel)

theorem realizes_060 : Column 60 :=
  ⟨7382, by decide +kernel, class_060⟩

theorem band_056 (g : Nat) (lo : 56 ≤ g) (hi : g ≤ 60) : Column g := by
  have hs : g = 56 ∨ g = 57 ∨ g = 58 ∨ g = 59 ∨ g = 60 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_056
  · exact realizes_057
  · exact realizes_058
  · exact realizes_059
  · exact realizes_060

#print axioms band_056
end Gain404
