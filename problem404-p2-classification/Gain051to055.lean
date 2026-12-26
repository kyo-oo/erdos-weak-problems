import GainKernel

/-! Exact extra exponents 51 through 55. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_051 : ∀ a, a % 2^52 = 22392 → ExactGain a 51 :=
  certify 22392 51 52
    [1, 3, 5, 6, 8, 9, 10, 11, 15, 16, 17, 24, 25, 26, 29, 30, 31, 35, 37, 38, 40, 41, 42, 47, 48]
    (by decide +kernel) (by decide +kernel)

theorem realizes_051 : Column 51 :=
  ⟨22392, by decide +kernel, class_051⟩

theorem class_052 : ∀ a, a % 2^53 = 20974 → ExactGain a 52 :=
  certify 20974 52 50
    [1, 3, 4, 5, 7, 8, 9, 13, 14, 15, 18, 19, 20, 23, 25, 26, 27, 28, 30, 31, 32, 37, 38, 39, 40, 42, 44, 47]
    (by decide +kernel) (by decide +kernel)

theorem realizes_052 : Column 52 :=
  ⟨20974, by decide +kernel, class_052⟩

theorem class_053 : ∀ a, a % 2^54 = 25490 → ExactGain a 53 :=
  certify 25490 53 54
    [1, 3, 4, 5, 10, 12, 13, 17, 18, 20, 21, 22, 23, 25, 27, 28, 30, 31, 34, 37, 41, 42, 45, 49, 50, 51, 52]
    (by decide +kernel) (by decide +kernel)

theorem realizes_053 : Column 53 :=
  ⟨25490, by decide +kernel, class_053⟩

theorem class_054 : ∀ a, a % 2^55 = 27138 → ExactGain a 54 :=
  certify 27138 54 58
    [1, 3, 4, 5, 9, 11, 12, 15, 18, 19, 20, 22, 26, 31, 32, 36, 38, 41, 43, 46, 47, 48, 51, 53, 54]
    (by decide +kernel) (by decide +kernel)

theorem realizes_054 : Column 54 :=
  ⟨27138, by decide +kernel, class_054⟩

theorem class_055 : ∀ a, a % 2^56 = 72057594037925106 → ExactGain a 55 :=
  certify 72057594037925106 55 54
    [1, 3, 6, 8, 10, 13, 17, 18, 19, 21, 23, 24, 26, 29, 30, 31, 32, 35, 37, 38, 39, 40, 41, 44, 45, 46, 47, 48, 50]
    (by decide +kernel) (by decide +kernel)

theorem realizes_055 : Column 55 :=
  ⟨72057594037925106, by decide +kernel, class_055⟩

theorem band_051 (g : Nat) (lo : 51 ≤ g) (hi : g ≤ 55) : Column g := by
  have hs : g = 51 ∨ g = 52 ∨ g = 53 ∨ g = 54 ∨ g = 55 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_051
  · exact realizes_052
  · exact realizes_053
  · exact realizes_054
  · exact realizes_055

#print axioms band_051
end Gain404
