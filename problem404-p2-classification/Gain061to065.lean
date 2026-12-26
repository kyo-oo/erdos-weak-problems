import GainKernel

/-! Exact extra exponents 61 through 65. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_061 : ∀ a, a % 2^62 = 26770 → ExactGain a 61 :=
  certify 26770 61 62
    [1, 3, 4, 5, 6, 7, 9, 10, 11, 13, 17, 19, 21, 24, 25, 26, 27, 29, 30, 31, 32, 34, 36, 37, 38, 41, 42, 43, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 60]
    (by decide +kernel) (by decide +kernel)

theorem realizes_061 : Column 61 :=
  ⟨26770, by decide +kernel, class_061⟩

theorem class_062 : ∀ a, a % 2^63 = 20504 → ExactGain a 62 :=
  certify 20504 62 64
    [1, 3, 4, 7, 8, 10, 13, 15, 19, 20, 21, 27, 29, 32, 33, 36, 39, 40, 43, 44, 45, 46, 48, 49, 51, 52, 53, 54, 55, 59, 60, 61, 62]
    (by decide +kernel) (by decide +kernel)

theorem realizes_062 : Column 62 :=
  ⟨20504, by decide +kernel, class_062⟩

theorem class_063 : ∀ a, a % 2^64 = 18446744073709549266 → ExactGain a 63 :=
  certify 18446744073709549266 63 62
    [1, 3, 7, 9, 10, 11, 13, 14, 15, 18, 21, 22, 24, 26, 33, 37, 39, 40, 41, 43, 45, 49, 50, 51, 53, 56, 57, 61]
    (by decide +kernel) (by decide +kernel)

theorem realizes_063 : Column 63 :=
  ⟨18446744073709549266, by decide +kernel, class_063⟩

theorem class_064 : ∀ a, a % 2^65 = 15506 → ExactGain a 64 :=
  certify 15506 64 66
    [1, 3, 4, 5, 8, 9, 13, 17, 21, 22, 23, 27, 31, 32, 34, 37, 38, 39, 43, 44, 47, 48, 51, 53, 54, 55, 56, 58, 61, 62]
    (by decide +kernel) (by decide +kernel)

theorem realizes_064 : Column 64 :=
  ⟨15506, by decide +kernel, class_064⟩

theorem class_065 : ∀ a, a % 2^66 = 12566 → ExactGain a 65 :=
  certify 12566 65 66
    [1, 2, 6, 9, 11, 12, 14, 15, 16, 18, 19, 21, 22, 23, 25, 27, 28, 29, 30, 34, 36, 37, 39, 41, 43, 45, 47, 52, 55, 58, 59, 60, 62, 63, 64]
    (by decide +kernel) (by decide +kernel)

theorem realizes_065 : Column 65 :=
  ⟨12566, by decide +kernel, class_065⟩

theorem band_061 (g : Nat) (lo : 61 ≤ g) (hi : g ≤ 65) : Column g := by
  have hs : g = 61 ∨ g = 62 ∨ g = 63 ∨ g = 64 ∨ g = 65 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_061
  · exact realizes_062
  · exact realizes_063
  · exact realizes_064
  · exact realizes_065

#print axioms band_061
end Gain404
