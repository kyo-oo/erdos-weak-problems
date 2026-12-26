import GainKernel

/-! Exact extra exponents 46 through 50. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_046 : ∀ a, a % 2^47 = 23632 → ExactGain a 46 :=
  certify 23632 46 48
    [1, 3, 4, 6, 7, 8, 9, 10, 12, 16, 17, 18, 22, 27, 30, 32, 33, 34, 37, 38, 40, 41, 44]
    (by decide +kernel) (by decide +kernel)

theorem realizes_046 : Column 46 :=
  ⟨23632, by decide +kernel, class_046⟩

theorem class_047 : ∀ a, a % 2^48 = 1394 → ExactGain a 47 :=
  certify 1394 47 46
    [1, 3, 6, 8, 10, 12, 13, 17, 18, 19, 20, 22, 23, 26, 30, 31, 32, 34, 36, 37, 38, 39, 40, 42, 43]
    (by decide +kernel) (by decide +kernel)

theorem realizes_047 : Column 47 :=
  ⟨1394, by decide +kernel, class_047⟩

theorem class_048 : ∀ a, a % 2^49 = 4050 → ExactGain a 48 :=
  certify 4050 48 46
    [1, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 16, 17, 18, 20, 25, 29, 30, 31, 32, 37, 38, 43]
    (by decide +kernel) (by decide +kernel)

theorem realizes_048 : Column 48 :=
  ⟨4050, by decide +kernel, class_048⟩

theorem class_049 : ∀ a, a % 2^50 = 1125899906841382 → ExactGain a 49 :=
  certify 1125899906841382 49 50
    [1, 2, 4, 5, 8, 10, 12, 13, 14, 18, 20, 24, 27, 28, 33, 34, 35, 36, 40, 41, 45, 47]
    (by decide +kernel) (by decide +kernel)

theorem realizes_049 : Column 49 :=
  ⟨1125899906841382, by decide +kernel, class_049⟩

theorem class_050 : ∀ a, a % 2^51 = 17974 → ExactGain a 50 :=
  certify 17974 50 50
    [1, 2, 6, 8, 10, 12, 15, 18, 19, 20, 22, 23, 25, 26, 27, 28, 33, 36, 37, 38, 40, 41, 45, 46]
    (by decide +kernel) (by decide +kernel)

theorem realizes_050 : Column 50 :=
  ⟨17974, by decide +kernel, class_050⟩

theorem band_046 (g : Nat) (lo : 46 ≤ g) (hi : g ≤ 50) : Column g := by
  have hs : g = 46 ∨ g = 47 ∨ g = 48 ∨ g = 49 ∨ g = 50 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_046
  · exact realizes_047
  · exact realizes_048
  · exact realizes_049
  · exact realizes_050

#print axioms band_046
end Gain404
