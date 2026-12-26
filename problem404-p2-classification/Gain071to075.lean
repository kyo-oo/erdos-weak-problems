import GainKernel

/-! Exact extra exponents 71 through 75. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_071 : ∀ a, a % 2^72 = 13074 → ExactGain a 71 :=
  certify 13074 71 74
    [1, 3, 7, 9, 10, 13, 15, 16, 18, 20, 22, 23, 24, 27, 28, 30, 32, 33, 34, 35, 40, 41, 42, 44, 47, 49, 51, 52, 54, 55, 56, 58, 61, 62, 64, 69, 70]
    (by decide +kernel) (by decide +kernel)

theorem realizes_071 : Column 71 :=
  ⟨13074, by decide +kernel, class_071⟩

theorem class_072 : ∀ a, a % 2^73 = 14654 → ExactGain a 72 :=
  certify 14654 72 70
    [1, 3, 8, 9, 10, 14, 16, 17, 21, 23, 24, 26, 31, 32, 33, 34, 37, 38, 40, 42, 45, 48, 50, 51, 52, 54, 56, 61, 63, 65, 66]
    (by decide +kernel) (by decide +kernel)

theorem realizes_072 : Column 72 :=
  ⟨14654, by decide +kernel, class_072⟩

theorem class_073 : ∀ a, a % 2^74 = 18889465931478580850950 → ExactGain a 73 :=
  certify 18889465931478580850950 73 74
    [1, 2, 7, 8, 9, 11, 13, 14, 15, 17, 20, 21, 22, 26, 27, 28, 34, 37, 38, 39, 40, 42, 45, 47, 48, 50, 51, 52, 54, 56, 57, 58, 59, 61, 65, 69, 70, 71, 73]
    (by decide +kernel) (by decide +kernel)

theorem realizes_073 : Column 73 :=
  ⟨18889465931478580850950, by decide +kernel, class_073⟩

theorem class_074 : ∀ a, a % 2^75 = 24246 → ExactGain a 74 :=
  certify 24246 74 74
    [1, 2, 4, 5, 6, 7, 8, 10, 12, 13, 18, 20, 23, 27, 28, 30, 31, 34, 35, 38, 41, 42, 47, 49, 50, 53, 58, 59, 60, 65, 66, 69, 70, 73]
    (by decide +kernel) (by decide +kernel)

theorem realizes_074 : Column 74 :=
  ⟨24246, by decide +kernel, class_074⟩

theorem class_075 : ∀ a, a % 2^76 = 3090 → ExactGain a 75 :=
  certify 3090 75 78
    [1, 3, 6, 9, 13, 16, 17, 18, 22, 25, 26, 30, 31, 34, 35, 37, 42, 46, 47, 48, 49, 50, 52, 54, 57, 59, 62, 63, 64, 66, 68, 73, 77]
    (by decide +kernel) (by decide +kernel)

theorem realizes_075 : Column 75 :=
  ⟨3090, by decide +kernel, class_075⟩

theorem band_071 (g : Nat) (lo : 71 ≤ g) (hi : g ≤ 75) : Column g := by
  have hs : g = 71 ∨ g = 72 ∨ g = 73 ∨ g = 74 ∨ g = 75 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_071
  · exact realizes_072
  · exact realizes_073
  · exact realizes_074
  · exact realizes_075

#print axioms band_071
end Gain404
