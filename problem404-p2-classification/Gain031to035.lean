import GainKernel

/-! Exact extra exponents 31 through 35. Each upper bound covers
arbitrary finite increasing lists. The offsets in each application of
certify give a single lower witness for the whole progression. -/

namespace Gain404
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem class_031 : ∀ a, a % 2^32 = 3554 → ExactGain a 31 :=
  certify 3554 31 30
    [1, 3, 4, 5, 6, 7, 13, 14, 15, 16, 21, 22, 25, 26, 28]
    (by decide +kernel) (by decide +kernel)

theorem realizes_031 : Column 31 :=
  ⟨3554, by decide +kernel, class_031⟩

theorem class_032 : ∀ a, a % 2^33 = 9794 → ExactGain a 32 :=
  certify 9794 32 34
    [1, 3, 4, 5, 9, 13, 14, 16, 18, 20, 29, 30]
    (by decide +kernel) (by decide +kernel)

theorem realizes_032 : Column 32 :=
  ⟨9794, by decide +kernel, class_032⟩

theorem class_033 : ∀ a, a % 2^34 = 17179867926 → ExactGain a 33 :=
  certify 17179867926 33 34
    [1, 2, 6, 9, 13, 14, 15, 16, 21, 23, 25, 29, 33]
    (by decide +kernel) (by decide +kernel)

theorem realizes_033 : Column 33 :=
  ⟨17179867926, by decide +kernel, class_033⟩

theorem class_034 : ∀ a, a % 2^35 = 16678 → ExactGain a 34 :=
  certify 16678 34 34
    [1, 2, 4, 5, 8, 11, 13, 14, 16, 18, 20, 22, 23, 25, 29, 31]
    (by decide +kernel) (by decide +kernel)

theorem realizes_034 : Column 34 :=
  ⟨16678, by decide +kernel, class_034⟩

theorem class_035 : ∀ a, a % 2^36 = 12974 → ExactGain a 35 :=
  certify 12974 35 34
    [1, 3, 10, 11, 14, 18, 19, 20, 24, 26, 27, 28, 31]
    (by decide +kernel) (by decide +kernel)

theorem realizes_035 : Column 35 :=
  ⟨12974, by decide +kernel, class_035⟩

theorem band_031 (g : Nat) (lo : 31 ≤ g) (hi : g ≤ 35) : Column g := by
  have hs : g = 31 ∨ g = 32 ∨ g = 33 ∨ g = 34 ∨ g = 35 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl
  · exact realizes_031
  · exact realizes_032
  · exact realizes_033
  · exact realizes_034
  · exact realizes_035

#print axioms band_031
end Gain404
