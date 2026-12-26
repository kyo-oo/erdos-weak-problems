import Power
/- Uses the checked balanced factorial products from problem727-factorial-square.
Adjacent intervals are (a,b], with a at least 1 and b below the prime. -/
namespace Twelve1056
open Deep727
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536
abbrev P : Nat := 778699

def Segment (a b r : Nat) := ∃ u, fact a*u=fact b ∧ u%P=r

theorem piece (a b r : Nat) (h : a≤b) (h' : b≤a+16384)
    (he : pieces 9 a b%P=r) : Segment a b r :=
  ⟨_,piece_ok 9 a b h h',he⟩

theorem join {a b c r s t : Nat} (h : Segment a b r) (g : Segment b c s)
    (he : (r*s)%P=t) : Segment a c t := by
  obtain ⟨u,hu,hr⟩ := h
  obtain ⟨v,hv,hs⟩ := g
  exact ⟨u*v,by rw [← Nat.mul_assoc,hu,hv],by rw [Nat.mul_mod,hr,hs,he]⟩

theorem prime : 2 ≤ P ∧ ∀ d, 2 ≤ d → d*d ≤ P → P%d≠0 := by
  have ht : ∀ i < 882, P%(i+2)≠0 := by decide +kernel
  refine ⟨by decide,fun d hd he => ?_⟩
  have hb : d < 884 := by
    by_cases e : 884 ≤ d
    · have := Nat.mul_le_mul e e; unfold P at he; omega
    · omega
  have h := ht (d-2) (by omega)
  rw [Nat.sub_add_cancel hd] at h
  exact h

private theorem piece_0_0 : Segment 9080 25464 13496 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem piece_0_1 : Segment 25464 41848 71922 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_0_1 : Segment 9080 41848 400358 := join piece_0_0 piece_0_1 (by decide)
private theorem piece_0_2 : Segment 41848 58232 181284 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_0_2 : Segment 9080 58232 638076 := join j_0_1 piece_0_2 (by decide)
private theorem piece_0_3 : Segment 58232 74616 220491 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_0_3 : Segment 9080 74616 130889 := join j_0_2 piece_0_3 (by decide)
private theorem piece_0_4 : Segment 74616 91000 359220 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_0_4 : Segment 9080 91000 100960 := join j_0_3 piece_0_4 (by decide)
private theorem piece_0_5 : Segment 91000 107384 81267 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_0_5 : Segment 9080 107384 343656 := join j_0_4 piece_0_5 (by decide)
private theorem piece_0_6 : Segment 107384 123768 429958 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_0_6 : Segment 9080 123768 289897 := join j_0_5 piece_0_6 (by decide)
private theorem piece_0_7 : Segment 123768 137131 402212 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_0_7 : Segment 9080 137131 1 := join j_0_6 piece_0_7 (by decide)
private theorem piece_1_0 : Segment 137131 153515 17981 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem piece_1_1 : Segment 153515 163149 630893 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_1_1 : Segment 137131 163149 1 := join piece_1_0 piece_1_1 (by decide)
private theorem piece_2_0 : Segment 163149 179533 752847 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem piece_2_1 : Segment 179533 195917 590298 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_2_1 : Segment 163149 195917 559106 := join piece_2_0 piece_2_1 (by decide)
private theorem piece_2_2 : Segment 195917 212301 459022 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_2_2 : Segment 163149 212301 674009 := join j_2_1 piece_2_2 (by decide)
private theorem piece_2_3 : Segment 212301 228685 340517 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_2_3 : Segment 163149 228685 115490 := join j_2_2 piece_2_3 (by decide)
private theorem piece_2_4 : Segment 228685 240819 487764 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_2_4 : Segment 163149 240819 1 := join j_2_3 piece_2_4 (by decide)
private theorem piece_3_0 : Segment 240819 257203 51687 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem piece_3_1 : Segment 257203 273587 504129 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_3_1 : Segment 240819 273587 89685 := join piece_3_0 piece_3_1 (by decide)
private theorem piece_3_2 : Segment 273587 289971 335800 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_3_2 : Segment 240819 289971 39175 := join j_3_1 piece_3_2 (by decide)
private theorem piece_3_3 : Segment 289971 306355 547691 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_3_3 : Segment 240819 306355 301378 := join j_3_2 piece_3_3 (by decide)
private theorem piece_3_4 : Segment 306355 322739 737842 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_3_4 : Segment 240819 322739 166341 := join j_3_3 piece_3_4 (by decide)
private theorem piece_3_5 : Segment 322739 339123 536140 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_3_5 : Segment 240819 339123 3367 := join j_3_4 piece_3_5 (by decide)
private theorem piece_3_6 : Segment 339123 355507 627031 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_3_6 : Segment 240819 355507 160388 := join j_3_5 piece_3_6 (by decide)
private theorem piece_3_7 : Segment 355507 371891 67191 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_3_7 : Segment 240819 371891 214647 := join j_3_6 piece_3_7 (by decide)
private theorem piece_3_8 : Segment 371891 382404 94334 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_3_8 : Segment 240819 382404 1 := join j_3_7 piece_3_8 (by decide)
private theorem piece_4_0 : Segment 382404 398788 131958 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem piece_4_1 : Segment 398788 415172 265027 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_4_1 : Segment 382404 415172 282077 := join piece_4_0 piece_4_1 (by decide)
private theorem piece_4_2 : Segment 415172 431556 739274 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_4_2 : Segment 382404 431556 493393 := join j_4_1 piece_4_2 (by decide)
private theorem piece_4_3 : Segment 431556 447940 410024 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_4_3 : Segment 382404 447940 86028 := join j_4_2 piece_4_3 (by decide)
private theorem piece_4_4 : Segment 447940 464324 71096 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_4_4 : Segment 382404 464324 344742 := join j_4_3 piece_4_4 (by decide)
private theorem piece_4_5 : Segment 464324 473719 435745 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_4_5 : Segment 382404 473719 1 := join j_4_4 piece_4_5 (by decide)
private theorem piece_5_0 : Segment 473719 476285 1 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem piece_6_0 : Segment 476285 482827 1 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem piece_7_0 : Segment 482827 486833 1 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem piece_8_0 : Segment 486833 503217 728930 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem piece_8_1 : Segment 503217 519601 484144 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_8_1 : Segment 486833 519601 699120 := join piece_8_0 piece_8_1 (by decide)
private theorem piece_8_2 : Segment 519601 535985 472113 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_8_2 : Segment 486833 535985 388925 := join j_8_1 piece_8_2 (by decide)
private theorem piece_8_3 : Segment 535985 552369 144847 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_8_3 : Segment 486833 552369 419019 := join j_8_2 piece_8_3 (by decide)
private theorem piece_8_4 : Segment 552369 565418 278717 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_8_4 : Segment 486833 565418 1 := join j_8_3 piece_8_4 (by decide)
private theorem piece_9_0 : Segment 565418 581802 417512 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem piece_9_1 : Segment 581802 592882 79522 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_9_1 : Segment 565418 592882 1 := join piece_9_0 piece_9_1 (by decide)
private theorem piece_10_0 : Segment 592882 609266 259111 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem piece_10_1 : Segment 609266 624737 709722 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_10_1 : Segment 592882 624737 1 := join piece_10_0 piece_10_1 (by decide)
private theorem piece_11_0 : Segment 624737 641121 610169 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem piece_11_1 : Segment 641121 657505 176180 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_11_1 : Segment 624737 657505 177470 := join piece_11_0 piece_11_1 (by decide)
private theorem piece_11_2 : Segment 657505 673889 223418 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_11_2 : Segment 624737 673889 196778 := join j_11_1 piece_11_2 (by decide)
private theorem piece_11_3 : Segment 673889 690273 389806 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_11_3 : Segment 624737 690273 278772 := join j_11_2 piece_11_3 (by decide)
private theorem piece_11_4 : Segment 690273 706657 664782 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_11_4 : Segment 624737 706657 32694 := join j_11_3 piece_11_4 (by decide)
private theorem piece_11_5 : Segment 706657 723041 175004 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_11_5 : Segment 624737 723041 479223 := join j_11_4 piece_11_5 (by decide)
private theorem piece_11_6 : Segment 723041 730034 5073 :=
  piece _ _ _ (by decide) (by decide) (by decide +kernel)
private theorem j_11_6 : Segment 624737 730034 1 := join j_11_5 piece_11_6 (by decide)

theorem twelve :
    (2 ≤ P ∧ ∀ d, 2 ≤ d → d*d ≤ P → P%d≠0) ∧
    (1 < 9080 ∧ 9080 < 137131 ∧ 137131 < 163149 ∧ 163149 < 240819 ∧ 240819 < 382404 ∧ 382404 < 473719 ∧ 473719 < 476285 ∧ 476285 < 482827 ∧ 482827 < 486833 ∧ 486833 < 565418 ∧ 565418 < 592882 ∧ 592882 < 624737 ∧ 624737 < 730034 ∧ 730034 < P) ∧
    Segment 9080 137131 1 ∧
    Segment 137131 163149 1 ∧
    Segment 163149 240819 1 ∧
    Segment 240819 382404 1 ∧
    Segment 382404 473719 1 ∧
    Segment 473719 476285 1 ∧
    Segment 476285 482827 1 ∧
    Segment 482827 486833 1 ∧
    Segment 486833 565418 1 ∧
    Segment 565418 592882 1 ∧
    Segment 592882 624737 1 ∧
    Segment 624737 730034 1 :=
  ⟨prime, by decide, j_0_7, j_1_1, j_2_4, j_3_8, j_4_5, piece_5_0, piece_6_0, piece_7_0, j_8_4, j_9_1, j_10_1, j_11_6⟩
#print axioms twelve
end Twelve1056
