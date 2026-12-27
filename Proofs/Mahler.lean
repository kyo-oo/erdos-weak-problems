import Init

/- Real numbers as nonempty proper rounded lower cuts of the rationals.
   No real-number axioms or external theorem packages. -/
namespace Nine.Mahler
set_option maxHeartbeats 1600000

structure Cut where
  mem : Rat → Prop
  inhabited : ∃ q, mem q
  bounded : ∃ q, ¬ mem q
  lower : ∀ {p q}, p < q → mem q → mem p
  rounded : ∀ {p}, mem p → ∃ q, p < q ∧ mem q

def Cut.ge (x : Cut) (a : Rat) := ∀ p, p < a → x.mem p
def Cut.lt (x : Cut) (b : Rat) := ∃ p, p < b ∧ ¬ x.mem p

def w (n : Nat) : Rat := (2/3 : Rat)^n
theorem wp (n : Nat) : 0 < w n := Rat.pow_pos (by grind)
theorem ws (n : Nat) : w (n+1) = w n * (2/3) := Rat.pow_succ _ _

def L (a n : Nat) := w n * (a : Rat)
def U (a n : Nat) := L a n + w n / 2
def R (a n : Nat) := L a n + w n
def next (a : Nat) := (3*a+1)/2

theorem order {x : Cut} {a b : Rat} (h : x.ge a) (g : x.lt b) : a < b := by
  obtain ⟨r,hr,hr'⟩ := g
  by_cases e : r < a
  · exact (hr' (h _ e)).elim
  grind

theorem squeeze (a n : Nat) :
    L a n ≤ L (next a) (n+1) ∧ R (next a) (n+1) ≤ R a n := by
  have e : 2 * next a = 3*a ∨ 2 * next a = 3*a+1 := by unfold next;omega
  have p := wp n
  unfold R L
  rw [ws]
  rcases e with e|e
  · have t := congrArg (fun k : Nat => w n * (k : Rat)) e
    simp only [Rat.natCast_mul,Rat.natCast_ofNat] at t
    grind
  · have t := congrArg (fun k : Nat => w n * (k : Rat)) e
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at t
    grind

theorem forced {a b n : Nat} (g : L b (n+1) < U a n) (h : L a n < U b (n+1)) :
    b = next a := by
  have p := wp n
  unfold U L at g h
  rw [ws] at g h
  by_cases e : 2*b < 3*a
  · have t := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (show 2*b+1≤3*a by omega))
      (show 0≤w n by grind)
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at t
    grind
  by_cases f : 3*a+2 ≤ 2*b
  · have t := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr f)
      (show 0≤w n by grind)
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at t
    grind
  unfold next;omega


def trace (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => next (trace a n)

def lo (a n : Nat) := L (trace a n) n
def hi (a n : Nat) := U (trace a n) n
def cap (a n : Nat) := R (trace a n) n

theorem monotone (a : Nat) {i j : Nat} (e : i ≤ j) :
    lo a i ≤ lo a j ∧ cap a j ≤ cap a i ∧ w j ≤ w i := by
  induction j with
  | zero => have : i=0 := by omega
            subst i;grind
  | succ j ih =>
    by_cases f : i=j+1
    · subst i; grind
    have t := ih (by omega)
    have u : lo a j ≤ lo a (j+1) ∧ cap a (j+1) ≤ cap a j := squeeze (trace a j) j
    have := wp j
    rw [ws]
    grind

theorem cross (a i j : Nat) : lo a i < cap a j := by
  have h := monotone a (Nat.le_max_left i j)
  have g := monotone a (Nat.le_max_right i j)
  have z : cap a (max i j) = lo a (max i j) + w (max i j) := rfl
  have := wp (max i j)
  grind

def candidate (a : Nat) : Cut where
  mem q := ∃ n, q < lo a n
  inhabited := ⟨lo a 0 - 1, 0, by grind⟩
  bounded := ⟨cap a 0, by
    rintro ⟨n,h⟩
    have := cross a n 0
    grind⟩
  lower := by
    rintro p q h ⟨n,g⟩
    exact ⟨n,by grind⟩
  rounded := by
    rintro p ⟨n,h⟩
    exact ⟨(p+lo a n)/2,by grind,n,by grind⟩

theorem shrink {ε : Rat} (h : 0 < ε) : ∃ n, w n < ε := by
  have g (n : Nat) : ((n : Rat)+1)*w (2*n) ≤ 1 := by
    induction n with
    | zero => simp [w]; grind
    | succ n ih =>
      rw [show 2*(n+1)=2*n+1+1 by omega,ws,ws,Rat.natCast_add]
      have hh := wp (2*n)
      have := Rat.mul_le_mul_of_nonneg_right (show 0 ≤ (n:Rat) from Rat.natCast_nonneg) (show 0≤w (2*n) by grind)
      grind
  let N := (1 / ε).floor.toNat
  have hN : 1 / ε < (N : Rat)+1 := by
    have z := Rat.lt_floor_add_one (1/ε)
    have p := Rat.intCast_le_intCast.mpr (show (1/ε).floor ≤ (N : Int) by unfold N;omega)
    rw [Rat.intCast_add,Rat.intCast_one] at z
    rw [Rat.intCast_natCast] at p
    grind
  have u := (Rat.div_lt_iff h).mp hN
  exact ⟨2*N,Rat.lt_of_mul_lt_mul_left (by have := g N;grind)
    (show 0 ≤ (N : Rat)+1 by grind)⟩


/-- A nonnegative real satisfies all strict half-window tests.
    At stage n this means a ≤ (3/2)^n x < a+1/2 for some natural a. -/
def Windows (x : Cut) := ∀ n, ∃ a, x.ge (L a n) ∧ x.lt (U a n)
def Z (x : Cut) := x.mem 0 ∧ Windows x

theorem follow {x : Cut} (h : Windows x) {a : Nat}
    (ha : x.ge (L a 0) ∧ x.lt (U a 0)) (n : Nat) :
    x.ge (lo a n) ∧ x.lt (hi a n) := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    obtain ⟨b,hb,gb⟩ := h (n+1)
    have eq : b = next (trace a n) := forced (order hb ih.2) (order ih.1 gb)
    subst b
    exact ⟨hb,gb⟩

theorem reconstruction {x : Cut} {a : Nat}
    (h : ∀ n, x.ge (lo a n) ∧ x.lt (hi a n)) :
    ∀ q, x.mem q ↔ (candidate a).mem q := by
  intro q
  constructor
  · intro u
    obtain ⟨r,hr,mr⟩ := x.rounded u
    obtain ⟨n,hn⟩ := shrink (show 0<r-q by grind)
    obtain ⟨s,hs,ns⟩ := (h n).2
    have g : ¬ s<r := fun t => ns (x.lower t mr)
    have e : hi a n = lo a n + w n / 2 := rfl
    exact ⟨n, by grind⟩
  · rintro ⟨n,hn⟩
    exact (h n).1 q hn

def Cofinal (S : Nat → Prop) := ∀ i, ∃ j, i≤j ∧ S j

/-- An arbitrary unbounded schedule of future tests suffices. -/
def Certified (a : Nat) (S : Nat → Prop) :=
  ∀ n, ∃ m, n ≤ m ∧ S m ∧ cap a m < hi a n

theorem all_schedules {S : Nat → Prop} (hs : Cofinal S) (a : Nat) :
    (∃ x : Cut, Windows x ∧ x.ge (L a 0) ∧ x.lt (U a 0)) ↔ Certified a S := by
  constructor
  · rintro ⟨x,h,ha⟩ n
    have f := follow h ha
    obtain ⟨r,hr,nr⟩ := (f n).2
    obtain ⟨k,hk⟩ := shrink (show 0 < hi a n - r by grind)
    obtain ⟨m,hm,s⟩ := hs (max n k)
    have wle := (monotone a (show k≤m by omega)).2.2
    have b : ¬ r < lo a m := fun g => nr ((f m).1 r g)
    have e : cap a m = lo a m + w m := rfl
    exact ⟨m,by omega,s,by grind⟩
  · intro c
    have f (n : Nat) : (candidate a).ge (lo a n) ∧ (candidate a).lt (hi a n) := by
      obtain ⟨m,_,_,hm⟩ := c n
      refine ⟨fun q h => ⟨n,h⟩,cap a m,hm,?_⟩
      rintro ⟨j,hj⟩
      have := cross a j m
      grind
    exact ⟨candidate a,fun n => ⟨trace a n,f n⟩,f 0⟩

theorem existence {S : Nat → Prop} (hs : Cofinal S) :
    (∃ x, Z x) ↔ ∃ a, 0<a ∧ Certified a S := by
  constructor
  · rintro ⟨x,pos,h⟩
    obtain ⟨a,ha⟩ := h 0
    refine ⟨a,?_,(all_schedules hs a).mp ⟨x,h,ha⟩⟩
    obtain ⟨n,hn⟩ := (reconstruction (follow h ha) 0).mp pos
    by_cases g : a=0
    · have e (i : Nat) : trace 0 i = 0 := by
        induction i with
        | zero => rfl
        | succ i ih => rw [trace,ih];rfl
      subst a
      simp [lo,L,e] at hn
    omega
  · rintro ⟨a,ha,c⟩
    obtain ⟨x,h,hg,hl⟩ := (all_schedules hs a).mpr c
    exact ⟨x,hg 0 (by simpa [L,w] using Rat.natCast_pos.mpr ha),h⟩


theorem powerScale (k : Nat) : w k * (3:Rat)^k = (2:Rat)^k := by
  induction k with
  | zero => simp [w]
  | succ k ih =>
    rw [ws,Rat.pow_succ,Rat.pow_succ (2:Rat),← ih]
    grind

def Test (a n k : Nat) : Prop :=
  2^(k+1) * (trace a (n+k)+1) < 3^k * (2*trace a n+1)

theorem clear (a n k : Nat) : Test a n k ↔ cap a (n+k) < hi a n := by
  unfold Test cap hi R U L
  rw [← Rat.natCast_lt_natCast]
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat]
  have p := wp n
  have t : 0 < (3:Rat)^k := Rat.pow_pos (by grind)
  have rel : w (n+k) * (3:Rat)^k = w n * (2:Rat)^k := by
    have u (i : Nat) : w (n+i) = w n * w i := by
      induction i with
      | zero => simp [w]
      | succ i ih => rw [← Nat.add_assoc,ws (n+i),ih,ws,Rat.mul_assoc]
    rw [u, Rat.mul_assoc,powerScale]
  rw [← Rat.mul_lt_mul_left p,← Rat.mul_lt_mul_right (Rat.mul_pos t (show (0:Rat)<2 by grind)) (a:=w (n+k) * (trace a (n+k) : Rat) + w (n+k)),Rat.pow_succ]
  generalize (3:Rat)^k = u, (2:Rat)^k = v at *
  have eq (x : Rat) : w n * (v*2*(x+1)) = (w (n+k)*x+w (n+k))*(u*2) := by
    calc
      _ = (w n*v)*(2*(x+1)) := by grind
      _ = _ := by rw [← rel];grind
  have eq' (x : Rat) : w n * (u*(2*x+1)) = (w n*x+w n/2)*(u*2) := by grind
  rw [eq,eq']

/-- For each prescribed observation horizon, a single future checkpoint
    certifies every earlier strict inequality. -/
def Audit (a : Nat) (S : Nat → Prop) :=
  ∀ B, ∃ m, B≤m ∧ S m ∧ ∀ n, n≤B → Test a n (m-n)

theorem audit_iff {a : Nat} {S : Nat → Prop} :
    Audit a S ↔ Certified a S := by
  constructor
  · intro audit n
    obtain ⟨m,h,s,u⟩ := audit n
    have g := (clear _ _ _).mp (u n (Nat.le_refl _))
    rw [show n+(m-n)=m by omega] at g
    exact ⟨m,h,s,g⟩
  · intro c B
    induction B with
    | zero =>
      obtain ⟨m,h,s,g⟩ := c 0
      refine ⟨m,h,s,?_⟩
      intro n hn
      rw [clear,show n=0 by omega,Nat.zero_add,Nat.sub_zero]
      exact g
    | succ B ih =>
      obtain ⟨i,hi,si,u⟩ := ih
      obtain ⟨j,hj,sj,v⟩ := c (B+1)
      let m := max i j
      have s : S m := by
        unfold m;cases Nat.le_total i j with
        | inl h => rw [Nat.max_eq_right h]; exact sj
        | inr h => rw [Nat.max_eq_left h]; exact si
      have mi : i≤m := Nat.le_max_left _ _
      have mj : j≤m := Nat.le_max_right _ _
      refine ⟨m,by omega,s,?_⟩
      intro n hn
      rw [clear,show n+(m-n)=m by omega]
      by_cases f : n≤B
      · have h := (clear _ _ _).mp (u n f)
        rw [show n+(i-n)=i by omega] at h
        have := (monotone a mi).2.1
        grind
      rw [show n=B+1 by omega]
      have := (monotone a mj).2.1
      grind

theorem mahler_iff_integer_audits {S : Nat → Prop} (hs : Cofinal S) :
    (∃ x : Cut, Z x) ↔ ∃ a : Nat, 0<a ∧ Audit a S := by
  simp only [audit_iff]
  exact existence hs

#print axioms forced
#print axioms reconstruction
#print axioms all_schedules
#print axioms mahler_iff_integer_audits
end Nine.Mahler

