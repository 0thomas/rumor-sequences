import Std

/- First-zero bounds for running modulus recursions.
   Natural-seed recurrence in the indexing of OEIS A177356. -/
namespace OMA.S_oeis_a177356
def rumorSeq (b n z0 : Nat) : Nat → Nat
  | 0 => z0
  | k + 1 => (b * rumorSeq b n z0 k) % (k + 1 + n)
end OMA.S_oeis_a177356

namespace Rumor.Coeff
def sum (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | k+1 => sum f k + f k

theorem sum_ext {n : Nat} {f g : Nat → Nat} (he : ∀ i < n, f i = g i) :
    sum f n = sum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum,sum,he n (by omega),ih (fun i hi => he i (by omega))]

theorem sum_zero {f : Nat → Nat} {n : Nat} (hz : ∀ i < n, f i = 0) : sum f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum,hz n (by omega),ih (fun i hi => hz i (by omega)),Nat.add_zero]

theorem sum_one {f : Nat → Nat} {n j : Nat} (hj : j < n)
    (hz : ∀ i < n, i ≠ j → f i = 0) : sum f n = f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum]
    by_cases h : j = n
    · subst j
      rw [sum_zero (fun i hi => hz i (by omega) (by omega)),Nat.zero_add]
    · rw [ih (by omega) (fun i hi => hz i (by omega)),hz n (by omega) (by omega),Nat.add_zero]


theorem sum_first (f : Nat → Nat) (n : Nat) :
    sum f (n+1) = f 0 + sum (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,ih,sum,Nat.add_assoc]

def mark (n k : Nat) := if n = k then 1 else 0
end Rumor.Coeff

/-!
Correction of the complete output histogram for the ordinary recurrence.
Formal histories are counted by the last digit, with an unrestricted
integer at the launch row. Each possible excess is carried by an ordinary
trajectory starting at the upper boundary of an earlier row.
-/
namespace Rumor.Boundary
open OMA.S_oeis_a177356 Rumor.Coeff
variable {b n m h x y u v i j : Nat}

theorem plus (f g : Nat → Nat) (k : Nat) :
    sum (fun i => f i + g i) k = sum f k + sum g k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum,ih,sum,sum]; omega

theorem times (f : Nat → Nat) (k c : Nat) :
    sum f k * c = sum (fun i => f i * c) k := by
  induction k with
  | zero => simp [sum]
  | succ k ih => rw [sum,Nat.add_mul,ih,sum]

theorem exchange (f : Nat → Nat → Nat) (a c : Nat) :
    sum (fun i => sum (f i) c) a = sum (fun j => sum (fun i => f i j) a) c := by
  induction a with
  | zero => simp [sum]; exact (sum_zero (fun _ _ => rfl)).symm
  | succ a ih =>
    rw [sum,ih,← plus]
    apply sum_ext
    intro k _
    rw [sum]

theorem delta (f : Nat → Nat) (k : Nat) (hx : x < m) :
    sum (fun z => k * mark x z * f z) m = k * f x := by
  rw [sum_one (j:=x) hx]
  · simp [mark]
  · intro j _ hj
    simp [mark,Ne.symm hj]

/-- At each step choose a digit, require integral division and step back.
The empty history has one unrestricted representative at every output. -/
def hist (b n : Nat) : Nat → Nat → Nat
 | 0, _ => 1
 | h+1, y => sum (fun d =>
     if b ∣ y + (n+h+1)*d then hist b n h ((y+(n+h+1)*d)/b) else 0) b

/-- Count actual launches, including seed zero. -/
def actual (b n h y : Nat) :=
  sum (fun z => mark (rumorSeq b n z h) y) n

def extra (b n h y : Nat) :=
  sum (fun i => hist b n i (n+i) * mark (rumorSeq b (n+i) (n+i) (h-i)) y) h

def push (b m : Nat) (F : Nat → Nat) (y : Nat) :=
  sum (fun x => F x * mark (b*x%m) y) m

theorem last_digit (hb : 0 < b) (hy : y < m) (F : Nat → Nat) :
    sum (fun d => if b ∣ y+m*d then F ((y+m*d)/b) else 0) b =
      push b m F y := by
  let G := fun d x => if b*x = y+m*d then F x else 0
  apply Eq.trans (b := sum (fun d => sum (G d) m) b)
  · apply sum_ext
    intro d hd
    by_cases h : b ∣ y+m*d
    · obtain ⟨x,hx⟩ := h
      have hxm : x < m := by
        have h1 := Nat.mul_le_mul_left m (show d+1 ≤ b by omega)
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm m b] at h1
        exact Nat.lt_of_mul_lt_mul_left (by omega : b*x < b*m)
      rw [sum_one (j:=x) hxm]
      · simp [G,hx,Nat.dvd_mul_right,Nat.mul_div_cancel_left _ hb]
      · intro t _ ht
        have hne : b*t ≠ y+m*d := fun he => ht (Nat.eq_of_mul_eq_mul_left hb (he.trans hx))
        simp [G,hne]
    · rw [if_neg h]
      symm
      apply sum_zero
      intro t _
      have hne : b*t ≠ y+m*d := fun he => h ⟨t,he.symm⟩
      simp [G,hne]
  · rw [exchange]
    apply sum_ext
    intro x hx
    by_cases h : b*x%m = y
    · have hq : b*x/m < b := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr
        (Nat.mul_lt_mul_of_pos_left hx hb)
      have he := Nat.div_add_mod (b*x) m
      rw [sum_one (j:=b*x/m) hq]
      · have ht : b*x = y+m*(b*x/m) := by omega
        simp only [G,if_pos ht,mark,if_pos h,Nat.mul_one]
      · intro t _ ht
        have hne : b*x ≠ y+m*t := by
          intro h1
          apply ht
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (by omega)
        simp [G,hne]
    · simp only [mark, if_neg h,Nat.mul_zero]
      apply sum_zero
      intro t _
      have hne : b*x ≠ y+m*t := by
        intro he
        apply h
        rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hy]
      simp [G,hne]

theorem step (hb : 1 < b) (hy : y < n+h+1) :
    hist b n (h+1) y = push b (n+h+1) (hist b n h) y := by
  rw [hist,last_digit (by omega : 0 < b) hy]

theorem path {z : Nat} (hz : z < n ∨ 0 < h) :
    rumorSeq b n z h < n+h := by
  cases h with
  | zero => simpa [rumorSeq] using hz
  | succ h => rw [rumorSeq,Nat.add_comm n];exact Nat.mod_lt _ (by omega)

theorem ordinary (b n h y : Nat) :
    sum (fun x => actual b n h x * mark (b*x%(n+h+1)) y) (n+h)
       = actual b n (h+1) y := by
  unfold actual
  simp only [times]
  rw [exchange (fun x z => mark (rumorSeq b n z h) x * mark (b*x%(n+h+1)) y)]
  apply sum_ext
  intro z hz
  have he := delta (fun x => mark (b*x%(n+h+1)) y) 1
    (path (b:=b) (h:=h) (Or.inl hz))
  rw [rumorSeq,show h+1+n=n+h+1 by omega]
  simpa only [Nat.one_mul] using he

theorem carry (b n h y : Nat) :
    sum (fun x => extra b n h x * mark (b*x%(n+h+1)) y) (n+h) +
        hist b n h (n+h) * mark (b*(n+h)%(n+h+1)) y
       = extra b n (h+1) y := by
  unfold extra
  rw [sum.eq_2 _ h]
  simp only [times]
  rw [exchange (fun x i => hist b n i (n+i) * mark (rumorSeq b (n+i) (n+i) (h-i)) x *
      mark (b*x%(n+h+1)) y)]
  congr 1
  · apply sum_ext
    intro i hi
    have hu : rumorSeq b (n+i) (n+i) (h-i) < n+h := by
      have he := path (b:=b) (n:=n+i) (h:=h-i) (z:=n+i) (Or.inr (by omega))
      rwa [show n+i+(h-i)=n+h by omega] at he
    rw [delta (fun x => mark (b*x%(n+h+1)) y) _ hu,
        show h+1-i=h-i+1 by omega,rumorSeq,show h-i+1+(n+i)=n+h+1 by omega]
  · rw [show h+1-h=1 by omega,rumorSeq,rumorSeq,show 0+1+(n+h)=n+h+1 by omega]

theorem correction (hb : 1 < b) (hy : y < n+h) :
    hist b n h y = actual b n h y + extra b n h y := by
  induction h generalizing y with
  | zero =>
    simp only [Nat.add_zero] at hy
    simp only [hist,actual,extra,sum,rumorSeq,Nat.add_zero]
    rw [sum_one (j:=y) hy]
    · simp [mark]
    · intro i _ hi
      simp [mark,hi]
  | succ h ih =>
    rw [step hb hy,push,sum]
    have he : sum (fun x => hist b n h x * mark (b*x%(n+h+1)) y) (n+h) =
        sum (fun x => actual b n h x * mark (b*x%(n+h+1)) y +
              extra b n h x * mark (b*x%(n+h+1)) y) (n+h) := by
      apply sum_ext
      intro x hx
      rw [ih hx,Nat.add_mul]
    rw [he,plus,ordinary,Nat.add_assoc,carry]

theorem off (hb : 1 < b) (hy : y < n+h)
    (hx : ∀ i < h, rumorSeq b (n+i) (n+i) (h-i) ≠ y) :
    hist b n h y = actual b n h y := by
  rw [correction hb hy]
  have he : extra b n h y = 0 := by
    apply sum_zero
    intro i hi
    simp [mark,hx i hi]
  rw [he,Nat.add_zero]
end Rumor.Boundary
#print axioms Rumor.Boundary.correction
#print axioms Rumor.Boundary.off

/-!
Translated launch sets for increasing moduli in every base.
The geometric correction below gives a sharp universal cutoff.
-/
namespace Rumor.Translate
open OMA.S_oeis_a177356 Rumor.Coeff Rumor.Boundary
variable {b n m h w x y j : Nat}

def loss (b : Nat) : Nat → Nat
 | 0 => 0
 | i+1 => b * (loss b i + 1)

theorem loss_step (hb : 1 < b) (h : Nat) :
    loss b h + 1 ≤ loss b (h+1) := by
  rw [loss]
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem loss_mono (hb : 1 < b) (hj : j ≤ h) : loss b j ≤ loss b h := by
  induction h with
  | zero => rw [show j = 0 by omega]; exact Nat.le_refl _
  | succ h ih =>
    by_cases hj' : j ≤ h
    · have := loss_step hb h
      exact Nat.le_trans (ih hj') (by omega)
    · rw [show j = h+1 by omega]; exact Nat.le_refl _

theorem pow_mul (b h x : Nat) : b^(h+1)*x = b*(b^h*x) := by
  rw [Nat.pow_succ',Nat.mul_assoc]

theorem add_mod_of_le (hm : 0 < m) (ht : x ≤ (y+x)%m) :
    (y+x)%m = y%m + x := by
  rw [← Nat.mod_add_mod y m x] at ht ⊢
  by_cases he : y%m+x < m
  · exact Nat.mod_eq_of_lt he
  · have hl := Nat.mod_lt y hm
    rw [Nat.mod_eq_sub_mod (by omega : y%m+x ≥ m)] at ht
    have hu := Nat.mod_le (y%m+x-m) m
    omega

/-- Subtraction of a seed is exact whenever its scaled value fits
beneath the observed endpoint, even for an unrestricted initial seed. -/
theorem lower (hb : 1 < b)
    (ht : b^h*x ≤ rumorSeq b n (w+x) h) :
    rumorSeq b n (w+x) h = rumorSeq b n w h + b^h*x := by
  induction h with
  | zero => simp [rumorSeq]
  | succ h ih =>
    rw [rumorSeq,pow_mul] at ht
    have hs := Nat.le_trans ht (Nat.mod_le _ _)
    have hh := Nat.le_of_mul_le_mul_left hs (by omega : 0 < b)
    rw [ih hh,Nat.mul_add] at ht
    rw [rumorSeq,ih hh,Nat.mul_add]
    rw [rumorSeq,pow_mul]
    exact add_mod_of_le (by omega) ht

theorem earlier (hb : 1 < b) (hw : w ≤ n)
    (ht : rumorSeq b n w (h+1) + b^(h+1)*x + loss b (h+1) < n+(h+1)) :
    rumorSeq b n w h + b^h*x + loss b h < n+h := by
  have hn : rumorSeq b n w h < n+h+1 := by
    cases h with
    | zero => simp only [rumorSeq]; omega
    | succ i =>
      have hh := path (b:=b) (n:=n) (h:=i+1) (z:=w) (Or.inr (by omega))
      omega
  let v := b*rumorSeq b n w h
  let m := n+h+1
  have hm : 0 < m := by unfold m; omega
  have hd : v/m < b := (Nat.div_lt_iff_lt_mul hm).mpr
    (Nat.mul_lt_mul_of_pos_left hn (by omega))
  have hl := Nat.mul_le_mul_left m (show v/m+1 ≤ b by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm m b] at hl
  have he := Nat.div_add_mod v m
  rw [rumorSeq,show h+1+n=m by unfold m; omega,pow_mul,loss] at ht
  change v%m + _ + _ < _ at ht
  have hi : b*(rumorSeq b n w h + b^h*x + loss b h + 1) < b*m := by
    rw [Nat.add_assoc (rumorSeq b n w h + b^h*x),Nat.mul_add,Nat.mul_add]
    change v + _ + _ < _
    unfold m at *
    omega
  have := Nat.lt_of_mul_lt_mul_left hi
  unfold m at this
  omega

/-- Every translated state is normalized throughout the common window. -/
theorem lift (hb : 1 < b) (hw : w ≤ n)
    (ht : rumorSeq b n w h + b^h*x + loss b h < n+h) :
    ∀ j ≤ h, rumorSeq b n (w+x) j = rumorSeq b n w j + b^j*x ∧
             rumorSeq b n (w+x) j < n+j := by
  induction h with
  | zero =>
    intro j hj
    rw [show j=0 by omega]
    simp only [rumorSeq,Nat.pow_zero,Nat.one_mul,loss,Nat.add_zero] at ht ⊢
    exact ⟨True.intro,ht⟩
  | succ h ih =>
    have prev := ih (earlier hb hw ht)
    intro j hj
    by_cases hj' : j ≤ h
    · exact prev j hj'
    rw [show j = h+1 by omega]
    have he : rumorSeq b n (w+x) (h+1) = rumorSeq b n w (h+1) + b^(h+1)*x := by
      rw [rumorSeq,(prev h (by omega)).1,Nat.mul_add,← Nat.mod_add_mod,
          ← pow_mul,← rumorSeq]
      exact Nat.mod_eq_of_lt (by change rumorSeq b n w (h+1) + b^(h+1)*x < h+1+n; omega)
    exact ⟨he,by omega⟩

theorem matched (hb : 1 < b) (hw : w < n)
    (ht : y + b^h*x + loss b h < n+h) :
    rumorSeq b n w h = y ↔
      w+x < n ∧ rumorSeq b n (w+x) h = y + b^h*x := by
  constructor
  · intro hy
    rw [← hy] at ht
    have hh := lift hb (Nat.le_of_lt hw) ht
    have he := (hh 0 (by omega)).2
    simpa [rumorSeq,hy] using And.intro he (hh h (by omega)).1
  · rintro ⟨_,he⟩
    have hh := lower (w:=w) (x:=x) (h:=h) (n:=n) hb (by omega)
    omega

theorem regular (hb : 1 < b) (hy : y + loss b h < n+h) :
    hist b n h y = actual b n h y := by
  apply off hb (by omega)
  intro i hi he
  have hm := loss_mono hb (show h-i ≤ h by omega)
  have hc : rumorSeq b (n+i) (n+i) (h-i) + b^(h-i)*0 + loss b (h-i) < n+i+(h-i) := by
    rw [he,Nat.mul_zero]
    omega
  have hz := (lift hb (Nat.le_refl _) hc 0 (by omega)).2
  simp [rumorSeq] at hz
theorem earlier_weak (hb : 1 < b) (hw : w ≤ n)
    (ht : rumorSeq b n w (h+1) + b^(h+1)*x + loss b (h+1) ≤ n+(h+1)) :
    rumorSeq b n w h + b^h*x + loss b h ≤ n+h := by
  have hn : rumorSeq b n w h < n+h+1 := by
    cases h with
    | zero => simp only [rumorSeq]; omega
    | succ i =>
      have hh := path (b:=b) (n:=n) (h:=i+1) (z:=w) (Or.inr (by omega))
      omega
  let v := b*rumorSeq b n w h
  let m := n+h+1
  have hm : 0 < m := by unfold m; omega
  have hd : v/m < b := (Nat.div_lt_iff_lt_mul hm).mpr
    (Nat.mul_lt_mul_of_pos_left hn (by omega))
  have hl := Nat.mul_le_mul_left m (show v/m+1 ≤ b by omega)
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm m b] at hl
  have he := Nat.div_add_mod v m
  rw [rumorSeq,show h+1+n=m by unfold m; omega,pow_mul,loss] at ht
  change v%m + _ + _ ≤ _ at ht
  have hi : b*(rumorSeq b n w h + b^h*x + loss b h + 1) ≤ b*m := by
    rw [Nat.add_assoc (rumorSeq b n w h + b^h*x),Nat.mul_add,Nat.mul_add]
    change v + _ + _ ≤ _
    unfold m at *
    omega
  have := Nat.le_of_mul_le_mul_left hi (by omega : 0 < b)
  unfold m at this
  omega


theorem equal_edge (hb : 1 < b) (hw : w ≤ n)
    (ht : rumorSeq b n w h + b^h*x + loss b h ≤ n+h) :
    rumorSeq b n (w+x) h = rumorSeq b n w h + b^h*x := by
  induction h with
  | zero => simp [rumorSeq]
  | succ h ih =>
    have prev := ih (earlier_weak hb hw ht)
    rw [rumorSeq,prev,Nat.mul_add,← Nat.mod_add_mod,← pow_mul,← rumorSeq]
    have hl := loss_step hb h
    exact Nat.mod_eq_of_lt (by change rumorSeq b n w (h+1) + b^(h+1)*x < h+1+n; omega)

theorem top (hb : 1 < b) (ht : loss b h ≤ n+h) :
    rumorSeq b n n h + loss b h = n+h := by
  induction h with
  | zero => simp [rumorSeq,loss]
  | succ h ih =>
    have hl := loss_step hb h
    have prev := ih (by omega)
    let m := n+h+1
    have hy : m-loss b (h+1) < m := by unfold m; omega
    have hi := congrArg (b * ·) (show rumorSeq b n n h + (loss b h+1) = m by
      unfold m; omega)
    rw [Nat.mul_add,← loss,Nat.mul_comm b m] at hi
    change b*rumorSeq b n n h + loss b (h+1) = m*b at hi
    have hu := Nat.mul_sub_left_distrib m b 1
    rw [Nat.mul_one] at hu
    have hm := Nat.le_mul_of_pos_right m (by omega : 0 < b)
    have ht' : loss b (h+1) ≤ m := ht
    have he : b*rumorSeq b n n h = m-loss b (h+1)+m*(b-1) := by omega
    rw [rumorSeq,he,show h+1+n=m by unfold m; omega,Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hy]
    unfold m
    omega

theorem zero_seed (b n h : Nat) : rumorSeq b n 0 h = 0 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [rumorSeq,ih]

theorem sum_le {f g : Nat → Nat} (hl : ∀ i < n, f i ≤ g i) : sum f n ≤ sum g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [sum,sum]
    exact Nat.add_le_add (ih (fun i hi => hl i (by omega))) (hl n (by omega))

theorem shift_sum (hb : 1 < b) (n h y : Nat) :
    actual b n h (y+b^h) + mark (rumorSeq b n n h) (y+b^h) =
    sum (fun i => mark (rumorSeq b n (i+1) h) (y+b^h)) n := by
  let f := fun i => mark (rumorSeq b n i h) (y+b^h)
  have hp := Nat.one_le_pow h b (by omega)
  have he : f 0 = 0 := by
    simp only [f,mark,zero_seed]
    rw [if_neg (by omega)]
  have hs := sum_first f n
  rw [sum,he,Nat.zero_add] at hs
  exact hs

/-- Preimage counts never increase when the output rises by one full
period of the unrestricted history counts. -/
theorem decreasing (hb : 1 < b) (n h y : Nat) :
    actual b n h (y+b^h) + mark (rumorSeq b n n h) (y+b^h) ≤ actual b n h y := by
  rw [shift_sum hb]
  apply sum_le
  intro i _
  by_cases he : rumorSeq b n (i+1) h = y+b^h
  · have hh := lower (w:=i) (x:=1) (h:=h) (n:=n) hb (by rw [Nat.mul_one]; omega)
    rw [Nat.mul_one] at hh
    have hz : rumorSeq b n i h = y := by omega
    simp [mark,he,hz]
  · simp [mark,he]

/-- At the threshold the entire difference is one launch, and below
it the two normalized counts are identical. -/
theorem count (hb : 1 < b) (ht : y + b^h + loss b h ≤ n+h) :
    actual b n h y = actual b n h (y+b^h) +
      (if y + b^h + loss b h = n+h then 1 else 0) := by
  have he : mark (rumorSeq b n n h) (y+b^h) =
      (if y + b^h + loss b h = n+h then 1 else 0) := by
    have hp := top (b:=b) (h:=h) (n:=n) hb (by omega)
    unfold mark
    split <;> split <;> omega
  rw [← he,shift_sum hb]
  apply sum_ext
  intro i hi
  by_cases hy : rumorSeq b n i h = y
  · have hs := equal_edge (n:=n) (w:=i) (x:=1) (h:=h) hb (by omega) (by
      rw [Nat.mul_one]; omega)
    simp [mark,hs,hy]
  · have hs : rumorSeq b n (i+1) h ≠ y+b^h := by
      intro hx
      have hh := lower (w:=i) (x:=1) (h:=h) (n:=n) hb (by rw [Nat.mul_one]; omega)
      rw [Nat.mul_one] at hh
      omega
    simp [mark,hy,hs]

theorem sharp (hb : 1 < b) (ht : b^h + loss b h = n+h) :
    actual b n h 0 = actual b n h (b^h) + 1 := by
  simpa [ht] using count (b:=b) (n:=n) (h:=h) (y:=0) hb (by omega)


theorem split_walk (b n w l h : Nat) :
    rumorSeq b n w (l+h) = rumorSeq b (n+l) (rumorSeq b n w l) h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [← Nat.add_assoc,rumorSeq,ih,rumorSeq,show l+h+1+n=h+1+(n+l) by omega]

theorem growth (b n w h : Nat) : rumorSeq b n w h ≤ b^h*w := by
  induction h with
  | zero => simp [rumorSeq]
  | succ h ih =>
    rw [rumorSeq,pow_mul]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.mul_le_mul_left b ih)

/-- Count representatives from an earlier row by summing the earlier
multiplicities over the translated launch set. -/
theorem representatives {l : Nat} (hb : 1 < b)
    (ht : y + b^h*x + loss b h < n+l+h) :
    actual b n (l+h) (y+b^h*x) =
    sum (fun w => actual b n l (w+x) * mark (rumorSeq b (n+l) w h) y) (n+l) := by
  unfold actual
  simp only [times]
  rw [exchange (fun w z =>
     mark (rumorSeq b n z l) (w+x) * mark (rumorSeq b (n+l) w h) y)]
  apply sum_ext
  intro z hz
  rw [split_walk]
  have hv := path (b:=b) (h:=l) (Or.inl hz)
  let v := rumorSeq b n z l
  change mark (rumorSeq b (n+l) v h) (y+b^h*x) =
    sum (fun w => mark v (w+x) * mark (rumorSeq b (n+l) w h) y) (n+l)
  change v < n+l at hv
  by_cases hx : x ≤ v
  · let w := v-x
    have he : v = w+x := by unfold w; omega
    have hw : w < n+l := by omega
    rw [sum_one (j:=w) hw]
    · have hiff := matched hb hw ht
      rw [← he] at hiff
      by_cases hw' : rumorSeq b (n+l) w h = y
      · rw [(hiff.mp hw').2]; simp [mark,hw',he]
      · have hne : rumorSeq b (n+l) v h ≠ y+b^h*x :=
          fun hh => hw' (hiff.mpr ⟨hv,hh⟩)
        simp [mark,hne,hw']
    · intro i _ hi
      have hne : v ≠ i+x := by omega
      simp [mark,hne]
  · have hg := growth b (n+l) v h
    have hu := Nat.mul_lt_mul_of_pos_left (show v < x by omega)
        (show 0 < b^h from Nat.one_le_pow h b (by omega))
    have hne : rumorSeq b (n+l) v h ≠ y+b^h*x := by omega
    rw [sum_zero]
    · simp [mark,hne]
    · intro i _
      have hni : v ≠ i+x := by omega
      simp [mark,hni]

theorem zero_representatives {l : Nat} (hb : 1 < b)
    (ht : b^h*x + loss b h < n+l+h) :
    actual b n (l+h) (b^h*x) =
    sum (fun w => actual b n l (w+x) * mark (rumorSeq b (n+l) w h) 0) (n+l) := by
  simpa only [Nat.zero_add] using representatives (n:=n) (l:=l) (h:=h) (x:=x) (y:=0)
    hb (by omega)

end Rumor.Translate
#print axioms Rumor.Translate.lower
#print axioms Rumor.Translate.lift
#print axioms Rumor.Translate.matched
#print axioms Rumor.Translate.regular
#print axioms Rumor.Translate.decreasing
#print axioms Rumor.Translate.count
#print axioms Rumor.Translate.sharp
#print axioms Rumor.Translate.representatives
#print axioms Rumor.Translate.zero_representatives
