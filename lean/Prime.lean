import Translation

/-!
Prime bases. At the next multiple of the base every positive multiple below
that row is attained, even for one prescribed launch row. We also include
the elementary multiple-of-the-base upper bound for composite bases.
-/
namespace Rumor.Cuts
open OMA.S_oeis_a177356 Rumor.Coeff Rumor.Boundary Rumor.Translate
variable {p b n q h a m x y k : Nat}

theorem multiple (hpos : 0 < h) (he : n+h = b*q) (z : Nat) :
    ∃ r < q, rumorSeq b n z h = b*r := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
  have hq : 0 < q := by
    by_cases h : q = 0
    · simp [h] at he
    · omega
  refine ⟨rumorSeq b n z i % q, Nat.mod_lt _ hq, ?_⟩
  rw [rumorSeq,show i+1+n=b*q by omega,Nat.mul_mod_mul_left]

theorem mod_sub (e : x%m = y%m) : m ∣ x-y := by
  have h := Nat.mod_add_div x m
  have g := Nat.mod_add_div y m
  have le := Nat.mod_le x m
  have le' := Nat.mod_le y m
  have h' : x-y = m*(x/m)-m*(y/m) := by omega
  rw [h']
  exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

theorem one_inj (hp : Nat.Coprime m p) (hx : x<m) (hy : y<m)
    (he : p*x%m=p*y%m) : x=y := by
  have aux : ∀ {i j : Nat}, i<m → p*i%m=p*j%m → i≤j := by
    intro i j hi e
    have d := mod_sub e
    rw [← Nat.mul_sub] at d
    have hd := hp.dvd_of_dvd_mul_left d
    by_cases ht : i-j=0
    · omega
    · have := Nat.le_of_dvd (show 0<i-j by omega) hd
      omega
  exact Nat.le_antisymm (aux hx he) (aux hy he.symm)

theorem injective (hg : ∀ j, 0<j → j≤h → Nat.Coprime (n+j) p)
    (hx : x≤n) (hy : y≤n) (he : rumorSeq p n x h = rumorSeq p n y h) :
    x=y := by
  induction h with
  | zero => exact he
  | succ h ih =>
    rw [rumorSeq,rumorSeq, Nat.add_comm (h+1) n] at he
    have bd : ∀ z ≤ n, rumorSeq p n z h < n+(h+1) := by
      intro z hz
      cases h with
      | zero => simp [rumorSeq]; omega
      | succ k =>
        have := path (b:=p) (n:=n) (z:=z) (h:=k+1) (Or.inr (by omega))
        omega
    exact ih (fun j hj hle => hg j hj (by omega))
        (one_inj (hg _ (by omega) (by omega)) (bd x hx) (bd y hy) he)

def occ (f : Nat → Nat) (a i : Nat) := sum (fun t => mark (f t) i) a

theorem ones (k : Nat) : sum (fun _ => 1) k = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum,ih]

theorem mass {f : Nat → Nat} (hf : ∀ i<a, f i < m) :
    sum (occ f a) m = a := by
  unfold occ
  rw [exchange (fun i t => mark (f t) i)]
  apply Eq.trans _ (ones a)
  apply sum_ext
  intro i hi
  rw [sum_one (j:=f i) (hf i hi)]
  · simp [mark]
  · intro j _ hj
    simp [mark,Ne.symm hj]

theorem small_occ {f : Nat → Nat} {i : Nat} (h : ∀ u<a, ∀ v<a, f u = f v → u=v) :
    occ f a i ≤ 1 := by
  unfold occ
  by_cases e : ∃ t<a, f t=i
  · obtain ⟨t,ht,he⟩ := e
    rw [sum_one ht]
    · simp [mark,he]
    · intro u hu hne
      have : f u ≠ i := fun hu' => hne (h u hu t ht (hu'.trans he.symm))
      simp [mark,this]
  · rw [sum_zero]
    · omega
    · intro t ht
      have hne : f t ≠ i := fun he => e ⟨t,ht,he⟩
      simp [mark,hne]

theorem overlap {f g : Nat → Nat}
    (hf : ∀ i<a, f i < m) (hg : ∀ j<b, g j < m)
    (hfi : ∀ i<a, ∀ j<a, f i = f j → i=j)
    (hgi : ∀ i<b, ∀ j<b, g i = g j → i=j)
    (hlen : m<a+b) : ∃ i<a, ∃ j<b, f i=g j := by
  apply Classical.byContradiction
  intro h
  have hl : ∀ u<m, occ f a u + occ g b u ≤ 1 := by
    intro u _
    by_cases e : ∃ i<a, f i=u
    · obtain ⟨i,hi,he⟩ := e
      have hz : occ g b u = 0 := by
        apply sum_zero
        intro j hj
        have hn : g j ≠ u := fun hj' => h ⟨i,hi,j,hj,he.trans hj'.symm⟩
        simp [mark,hn]
      rw [hz,Nat.add_zero]
      exact small_occ hfi
    · have hz : occ f a u = 0 := by
        apply sum_zero
        intro i hi
        have hn : f i ≠ u := fun hi' => e ⟨i,hi,hi'⟩
        simp [mark,hn]
      rw [hz,Nat.zero_add]
      exact small_occ hgi
  have hs := sum_le (f:=fun i => occ f a i + occ g b i) (g:=fun _ => 1) hl
  rw [plus,mass hf,mass hg,ones] at hs
  omega

/-- Here q is the index of the next multiple. Any r below q occurs.
The divisor condition is primality, stated without a Mathlib dependency. -/
theorem prime_cut (hp : 1<p) (hprime : ∀ d : Nat, d ∣ p → d=1 ∨ d=p)
    (hh : h<p) (he : n+(h+1)=p*q) (hr : x<q) :
    ∃ z≤n, rumorSeq p n z (h+1)=p*x := by
  have hg : ∀ j, 0<j → j≤h → Nat.Coprime (n+j) p := by
    intro j hj hj'
    unfold Nat.Coprime
    rcases hprime _ (Nat.gcd_dvd_right (n+j) p) with h1|h2
    · exact h1
    have hdiv := Nat.gcd_dvd_left (n+j) p
    rw [h2] at hdiv
    have hsub := Nat.dvd_sub (show p∣n+(h+1) from ⟨q,he⟩) hdiv
    have ht := Nat.le_of_dvd (show 0<n+(h+1)-(n+j) by omega) hsub
    omega
  let f := fun z => rumorSeq p n z h
  let g := fun t => x + q*t
  have hf : ∀ z<n+1, f z < p*q := by
    intro z hz
    unfold f
    cases h with
    | zero => simp only [rumorSeq]; omega
    | succ k =>
      have := path (b:=p) (n:=n) (z:=z) (h:=k+1) (Or.inr (by omega))
      omega
  have hgb : ∀ t<p, g t < p*q := by
    intro t ht
    have hu := Nat.mul_le_mul_right q ht
    rw [Nat.succ_mul,Nat.mul_comm t q] at hu
    unfold g
    omega
  have hgi : ∀ i<p, ∀ j<p, g i = g j → i=j := by
    intro i _ j _ e
    exact Nat.eq_of_mul_eq_mul_left (show 0<q by omega) (Nat.add_left_cancel e)
  obtain ⟨z,hz,t,_,ht⟩ := overlap hf hgb
    (fun i hi j hj e => injective hg (by omega : i≤n) (by omega : j≤n) e)
    hgi (by omega)
  refine ⟨z,by omega,?_⟩
  change rumorSeq p n z h=x+q*t at ht
  rw [rumorSeq,ht,show h+1+n=p*q by omega,Nat.mul_mod_mul_left,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]

/-- A zero check at a cut bounds every launch before it, including earlier
rows. The input t is the number of additional steps after the cut. -/
theorem cover {s t : Nat} (hn : n < s) (he : s = b*q)
    (hc : ∀ i < q, rumorSeq b s (b*i) t = 0) (z : Nat) :
    rumorSeq b n z (s-n+t) = 0 := by
  have hs : n+(s-n) = s := by omega
  obtain ⟨i,hi,hu⟩ := multiple (b:=b) (n:=n) (h:=s-n) (by omega) (hs.trans he) z
  rw [split_walk, hu, hs]
  exact hc i hi

/-- For a prime base, testing all launch residues and testing the cut
are equivalent at every prescribed deadline on or beyond the cut. -/
theorem prime_iff {t : Nat} (hp : 1<p) (hprime : ∀ d : Nat, d ∣ p → d=1 ∨ d=p)
    (hh : h<p) (he : n+(h+1)=p*q) :
    (∀ z ≤ n, rumorSeq p n z (h+1+t)=0) ↔
    (∀ i < q, rumorSeq p (p*q) (p*i) t=0) := by
  constructor
  · intro hz i hi
    obtain ⟨z,hz',hu⟩ := prime_cut hp hprime hh he hi
    have hv := hz z hz'
    rwa [split_walk, hu, he] at hv
  · intro hc z _
    have ht := cover (n:=n) (s:=p*q) (by omega) rfl hc z
    rwa [show p*q-n=h+1 by omega] at ht

theorem composite : ∀ z : Fin 17, rumorSeq 4 16 z.val 4 ≠ 16 := by decide

end Rumor.Cuts
#print axioms Rumor.Cuts.multiple
#print axioms Rumor.Cuts.prime_cut
#print axioms Rumor.Cuts.cover
#print axioms Rumor.Cuts.prime_iff
#print axioms Rumor.Cuts.composite
