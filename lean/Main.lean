/-!
# Finite certificates for receiver-interference rounding

Denominators are cleared in each lemma. The file uses only Lean's `Init`
(no Mathlib). This file does not implement a linear-programming solver,
construct geometric witnesses, or claim to verify the whole algorithm.
-/

namespace ReceiverInterference
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


/-- Sum of a finite list of nonnegative numerators. -/
def total : List Nat → Nat
  | [] => 0
  | a :: xs => a + total xs

/-- Numerator of a product of the factors `1 + a/d`, all with denominator `d`. -/
def incProd (d : Nat) : List Nat → Nat
  | [] => 1
  | a :: xs => (d + a) * incProd d xs

/-- Numerator of a product of `1 - a/d`, for rates `a ≤ d`. -/
def decProd (d : Nat) : List Nat → Nat
  | [] => 1
  | a :: xs => (d - a) * decProd d xs

/-- Division-free Bernoulli lower bound for integer powers. -/
theorem bernoulliNat (a b k : Nat) :
    a ^ k * (a + k * b) ≤ (a + b) ^ k * a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : a * (a + (k + 1) * b) ≤ (a + k * b) * (a + b) := by
      have he : (a + k*b)*(a+b) = a*(a+(k+1)*b)+(k*b)*b := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
        rw [Nat.mul_comm (k*b) a]
        ac_rfl
      rw [he]
      exact Nat.le_add_right ..
    calc
      a ^ (k + 1) * (a + (k + 1) * b) =
          a ^ k * (a * (a + (k + 1) * b)) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ a ^ k * ((a + k * b) * (a + b)) := Nat.mul_le_mul_left _ hp
      _ = (a ^ k * (a + k * b)) * (a + b) := by ac_rfl
      _ ≤ ((a + b) ^ k * a) * (a + b) := Nat.mul_le_mul_right _ ih
      _ = (a + b) ^ (k + 1) * a := by rw [Nat.pow_succ]; ac_rfl

/-- One step in the rational majorization of `prod (1 + a/d)`. -/
theorem budgetFactor (a b d k : Nat) (ha : 0 < a) (h : a ≤ k * d) :
    (d + b) * a ^ k ≤ d * (a + b) ^ k := by
  have h₀ : a * (d + b) ≤ d * (a + k * b) := calc
    a * (d + b) = a * d + a * b := Nat.mul_add ..
    _ ≤ a * d + (k * d) * b := Nat.add_le_add_left (Nat.mul_le_mul_right b h) _
    _ = d * (a + k * b) := by rw [Nat.mul_add]; ac_rfl
  have h₁ : a * ((d + b) * a ^ k) ≤ a * (d * (a + b) ^ k) := calc
    a * ((d + b) * a ^ k) = a ^ k * (a * (d + b)) := by ac_rfl
    _ ≤ a ^ k * (d * (a + k * b)) := Nat.mul_le_mul_left _ h₀
    _ = d * (a ^ k * (a + k * b)) := by ac_rfl
    _ ≤ d * ((a + b) ^ k * a) := Nat.mul_le_mul_left _ (bernoulliNat a b k)
    _ = a * (d * (a + b) ^ k) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h₁ ha

/-- A finite rational product bound via a residual-budget induction. -/
theorem incProdBudget (d : Nat) (hd : 0 < d) (xs : List Nat) (ht : total xs ≤ 2*d) :
    incProd d xs * (32*d - total xs)^32 ≤ d^xs.length * (32*d)^32 := by
  induction xs with
  | nil => simp [incProd, total]
  | cons a xs ih =>
    have ht' : total xs ≤ 2*d := by simp only [total] at ht; omega
    simp only [incProd, total, List.length_cons]
    let x := 32*d - (a + total xs)
    have hx : 0 < x := by simp only [total] at ht; dsimp [x]; omega
    have hb : x ≤ 32*d := Nat.sub_le ..
    have hxa : x + a = 32*d - total xs := by
      simp only [total] at ht; dsimp [x]; omega
    change ((d + a) * incProd d xs) * x^32 ≤ d^xs.length.succ * (32*d)^32
    calc
      _ = incProd d xs * ((d + a) * x^32) := by ac_rfl
      _ ≤ incProd d xs * (d * (x+a)^32) :=
        Nat.mul_le_mul_left _ (budgetFactor x a d 32 hx hb)
      _ = d * (incProd d xs * (32*d - total xs)^32) := by rw [hxa]; ac_rfl
      _ ≤ d * (d^xs.length * (32*d)^32) := Nat.mul_le_mul_left _ (ih ht')
      _ = d^xs.length.succ * (32*d)^32 := by rw [Nat.pow_succ d xs.length]; ac_rfl

theorem budgetConstant : (32 : Nat)^32 ≤ 8*30^32 := by decide

theorem scaleBudgetConstant (d : Nat) : (32*d)^32 ≤ 8 * (30*d)^32 := by
  rw [Nat.mul_pow 32 d 32, Nat.mul_pow 30 d 32, ←Nat.mul_assoc]
  exact Nat.mul_le_mul_right (d^32) budgetConstant

/-- If the sum of expected star charges divided by `d` is at most 2,
then the product of their linear expectation factors is at most 8.
This replaces the appeal to `exp 2 < 8` by an exact rational inequality. -/
theorem receiverExpectationFactor (d : Nat) (hd : 0 < d) (xs : List Nat)
    (ht : total xs ≤ 2*d) : incProd d xs ≤ 8*d^xs.length := by
  have hb : 30*d ≤ 32*d - total xs := by omega
  have hpos : 0 < (30*d)^32 := Nat.pow_pos (Nat.mul_pos (by decide : 0 < 30) hd)
  have h₁ : (30*d)^32 * incProd d xs ≤ (30*d)^32 * (8*d^xs.length) := calc
      _ = incProd d xs * (30*d)^32 := by rw [Nat.mul_comm]
      _ ≤ incProd d xs * (32*d-total xs)^32 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
      _ ≤ d^xs.length * (32*d)^32 := incProdBudget d hd xs ht
      _ ≤ d^xs.length * (8*(30*d)^32) := Nat.mul_le_mul_left _ (scaleBudgetConstant d)
      _ = (30*d)^32 * (8*d^xs.length) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h₁ hpos

/-- One factor for the elementary upper bound on the chance of no coverage. -/
theorem noCoverFactor (d a s : Nat) (ha : a ≤ d) :
    (d-a) * (d+(a+s)) ≤ d * (d+s) := by
  have h₀ : d-a ≤ d+s := by omega
  calc
    (d-a) * (d+(a+s)) = (d-a)*(d+s) + (d-a)*a := by
      rw [show d+(a+s) = d+s+a by ac_rfl, Nat.mul_add]
    _ ≤ (d-a)*(d+s) + a*(d+s) := by
      rw [Nat.mul_comm (d-a) a]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left a h₀) _
    _ = d*(d+s) := by rw [←Nat.add_mul, Nat.sub_add_cancel ha]

/-- `prod(1-p)` is at most `1/(1+sum p)` for rates in `[0,1]`,
written with identical positive denominators for the rates. -/
theorem noCoverRational (d : Nat) (xs : List Nat) (hx : ∀ a ∈ xs, a ≤ d) :
    decProd d xs * (d+total xs) ≤ d^xs.length * d := by
  induction xs with
  | nil => simp [decProd, total]
  | cons a xs ih =>
    have ha : a ≤ d := hx a (List.mem_cons.mpr (Or.inl rfl))
    have hrest : ∀ x ∈ xs, x ≤ d := fun x h => hx x (List.mem_cons.mpr (Or.inr h))
    simp only [decProd, total, List.length_cons]
    calc
      _ = decProd d xs * ((d-a)*(d+(a+total xs))) := by ac_rfl
      _ ≤ decProd d xs * (d*(d+total xs)) := Nat.mul_le_mul_left _ (noCoverFactor d a (total xs) ha)
      _ = d * (decProd d xs * (d+total xs)) := by ac_rfl
      _ ≤ d * (d^xs.length*d) := Nat.mul_le_mul_left _ (ih hrest)
      _ = d^xs.length.succ * d := by rw [Nat.pow_succ]; ac_rfl

/-- A component with total incident-selection probability at least 1
is untouched with probability at most one half under independent stars. -/
theorem untouchedAtMostHalf (d : Nat) (hd : 0 < d) (xs : List Nat)
    (hx : ∀ a ∈ xs, a ≤ d) (hs : d ≤ total xs) :
    2 * decProd d xs ≤ d^xs.length := by
  have h₀ : d*2 ≤ d+total xs := by omega
  have h₁ : d*(2*decProd d xs) ≤ d*d^xs.length := calc
    _ = decProd d xs * (d*2) := by ac_rfl
    _ ≤ decProd d xs * (d+total xs) := Nat.mul_le_mul_left _ h₀
    _ ≤ d^xs.length*d := noCoverRational d xs hx
    _ = d*d^xs.length := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h₁ hd

/-- Unnormalised finite expectation for positive integer masses.
A common denominator turns these masses into rational probabilities. -/
def expect {α : Type} (f : α → Nat) : List (Nat × α) → Nat
  | [] => 0
  | (w, a) :: xs => w * f a + expect f xs

abbrev mass {α : Type} (xs : List (Nat × α)) := expect (fun _ => 1) xs

theorem expectLinear {α : Type} (c d : Nat) (f g : α → Nat) (xs : List (Nat × α)) :
    expect (fun a => c*f a + d*g a) xs = c*expect f xs+d*expect g xs := by
  induction xs with
  | nil => simp [expect]
  | cons p xs ih =>
    cases p with
    | mk w a =>
      simp only [expect, ih, Nat.mul_add]
      ac_rfl

theorem expectAppend {α : Type} (f : α → Nat) (xs ys : List (Nat × α)) :
    expect f (xs++ys) = expect f xs+expect f ys := by
  induction xs with
  | nil => simp [expect]
  | cons p xs ih => cases p; simp [expect, ih, Nat.add_assoc]

/-- The product distribution has products of the input masses. -/
def independent {α β : Type} (xs : List (Nat × α)) (ys : List (Nat × β)) :
    List (Nat × (α × β)) :=
  match xs with
  | [] => []
  | (w,a) :: zs => ys.map (fun z => (w*z.1, (a,z.2))) ++ independent zs ys

private theorem expectIndependentRow {α β : Type} (f : α → Nat) (g : β → Nat)
    (w : Nat) (a : α) (ys : List (Nat × β)) :
    expect (fun z : α × β => f z.1 * g z.2) (ys.map fun z => (w*z.1,(a,z.2))) =
      (w*f a)*expect g ys := by
  induction ys with
  | nil => simp [expect]
  | cons p ys ih =>
    cases p
    simp only [List.map, expect, ih, Nat.mul_add]
    ac_rfl

/-- Exact factorisation for independent finite star choices. -/
theorem expectIndependent {α β : Type} (f : α → Nat) (g : β → Nat)
    (xs : List (Nat × α)) (ys : List (Nat × β)) :
    expect (fun z : α × β => f z.1 * g z.2) (independent xs ys) =
      expect f xs*expect g ys := by
  induction xs with
  | nil => simp [independent, expect]
  | cons p xs ih =>
    cases p
    simp only [independent, expect, expectAppend, expectIndependentRow, ih, Nat.add_mul]

private theorem expectLower {α : Type} (xs : List (Nat × α)) (f : α → Nat) (L : Nat)
    (h : ∀ p ∈ xs, 0 < p.1 → L ≤ f p.2) : mass xs * L ≤ expect f xs := by
  induction xs with
  | nil => simp [mass, expect]
  | cons p xs ih =>
    cases p with
    | mk w a =>
      have ht : ∀ p ∈ xs, 0 < p.1 → L ≤ f p.2 :=
        fun v hv hp => h v (List.mem_cons.mpr (Or.inr hv)) hp
      have hw : w*L ≤ w*f a := by
        by_cases hp : 0 < w
        · exact Nat.mul_le_mul_left _ (h (w,a) (List.mem_cons.mpr (Or.inl rfl)) hp)
        · simp [Nat.eq_zero_of_not_pos hp]
      simpa only [mass, expect, Nat.mul_one, Nat.add_mul] using Nat.add_le_add hw (ih ht)

/-- Some outcome of positive probability has score no larger than any
upper bound on the conditional expected score. All probabilities may be rational. -/
theorem selectPositiveOutcome {α : Type} (xs : List (Nat × α)) (f : α → Nat) (B : Nat)
    (hm : 0 < mass xs) (hb : expect f xs ≤ mass xs * B) :
    ∃ p ∈ xs, 0 < p.1 ∧ f p.2 ≤ B := by
  by_cases h : ∃ p ∈ xs, 0 < p.1 ∧ f p.2 ≤ B
  · exact h
  · have hg : ∀ p ∈ xs, 0 < p.1 → B+1 ≤ f p.2 := by
      intro p hp hmass
      by_cases hg' : f p.2 ≤ B
      · exact False.elim (h ⟨p,hp,hmass,hg'⟩)
      · omega
    have hl := expectLower xs f (B+1) hg
    rw [Nat.mul_add, Nat.mul_one] at hl
    omega

/-- Rational numerator of `untouched/N + newWeight/(32*weight)`
with common denominator `32*weight*N`. -/
def phaseScore (N W : Nat) (z : Nat × Nat) : Nat := 32*W*z.1 + N*z.2

/-- Expected untouched count ≤ N/2 and expected weight ≤ 8W
imply a deterministic choice attaining combined score ≤ 3/4. -/
theorem choosePhase {α : Type} (xs : List (Nat × α)) (N W : Nat) (U V : α → Nat)
    (hm : 0 < mass xs)
    (hu : 2*expect U xs ≤ N*mass xs)
    (hw : expect V xs ≤ 8*W*mass xs) :
    ∃ p ∈ xs, 0 < p.1 ∧ phaseScore N W (U p.2,V p.2) ≤ 24*W*N := by
  let score := fun a => phaseScore N W (U a,V a)
  refine selectPositiveOutcome xs score (24*W*N) hm ?_
  have he : expect score xs = (32*W)*expect U xs+N*expect V xs :=
    expectLinear (32*W) N U V xs
  have h₀ : 2*expect score xs ≤ 2*(mass xs*(24*W*N)) := calc
    _ = (32*W)*(2*expect U xs)+(2*N)*expect V xs := by
      rw [he, Nat.mul_add]; ac_rfl
    _ ≤ (32*W)*(N*mass xs)+(2*N)*(8*W*mass xs) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul_left _ hw)
    _ = 2*(mass xs*(24*W*N)) := by
      have ha : (32*W)*(N*mass xs) = 32*(W*N*mass xs) := by ac_rfl
      have hb : (2*N)*(8*W*mass xs) = 16*(W*N*mass xs) := by
        calc _ = (2*8)*(W*N*mass xs) := by ac_rfl
             _ = _ := rfl
      have hc : 2*(mass xs*(24*W*N)) = 48*(W*N*mass xs) := by
        calc _ = (2*24)*(W*N*mass xs) := by ac_rfl
             _ = _ := rfl
      rw [ha,hb,hc]; omega
  exact Nat.le_of_mul_le_mul_left h₀ (by decide)

/-- The selected score bounds both the untouched count and weight increase. -/
theorem phaseScoreBounds (N W U V : Nat) (hN : 0 < N) (hW : 0 < W)
    (hs : phaseScore N W (U,V) ≤ 24*W*N) : 4*U ≤ 3*N ∧ V ≤ 24*W := by
  change 32*W*U+N*V ≤ 24*W*N at hs
  have h₀ : 32*W*U ≤ 24*W*N := Nat.le_trans (Nat.le_add_right ..) hs
  have h₁ : N*V ≤ 24*W*N := Nat.le_trans (Nat.le_add_left ..) hs
  constructor
  · apply Nat.le_of_mul_le_mul_left (c := 8*W) _ (Nat.mul_pos (by decide) hW)
    calc
      (8*W)*(4*U) = 32*W*U := by
        calc _ = (8*4)*W*U := by ac_rfl
             _ = _ := rfl
      _ ≤ 24*W*N := h₀
      _ = (8*W)*(3*N) := by
        calc _ = (8*3)*(W*N) := by rw [Nat.mul_assoc]
             _ = _ := by ac_rfl
  · apply Nat.le_of_mul_le_mul_left (c := N) _ hN
    simpa only [Nat.mul_comm (24*W) N] using h₁

/-- A quotient block is labelled by its size and its number of marked old
components. A singleton cannot be marked by an inter-component link. -/
def ValidBlock (p : Nat × Nat) : Prop := 0 < p.1 ∧ p.2 ≤ p.1 ∧ (p.1 = 1 → p.2 = 0)

/-- Root need not be marked. The number of old components lost by merging
is half the marked count or more, even when only nonroots are tallied. -/
theorem blockAccounting (xs : List (Nat × Nat)) (hx : ∀ p ∈ xs, ValidBlock p) :
    total (xs.map Prod.snd) + 2*xs.length ≤ 2*total (xs.map Prod.fst) := by
  induction xs with
  | nil => simp [total]
  | cons p xs ih =>
    have hp := hx p (List.mem_cons.mpr (Or.inl rfl))
    have ht := ih (fun q hq => hx q (List.mem_cons.mpr (Or.inr hq)))
    have hs : p.2+2 ≤ 2*p.1 := by
      rcases hp with ⟨hpos,hcap,hsingle⟩
      by_cases h : p.1 = 1
      · have hz := hsingle h; omega
      · omega
    simp only [List.map, total, List.length_cons]
    omega

/-- Contraction by 7/8 in the component count minus one.
`N` counts the old nonroot components and `U` the untouched nonroots. -/
theorem quotientContraction (xs : List (Nat × Nat)) (N U : Nat)
    (hx : ∀ p ∈ xs, ValidBlock p)
    (hN : total (xs.map Prod.fst) = N+1)
    (hU : U + total (xs.map Prod.snd) = N)
    (hu : 4*U ≤ 3*N) : 8*(xs.length-1) ≤ 7*N := by
  have hh := blockAccounting xs hx
  cases xs with
  | nil => simp
  | cons p xs => simp only [List.length_cons] at hh ⊢; omega

/-- Multiplicative phase bounds telescope exactly after denominator clearing. -/
theorem iterateBound (A B : Nat) (F : Nat → Nat) (t : Nat)
    (h : ∀ i < t, A*F (i+1) ≤ B*F i) : A^t*F t ≤ B^t*F 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hi := ih (fun i hi => h i (by omega))
    have hs := h t (by omega)
    calc
      A^t.succ*F t.succ = A^t*(A*F (t+1)) := by rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ A^t*(B*F t) := Nat.mul_le_mul_left _ hs
      _ = B*(A^t*F t) := by ac_rfl
      _ ≤ B*(B^t*F 0) := Nat.mul_le_mul_left _ hi
      _ = B^t.succ*F 0 := by rw [Nat.pow_succ]; ac_rfl

/-- Six rounds per input-size bit suffice to leave one component. -/
theorem contractionTime (F : Nat → Nat) (b : Nat) (hin : F 0 < 2^b)
    (h : ∀ i < 6*b, 8*F (i+1) ≤ 7*F i) : F (6*b) = 0 := by
  have hi := iterateBound 8 7 F (6*b) h
  have hc : 2^b*7^(6*b) ≤ 8^(6*b) := by
    rw [Nat.pow_mul 7 6 b, Nat.pow_mul 8 6 b, ←Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide : (2:Nat)*7^6 ≤ 8^6) b
  by_cases hp : 0 < F (6*b)
  · have h₀ : 8^(6*b) ≤ 8^(6*b)*F (6*b) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (8^(6*b)) (Nat.succ_le_of_lt hp)
    have h₁ : 7^(6*b)*F 0 < 2^b*7^(6*b) := by
      rw [Nat.mul_comm (2^b) (7^(6*b))]
      exact Nat.mul_lt_mul_of_pos_left hin (Nat.pow_pos (by decide))
    exact False.elim (Nat.not_lt_of_ge hc (Nat.lt_of_le_of_lt (Nat.le_trans h₀ hi) h₁))
  · exact Nat.eq_zero_of_not_pos hp

/-- Integer upper bound on the rational total-weight growth in `t` rounds. -/
theorem weightAfterRounds (w : Nat → Nat) (b t : Nat) (h₀ : w 0 ≤ 2^b)
    (h : ∀ i < t, w (i+1) ≤ 24*w i) : w t ≤ 2^(b+5*t) := by
  have hi := iterateBound 1 24 w t (fun i hi => by simpa using h i hi)
  simp only [Nat.one_pow, Nat.one_mul] at hi
  calc
    _ ≤ 24^t * w 0 := hi
    _ ≤ (2^5)^t * 2^b := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 24 ≤ (2:Nat)^5) t) h₀
    _ = _ := by rw [Nat.pow_add, Nat.pow_mul]; ac_rfl

/-- Within a half-open interval of length at most the scaled period,
a residue is hit at most once. This also applies to an entire component's
contiguous interval group in systematic rounding. -/
theorem systematicNoDuplicate (d start len x y : Nat)
    (hl : len ≤ d) (hx₀ : start ≤ x) (hx₁ : x < start+len)
    (hy₀ : start ≤ y) (hy₁ : y < start+len)
    (he : x%d = y%d) : x = y := by
  have hx := Nat.div_add_mod x d
  have hy := Nat.div_add_mod y d
  rw [←he] at hy
  have hp : ∀ i j : Nat, i < j → d*i+d ≤ d*j := by
    intro i j hij
    simpa [Nat.mul_add] using Nat.mul_le_mul_left d (Nat.succ_le_of_lt hij)
  by_cases h₁ : x/d < y/d
  · have hh := hp (x/d) (y/d) h₁
    omega
  · by_cases h₂ : y/d < x/d
    · have hh := hp (y/d) (x/d) h₂
      omega
    · have hh : x/d = y/d := by omega
      rw [hh] at hx
      omega

/-- Merging two partial increments without filling a whole period can
only decrease the product of those two fractions. -/
theorem packTwoUnder (d a r : Nat) : d*(d+(a+r)) ≤ (d+r)*(d+a) := by
  calc
    d*(d+(a+r)) = d*d+(d*a+d*r) := by simp only [Nat.mul_add]
    _ ≤ d*d+(d*a+d*r)+r*a := Nat.le_add_right ..
    _ = (d+r)*(d+a) := by simp only [Nat.mul_add, Nat.add_mul]; ac_rfl

/-- Filling one increment to capacity and carrying the remainder likewise
can only decrease the product whenever both increments fit the capacity. -/
theorem packTwoOver (d a r : Nat) (ha : a ≤ d) (hr : r ≤ d) :
    (2*d)*(a+r) ≤ (d+r)*(d+a) := by
  let t := d-r
  have ht : r+t = d := by dsimp [t]; omega
  have hab : d*a+d*r ≤ d*d+r*a := calc
    d*a+d*r = (r*a+t*a)+d*r := by
      rw [←Nat.add_mul, ht]
    _ ≤ (r*a+t*d)+d*r :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left t ha) _) _
    _ = r*a+(r+t)*d := by simp only [Nat.add_mul]; ac_rfl
    _ = _ := by rw [ht, Nat.add_comm]
  calc
    (2*d)*(a+r) = (d*a+d*r)+(d*a+d*r) := by
      rw [show 2*d = d+d by omega, Nat.add_mul, Nat.mul_add]
    _ ≤ (d*d+r*a)+(d*a+d*r) := Nat.add_le_add_right hab _
    _ = (d+r)*(d+a) := by simp only [Nat.mul_add, Nat.add_mul]; ac_rfl

/-- Packing all increments into full units and a final remainder gives a
lower bound on the actual product. This is the division-free substitute
for taking logarithms of the per-receiver weight. -/
theorem chargeProductLower (d : Nat) (hd : 0 < d) (xs : List Nat)
    (hx : ∀ a ∈ xs, a ≤ d) :
    d^xs.length * (2^(total xs/d) * (d+total xs%d)) ≤ d*incProd d xs := by
  induction xs with
  | nil => simp [total, incProd]
  | cons a xs ih =>
    have ha := hx a (List.mem_cons.mpr (Or.inl rfl))
    have hi := ih (fun z hz => hx z (List.mem_cons.mpr (Or.inr hz)))
    let r := total xs % d
    let b := total xs / d
    let c := (a+r)/d
    let v := (a+r)%d
    have hr : r < d := Nat.mod_lt _ hd
    have hdiv : (a+total xs)/d = c+b := by
      have he : a+total xs = (a+r)+d*b := by
        have hs := Nat.mod_add_div (total xs) d
        dsimp [r,b]; omega
      rw [he, Nat.add_mul_div_left _ _ hd]
    have hmod : (a+total xs)%d = v := (Nat.add_mod_mod ..).symm
    have ht : d*2^c*(d+v) ≤ (d+r)*(d+a) := by
      by_cases h : a+r < d
      · have hc : c = 0 := Nat.div_eq_of_lt h
        have hv : v = a+r := Nat.mod_eq_of_lt h
        simpa [hc,hv] using packTwoUnder d a r
      · have hz : d ≤ a+r := by omega
        have hlt : a+r-d < d := by omega
        have hc : c = 1 := by
          dsimp [c]; rw [Nat.div_eq_sub_div hd hz, Nat.div_eq_of_lt hlt]
        have hv : v = a+r-d := by
          dsimp [v]; rw [Nat.mod_eq_sub_mod hz, Nat.mod_eq_of_lt hlt]
        rw [hc,hv,show (2:Nat)^1 = 2 by decide, Nat.mul_comm d 2,
          show d+(a+r-d) = a+r by omega]
        exact packTwoOver d a r ha (Nat.le_of_lt hr)
    simp only [total, List.length_cons, incProd, hdiv, hmod]
    calc
      d^xs.length.succ * (2^(c+b)*(d+v))
          = d^xs.length * (2^b * (d*2^c*(d+v))) := by
            rw [Nat.pow_succ d xs.length, Nat.pow_add]; ac_rfl
      _ ≤ d^xs.length * (2^b * ((d+r)*(d+a))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ht)
      _ = (d+a) * (d^xs.length * (2^b*(d+r))) := by ac_rfl
      _ ≤ (d+a) * (d*incProd d xs) := Nat.mul_le_mul_left _ hi
      _ = _ := by ac_rfl

/-- The arithmetic weight bound implies a bound on the cumulative integer
charge, with no trailing rounding loss. -/
theorem cumulativeCharge (d H : Nat) (hd : 0 < d) (xs : List Nat)
    (hx : ∀ a ∈ xs, a ≤ d) (hW : incProd d xs ≤ d^xs.length*2^H) : total xs ≤ d*H := by
  let q := total xs / d
  let r := total xs % d
  have hqr : d*q+r = total xs := Nat.div_add_mod ..
  have hr : r < d := Nat.mod_lt _ hd
  have hp : 2^q*(d+r) ≤ d*2^H := by
    apply Nat.le_of_mul_le_mul_left (c := d^xs.length) _ (Nat.pow_pos hd)
    calc
      _ ≤ d*incProd d xs := chargeProductLower d hd xs hx
      _ ≤ d*(d^xs.length*2^H) := Nat.mul_le_mul_left _ hW
      _ = _ := by ac_rfl
  have hpow : 2^q ≤ 2^H := by
    apply Nat.le_of_mul_le_mul_left (c := d) _ hd
    calc
      d*2^q = 2^q*d := by ac_rfl
      _ ≤ 2^q*(d+r) := Nat.mul_le_mul_left _ (Nat.le_add_right ..)
      _ ≤ _ := hp
  have hq : q ≤ H := by
    by_cases h : H < q
    · have h₀ : (2:Nat)^(H+1) ≤ 2^q := Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt h)
      have h₁ : (2:Nat)^H < 2^(H+1) := by
        have h₂ : 0 < (2:Nat)^H := Nat.pow_pos (by decide)
        rw [Nat.pow_succ]; omega
      omega
    · omega
  by_cases he : q = H
  · have h₀ : d+r ≤ d := by
      rw [he, Nat.mul_comm d (2^H)] at hp
      exact Nat.le_of_mul_le_mul_left hp (Nat.pow_pos (by decide))
    have hz : r = 0 := by omega
    simpa [he,hz] using (Nat.le_of_eq hqr.symm)
  · have h₀ : q+1 ≤ H := by omega
    calc
      total xs = d*q+r := hqr.symm
      _ ≤ d*q+d := Nat.add_le_add_left (Nat.le_of_lt hr) _
      _ = d*(q+1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ d*H := Nat.mul_le_mul_left _ h₀

/-- A list has no repeated entries, expressed without an extra library. -/
def Distinct {α : Type} : List α → Prop
  | [] => True
  | a :: xs => (∀ x ∈ xs, x ≠ a) ∧ Distinct xs

/-- Integer ticks of a half-open interval `[start,start+len)`. -/
def ticks (start : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => start :: ticks (start+1) n

theorem ticksLength (start len : Nat) : (ticks start len).length = len := by
  induction len generalizing start with
  | zero => rfl
  | succ len ih => simp only [ticks, List.length_cons, ih]

theorem ticksMem (start len x : Nat) : x ∈ ticks start len ↔ start ≤ x ∧ x < start+len := by
  induction len generalizing start with
  | zero => simp [ticks]
  | succ len ih =>
    rw [ticks, List.mem_cons, ih]; omega

private theorem mapMem {α β : Type} (f : α → β) (xs : List α) (y : β) :
    y ∈ xs.map f ↔ ∃ x ∈ xs, f x = y := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map, List.mem_cons, ih]
    constructor
    · intro h
      cases h with
      | inl he => exact ⟨a,Or.inl rfl,he.symm⟩
      | inr hh =>
        rcases hh with ⟨x,hx,he⟩
        exact ⟨x,Or.inr hx,he⟩
    · rintro ⟨x,hx,he⟩
      cases hx with
      | inl hh => rw [hh] at he; exact Or.inl he.symm
      | inr hh => exact Or.inr ⟨x,hh,he⟩

private theorem residueDistinct (d start len : Nat) (hl : len ≤ d) :
    Distinct ((ticks start len).map fun x => x%d) := by
  induction len generalizing start with
  | zero => trivial
  | succ len ih =>
    simp only [ticks, List.map, Distinct]
    constructor
    · intro z hz hEq
      rcases (mapMem (fun x => x%d) (ticks (start+1) len) z).mp hz with ⟨x,hx,he⟩
      have hr := (ticksMem (start+1) len x).mp hx
      have hm : x%d = start%d := he.trans hEq
      have hx' := systematicNoDuplicate d start (len+1) x start hl (by omega) (by omega)
          (by omega) (by omega) hm
      omega
    · exact ih (start+1) (by omega)

/-- A length-`len` interval exposes exactly `len` different possible phases
out of `d` when its length is at most one period. This proves the exact
marginal `len/d` in the integer representation of systematic rounding. -/
theorem systematicMarginal (d start len : Nat) (hd : 0 < d) (hl : len ≤ d) :
    let choices := (ticks start len).map fun x => x%d
    choices.length = len ∧ Distinct choices ∧ (∀ r ∈ choices, r < d) := by
  dsimp
  constructor
  · rw [List.length_map, ticksLength]
  · refine ⟨residueDistinct d start len hl, ?_⟩
    intro r hr
    rcases (mapMem _ _ r).mp hr with ⟨x,_,he⟩
    rw [←he]; exact Nat.mod_lt _ hd

/-- All the period indices sampled from an interval spanning at most `K`
periods belong to `0, …, K-1` (so there are at most `K` choices). -/
theorem systematicPeriodBound (d K t j : Nat) (h : t+d*j < K*d) : j < K := by
  by_cases hj : j < K
  · exact hj
  · have hh : K*d ≤ d*j := by
      rw [Nat.mul_comm K d]
      exact Nat.mul_le_mul_left d (by omega)
    omega

/-- Growth of rational total weights. The changing numerator/denominator
allows differing probability denominators in different phases. -/
theorem ratioIteration (c t : Nat) (num den : Nat → Nat)
    (hp : ∀ i ≤ t, 0 < den i)
    (h : ∀ i < t, num (i+1)*den i ≤ c*num i*den (i+1)) :
    num t*den 0 ≤ c^t*num 0*den t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h₀ := ih (fun i hi => hp i (by omega)) (fun i hi => h i (by omega))
    have h₁ := h t (by omega)
    apply Nat.le_of_mul_le_mul_left (c := den t) _ (hp t (by omega))
    calc
      _ = den 0*(num (t+1)*den t) := by ac_rfl
      _ ≤ den 0*(c*num t*den (t+1)) := Nat.mul_le_mul_left _ h₁
      _ = (c*den (t+1))*(num t*den 0) := by ac_rfl
      _ ≤ (c*den (t+1))*(c^t*num 0*den t) := Nat.mul_le_mul_left _ h₀
      _ = _ := by rw [Nat.pow_succ c t]; ac_rfl

/-- Total rational weight after `t` rounds, bounded by `2^(b+5*t)` when
initial total weight is at most `2^b` and each phase multiplies by at most 24. -/
theorem rationalWeightAfterRounds (b t : Nat) (num den : Nat → Nat)
    (hp : ∀ i ≤ t, 0 < den i) (h₀ : num 0 ≤ 2^b*den 0)
    (h : ∀ i < t, num (i+1)*den i ≤ 24*num i*den (i+1)) :
    num t ≤ 2^(b+5*t)*den t := by
  have hi := ratioIteration 24 t num den hp h
  apply Nat.le_of_mul_le_mul_left (c := den 0) _ (hp 0 (Nat.zero_le _))
  calc
    _ = num t*den 0 := by ac_rfl
    _ ≤ 24^t*num 0*den t := hi
    _ ≤ (2^5)^t*(2^b*den 0)*den t :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 24 ≤ (2:Nat)^5) t) h₀)
    _ = _ := by rw [Nat.pow_add, Nat.pow_mul]; ac_rfl

/-- Endgame for the finite arithmetic certificates. If contraction and
per-phase weight certificates are given, `6*b` phases suffice; at that
time each bounded charge sequence dominated by the total rational weight
has the stated cumulative charge. `components` counts nonroot components. -/
theorem finiteRoundingEndgame (components num den : Nat → Nat) (b r d : Nat) (hd : 0 < d)
    (hc : components 0 < 2^b)
    (hstep : ∀ i < 6*b, 8*components (i+1) ≤ 7*components i)
    (hp : ∀ i ≤ 6*b, 0 < den i)
    (hW₀ : num 0 ≤ 2^r*den 0)
    (hw : ∀ i < 6*b, num (i+1)*den i ≤ 24*num i*den (i+1))
    (charges : List Nat) (hl : ∀ a ∈ charges, a ≤ d)
    (hrecv : incProd d charges*den (6*b) ≤ num (6*b)*d^charges.length) :
    components (6*b) = 0 ∧ total charges ≤ d*(r+30*b) := by
  refine ⟨contractionTime components b hc hstep, ?_⟩
  have he : r+5*(6*b) = r+30*b := by omega
  have hT := rationalWeightAfterRounds r (6*b) num den hp hW₀ hw
  rw [he] at hT
  apply cumulativeCharge d (r+30*b) hd charges hl
  apply Nat.le_of_mul_le_mul_left (c := den (6*b)) _ (hp _ (Nat.le_refl _))
  calc
    _ = incProd d charges*den (6*b) := by ac_rfl
    _ ≤ num (6*b)*d^charges.length := hrecv
    _ ≤ (2^(r+30*b)*den (6*b))*d^charges.length := Nat.mul_le_mul_right _ hT
    _ = _ := by ac_rfl

/-- A phase outcome chosen from the finite probability table satisfies
both the weight and the connectivity contractions. `blocks` provides the
size and the number of marked old components in each new component, with
the distinguished root excluded from the count of marked components. -/
theorem phaseStepFromFiniteCertificate {α : Type} (xs : List (Nat × α))
    (N W : Nat) (U V : α → Nat) (blocks : α → List (Nat × Nat))
    (hN : 0 < N) (hW : 0 < W) (hm : 0 < mass xs)
    (hu : 2*expect U xs ≤ N*mass xs) (hw : expect V xs ≤ 8*W*mass xs)
    (hBlock : ∀ p ∈ xs, 0 < p.1 → ∀ a ∈ blocks p.2, ValidBlock a)
    (hSize : ∀ p ∈ xs, 0 < p.1 → total ((blocks p.2).map Prod.fst) = N+1)
    (hMarks : ∀ p ∈ xs, 0 < p.1 → U p.2+total ((blocks p.2).map Prod.snd) = N) :
    ∃ p ∈ xs, 0 < p.1 ∧ 8*((blocks p.2).length-1) ≤ 7*N ∧ V p.2 ≤ 24*W := by
  rcases choosePhase xs N W U V hm hu hw with ⟨p,hp,hpos,hs⟩
  have hh := phaseScoreBounds N W (U p.2) (V p.2) hN hW hs
  have hc := quotientContraction (blocks p.2) N (U p.2)
    (hBlock p hp hpos) (hSize p hp hpos) (hMarks p hp hpos) hh.1
  exact ⟨p,hp,hpos,hc,hh.2⟩

/-- Integer indicator for exceeding a transmission threshold. -/
def covers (threshold radius : Nat) : Nat := if threshold ≤ radius then 1 else 0

/-- An untouched transmitter retains zero radius. A used one retains the
maximum radius ever selected by any star. -/
def retainedRadius : List Nat → Nat
  | [] => 0
  | r :: rs => max r (retainedRadius rs)

theorem retainedCoverage (t : Nat) (rs : List Nat) :
    covers t (retainedRadius rs) ≤ covers t 0 + total (rs.map (covers t)) := by
  induction rs with
  | nil => simp [covers, retainedRadius, total]
  | cons r rs ih =>
    simp only [retainedRadius, List.map, total]
    by_cases h : t ≤ r
    · have h₀ : 1 ≤ covers t 0 + (1 + total (rs.map (covers t))) := by omega
      have h₁ : covers t (max r (retainedRadius rs)) ≤ 1 := by
        unfold covers; split <;> omega
      exact Nat.le_trans h₁ (by simpa [covers, h] using h₀)
    · have hrest : covers t (max r (retainedRadius rs)) ≤ covers t (retainedRadius rs) := by
        unfold covers
        by_cases hmax : r ≤ retainedRadius rs
        · rw [Nat.max_eq_right hmax]; exact Nat.le_refl _
        · rw [Nat.max_eq_left (by omega)]; simp [h]
      simpa [covers, h] using Nat.le_trans hrest ih

/-- For one receiver, the load of the final union of radii is no larger
than its zero-radius baseline plus the total charged star occurrences.
A list member stores that receiver's threshold from one transmitter and
all radius choices for that transmitter. For the site-only convention the
receiver's own transmitter is omitted. -/
theorem unionLoadAccounting (xs : List (Nat × List Nat)) :
    total (xs.map fun p => covers p.1 (retainedRadius p.2)) ≤
      total (xs.map fun p => covers p.1 0) + total (xs.map fun p => total (p.2.map (covers p.1))) := by
  induction xs with
  | nil => simp [total]
  | cons p xs ih =>
    have hp := retainedCoverage p.1 p.2
    simp only [List.map, total]
    omega

end ReceiverInterference

#print axioms ReceiverInterference.receiverExpectationFactor
#print axioms ReceiverInterference.untouchedAtMostHalf
#print axioms ReceiverInterference.expectIndependent
#print axioms ReceiverInterference.selectPositiveOutcome
#print axioms ReceiverInterference.phaseStepFromFiniteCertificate
#print axioms ReceiverInterference.systematicMarginal
#print axioms ReceiverInterference.systematicPeriodBound
#print axioms ReceiverInterference.cumulativeCharge
#print axioms ReceiverInterference.finiteRoundingEndgame
#print axioms ReceiverInterference.unionLoadAccounting
