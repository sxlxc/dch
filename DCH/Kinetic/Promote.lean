module

public import DCH.Kinetic.Rounds

/-! Actual logarithmic-method carries on blocks. Every rank bucket stores
its distinct block records. A carry calls the supplied balanced group join,
then publishes a single new block at the next rank. -/

@[expose] public section

namespace DCH.Kinetic

abbrev Buckets (α : Type) := List (List α)

def push {α : Type} (g : ℕ) (join : List α → α) (x : α) : Buckets α → Buckets α
  | [] => [[x]]
  | b::bs => if (x::b).length < g then (x::b)::bs else []::push g join (join (x::b)) bs

def pushMass {α : Type} (g : ℕ) (w : α → ℕ) (join : List α → α) (x : α) : Buckets α → ℕ
  | [] => w x
  | b::bs => w x + if (x::b).length < g then 0 else pushMass g w join (join (x::b)) bs

def mass {α : Type} (w : α → ℕ) (bs : Buckets α) := (bs.flatten.map w).sum

def reserve {α : Type} (w : α → ℕ) : ℕ → Buckets α → ℕ
  | _, [] => 0
  | d, b::bs => d*(b.map w).sum + reserve w (d-1) bs

@[simp] theorem mass_cons {α : Type} (w : α → ℕ) (b : List α) (bs : Buckets α) :
    mass w (b::bs) = (b.map w).sum + mass w bs := by simp [mass]

@[simp] theorem push_counts {α : Type} (g : ℕ) (join : List α → α) (x : α) (bs : Buckets α) :
    (push g join x bs).map List.length = Blocks.addSingleton g (bs.map List.length) := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih =>
    simp only [push,Blocks.addSingleton,List.map_cons,List.length_cons]
    split <;> simp [ih]

theorem push_mass {α : Type} (g : ℕ) (w : α → ℕ) (join : List α → α)
    (hj : ∀ xs, w (join xs) = (xs.map w).sum) (x : α) (bs : Buckets α) :
    mass w (push g join x bs) = w x + mass w bs := by
  induction bs generalizing x with
  | nil => simp [push,mass]
  | cons b bs ih =>
    unfold push
    split <;> simp [ih,hj,Nat.add_assoc]

/-- Each real promotion pays for its newly formed block by consuming one
credit per participating historical handle. During an epoch the cap d is
the finite maximum possible number of ranks. -/
theorem push_credit {α : Type} (g : ℕ) (w : α → ℕ) (join : List α → α)
    (hj : ∀ xs, w (join xs) = (xs.map w).sum)
    (d : ℕ) (x : α) (bs : Buckets α) (cap : (push g join x bs).length ≤ d+1) :
    pushMass g w join x bs + reserve w d (push g join x bs) =
      reserve w d bs + (d+1)*w x := by
  induction bs generalizing d x with
  | nil => simp [push,pushMass,reserve,Nat.add_mul,Nat.add_comm]
  | cons b bs ih =>
    by_cases h : b.length+1 < g
    · simp [push,pushMass,h,reserve,Nat.mul_add,Nat.add_mul]
      omega
    · have subcap : (push g join (join (x::b)) bs).length ≤ d := by simpa [push,h] using cap
      have hpos : 0 < (push g join (join (x::b)) bs).length := by cases bs <;> simp [push]; split <;> simp
      have hd : 0 < d := hpos.trans_le subcap
      have hs := ih (d-1) (join (x::b)) (by omega)
      simp only [push,pushMass,List.length_cons,h,ite_false,reserve,List.map_nil,List.sum_nil,Nat.mul_zero,Nat.zero_add]
      rw [Nat.add_assoc,hs,hj,List.map_cons,List.sum_cons,show d-1+1=d by omega]
      ring

def buildBuckets {α : Type} (g : ℕ) (join : List α → α) (leaf : ℕ → α) : ℕ → Buckets α
  | 0 => []
  | n+1 => push g join (leaf n) (buildBuckets g join leaf n)

def buildMass {α : Type} (g : ℕ) (w : α → ℕ) (join : List α → α) (leaf : ℕ → α) :
    ℕ → ℕ
  | 0 => 0
  | n+1 => buildMass g w join leaf n + pushMass g w join (leaf n) (buildBuckets g join leaf n)

theorem build_counts {α : Type} (g : ℕ) (join : List α → α) (leaf : ℕ → α) (n : ℕ) :
    (buildBuckets g join leaf n).map List.length = Blocks.schedule g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [buildBuckets,Blocks.schedule,ih]

theorem build_credit {α : Type} (g : ℕ) (hg : 2 ≤ g) (w : α → ℕ) (join : List α → α)
    (hj : ∀ xs, w (join xs) = (xs.map w).sum) (leaf : ℕ → α) (unit : ∀ j, w (leaf j) = 1)
    (N : ℕ) :
    buildMass g w join leaf N ≤ N*(Nat.log g N + 1) := by
  let d := Nat.log g N
  have hh (n : ℕ) (hn : n ≤ N) : buildMass g w join leaf n + reserve w d (buildBuckets g join leaf n) =
      n*(d+1) := by
    induction n with
    | zero => simp [buildMass,buildBuckets,reserve]
    | succ n ih =>
      have cap := (Blocks.rank_bound hg (n+1)).1.trans (Nat.add_le_add_left (Nat.log_mono_right hn) 1)
      rw [←build_counts g join leaf (n+1),List.length_map] at cap
      have h := push_credit g w join hj d (leaf n) (buildBuckets g join leaf n) (by simpa only [buildBuckets,d,Nat.add_comm 1 _] using cap)
      rw [unit,Nat.mul_one] at h
      rw [buildMass,buildBuckets,Nat.succ_mul]
      have := ih (by omega)
      omega
  have := hh N le_rfl
  change _ ≤ N*(d+1)
  omega

end DCH.Kinetic

namespace DCH.Kinetic

/-- The actual sequence of new block lifetimes initiated by one carry.
Existing left-behind blocks continue their previous lifetimes. -/
def births {α : Type} (g : ℕ) (join : List α → α) (x : α) : Buckets α → List α
  | [] => [x]
  | b::bs => x :: (if (x::b).length < g then [] else births g join (join (x::b)) bs)

def history {α : Type} (g : ℕ) (join : List α → α) (leaf : ℕ → α) : ℕ → List α
  | 0 => []
  | n+1 => history g join leaf n ++ births g join (leaf n) (buildBuckets g join leaf n)

theorem birth_sum {α : Type} (g : ℕ) (join : List α → α) (w : α → ℕ) (x : α) (bs : Buckets α) :
    ((births g join x bs).map w).sum = pushMass g w join x bs := by
  induction bs generalizing x with
  | nil => simp [births,pushMass]
  | cons b bs ih =>
    simp only [births,pushMass,List.map_cons,List.sum_cons]
    split <;> simp [ih]

theorem history_sum {α : Type} (g : ℕ) (w : α → ℕ) (join : List α → α) (leaf : ℕ → α) (n : ℕ) :
    ((history g join leaf n).map w).sum = buildMass g w join leaf n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [history,buildMass,List.sum_append,birth_sum,ih]

end DCH.Kinetic

namespace DCH.Kinetic

/-- Epoch charges for the concrete promoted blocks. The fit premise permits
a deletion-only block to contain fewer live lines than its historical weight.
The left side pays registrations at birth, every forward change, deletions'
extra replacements, complete scans, and one prefix test per query. -/
theorem event_bound {α : Type} (w : α → ℕ) (join : List α → α)
    (hj : ∀ xs, w (join xs) = (xs.map w).sum) (leaf : ℕ → α) (unit : ∀ j, w (leaf j) = 1)
    {j n : ℕ} (large : 256 ≤ j) (cap : n ≤ 2^(j+1))
    (lines : α → Finset Point)
    (fit : ∀ a ∈ history (degree j) join leaf n, (lines a).card ≤ w a)
    (positive : ∀ a ∈ history (degree j) join leaf n, 1 ≤ w a)
    (trace : (i : Fin (history (degree j) join leaf n).length) →
      LifetimeTrace (lines ((history (degree j) join leaf n).get i)))
    (queries externalDeletes : ℕ) :
    let H := history (degree j) join leaf n
    queries + (∑ i, (trace i).scans) +
      (H.length+(∑ i, (trace i).advances)+externalDeletes)*(degreeLog j+1) ≤
      queries + 12*n*j + externalDeletes*(degreeLog j+1) := by
  let H := history (degree j) join leaf n
  let M := (H.map w).sum
  have hp : 0 < degreeLog j := by
    have : 8 ≤ Nat.log 2 j := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
    unfold degreeLog; omega
  have hg : 2 ≤ degree j := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ degreeLog j from hp)
  have hsum : (∑ i : Fin H.length, w (H.get i)) = M := by
    rw [←List.sum_ofFn]
    exact congrArg List.sum (List.map_ofFn.symm.trans (congrArg (List.map w) (List.ofFn_get H)))
  have hlen : H.length ≤ M := by
    have h := List.sum_le_sum (l := H) (f := fun _ => 1) (g := w) positive
    simpa [M] using h
  have ha : (∑ i, (trace i).advances) ≤ M := by
    rw [←hsum]
    apply Finset.sum_le_sum
    intro i _
    have h := change_count _ _ (trace i).adv_first (trace i).adv_shrink (trace i).adv_order
    exact (show (trace i).advances ≤ _ by simpa using h).trans (fit _ (List.get_mem H i))
  have hs : (∑ i, (trace i).scans) ≤ M := by
    rw [←hsum]
    apply Finset.sum_le_sum
    intro i _
    have h := scan_count _ _ (trace i).scan_first (trace i).scan_shrink (trace i).scan_order
    exact (show (trace i).scans ≤ _ by simpa using h).trans (fit _ (List.get_mem H i))
  have hM : M ≤ n*(Nat.log (degree j) n+1) := by rw [show M = _ from history_sum ..]; exact build_credit _ hg w join hj leaf unit _
  let p := degreeLog j
  have hlg : Nat.log (degree j) n ≤ (j+1)/p := by
    simpa [degree,p,Nat.log_pow (by decide : 1<2)] using Nat.log_mono_right (b := degree j) cap
  have hpJ : p ≤ j := (Nat.sub_le ..).trans (Nat.log_le_self _ _)
  have hh := Nat.div_mul_le_self (j+1) p
  have hbudget : (Nat.log (degree j) n+1)*(p+1) ≤ 4*j := by
    have hh' := Nat.mul_le_mul_right p hlg
    have hj' : p+2 ≤ j := by
      dsimp [p,degreeLog]
      have := Nat.log_le_self 2 j
      omega
    nlinarith [Nat.mul_le_mul_left (Nat.log (degree j) n) hp]
  have work : M*(p+1) ≤ 4*n*j := by
    have hh₂ := Nat.mul_le_mul_right (p+1) hM
    nlinarith [Nat.mul_le_mul_left n hbudget]
  have hscan := hs.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans work)
  have hcalls := Nat.mul_le_mul_right (p+1) (Nat.add_le_add hlen ha)
  change queries + _ + (H.length+_+externalDeletes)*(p+1) ≤ _
  nlinarith

end DCH.Kinetic
