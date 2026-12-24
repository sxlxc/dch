module

public import DCH.FingerTree.Search
import Mathlib.Tactic

/-! A concrete static level-linked (2,3)-tree on any nonempty number of
leaves. At each level children are paired from the left. If their count is
odd the last parent receives three. Node indices name the allocated records. -/

@[expose] public section
namespace DCH.FingerTree.Bulk

def count (n d : ℕ) := n/2^d

theorem count_succ (n d : ℕ) : count n (d+1) = count n d / 2 := by
  simp [count,Nat.div_div_eq_div_mul,pow_succ]

theorem count_pos {n d : ℕ} (hn : 0 < n) (hd : d ≤ n.log2) : 0 < count n d := by
  exact Nat.div_pos ((Nat.le_log2 hn.ne').mp hd) (by positivity)

theorem root_count {n : ℕ} (hn : 0 < n) : count n n.log2 = 1 := by
  have hlo := Nat.log2_self_le hn.ne'
  have hhi := Nat.lt_log2_self (n := n)
  have pos : 0 < 2^n.log2 := by positivity
  change n/2^n.log2 = 1
  apply Nat.div_eq_of_lt_le <;> first | simpa using hlo | simpa [pow_succ,Nat.mul_comm] using hhi

structure Address (n : ℕ) where
  level : ℕ
  bound : level ≤ n.log2
  index : Fin (count n level)
  deriving DecidableEq

variable {n : ℕ}

def Address.start (a : Address n) := a.index.val*2^a.level

def Address.stop (a : Address n) :=
  if a.index.val+1 = count n a.level then n else (a.index.val+1)*2^a.level

theorem Address.ends (a : Address n) : a.start < a.stop ∧ a.stop ≤ n := by
  have hle : (a.index.val+1)*2^a.level ≤ n := (Nat.le_div_iff_mul_le (by positivity)).mp a.index.isLt
  have hlt : a.index.val*2^a.level < (a.index.val+1)*2^a.level :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  unfold start stop
  split <;> omega

def left (a : Address n) : Option (Address n) :=
  if h : 0 < a.index.val then some ⟨a.level,a.bound,⟨a.index.val-1,by have := a.index.isLt; omega⟩⟩ else none

def right (a : Address n) : Option (Address n) :=
  if h : a.index.val+1 < count n a.level then some ⟨a.level,a.bound,⟨a.index.val+1,h⟩⟩ else none

def parent (a : Address n) : Address n :=
  if above : a.level < n.log2 then
    let i := min (a.index.val/2) (count n (a.level+1)-1)
    ⟨a.level+1,above,⟨i,by
      have hn : 0 < n := by
        by_contra! hz
        have hzero : n = 0 := by omega
        have hv := a.index.isLt
        simp [count,hzero] at hv
      have hcount : 0 < count n (a.level+1) := count_pos hn above
      exact lt_of_le_of_lt (min_le_right ..) (Nat.sub_lt hcount (by decide))⟩⟩
  else a

/-- Each parent's first child has twice its index. All children except the
last possible third are present by integer division. -/
def child (a : Address n) (d j : ℕ) (hl : a.level = d+1) (hj : j < count n d) : Address n :=
  ⟨d,by have := a.bound; omega,⟨j,hj⟩⟩

def children (a : Address n) : Option (Children (Address n)) :=
  match e : a.level with
  | 0 => none
  | d+1 =>
    have h : a.index.val < count n d / 2 := by
      exact a.index.isLt.trans_eq ((congrArg (count n) e).trans (count_succ n d))
    let x := child a d (2*a.index.val) e (by omega)
    let y := child a d (2*a.index.val+1) e (by omega)
    if third : a.index.val+1 = count n (d+1) ∧ 2*a.index.val+2 < count n d then
      some (.three x y (child a d (2*a.index.val+2) e third.2))
    else some (.two x y)

def links (n : ℕ) : Links (Address n) ℕ :=
  ⟨Address.start,fun a => a.stop-1,parent,left,right,children⟩

theorem child_spec (a : Address n) {cs : Children (Address n)} (hc : children a = some cs) :
    (∀ u ∈ cs.list, u.level+1 = a.level) ∧
    (cs.list.map Address.start).head? = some a.start ∧
    (cs.list.map Address.stop).getLast? = some a.stop ∧
    cs.list.IsChain (fun x y => x.stop = y.start) := by
  obtain ⟨d,hd,⟨i,hi⟩⟩ := a
  cases d with
  | zero => simp [children] at hc
  | succ d =>
    have hdiv := count_succ n d
    change i < count n (d+1) at hi
    by_cases three : i+1 = count n (d+1) ∧ 2*i+2 < count n d
    · simp only [children,dite_eq_left three,Option.some.injEq] at hc
      subst cs
      have q₁ : 2*i+1 ≠ count n d := by omega
      have q₂ : 2*i+2 ≠ count n d := by omega
      have q₃ : 2*i+2+1 = count n d := by omega
      simp [Children.list,child,Address.start,Address.stop,three.1,q₁,q₂,q₃,pow_succ]
      ring
    · simp only [children,dite_eq_right three,Option.some.injEq] at hc
      subst cs
      have q₁ : 2*i+1 ≠ count n d := by omega
      have q₂ : 2*i+1+1 = count n d ↔ i+1 = count n (d+1) := by omega
      simp [Children.list,child,Address.start,Address.stop,q₁,q₂,pow_succ]
      constructor
      · ring
      · split <;> first | rfl | ring

theorem parent_child (a : Address n) (hh : a.level < n.log2) :
    ∃ cs, children (parent a) = some cs ∧ a ∈ cs.list := by
  obtain ⟨d,hd,⟨i,hi⟩⟩ := a
  change d < n.log2 at hh
  let p := min (i/2) (count n (d+1)-1)
  have hn : 0 < n := by
    by_contra! h; have h0 : n = 0 := by omega
    simp [count,h0] at hi
  have hp := count_pos hn (show d+1 ≤ n.log2 from hh)
  have div := count_succ n d
  let par : Address n := ⟨d+1,hh,⟨p,lt_of_le_of_lt (min_le_right ..) (Nat.sub_lt hp (by decide))⟩⟩
  have parEq : parent (⟨d,hd,⟨i,hi⟩⟩ : Address n) = par := by
    simp [parent,hh,par,p]
  rw [parEq]
  by_cases three : p+1 = count n (d+1) ∧ 2*p+2 < count n d
  · simp only [par,children,dite_eq_left three,Option.some.injEq,exists_eq_left',Children.list,
      List.mem_cons,List.not_mem_nil,or_false]
    have he : i = 2*p ∨ i = 2*p+1 ∨ i = 2*p+2 := by dsimp [p] at *; omega
    rcases he with h|h|h
    · left; exact congrArg (fun j : Fin (count n d) => (⟨d,hd,j⟩ : Address n)) (Fin.ext h)
    · right; left; exact congrArg (fun j : Fin (count n d) => (⟨d,hd,j⟩ : Address n)) (Fin.ext h)
    · right; right; exact congrArg (fun j : Fin (count n d) => (⟨d,hd,j⟩ : Address n)) (Fin.ext h)
  · simp only [par,children,dite_eq_right three,Option.some.injEq,exists_eq_left',Children.list,
      List.mem_cons,List.not_mem_nil,or_false]
    have he : i = 2*p ∨ i = 2*p+1 := by dsimp [p] at *; omega
    rcases he with h|h
    · left; exact congrArg (fun j : Fin (count n d) => (⟨d,hd,j⟩ : Address n)) (Fin.ext h)
    · right; exact congrArg (fun j : Fin (count n d) => (⟨d,hd,j⟩ : Address n)) (Fin.ext h)

theorem parent_contains (a : Address n) : (parent a).start ≤ a.start ∧ a.stop ≤ (parent a).stop := by
  by_cases h : a.level < n.log2
  · obtain ⟨cs,hc,hm⟩ := parent_child a h
    obtain ⟨_,hs,he,hj⟩ := child_spec (parent a) hc
    cases cs with
    | two l r =>
      have hl := l.ends.1
      have hr := r.ends.1
      simp [Children.list] at hm hs he hj
      rcases hm with hh|hh <;> have hst := congrArg Address.start hh <;>
        have hend := congrArg Address.stop hh <;> omega
    | three l r s =>
      have hl := l.ends.1
      have hr := r.ends.1
      have hw := s.ends.1
      simp [Children.list] at hm hs he hj
      rcases hm with hh|hh|hh <;> have hst := congrArg Address.start hh <;>
        have hend := congrArg Address.stop hh <;> omega
    | four l r s w =>
      have hl := l.ends.1
      have hr := r.ends.1
      have hw := s.ends.1
      have hv := w.ends.1
      simp [Children.list] at hm hs he hj
      rcases hm with hh|hh|hh|hh <;> have hst := congrArg Address.start hh <;>
        have hend := congrArg Address.stop hh <;> omega
  · simp [parent,h]

def layout (n : ℕ) (hn : 0 < n) : Layout (links n) where
  n := n
  height := Address.level
  rootHeight := n.log2
  start := Address.start
  stop := Address.stop
  nonempty a := a.ends.1
  bounded a := a.ends.2
  hbound := Address.bound
  rootCovers a hh := by
    obtain ⟨d,hd,⟨i,hi⟩⟩ := a
    change d = n.log2 at hh
    subst d
    rw [root_count hn] at hi
    have hh' : i = 0 := by omega
    simp [Address.start,Address.stop,root_count hn,hh']
  ascends u hh := by simp [links,parent,hh]
  contains := parent_contains
  prev_none u he := by
    change left u = none at he
    have hn : u.index.val = 0 := by
      by_contra! h
      have hp : 0 < u.index.val := Nat.pos_of_ne_zero h
      simp [left,hp] at he
    simp [Address.start,hn]
  prev_some u v he := by
    change left u = some v at he
    unfold left at he
    split at he
    next hp =>
      cases he
      constructor
      · rfl
      · have a : u.index.val-1+1 = u.index.val := by omega
        have b : u.index.val ≠ count n u.level := u.index.isLt.ne
        simp [Address.stop,Address.start,a,b]
    next => contradiction
  next_none u he := by
    change right u = none at he
    have last : u.index.val+1 = count n u.level := by
      by_contra! h
      have hp : u.index.val+1 < count n u.level := by have := u.index.isLt; omega
      simp [right,hp] at he
    simp [Address.stop,last]
  next_some u v he := by
    change right u = some v at he
    unfold right at he
    split at he
    next hp => cases he; exact ⟨rfl,by simp [Address.start,Address.stop,hp.ne]⟩
    next => contradiction
  leaf u := by
    change children u = none ↔ u.level = 0
    obtain ⟨d,hd,⟨i,hi⟩⟩ := u
    cases d with
    | zero => simp [children]
    | succ d => simp [children]; split <;> simp
  leafWidth u hh := by
    obtain ⟨d,hd,⟨i,hi⟩⟩ := u
    change d = 0 at hh
    subst d
    simp [Address.start,Address.stop,count]
    exact Eq.symm
  parentChild := parent_child
  childrenHeight u cs hc := (child_spec u hc).1
  childrenStart u cs hc := (child_spec u hc).2.1
  childrenStop u cs hc := (child_spec u hc).2.2.1
  childrenJoin u cs hc := (child_spec u hc).2.2.2

end DCH.FingerTree.Bulk
