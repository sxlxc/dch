module

public import DCH.Splitter.OracleArray
public import DCH.Splitter.FingerCredit
import Mathlib.Tactic

/-! A real payload array shared by open and closed split-result handles.
Both child descriptors include the pivot. Closing, shrinking a slice, and
reading its endpoint records take constant array-RAM work. Geometric color
evaluation is supplied on the observed payload, with sentinel handling. -/

@[expose] public section
namespace DCH.OracleArray

structure Slice (α : Type*) where
  data : Array α
  first : ℕ
  past : ℕ
  order : first ≤ past
  bound : past ≤ data.size

namespace Slice
variable {α : Type*}

def size (s : Slice α) := s.past-s.first

def get (s : Slice α) (i : ℕ) (h : i<s.size) : α :=
  s.data[s.first+i]'(by have := s.bound; unfold size at h; omega)

def items (s : Slice α) : List α := List.ofFn fun k : Fin s.size => s.get k k.isLt

@[simp] theorem length_items (s : Slice α) : s.items.length=s.size := by simp [items]

@[simp] theorem atIndex (s : Slice α) (i : ℕ) (h : i < s.size) :
    s.items[i]'(by simpa using h) = s.get i h := by simp [items]

def ofList (L : List α) : Slice α := ⟨L.toArray,0,L.length,Nat.zero_le _,by simp⟩

@[simp] theorem ofList_items (L : List α) : (ofList L).items=L := by
  apply List.ext_getElem
  · simp [ofList,size]
  · intro i h j
    rw [atIndex (ofList L) i (by simpa using h)]
    simp [get,ofList]

def sub (s : Slice α) (a b : ℕ) (h : a ≤ b) (hb : b ≤ s.size) : Slice α :=
  ⟨s.data,s.first+a,s.first+b,by omega,by have := s.bound; unfold size at hb; have := s.order; omega⟩

@[simp] theorem sub_size (s : Slice α) (a b : ℕ) (h : a ≤ b) (hb : b ≤ s.size) :
    (s.sub a b h hb).size=b-a  := by simp [size,sub]; omega

theorem sub_items (s : Slice α) (a b : ℕ) (h : a ≤ b) (hb : b ≤ s.size) :
    (s.sub a b h hb).items=(s.items.drop a).take (b-a) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi hj
    have i' : i < b-a := by simpa using hi
    rw [List.getElem_take,List.getElem_drop]
    rw [atIndex (s.sub a b h hb) _ (by simpa using hi),atIndex s _ (by omega)]
    simp [get,sub,Nat.add_assoc]

def left (s : Slice α) (i : ℕ) (h : i ≤ s.size) := s.sub 0 i (Nat.zero_le _) h

def right (s : Slice α) (i : ℕ) (h : i ≤ s.size) := s.sub (i-1) s.size (by omega) le_rfl

@[simp] theorem left_items (s : Slice α) (i : ℕ) (h : i ≤ s.size) : (s.left i h).items=s.items.take i := by
  simp [left,sub_items]

@[simp] theorem right_items (s : Slice α) (i : ℕ) (h : i ≤ s.size) :
    (s.right i h).items=s.items.drop (i-1) := by simp [right,sub_items]

def inspect (s : Slice α) (test : α → Bool × Bool) (i : ℕ) : Bool × Bool :=
  if h : i=0 then (true,false) else if j : i≤s.size then test (s.get (i-1) (by omega)) else (false,true)

def Realizes (s : Slice α) (test : α → Bool × Bool) (c : ProtectedColoring s.size) : Prop :=
  ∀ i (h : i<s.size), test (s.get i h) = c.inspect (i+1)

def oracle (s : Slice α) (test : α → Bool × Bool) (c : ProtectedColoring s.size)
    (rep : s.Realizes test c) : Oracle c := by
  refine ⟨s.inspect test,?_⟩
  intro i
  cases i with
  | zero => simp [inspect,ProtectedColoring.inspect]
  | succ i =>
    by_cases hit : i < s.size
    · simpa only [inspect,Nat.add_one_ne_zero,↓reduceDIte,Nat.succ_le_iff,hit,Nat.add_one_sub_one] using rep i hit
    · have hc := c.redEnd.isLt
      have hb := c.beforeBlue.isLt
      simp [inspect,hit,ProtectedColoring.inspect,show ¬ i+1 ≤ c.redEnd.val by omega,show c.beforeBlue.val < i+1 by omega]

def all (n : ℕ) : ProtectedColoring n := ⟨⟨n,by omega⟩,0⟩

theorem all_shrinks {n : ℕ} (c : ProtectedColoring n) : (all n).Shrinks c := by
  change c.redEnd.val ≤ n ∧ 0 ≤ c.beforeBlue.val; have := c.redEnd.isLt; omega

/-- The two ranks of a fresh closed search are independent of the eventual
color bounds. Closing retains the full backing array. -/
def close (s : Slice α) := State.start (all s.size)

inductive Answer (s : Slice α) (c : ProtectedColoring s.size)
  | cut (i : ℕ) (free : c.Uncolored i)
  | pause (more : State c) (covered : ∀ i, ¬c.Uncolored i)

def Answer.children {s : Slice α} {c : ProtectedColoring s.size} :
    Answer s c → Option (Slice α × α × Slice α)
  | .cut i h => some (s.left i h.real.2,s.get (i-1) (by have := h.real; omega),s.right i h.real.2)
  | .pause .. => none

def query (s : Slice α) {old c : ProtectedColoring s.size} (state : State old) (shrink : old.Shrinks c)
    (test : α → Bool × Bool) (rep : s.Realizes test c) : Answer s c × ℕ :=
  let out := (state.shrink shrink).query (s.oracle test c rep)
  match out.reply with
  | .split i ok => (.cut i ok,out.rounds)
  | .pause next cov => (.pause next cov,out.rounds)

/-- A suspension defers its permanent bracket moves, which the eventual
split pays from its size release. This credit is nonnegative by the
depth bound on a valid search state. -/
def credit (s : Slice α) := SplitArray.potential s.size

theorem query_charge (s : Slice α) {old c : ProtectedColoring s.size} (state : State old) (shrink : old.Shrinks c)
    (test : α → Bool × Bool) (rep : s.Realizes test c) :
    let out := s.query state shrink test rep
    match out.1 with
    | .pause next _ => state.moves + out.2 = next.moves+1
    | .cut i ok =>
      state.moves + out.2 + (s.left i ok.real.2).credit + (s.right i ok.real.2).credit ≤ s.credit+10 := by
  let res := (state.shrink shrink).query (s.oracle test c rep)
  have h := res.account
  have asPair : s.query state shrink test rep =
      (match res.reply with | .split i ok => (Answer.cut i ok,res.rounds) | .pause t h => (.pause t h,res.rounds)) := rfl
  dsimp only
  rw [asPair]
  cases obs : res.reply with
  | pause t cov =>
    rw [obs] at h; simpa only [State.shrink_moves] using h
  | split i ok =>
    rw [obs] at h
    simp only [State.shrink_moves,SplitterTree.limit] at h
    let a := i
    let b := s.size+1-i
    have real := ok.real
    have sum : a+b=s.size+1 := by dsimp [a,b]; omega
    have one := SplitArray.split_credit a b
    rw [sum] at one
    have ext := FingerTree.sizeCredit_extend s.size
    unfold FingerTree.sizeCredit at ext
    change state.moves+res.rounds+(s.left i real.2).credit+(s.right i real.2).credit ≤ s.credit+10
    have sizes : (s.left i real.2).size=a ∧ (s.right i real.2).size=b := by
      simp [left,right,a,b]; omega
    simp only [credit,sizes.1,sizes.2]
    change state.moves+res.rounds ≤ 2*((min a b).log2+1)+2 at h
    omega

end Slice
end DCH.OracleArray
