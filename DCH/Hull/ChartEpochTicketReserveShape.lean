module

public import DCH.Machine.ArenaProjection
import Mathlib.Tactic

/-! Inactive rows of a local call stay resident until the arena is retired.
The high end of the address range is a free stack. The two directions of
the stack let the next allocation reuse exactly the logical fresh address. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Reserve
open HeapFrame Arena Merger.Physical.BridgeCode
open scoped Classical

variable {R : ℕ} {h : Rows 6} {k : Rows 8} {z a b i : ℕ}

abbrev Data := Fin 6 → Word
abbrev Row := Fin 8 → Word
abbrev State (R : ℕ) := Store R 6
abbrev Host (R : ℕ) := Store (R+4) 8
abbrev Steps (R : ℕ) := Script (R+4) 8
abbrev Op (R : ℕ) := Routine (R+4) 8

def high (h : Rows F) := h.keys.sup Nat.succ

theorem lt {h : Rows F} (mem : i∈h) : i<high h :=
  Finset.le_sup (f:=Nat.succ) (show i∈h.keys from mem)

theorem missing {h : Rows F} (ge : high h≤ i) : i∉h :=
  fun m => Nat.not_le_of_lt (lt m) ge

theorem high_insert (h : Rows F) (i : ℕ) (r : Fin F → Word) :
    high (h.insert i r)=max (i+1) (high h) := by
  have keys : (h.insert i r).keys=insert i h.keys := by ext;simp [Finmap.mem_keys]
  rw [high,keys,Finset.sup_insert]
  rfl

theorem high_at (h : Rows F) (i : ℕ) (hit : i∈h) (r : Fin F → Word) :
    high (h.insert i r)=high h := (high_insert ..).trans (max_eq_right (lt hit))


def nextFree (a b : ℕ) := if a<b then Word.ptr a else .nil
def marked (h : Rows 6) (i : ℕ) := if i∈h then Word.ptr i else .nil

/-- The footprint begins at z, the live top is a-1, and b is the first never-used address. -/
structure Shape (z a b : ℕ) (h : Rows 6) (k : Rows 8) : Prop where
  cap : high h≤a
  low : z<a
  bound : a≤b
  limit : high k=b
  data : ∀i r,h.lookup i=some r → ∃v,k.lookup i=some v ∧ dataFields v=r
  links : ∀i,z≤ i → i<b → ∃v,k.lookup i=some v ∧ v 7=marked h i ∧
    v 6=(if i=z then .nil else if i<a then .ptr (i-1) else nextFree (i+1) b)

theorem Shape.peek (old : Shape z a b h k) (val : z< i) (top : i<a) :
    ∃v,k.lookup i=some v ∧ v 7=marked h i ∧ v 6=.ptr (i-1) := by
  obtain ⟨v,rd,tag,link⟩ := old.links i val.le (top.trans_le old.bound)
  exact ⟨v,rd,tag,by rw [link,ite_eq_right val.ne',ite_eq_left top]⟩

theorem Shape.free (old : Shape z a b h k) (room : a<b) :
    ∃v,k.lookup a=some v ∧ v 6=nextFree (a+1) b := by
  obtain ⟨v,rd,_,link⟩ := old.links a old.low.le room
  exact ⟨v,rd,by rw [link,ite_eq_right old.low.ne',ite_eq_right (lt_irrefl _)]⟩

theorem Shape.sub (old : Shape z a b h k) : h.keys⊆k.keys := by
  intro i hi
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp hi
  obtain ⟨_,hit,_⟩ := old.data i r rd
  exact Finmap.mem_of_lookup_eq_some hit

variable {s : State R} {t : Host R}
structure View (z a b : ℕ) (s : State R) (t : Host R) : Prop where
  shape : Shape z a b s.heap t.heap
  ports : ∀r,t.reg (port r)=s.reg r
  hi : t.reg (head R)=.ptr (a-1)
  free : t.reg (prev R)=nextFree a b
  nil_ : t.reg (null R)=.nil

theorem Shape.live_top (old : Shape z (high h) b h k) : high h-1∈h := by
  have pos := old.low
  by_contra miss
  have le : high h≤high h-1 := by
    apply Finset.sup_le
    intro i hi
    have ne : i≠high h-1 := fun e => miss (e ▸ hi)
    have lower := lt (show i∈h from hi)
    omega
  omega

end DCH.PointerMachine.Reserve
