module

public import DCH.Hull.ChartEpochHeaders
public import DCH.Kinetic.Routes
import Mathlib.Tactic

/-! Intrusive lists of block slots for the logarithmic method in §3.3.
Field zero links an entire rank or a batch of retired slots. Joining
two batches changes just the last link in the first batch. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
open PointerMachine HeapFrame Kinetic.Tournament
open scoped Classical

variable {h : ℕ}

abbrev Row := Fin 6 → Word

def first (addr : Route h → ℕ) : List (Route h) → Word
  | [] => .nil
  | r::_ => .ptr (addr r)

def last (addr : Route h → ℕ) (xs : List (Route h)) := first addr xs.reverse

def Chain (addr : Route h → ℕ) (m : Rows 6) : List (Route h) → Prop
  | [] => True
  | r::xs => (∃ row,m.lookup (addr r)=some row ∧ row 0=first addr xs) ∧ Chain addr m xs

variable {addr other : Route h → ℕ} {m k : Rows 6} {xs ys : List (Route h)}
  {i : ℕ} {row : Row}

@[simp] theorem first_nil : first addr xs=.nil ↔ xs=[] := by cases xs <;> simp [first]

theorem first_append (nonempty : xs≠[]) (ys : List (Route h)) :
    first addr (xs++ys)=first addr xs := by
  cases xs <;> simp_all [first]

theorem last_append (nonempty : ys≠[]) (xs : List (Route h)) :
    last addr (xs++ys)=last addr ys := by
  rw [last,last,List.reverse_append,first_append (by simpa)]

theorem first_mem (eq : first addr xs=.ptr i) : i∈xs.map addr := by
  cases xs with
  | nil => cases eq
  | cons r xs =>
    cases Word.ptr.inj eq
    exact List.mem_cons_self

theorem last_mem (eq : last addr xs=.ptr i) : i∈xs.map addr := by
  simpa using first_mem eq

theorem first_congr (held : ∀ r∈xs,other r=addr r) : first other xs=first addr xs := by
  cases xs with
  | nil => rfl
  | cons r xs => exact congrArg Word.ptr (held _ List.mem_cons_self)

theorem last_congr (held : ∀ r∈xs,other r=addr r) : last other xs=last addr xs :=
  first_congr (fun _ mem => held _ (List.mem_reverse.mp mem))

theorem Chain.mono (ok : Chain addr m xs) (held : ∀ i∈xs.map addr,k.lookup i=m.lookup i) :
    Chain addr k xs := by
  induction xs with
  | nil => trivial
  | cons r xs ih =>
    obtain ⟨⟨v,rd,next⟩,tail⟩ := ok
    exact ⟨⟨v,(held _ List.mem_cons_self).trans rd,next⟩,ih tail
      (fun i hi => held _ (.tail _ hi))⟩

theorem Chain.rename (ok : Chain addr m xs) (held : ∀ r∈xs,other r=addr r) :
    Chain other m xs := by
  induction xs with
  | nil => trivial
  | cons r xs ih =>
    obtain ⟨⟨v,rd,next⟩,tail⟩ := ok
    have stable : ∀ r∈xs,other r=addr r := fun _ mem => held _ (.tail _ mem)
    exact ⟨⟨v,by rw [held _ List.mem_cons_self,rd],next.trans (first_congr stable).symm⟩,
      ih tail stable⟩

theorem Chain.lookup (ok : Chain addr m xs) (hit : i∈xs.map addr) :
    ∃ row,m.lookup i=some row := by
  induction xs with
  | nil => cases hit
  | cons r xs ih =>
    rcases List.mem_cons.mp hit with rfl|hit
    · obtain ⟨⟨v,rd,_⟩,_⟩ := ok;exact ⟨_,rd⟩
    · exact ih ok.2 hit

def link (m : Rows 6) (i : ℕ) (row : Row) (w : Word) : Rows 6 :=
  m.insert i (Function.update row 0 w)

theorem Chain.append (left : Chain addr m xs) (right : Chain addr m ys)
    (unique : ((xs++ys).map addr).Nodup) (tail : last addr xs=.ptr i)
    (rd : m.lookup i=some row) :
    Chain addr (link m i row (first addr ys)) (xs++ys) := by
  induction xs with
  | nil => cases tail
  | cons r xs ih =>
    obtain ⟨⟨v,read_,next⟩,rest⟩ := left
    simp only [List.cons_append,List.map_cons,List.nodup_cons] at unique
    cases xs with
    | nil =>
      cases Word.ptr.inj tail
      exact ⟨⟨_,Finmap.lookup_insert _,Function.update_self ..⟩,
        right.mono (fun j hit => Finmap.lookup_insert_of_ne _
          (fun eq => unique.1 (eq ▸ hit)))⟩
    | cons a xs =>
      have stop : last addr (a::xs)=.ptr i := by
        exact (last_append (show a::xs≠[] by simp) [r]).symm.trans tail
      have ne : addr r≠i := by
        intro eq
        apply unique.1
        rw [eq,List.map_append]
        exact List.mem_append_left _ (last_mem stop)
      exact ⟨⟨v,(Finmap.lookup_insert_of_ne _ ne).trans read_,next⟩,
        ih rest unique.2 stop⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot
