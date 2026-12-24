module

public import DCH.Hull.ChartEpochSplice
import Mathlib.Tactic

/-! Allocate the new front point, copy its two coordinates and owner
handle, and link it to both the old live list and the release chain. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Roster
open PointerMachine HeapFrame RecordFields Arena
open Merger.Physical.BridgeCode (Script Atom assign ops)
open scoped Classical

variable {h frame : Rows 6} {values : Value} {e : Extra 2} {xs : List ℕ} {a : ℕ}

def row (p : Point) (head owner all_ : Word) : Row :=
  ![.scalar p.1,.scalar p.2,head,.nil,owner,all_]

def fill : Text := ops [.write 6 0 1,.write 6 1 2,.write 6 2 0,
  .write 6 4 4,.write 6 5 3,.assignment (.clear 7)]

def connect : Text := .seq (patch 0 0 6) (ops
  [.assignment (.copy 6 0),.assignment (.copy 6 3)])

def push : Routine 8 6 := .seq 7 (blankPtr (F:=4) (R:=4) 6)
  ((Script.seq fill connect).code 7)

def address (s : Mem) := s.heap.keys.sup Nat.succ

def linked (h : Rows 6) (a : ℕ) (v : Row) (xs : List ℕ) :=
  stamp (h.insert a v) (front xs .nil) 0 (.ptr a)

theorem insertedRows (ok : RowsAt h values e xs) (free : a∉xs) (p : Point) (owner all_ : Word) :
    RowsAt (h.insert a (row p (front xs .nil) owner all_)) (Function.update values a p)
      (Function.update e a ![.nil,front xs .nil]) (a::xs) := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl|rest
  · exact ⟨_,Finmap.lookup_insert _,by simp [row]⟩
  · obtain ⟨v,rd,x,y,n,l⟩ := ok i rest
    have ne : i≠a := fun eq => free (eq ▸ rest)
    exact ⟨v,(Finmap.lookup_insert_of_ne _ ne).trans rd,by simp [ne,x,y,n,l]⟩

theorem push_runs (s : Mem) (p : Point) (union : s.heap=h ∪ frame) (ok : At h values e xs)
    (head : s.reg 0=front xs .nil) (x : s.reg 1=.scalar p.1) (y : s.reg 2=.scalar p.2) :
    let i := address s
    let v := row p (front xs .nil) (s.reg 4) (s.reg 3)
    let k := linked h i v xs
    ∃t,push.Runs s t 22 (s.size+1) ∧ t.heap=k ∪ frame ∧
      t.reg 0=.ptr i ∧ t.reg 3=.ptr i ∧ t.reg 6=.ptr i ∧
      i∉h ∧ i∉frame ∧ Changed (h.insert i v) k (i::xs) ∧
      At k (Function.update values i p) (inserted e xs i) (i::xs) := by
  let i := address s
  let v := row p (front xs .nil) (s.reg 4) (s.reg 3)
  let k := linked h i v xs
  have fresh : i∉s.heap := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) hi)
  rw [union,Finmap.mem_union,not_or] at fresh
  have free : i∉xs := fun hi => fresh.1 (ok.rows.allocated hi)
  let b : Mem := ⟨Function.update s.reg 6 (.ptr i),s.heap.insert i (fun _ => .nil)⟩
  let g := Function.update b.reg 7 .nil
  let m := h.insert i v
  have rows : RowsAt m (Function.update values i p)
      (Function.update e i ![.nil,front xs .nil]) (i::xs) :=
    insertedRows ok.rows free p (s.reg 4) (s.reg 3)
  have first := (first_inside xs).mono (List.subset_cons_of_subset i (List.Subset.refl _))
  have init : fill.exec b=some ⟨g,m ∪ frame⟩ := by
    let r : Row := fun _ => .nil
    have set : Function.update (Function.update (Function.update (Function.update
        (Function.update r 0 (.scalar p.1)) 1 (.scalar p.2)) 2 (front xs .nil)) 4
        (s.reg 4)) 5 (s.reg 3)=v := by
      funext j;fin_cases j <;> rfl
    simp [fill,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,b,g,x,y,head,
      m,union,←set,r,Finmap.insert_union]
  have a₀ : g 0=front xs .nil := head
  have a₆ : g 6=.ptr i := rfl
  have update := patch_exec (frame:=frame) g rows 0 0 6 rfl (a₀.symm ▸ first)
  rw [a₀,a₆] at update
  let out : Mem := ⟨Function.update (Function.update g 0 (.ptr i)) 3 (.ptr i),k ∪ frame⟩
  have exec : (Script.seq fill connect).exec b=some out := by
    rw [Script.exec,init,Option.bind_some,connect,Script.exec,update,Option.bind_some]
    rfl
  have alloc : (blankPtr (F:=4) (R:=4) 6).Runs s b 1 (s.size+1) := blankPtr_runs s 6
  have run := Routine.seq_runs 7 alloc ((Script.seq fill connect).sound 7 exec).1
  exact ⟨out,run.mono le_rfl (max_le le_rfl alloc.output_size),rfl,rfl,rfl,rfl,
    fresh.1,fresh.2,stamp_changed rows first 0 (.ptr i),
    ⟨rows.stamp _ _ _,insert_thread ok.chain ok.nodup free,List.nodup_cons.mpr ⟨free,ok.nodup⟩⟩⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Roster
