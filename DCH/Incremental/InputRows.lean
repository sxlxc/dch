module

public import DCH.Machine.ArenaProjection
import Mathlib.Tactic

/-! The base retains every input point, including points hidden under the
upper chain. Its independently owned singly linked list supplies the
coordinates for rebuilding the index after a deletion. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.InputRows
open PointerMachine Arena HeapFrame Merger.Physical.BridgeCode
open scoped Classical

abbrev Mem := Store 37 6
abbrev Code := Script 37 6
structure Cell where
  addr : ℕ
  point : Point

def front : List Cell → Word
  | [] => .nil
  | a::_ => .ptr a.addr

def row (p : Point) (link : Word) : Fin 6→Word := ![.scalar p.1,.scalar p.2,link,.nil,.nil,.nil]

def Cells (h : Rows 6) : List Cell→Prop
  | [] => True
  | a::xs => h.lookup a.addr=some (row a.point (front xs)) ∧ Cells h xs

def names (xs : List Cell) := (xs.map Cell.addr).toFinset
def points (xs : List Cell) := (xs.map Cell.point).toFinset
@[simp] theorem names_nil : names []=∅ := rfl
@[simp] theorem names_cons (a : Cell) (xs : List Cell) : names (a::xs)=insert a.addr (names xs) := by simp [names]
@[simp] theorem points_nil : points []=∅ := rfl
@[simp] theorem points_cons (a : Cell) (xs : List Cell) : points (a::xs)=insert a.point (points xs) := by simp [points]

theorem Cells.live {h xs} (ok : Cells h xs) : names xs⊆h.keys := by
  induction xs with
  | nil => simp
  | cons a xs ih => rw [names_cons,Finset.insert_subset_iff];exact ⟨Finmap.mem_of_lookup_eq_some ok.1,ih ok.2⟩

theorem Cells.mono {h k xs} (ok : Cells h xs) (same : ∀i∈names xs,k.lookup i=h.lookup i) : Cells k xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    rw [names_cons] at same
    exact ⟨(same _ (Finset.mem_insert_self ..)).trans ok.1,ih ok.2 (fun i hi => same i (Finset.mem_insert_of_mem hi))⟩

structure ListRep (h : Rows 6) (xs : List Cell) : Prop where
  cells : Cells h xs
  unique : (xs.map Cell.addr).Nodup
  distinct : (xs.map Cell.point).Nodup

theorem ListRep.nil (h : Rows 6) : ListRep h [] := ⟨trivial,by simp,by simp⟩

theorem ListRep.cons {h xs a} (ok : ListRep h xs) (rd : h.lookup a.addr=some (row a.point (front xs)))
    (addr : a.addr∉names xs) (fresh : a.point∉points xs) : ListRep h (a::xs) :=
  ⟨⟨rd,ok.cells⟩,by simpa [List.nodup_cons,names] using And.intro addr ok.unique,
    by simpa [List.nodup_cons,points] using And.intro fresh ok.distinct⟩

theorem ListRep.mono {h k xs} (ok : ListRep h xs) (same : ∀i∈names xs,k.lookup i=h.lookup i) : ListRep k xs :=
  ⟨ok.cells.mono same,ok.unique,ok.distinct⟩

theorem row_change (p : Point) (old new_ : Word) : Function.update (row p old) 2 new_=row p new_ := by
  funext j;fin_cases j <;> rfl

def writeFront : Code := ops [.write 31 0 1,.write 31 1 2,.write 31 2 30,.assignment (.copy 31 30)]
def push : Routine 37 6 := .seq 29 (blankPtr (R:=33) (F:=4) 31) (writeFront.code 29)

theorem push_runs (s : Mem) (p : Point) (xs : List Cell) (rep : ListRep s.heap xs) (fresh : p∉points xs)
    (hd : s.reg 30=front xs) (x : s.reg 1=.scalar p.1) (y : s.reg 2=.scalar p.2) :
    let a := s.heap.keys.sup Nat.succ
    let v : Mem := ⟨Function.update (Function.update s.reg 31 (.ptr a)) 30 (.ptr a),s.heap.insert a (row p (front xs))⟩
    push.Runs s v 10 (s.size+1) ∧ ListRep v.heap (⟨a,p⟩::xs) ∧ a∉s.heap.keys := by
  let a := s.heap.keys.sup Nat.succ
  let b := (⟨Function.update s.reg 31 (.ptr a),s.heap.insert a (fun _ => .nil)⟩ : Mem)
  have make := blankPtr_runs (R:=33) (F:=4) s 31
  have miss : a∉s.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) hi)
  have words : Function.update (Function.update (Function.update (fun _ : Fin 6 => Word.nil) 0 (.scalar p.1)) 1 (.scalar p.2)) 2 (front xs)=row p (front xs) := by
    funext f;fin_cases f <;> rfl
  let v : Mem := ⟨Function.update b.reg 30 (.ptr a),s.heap.insert a (row p (front xs))⟩
  have wr : writeFront.exec b=some v := by
    simp [writeFront,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,b,v,hd,x,y,words]
  have peak : b.size≤s.size+1 := make.output_size
  have run := Routine.seq_runs 29 make (writeFront.sound 29 wr).1
  have old : ListRep v.heap xs := rep.mono (fun i hi => Finmap.lookup_insert_of_ne _
    (fun eq => miss (eq ▸ rep.cells.live hi)))
  exact ⟨run.mono (by decide) (max_le le_rfl peak),old.cons (Finmap.lookup_insert _)
    (fun hi => miss (rep.cells.live hi)) fresh,miss⟩

end DCH.Incremental.InputRows
