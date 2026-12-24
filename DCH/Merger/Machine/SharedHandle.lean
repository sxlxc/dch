module

public import DCH.Merger.Machine.PublicSplice
import Mathlib.Tactic

/-! Constant-time routing from a public union locator to either source
occurrence. A directory owns the two source headers. One header slot
keeps the union handle live across a linked source edit. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open scoped Classical

def side (right : Bool) : Fin 9 := if right then 4 else 3

structure Owners where
  left : Option Cell
  right : Option Cell
deriving DecidableEq

def Owners.atSide (o : Owners) (d : Bool) := if d then o.right else o.left

def Owners.replace (o : Owners) (d : Bool) (new_ : Option Cell) : Owners :=
  if d then {o with right:=new_} else {o with left:=new_}

@[simp] theorem Owners.replaced (o : Owners) (d : Bool) (c : Option Cell) : (o.replace d c).atSide d=c := by
  cases d <;> rfl
@[simp] theorem Owners.opposite (o : Owners) (d : Bool) (c : Option Cell) : (o.replace d c).atSide (!d)=o.atSide (!d) := by
  cases d <;> rfl

def Owners.owns (o : Owners) (a : ℕ) := ∃ d c, o.atSide d=some c ∧ c.base=a

def HasRows (h : Storage) (p : Point) (o : Owners) := ∀ d c, o.atSide d=some c →
  c.point=p ∧ FingerTree.Code.read h c.addr 0=some (.ptr c.base) ∧ Base h c

structure Fields (h : Storage) (handle base : ℕ) (o : Owners) : Prop where
  primary : FingerTree.Code.read h handle 0=some (.ptr base)
  shell : ∀ d, FingerTree.Code.read h handle (side d)=some (ptr ((o.atSide d).map Cell.addr))

structure Valid (h : Storage) (handle : ℕ) (p : Point) (base : ℕ) (o : Owners) : Prop extends Fields h handle base o where
  owned : o.owns base
  rows : HasRows h p o

structure Directory (h : Storage) (dir : ℕ) (headers : Bool → ℕ) : Prop where
  header : ∀ d, FingerTree.Code.read h dir (side d)=some (.ptr (headers d))
  parent : ∀ d, FingerTree.Code.read h (headers d) 2=some (.ptr dir)

theorem doRead (m : Memory) {src dst : Fin 10} {addr field w} (atAddr : m.regs src=.ptr addr)
    (val : FingerTree.Code.read m.heap addr field=some w) :
    (Op.read src field dst).apply m=some (m.set dst w) := by
  obtain ⟨r,lk,eq⟩ := fetch val
  simp [Op.apply,Memory.set,atAddr,lk,eq]

theorem doWrite (m : Memory) {dst src : Fin 10} {addr field} (atAddr : m.regs dst=.ptr addr)
    (exists_ : addr∈m.heap.keys) : (Op.put ⟨dst,field,src⟩).apply m=
      some {m with heap:=setField m.heap addr field (m.regs src)} := by
  obtain ⟨r,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp exists_))
  simp [Op.apply,change,setField,atAddr,lk]

def route (d : Bool) (b : Fin 2) : Block (Fin 2) :=
  if b=0 then ⟨[.read 9 (side d) 9,.put ⟨9,5,0⟩,.read 0 (side d) 0],.go 1⟩ else ⟨[],.stop⟩

def routed (m : Memory) (handle header shell : ℕ) : Memory :=
  ⟨Function.update (Function.update m.regs 9 (.ptr header)) 0 (.ptr shell),
    setField m.heap header 5 (.ptr handle)⟩

theorem route_run (m : Memory) (dir handle base : ℕ) (header : Bool → ℕ) (o : Owners) (d : Bool) (c : Cell)
    (ptrDir : m.regs 9=.ptr dir) (ptrHandle : m.regs 0=.ptr handle)
    (directory : Directory m.heap dir header) (fields : Fields m.heap handle base o) (present : o.atSide d=some c) :
    let z := routed m handle (header d) c.addr
    Trace (machine (route d)) (state (route d) (entry (route d) 0) m) (state (route d) (entry (route d) 1) z)
      4 m.heap.keys.card ∧ z.regs 0=.ptr c.addr ∧ z.regs 1=m.regs 1 ∧ z.regs 9=.ptr (header d) ∧
      FingerTree.Code.read z.heap (header d) 5=some (.ptr handle) ∧
      Directory z.heap dir header ∧ Fields z.heap handle base o := by
  obtain ⟨hr,hl,_⟩ := fetch (directory.parent d)
  have live : header d ∈ m.heap.keys := Finmap.mem_of_lookup_eq_some hl
  have preserve (a : ℕ) (f : Fin 9) (nf : f≠5) :
      FingerTree.Code.read (setField m.heap (header d) 5 (.ptr handle)) a f=FingerTree.Code.read m.heap a f := by
    simp [set_read live,nf]
  have sf : side d≠5 := by cases d <;> decide
  have shell : FingerTree.Code.read (setField m.heap (header d) 5 (.ptr handle)) handle (side d)=some (.ptr c.addr) := by
    rw [preserve _ _ sf,fields.shell,present]; rfl
  let a := m.set 9 (.ptr (header d))
  let b : Memory := {a with heap:=setField m.heap (header d) 5 (.ptr handle)}
  have r : (Op.read 9 (side d) 9).apply m=some a := doRead m ptrDir (directory.header d)
  have w : (Op.put ⟨9,5,0⟩).apply a=some b := by
    simpa [a,b,Memory.set,Function.update,ptrHandle] using
      (doWrite (src:=0) (field:=5) a (show a.regs 9=.ptr (header d) by simp [a,Memory.set]) live)
  have rr : (Op.read 0 (side d) 0).apply b=some (routed m handle (header d) c.addr) :=
    doRead b (by simp [b,a,Memory.set,Function.update,ptrHandle]) shell
  have go := block (route d) (b:=0) (dst:=1) (m:=m) (n:=routed m handle (header d) c.addr)
    (by simp [route,runOps,r,w,rr]) rfl
  refine ⟨by simpa [route,Op.allocations] using go,by simp [routed],by simp [routed,Function.update],
    by simp [routed,Function.update],by simp [routed,set_read live],?_,?_⟩
  · refine ⟨fun b => ?_,fun b => ?_⟩
    · exact (preserve _ _ (by cases b <;> decide)).trans (directory.header b)
    · exact (preserve _ _ (by decide)).trans (directory.parent b)
  · exact ⟨(preserve _ _ (by decide)).trans fields.primary,fun b => (preserve _ _ (by cases b <;> decide)).trans (fields.shell b)⟩

def restore (b : Fin 2) : Block (Fin 2) :=
  if b=0 then ⟨[.read 9 5 0,.read 9 2 9],.go 1⟩ else ⟨[],.stop⟩

theorem restore_run (m : Memory) {header dir handle} (root : m.regs 9=.ptr header)
    (parent : FingerTree.Code.read m.heap header 2=some (.ptr dir))
    (current : FingerTree.Code.read m.heap header 5=some (.ptr handle)) :
    let z : Memory := ⟨Function.update (Function.update m.regs 0 (.ptr handle)) 9 (.ptr dir),m.heap⟩
    Trace (machine restore) (state restore (entry restore 0) m) (state restore (entry restore 1) z)
      3 m.heap.keys.card := by
  obtain ⟨r,lk,pt⟩ := fetch parent
  have value : r 5=.ptr handle := by simpa [FingerTree.Code.read,lk] using current
  have go := block restore (b:=0) (dst:=1) (m:=m)
    (n:=⟨Function.update (Function.update m.regs 0 (.ptr handle)) 9 (.ptr dir),m.heap⟩)
    (by simp [restore,runOps,Op.apply,root,lk,pt,value,Function.update]) rfl
  simpa [restore,Op.allocations] using go

end DCH.Merger.Physical.SharedHandle
