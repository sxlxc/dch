module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.CrossingEmit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open FingerTree24Mut (Step fresh_notMem_heap)
open GuardWindowBridge Schedule
open scoped Classical

def opposite (c : Contact) (b : Bool) := if b then c.b else c.a

def mirror (c : Contact) (b : Bool) (v : Loc) (i : ℕ) : Line :=
  ⟨i,if b then c.source else v,if b then v else c.source,none,none,none⟩

def reverseEnd (c : Contact) (b : Bool) (v : Loc) (i j : ℕ) : BoundRec :=
  ⟨j,.equality,opposite c b,some (mirror c b v i)⟩

/-- The residual site keeps its own descriptor. Read the divider from the new
event and build the opposite orientation with its own reclaimable line. -/
def copyEnd (b : Bool) : Step R_tp 10 := .seqList [
  .read (slot (Emit.source 3)) 2 (port 1),
  .read (port 1) 1 (port 2), .read (port 1) 2 (port 3),
  .read (port 1) (if b then 4 else 3) (port 4), .read (port 4) 6 (port 5),
  .alloc (port 6), .write (port 6) 0 (port 2), .write (port 6) 1 (port 3),
  .const 0 (port 7), .alloc (port 8), .write (port 8) 0 (port 7),
  .write (port 8) 1 (port 4), .write (port 8) 2 (port 6), .write (port 8) 4 (port 5)]

variable {s : State} {c : Contact} {b : Bool} {v : Loc} {phy : Heap}
    {pool : Finset Point} {es : Entries} {xs : List Event}

theorem copyEnd_runs (out : Emitted s c b v phy pool es xs)
    (cache : s.heap.lookup (opposite c b).cache = some (cached (opposite c b))) :
    ∃ t i j, let a := mirror c b v i
      let d := reverseEnd c b v i j
      ((copyEnd b).toRoutine (port 27)).Runs s t 27 (s.size+2) ∧
      t.heap = (s.heap.insert i (lineRow a)).insert j (boundRow d) ∧
      i ∉ s.heap ∧ j ∉ s.heap.insert i (lineRow a) ∧
      t.reg (port 8) = .ptr j ∧ t.reg (port 4) = .ptr d.vertex.cache ∧
      t.reg (port 5) = .ptr d.vertex.addr ∧ t.reg (port 7) = .scalar 0 ∧
      t.reg (port 0) = s.reg (port 0) ∧ saved t = saved s := by
  obtain ⟨e,_,_,_,key,head,seq,_⟩ := out.event
  have lk := Emit.live seq e List.mem_cons_self
  change s.reg (slot (Emit.source 3)) = _ at head
  let i := s.heap.keys.sup Nat.succ
  let a := mirror c b v i
  let j := (s.heap.insert i (lineRow a)).keys.sup Nat.succ
  let d := reverseEnd c b v i j
  let u := (((s.put (port 1) (.ptr c.query.sep)).put (port 2) (.ptr a.a.cache)).put
    (port 3) (.ptr a.b.cache)).put (port 4) (.ptr d.vertex.cache)
  let t : State := ⟨((((u.put (port 5) (.ptr d.vertex.addr)).put (port 6) (.ptr i)).put
    (port 7) (.scalar 0)).put (port 8) (.ptr j)).reg,
    (s.heap.insert i (lineRow a)).insert j (boundRow d)⟩
  have x : divider c b v 1 = .ptr a.a.cache := rfl
  have y : divider c b v 2 = .ptr a.b.cache := rfl
  have z : divider c b v (if b then 4 else 3) = .ptr d.vertex.cache := by cases b <;> rfl
  have ln : Function.update (Function.update (fun _ : Fin 10 => Word.nil) 0
      (.ptr a.a.cache)) 1 (.ptr a.b.cache) = lineRow a := by funext k;fin_cases k <;> rfl
  have addr : cached d.vertex 6 = .ptr d.vertex.addr := rfl
  change s.heap.lookup d.vertex.cache = some (cached d.vertex) at cache
  have ev : (copyEnd b).exec s = some t := by
    simp +decide [copyEnd,Step.seqList,Step.exec,Store.put,head,lk,key,out.row,x,y,z,
      cache,addr,ln,t,u,i,j]
    congr 1;funext k;fin_cases k <;> rfl
  refine ⟨t,i,j,(Step.sound _ _ ev).1,rfl,fresh_notMem_heap _,fresh_notMem_heap _,?_,?_,?_,?_,?_,?_⟩
  case' refine_6 => funext k;change t.reg (slot k) = s.reg (slot k)
  all_goals simp +decide [t,u,d,Store.put,apart]

end DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
