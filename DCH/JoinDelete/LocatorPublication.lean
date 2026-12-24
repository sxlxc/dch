module

public import DCH.JoinDelete.LeafIndex
public import DCH.JoinDelete.Reclaim
import Mathlib.Tactic

/-! Stable occurrences for the base record's list of merger locators.
Each occurrence has a point base in field zero, the next occurrence at
the same level in field one, and its current merger handle in field
three. Links to higher and lower levels occupy fields four and five.
When an extractor recreates its merger its ordered hull is the same, so
the existing occurrences can be updated in place. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.LocatorPublication
open PointerMachine FingerTree.Code Merger.Physical Merger.Physical.BridgeCode
open ExtractorMove (Local)
open scoped Classical

abbrev Code := Script 10 9
def checkEnd : Code := LeafRemove.testEnd
def warm : Code := .seq (ops [.assignment (.copy 0 6),.assignment (.clear 1),.assignment (.constant 0 3)]) checkEnd
def copyHandle : Code := ops [.read 4 3 5,.write 0 3 5]
def nextPair : Code := .seq (ops [.read 0 1 0,.read 4 1 4]) checkEnd
def visit : Code := .seq copyHandle nextPair
def scan : Routine 10 9 := .repeatWhile (.less 3 2) 0 (visit.code 0)
def program : Routine 10 9 := .seq 0 (warm.code 0) scan

def Published (h : Storage) (loc : Point→ℕ) (xs : List Cell) :=
  ∀ c∈xs,FingerTree.Code.read h c.addr 3=some (.ptr (loc c.point))

private def Cursor (s : Local) (xs ys : List Cell) (root : Word) :=
  s.reg 0=head xs ∧ s.reg 1=.nil ∧ s.reg 2=.scalar (if xs.isEmpty then 0 else 1) ∧
  s.reg 3=.scalar 0 ∧ s.reg 4=head ys ∧ s.reg 6=root

private theorem check_exec (m : Local) (xs : List Cell) (cur : m.reg 0=head xs) (nil_ : m.reg 1=.nil) :
    checkEnd.exec m=some (m.put 2 (.scalar (if xs.isEmpty then 0 else 1))) := by
  cases xs <;> simp [checkEnd,LeafRemove.testEnd,Script.exec,Comparison.target,cur,nil_,head,BridgeCode.set,assign,Atom.exec,Assignment.eval]

private theorem scan_runs (xs ys : List Cell) (same : xs.map Cell.point=ys.map Cell.point)
    (loc : Point → ℕ) (m : Local) (a : Chain m.heap 1 xs) (b : Chain m.heap 1 ys)
    (seen : Published m.heap loc ys) (sep : (xs.map Cell.addr).Disjoint (ys.map Cell.addr))
    (root : Word) (cur : Cursor m xs ys root) :
    ∃ n, scan.Runs m n (14*xs.length+1) m.size ∧ n.reg 6=root ∧ Preserves m.heap n.heap 3 ∧
      Published n.heap loc xs ∧ ∀ i ∉ xs.map Cell.addr,n.heap.lookup i=m.heap.lookup i := by
  induction xs generalizing ys m with
  | nil =>
    have no : (Comparison.less 3 2).target m=some false := by simp [Comparison.target,cur.2.2.1,cur.2.2.2.1]
    exact ⟨m,(Routine.while_done (reg:=0) (body:=visit.code 0) no).mono (by simp) le_rfl,cur.2.2.2.2.2,.refl ..,by simp [Published],fun _ _ => rfl⟩
  | cons c xs ih =>
    cases ys with
    | nil => simp at same
    | cons v ys =>
      obtain ⟨pt,eq⟩ := List.cons.inj same
      obtain ⟨x,nil_,flag,zero,y,held⟩ := cur
      have go : (Comparison.less 3 2).target m=some true := by norm_num [Comparison.target,flag,zero]
      have unique : c.addr∉xs.map Cell.addr := (List.nodup_cons.mp a.nodup).1
      obtain ⟨row,lk,_,nxt,_,ar⟩ := a
      obtain ⟨data,dl,_,more,_,br⟩ := b
      have handle : data 3=.ptr (loc v.point) := by simpa [FingerTree.Code.read,dl] using seen v List.mem_cons_self
      let h := m.heap.insert c.addr (Function.update row 3 (.ptr (loc v.point)))
      let u : Local := ⟨(m.put 5 (.ptr (loc v.point))).reg,h⟩
      let z := (u.put 0 (head xs)).put 4 (head ys)
      let w := z.put 2 (.scalar (if xs.isEmpty then 0 else 1))
      have fr : Preserves m.heap h 3 := .edit lk ..
      have save : copyHandle.exec m=some u := by
        simp [copyHandle,ops,Script.exec,Atom.exec,x,y,head,lk,dl,handle,u,h,Store.put,Function.update]
      have different : v.addr≠c.addr := fun e => sep List.mem_cons_self (e ▸ List.mem_cons_self)
      have oldRight : u.heap.lookup v.addr=some data := (Finmap.lookup_insert_of_ne _ different).trans dl
      have warmup : (ops [.read 0 1 0,.read 4 1 4] : Code).exec u=some z := by
        simp [ops,Script.exec,Atom.exec,show u.reg 0=.ptr c.addr from x,show u.reg 4=.ptr v.addr from y,
          show u.heap.lookup c.addr=some (Function.update row 3 (.ptr (loc v.point))) from Finmap.lookup_insert _,
          oldRight,nxt,more,z,Store.put,Function.update]
      have curz : z.reg 0=head xs := by simp [z,Store.put,Function.update]
      have chk := check_exec z xs curz nil_
      have ev : visit.exec m=some w := by simp [visit,Script.exec,save,nextPair,warmup,chk,w]
      have dataTail : Published w.heap loc ys := by
        intro q hq
        have ne : q.addr≠c.addr := fun e => sep List.mem_cons_self (e ▸ List.mem_cons_of_mem v.addr (List.mem_map_of_mem hq))
        simpa [w,z,u,h,Store.put,FingerTree.Code.read,Finmap.lookup_insert_of_ne _ ne] using seen q (.tail _ hq)
      have sz : w.size=m.size := congrArg Finset.card fr.1.symm
      obtain ⟨n,tail,saved,keep,written,frame⟩ := ih ys eq w (fr.chain (by decide) (by decide) (by decide) ar)
        (fr.chain (by decide) (by decide) (by decide) br) dataTail (fun _ aa bb => sep (.tail _ aa) (.tail _ bb))
        ⟨curz,nil_,by simp [w,Store.put],zero,by simp [w,z,Store.put,Function.update],held⟩
      refine ⟨n,(Routine.while_step go (visit.sound 0 ev).1 tail).mono ?_ (by simp [sz]),saved,fr.trans keep,?_,?_⟩
      · change 12+2+(14*xs.length+1) ≤ _
        simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
      · intro q hq
        rcases List.mem_cons.mp hq with rfl|h
        · simp [FingerTree.Code.read,frame _ unique,w,z,u,h,Store.put,pt]
        · exact written q h
      · intro i hi
        exact (frame i (fun a => hi (.tail _ a))).trans (Finmap.lookup_insert_of_ne _ (fun e => hi (e ▸ List.mem_cons_self)))

/-- Refresh a permanent level list from the recreated merger's output.
All ancestor and descendant links and all unrelated records are unchanged.
Register six returns the original level list head. -/
theorem program_runs {d S} (m : Local) (slots out : List Cell) (loc : Point→ℕ)
    (level : JoinVisibility.HullList d m.heap S slots) (reply : JoinVisibility.HullList d m.heap S out)
    (handles : Published m.heap loc out) (separate : (slots.map Cell.addr).Disjoint (out.map Cell.addr))
    (atSlots : m.reg 0=head slots) (atOut : m.reg 4=head out) :
    ∃ n, program.Runs m n (14*slots.length+11) m.size ∧ n.reg 6=head slots ∧
      JoinVisibility.HullList d n.heap S slots ∧ Published n.heap loc slots ∧
      Preserves m.heap n.heap 3 ∧ ∀ i∉slots.map Cell.addr,n.heap.lookup i=m.heap.lookup i := by
  let u := ((m.put 6 (head slots)).put 1 .nil).put 3 (.scalar 0)
  let w := u.put 2 (.scalar (if slots.isEmpty then 0 else 1))
  have null : u.reg 1=.nil := by simp [u,Store.put,Function.update]
  have g := check_exec u slots atSlots null
  have init : warm.exec m=some w := by
    simp [warm,ops,Script.exec,Atom.exec,Assignment.eval,atSlots,u,w] at g ⊢
    exact g
  obtain ⟨n,run,root,frame,saved,elsewhere⟩ := scan_runs slots out (level.points.trans reply.points.symm) loc w
    level.chain reply.chain handles separate (head slots) ⟨atSlots,null,by simp [w,Store.put],by simp [w,u,Store.put,Function.update],
      atOut,by simp [w,u,Store.put,Function.update]⟩
  refine ⟨n,(Routine.seq_runs 0 (warm.sound 0 init).1 run).mono ?_ ?_,root,
    ⟨frame.chain (by decide) (by decide) (by decide) level.chain,level.points,level.handles⟩,saved,frame,elsewhere⟩
  · change 9+1+(14*slots.length+1) ≤ _;omega
  · change max m.size m.size≤_;simp

end DCH.JoinDelete.Physical.LocatorPublication
