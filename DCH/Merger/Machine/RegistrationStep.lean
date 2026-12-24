module

public import DCH.Merger.Machine.RegistrationFrame
public import DCH.Merger.Machine.FragmentLoop
import Mathlib.Tactic

/-! One loop body saves the next input shell before registration and
restores the source cursor afterwards. Both the charged execution and
its finite read/write footprint refer to the original packet. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Register
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open scoped Classical

def body (d : Bool) := (Fragment.straight [.read 0 1 8]).seq ((fragment d).seq (Fragment.straight [.copy 8 0]))
def handle (o : Option Old) (fresh_ : ℕ) := (o.map Old.handle).getD fresh_
def base (q : Cell) (o : Option Old) := (o.map (fun z => z.cell.base)).getD q.base
def mark (o : Option Old) := (o.map Old.flag).getD .nil
def count (o : Option Old) := if o.isSome then 0 else 1

structure Advanced (h : Storage) (n : Memory) (d : Bool) (dir : ℕ) (q : Cell) (qs : List Cell) (o : Option Old) (a : ℕ) : Prop where
  installed : Installed n.heap d dir q (o.map Old.cell) a (base q o) (mark o)
  patch : Patch h n.heap (writes q o)
  size : n.heap.keys.card=h.keys.card+count o
  next : n.regs 0=head qs
  zero : n.regs 2=.nil
  parent : n.regs 9=.ptr dir
  fields : ∀ i f w, f≠side d → f≠2 → read h i f=some w → read n.heap i f=some w

theorem step (d : Bool) (m : Memory) (dir : ℕ) (q : Cell) (qs : List Cell) (o : Option Old)
    (packet : m.regs 0=.ptr q.addr) (parent : m.regs 9=.ptr dir) (cx : Chain m.heap 1 (q::qs)) (pre : Prepared m.heap d dir q o) :
    ∃ n, (body d).Runs m n 20 (m.heap.keys.card+count o) ∧ Advanced m.heap n d dir q qs o (handle o m.fresh) := by
  let s := m.set 8 (head qs)
  have data := Chain.hasPayload cx List.mem_cons_self
  obtain ⟨row,lk,_,next,_,_⟩ := cx
  have rd := doRead (dst:=8) m packet (show FingerTree.Code.read m.heap q.addr 1=some (head qs) by simp [FingerTree.Code.read,lk,next])
  have start : (Fragment.straight [.read 0 1 8]).Runs m s 2 m.heap.keys.card := by
    simpa [Op.allocations] using Fragment.straight_run (m:=m) (n:=s) (ops:=[.read 0 1 8]) (by simp [runOps,rd,s])
  have pointer : s.regs 0=.ptr q.addr := by simpa [s,Memory.set,Function.update] using packet
  have par : s.regs 9=.ptr dir := by simpa [s,Memory.set,Function.update] using parent
  have ret (k : Memory) (eight : k.regs 8=s.regs 8) :
      (Fragment.straight [.copy 8 0]).Runs k (k.set 0 (head qs)) 2 k.heap.keys.card := by
    simpa [Op.allocations] using Fragment.straight_run (m:=k) (n:=k.set 0 (head qs)) (ops:=[.copy 8 0]) (by
      simp [runOps,Op.apply,Memory.set,eight,s])
  cases o with
  | none =>
    let t := argument d (loaded s none)
    let n := made t q.base dir (owners d q none)
    obtain ⟨created,installed,keys,_,eight,nine⟩ := fresh d s pointer par pre.1 data
    have run := Fragment.join start (Fragment.join created (ret n eight))
    have sz : n.heap.keys.card=m.heap.keys.card+1 := by change (made t q.base dir (owners d q none)).heap.keys.card=_;rw [keys,Finset.card_insert_of_notMem s.fresh_absent];rfl
    refine ⟨n.set 0 (head qs),run.weaken (by decide) ?_,installed,fresh_patch d s q dir,sz,by simp [Memory.set],?_,?_,?_⟩
    · have hs : s.heap=m.heap := rfl
      change max (max _ _) (max (max _ n.heap.keys.card) n.heap.keys.card)≤m.heap.keys.card+1
      rw [sz,hs];simp
    · cases d <;> simp [n,t,made,argument,loaded,Memory.set,Function.update]
    · simpa [Memory.set,Function.update] using nine.trans par
    · intro i f w _ field;exact fresh_fields d s q dir i f w (.inr field)
  | some z =>
    obtain ⟨entry_,apart⟩ := pre.2 z rfl
    let n := joined d s q z.cell z.handle
    obtain ⟨updated,installed,keys,_,eight,nine⟩ := collision d s pointer pre.1 entry_ data apart
    have run := Fragment.join start (Fragment.join updated (ret n eight))
    have sz : n.heap.keys.card=m.heap.keys.card := congrArg Finset.card keys
    refine ⟨n.set 0 (head qs),run.weaken (by decide) ?_,installed,collision_patch d s q z,by simpa [count,Memory.set] using sz,
      by simp [Memory.set],?_,?_,?_⟩
    · change max (max _ _) (max (max _ n.heap.keys.card) n.heap.keys.card)≤m.heap.keys.card+0
      simp [s,Memory.set,sz]
    · simp [n,joined,loaded,Memory.set,Function.update]
    · simpa [Memory.set,Function.update] using nine.trans par
    · intro i f w off back rd;exact (changed_read m.heap _ _ _ _ f (.inr off) (.inr back)).trans rd

end DCH.Merger.Physical.SharedHandle.Register
