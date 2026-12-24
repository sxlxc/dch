module

public import DCH.Hull.ChartBucketSeekSeeded
import Mathlib.Tactic

/-! Create the nonempty routing hierarchy and immediately insert a
further endpoint. The second pass receives its root and navigation
pointer from the first program's output registers. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys hiding Report
open Sentinels.Symbolic (Leaf Report)
open BucketMemory.Native.Historical (SideAt)
open Merger.Physical.BridgeCode (Script Atom ops)
open scoped Classical
local notation "p" => NavigationRoute.port

def extra (i : Fin 16) := Fin.natAdd (PageKeyMachine.Width+47) i
def handoff : Script (PageKeyMachine.Width+47+16) 6 := ops [
    .assignment (.copy (port 0) (port 20)),.assignment (.copy (port 1) (port 21)),
    .assignment (.copy (extra 0) (port 22)),.assignment (.copy (extra 1) (port 26))]
def create : FullProg := RegisterMap.program First.program (Fin.natAddEmb PageKeyMachine.Width)
def fromEmpty : WideProg := .seq (port 46) (create.bank 16) (.seq (port 46) (handoff.code (port 46)) routine)

variable {c post : Config} {epoch : Epoch} {q q' : Rows 6} {fb : Row} {m b : Fleet}
    {r : Report} {ids : List ℕ} {ticket : Point→ℕ} {i j n N M : ℕ}

theorem handoff_runs (s : Full) (e : Fin 16→Word) :
    ∃u : Full,∃f : Fin 16→Word,(handoff.code (port 46)).Runs (s.extend e) (u.extend f) 8 s.size ∧
      u.heap=s.heap ∧ u.reg (p 20)=s.reg (p 0) ∧ u.reg (p 21)=s.reg (p 1) ∧
      u.reg (p 22)=e 0 ∧ u.reg (p 26)=e 1 := by
  let a := s.extend e
  let v := (((a.put (port 20) (s.reg (p 0))).put (port 21) (s.reg (p 1))).put (port 22) (e 0)).put (port 26) (e 1)
  have reg (i) : a.reg (port i)=s.reg (p i) := by simp [a,port,Store.extend]
  have add (i) : a.reg (extra i)=e i := by simp [a,extra,Store.extend]
  have ne (i j) : extra i≠port j := by
    intro same
    have val := congrArg Fin.val same
    change PageKeyMachine.Width+47+i.val=PageKeyMachine.Width+j.val at val
    omega
  have eq (i j) : port i=port j ↔ i=j := by simp [port,NavigationRoute.port]
  have exec : handoff.exec a=some v := by
    simp [handoff,ops,Script.exec,Atom.exec,Assignment.eval,v,Store.put,eq,ne,reg,add]
  refine ⟨v.base (K:=16),v.extra (R:=PageKeyMachine.Width+47) (K:=16),?_,rfl,?_,?_,?_,?_⟩
  · rw [Store.extend_base];exact (handoff.sound (port 46) exec).1.mono (by decide) le_rfl
  · change v.reg (port 20)=_;simp [v,Store.put,eq]
  · change v.reg (port 21)=_;simp [v,Store.put,eq]
  · change v.reg (port 22)=_;simp [v,Store.put,eq]
  · change v.reg (port 26)=_;simp [v,Store.put]

theorem fromEmpty_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (s : Full) (e : Fin 16→Word) (old : Archive c s.heap m epoch q fb)
    (empty : epoch.tree.root=.empty) (blank : c.pages=∅)
    (logical : Stream.Legal c epoch ids ticket [r]) (large : 256≤c.exponent)
    (lo : s.reg (p 1)=.ptr i) (hi : s.reg (p 15)=.ptr j)
    (lower : SideAt fb c.tag q i (.key (Key.named c.tag r.lo)))
    (upper : SideAt fb c.tag q j (.key (Key.named c.tag r.hi)))
    (x : Leaf) (input : SideAt fb c.tag q n (.key (Key.named c.tag x)))
    (query : e 0=.ptr n) (degree_ : e 1=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃dst post b q' first v f time peak,
      fromEmpty.Runs (s.extend e) dst (41435+budget N M post (Stream.inserted post epoch [r]) x)
        (s.size+130+31*keyTime post (Stream.inserted post epoch [r]) x) ∧
      First.Done c epoch r q fb (small s) first m post b q' ∧
      Finished post (Stream.inserted post epoch [r]) fb b q' (first.reg 1) x 0 (initialRoot epoch r)
        n v f dst time peak := by
  obtain ⟨first,post,b,q',build,done⟩ := First.program_runs (small s) old empty blank logical lo hi lower upper
  let m' := RegisterMap.store (Fin.natAddEmb PageKeyMachine.Width) s.reg first
  have start_ : create.Runs s m' 41425 (s.size+86) := by
    have mapped := RegisterMap.runs First.program (Fin.natAddEmb PageKeyMachine.Width) s.reg build
    unfold small at mapped;rw [RegisterMap.store_gather] at mapped;exact mapped
  have inside (j) : m'.reg (p j)=first.reg j := RegisterMap.inside _ s.reg first.reg j
  obtain ⟨v,f,move,heap,page,side,key,g⟩ := handoff_runs m' e
  have actual : v.heap=first.heap := heap
  have ready := seeded done empty logical large
  rw [←actual] at ready
  have current := done.current
  have stable := done.stable
  rw [←actual] at current stable
  have size : 256≤post.exponent := by rw [done.next.exponent];exact large
  have selected : SideAt fb post.tag q n (.key (Key.named post.tag x)) := by rw [done.next.tag];exact input
  obtain ⟨dst,call,time,peak,out⟩ := bounded_runs limit compareTime v f current stable ready.root ready.cached
    ready.term done.next.reads ready.editable ready.unused ready.logical size x selected (key.trans query)
    (page.trans ((inside 0).trans done.root)) (side.trans (inside 1))
    (by rw [done.next.exponent];exact g.trans degree_)
  have both := Routine.seq_runs (port 46) (create.bank_runs e start_) (Routine.seq_runs (port 46) move call)
  have room := start_.output_size
  have eq : v.size=m'.size := congrArg (fun h => h.keys.card) heap
  exact ⟨dst,post,b,q',first,v,f,time,peak,both.mono (by omega) (by unfold space;omega),done,out⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
