module

public import DCH.Parametric.RecordKernel
import Mathlib.Tactic

/-! The addressed public erasure consumes output references through
their checked base tickets and physical exponent fields. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.RecordCatalog
open Kinetic Tournament ChainTree IntervalTree Sentinels.Symbolic.RecordKeys Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {V : Type} {E : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {hp : VerticalHeap V E}
  {j : ℕ} {b : TicketBook}

def Receipt.exposures {s : TaggedPhase hs hp b j} {p big mem} (stream : List Ticket.Named) :=
  stream=Ticket.named b.tag (Receipt (s:=s) p big mem).data.primary.exposed

theorem Receipt.issued {s : TaggedPhase hs hp b j} {p big mem} {q : Point}
    (m : q∈(Receipt (s:=s) p big mem).data.primary.exposed) : q∈b.domain := by
  let k := checkedRun (s.hit p) (s.LiveHit p) (s.actual_hit p mem)
  let z := Receipt (s:=s) p big mem
  let old := (s.frame.epoch.head.blocks.get k.ret.1.2.slot).lines
  have past : z.data.primary.exposed=JoinDelete.newlyVisible old (old.erase k.ret.1.2.line) := z.exposed
  rw [past] at m
  have pt : q∈old := Finset.mem_of_mem_erase (upperVertices_subset _ (mem_upperChain.mp (List.mem_filter.mp m).1))
  obtain ⟨i,c,got,on,valid,eq⟩ := (s.frame.epoch.valid.2.2.points _ q).1 pt
  apply (scope s).1
  exact eq ▸ deleted_live s.frame.epoch c i got valid

theorem receipt_origin {P : Merger.Program} {rep φ C} (machine : Merger.BaseIdentity P rep φ C) (id : Point→ℕ)
    {H : Type} {D : ℕ→ℕ} {A : Instance H D} (f : Frame (Ticket.certifiedSpec machine id) A j) (i : Address)
    (c : Cell (epochHeight j)) (read : f.epoch.head.directory.cells i=some c) (alive : c.live=true) (big : 256≤j) (mon : Monotone D) :
    let z := f.erase i c read alive big mon
    let before := f.epoch.head.blocks.get c.slot
    let after := z.after.epoch.head.blocks.get c.slot
    ∃ a∈before.block, ∃ b∈after.block, ∃ next, Ticket.Erased (Ticket.certified P id) a.form a.live (CleanBlock.bare a.tree) c.line next
      z.data.primary.hit (Ticket.named id z.data.primary.exposed) ∧ b.tree=next.tree := by
  let spec := Ticket.certifiedSpec machine id
  let z := f.erase i c read alive big mon
  let before := f.epoch.head.blocks.get c.slot
  let was := (f.epoch.valid.2.2.points _ _).2 ⟨i,c,read,rfl,alive,rfl⟩
  let out := Outer.erase spec before c.line was
  have run := (remove_origin spec f.store (rankBudget j) f.epoch.valid.2.2 i z.data z.returned).1
  have head : (f.store.head.erase spec f.epoch.valid.2.2 i).ret=some
    ⟨{f.store.head with blocks := (f.store.head.blocks.put c.slot out.block).ret,directory := f.store.head.directory.kill i},
      c.slot,c.line,before,out.hit,out.exposed⟩ := by
    simp only [Head.erase]
    split
    next bad => exact False.elim (by change f.epoch.head.directory.cells i=none at bad;rw [read] at bad;contradiction)
    next c' eq =>
      obtain rfl := Option.some.inj (eq.symm.trans read)
      simp only [alive,↓reduceDIte];rfl
  have cast := Option.some.inj (run.symm.trans head)
  have sys := (remove_origin spec f.store (rankBudget j) f.epoch.valid.2.2 i z.data z.returned).2.1
  have table : z.after.epoch.head.blocks.get c.slot=out.block := by
    change z.after.store.head.blocks.get c.slot=_
    rw [←z.updated,←sys,cast,Cache.get_put,ite_eq_left rfl]
  obtain ⟨a,ha,b,hb,next,call,tree⟩ := deletionPacket machine id before c.line was
  refine ⟨a,ha,b,table ▸ hb,next,?_,tree⟩
  change Ticket.Erased _ _ _ _ _ next z.data.primary.hit (Ticket.named id z.data.primary.exposed)
  rw [cast];exact call

def Resident.remove {s : TaggedPhase hs hp b j} (r : Resident s) (p : Row) (big mem) (supply : Powers)
    (ready : supply.ready) (allocated : supply.next=b.next) (named : p=Row.ofPoint b.tag p.point)
    (stream : List Ticket.Named) (packet : Receipt.exposures (s:=s) (p:=p.point) (big:=big) (mem:=mem) stream) :
    TimeM ℕ (Resident (s.remove p.point big mem).ret) := by
  let k := checkedRun (s.hit p.point) (s.LiveHit p.point) (s.actual_hit p.point mem)
  let z := Receipt (s:=s) p.point big mem
  let rc := eraseRows r.cells (s.frame.chunks.get k.ret.1.2.slot) s.frame.fresh (rankBudget j) p
    (rows supply stream).ret z.data.primary.hit
  let a := applyRows hp b.decode j r.index rc
  have ref := eraseRows_ok s.frame k.ret.1.1 k.ret.1.2 k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono b.tag r.cells r.store
  have back : Row.ofPoint b.tag k.ret.1.2.line=p := (congrArg (Row.ofPoint b.tag) k.ret.2.2.2).trans named.symm
  have rowsEq : (rows supply stream).ret=z.data.primary.exposed.map (Row.ofPoint b.tag) := by
    rw [packet];exact (rows_ok supply ready _ _ fun x m => allocated ▸ (b.named (Receipt.issued m)).1).1
  let e := eraseRows r.cells (s.frame.chunks.get k.ret.1.2.slot) s.frame.fresh (rankBudget j) (Row.ofPoint b.tag k.ret.1.2.line)
    (z.data.primary.exposed.map (Row.ofPoint b.tag)) z.data.primary.hit
  have both : HeapRows b.tag e.ret.1 (allPieces (z.after.store.views z.after.valid)) z.after.fresh ∧ e.ret.2=(z.data.symbolic b.tag).map (Sentinels.Symbolic.RecordKeys.Call.named b.tag) := ⟨ref.1,ref.2.1⟩
  have equiv : e=rc := by simp only [e,rc,back,rowsEq]
  rw [equiv] at both
  have pr := applied_named hp b.tag b.decode j s.idx rc _ both.2
  refine ⟨⟨a.ret.cells,a.ret.idx,both.1,?_⟩,k.time+(s.frame.store.remove hs (rankBudget j) s.frame.epoch.valid.2.2 k.ret.1.1).time+
    (rows supply stream).time+a.time+3⟩
  change (applyRows hp b.decode j r.index rc).ret.idx=Sentinels.Symbolic.RecordKeys.Mutable.named b.tag (z.data.execute hp b.decode b.tag j s.idx).ret
  rw [r.projection];simp only [Removed.execute,(z.data.emit_ok b.tag).1];exact pr.1

theorem Resident.remove_ok {s : TaggedPhase hs hp b j} (r : Resident s) (p : Row) (big mem supply ready allocated named stream packet)
    (mon : Monotone E) :
    let a := r.remove p big mem supply ready allocated named stream packet
    a.time+a.ret.credit≤r.credit+(symbolicFee hs hp+100020)*((j+1)+(E (j^4))^2) := by
  let k := checkedRun (s.hit p.point) (s.LiveHit p.point) (s.actual_hit p.point mem)
  let z := Receipt (s:=s) p.point big mem
  let rc := eraseRows r.cells (s.frame.chunks.get k.ret.1.2.slot) s.frame.fresh (rankBudget j) p
    (rows supply stream).ret z.data.primary.hit
  have rows_eq := rows_ok supply ready b.tag z.data.primary.exposed (fun x m => allocated ▸ (b.named (Receipt.issued m)).1)
  change stream=Ticket.named b.tag z.data.primary.exposed at packet
  rw [←packet] at rows_eq
  have back : Row.ofPoint b.tag k.ret.1.2.line=p := (congrArg (Row.ofPoint b.tag) k.ret.2.2.2).trans named.symm
  have price := erase_price s.frame k.ret.1.1 k.ret.1.2 k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono b.tag r.cells r.store
  have proof := eraseRows_ok s.frame k.ret.1.1 k.ret.1.2 k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono b.tag r.cells r.store
  let e := eraseRows r.cells (s.frame.chunks.get k.ret.1.2.slot) s.frame.fresh (rankBudget j) (Row.ofPoint b.tag k.ret.1.2.line)
    (z.data.primary.exposed.map (Row.ofPoint b.tag)) z.data.primary.hit
  have eq : e=rc := by simp only [e,rc,back,rows_eq.1]
  change e.time+3*z.data.primary.exposed.length+reserve z.after≤_ at price
  have cs : rc.ret.2=(z.data.symbolic b.tag).map (Sentinels.Symbolic.RecordKeys.Call.named b.tag) := eq ▸ proof.2.1
  have applied := (applied_named hp b.tag b.decode j s.idx rc _ cs).2
  have old := (s.remove_ok p.point big mem mon).2.2
  let time := (s.frame.store.remove hs (rankBudget j) s.frame.epoch.valid.2.2 k.ret.1.1).time
  let after_ := (s.remove p.point big mem).ret
  change k.time+(time+(z.data.execute hp b.decode b.tag j s.idx).time)+3+after_.balance≤_ at old
  change k.time+time+(rows supply stream).time+(applyRows hp b.decode j r.index rc).time+3+(after_.balance+reserve z.after)≤_
  rw [r.projection,applied,←eq,rows_eq.2]
  unfold credit;simp only [Removed.execute,(z.data.emit_ok b.tag).1] at old
  have amount := (Rebuild.logBudget_mono s.frame.epoch.capacity).trans (log_capacity (j+1))
  change logBudget s.count≤j+3 at amount
  nlinarith only [old,price,amount,Nat.zero_le (z.data.emit b.tag).time,Nat.zero_le (symbolicFee hs hp*j),Nat.zero_le (symbolicFee hs hp),Nat.zero_le ((E (j^4))^2)]

end DCH.Parametric.Outer.Catalog.RecordCatalog
