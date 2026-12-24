module

public import DCH.Parametric.RecordRebase
public import DCH.Parametric.RecordComparison
import Mathlib.Tactic

/-! The real secondary state of the online kernel. Public insertion uses
the immutable row issued by the epoch book. Addressed deletion consumes
the checked primary's returned ticket packet. Both calls update the
named-chunk table, run the native record comparisons, and return the
projection of the same fixed-epoch operation with an amortized clock. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.RecordCatalog
open Kinetic Tournament ChainTree IntervalTree Sentinels.Symbolic.RecordKeys Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {V : Type} {E : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {hp : VerticalHeap V E}
  {j : ℕ} {b : TicketBook}

structure Applied (V : Type) where
  cells : Table
  idx : Sentinels.Symbolic.RecordKeys.Mutable V

def applyRows (hp : VerticalHeap V E) (decode : ℕ→Point) (j : ℕ) (idx : Sentinels.Symbolic.RecordKeys.Mutable V)
    (emitted : TimeM ℕ (Table×List RCall)) : TimeM ℕ (Applied V) :=
  let z := Sentinels.Symbolic.RecordKeys.run hp decode j idx emitted.ret.2
  ⟨⟨emitted.ret.1,z.ret.data⟩,emitted.time+z.time+1⟩

theorem applied_named (hp : VerticalHeap V E) (tag : Point→ℕ) (decode : ℕ→Point) (j : ℕ)
    (idx : Sentinels.Symbolic.Mutable V) (e : TimeM ℕ (Table×List RCall)) (cs : List SCall)
    (eq : e.ret.2=cs.map (Sentinels.Symbolic.RecordKeys.Call.named tag)) :
    let a := applyRows hp decode j (Sentinels.Symbolic.RecordKeys.Mutable.named tag idx) e
    let z := ExecSymbolic hp decode tag j idx cs
    a.ret.idx=Sentinels.Symbolic.RecordKeys.Mutable.named tag z.ret.data ∧ a.time=e.time+z.time+1 := by
  simp only [applyRows,eq,run_named,liftRun,ExecSymbolic];exact ⟨trivial,trivial⟩

def Resident.add {s : TaggedPhase hs hp b j} (r : Resident s) (p : Row) (large room fresh) (allowed : p.point∈b.domain)
    (named : p=Row.ofPoint b.tag p.point) : TimeM ℕ (Resident (s.install p.point large room fresh allowed).ret) :=
  let z := s.frame.add p.point large room fresh
  let e := addRows r.cells z.data p
  let a := applyRows hp b.decode j r.index e
  let proof := addRows_ok s.frame p.point large room fresh b.tag r.cells r.store
  let eq : e=addRows r.cells z.data (Row.ofPoint b.tag p.point) := congrArg (addRows r.cells z.data) named
  let map := LineMap.write s.owners p.point z.data.primary.address
  ⟨⟨a.ret.cells,a.ret.idx,by
      change HeapRows b.tag e.ret.1 (allPieces (z.after.store.views z.after.valid)) z.after.fresh
      rw [eq];exact proof.1
    ,by
      have cs : e.ret.2=(z.data.symbolic b.tag).map (Sentinels.Symbolic.RecordKeys.Call.named b.tag) := by
        rw [eq];exact proof.2.1
      have pr := applied_named hp b.tag b.decode j s.idx e _ cs
      change (applyRows hp b.decode j r.index e).ret.idx=Sentinels.Symbolic.RecordKeys.Mutable.named b.tag (z.data.execute hp b.decode b.tag j s.idx).ret
      rw [r.projection];simp only [Added.execute,(z.data.emit_ok b.tag).1];exact pr.1⟩,
    (s.frame.store.add hs (degree j) (rankBudget j) p.point).time+a.time+map.time+3⟩

def Resident.credit {s : TaggedPhase hs hp b j} (_ : Resident s) := s.balance+reserve s.frame

theorem Resident.add_ok {s : TaggedPhase hs hp b j} (r : Resident s) (p : Row) (large room fresh allowed named)
    (mon : Monotone E) :
    let a := r.add p large room fresh allowed named
    a.time+a.ret.credit ≤ r.credit+(symbolicFee hs hp+100020)*(j+1) := by
  let z := s.frame.add p.point large room fresh
  let e := addRows r.cells z.data p
  have et : e=addRows r.cells z.data (Row.ofPoint b.tag p.point) := congrArg (addRows r.cells z.data) named
  obtain ⟨_,cs,_⟩ := addRows_ok s.frame p.point large room fresh b.tag r.cells r.store
  have applied := (applied_named hp b.tag b.decode j s.idx e _ (et.symm ▸ cs)).2
  have raw := s.install_ok p.point large room fresh allowed mon
  have bonus := add_price s.frame p.point large room fresh b.tag r.cells r.store
  change (addRows r.cells z.data (Row.ofPoint b.tag p.point)).time+reserve z.after≤_ at bonus
  rw [←et] at bonus
  let time := (s.frame.store.add hs (degree j) (rankBudget j) p.point).time
  let owner := (LineMap.write s.owners p.point z.data.primary.address).time
  let kernel := s.install p.point large room fresh allowed
  let after_ := kernel.ret
  obtain ⟨_,_,raw⟩ := raw
  change time+(z.data.execute hp b.decode b.tag j s.idx).time+owner+3+after_.balance≤_ at raw
  have amount := (Rebuild.logBudget_mono s.frame.epoch.capacity).trans (log_capacity (j+1))
  change logBudget s.count≤j+3 at amount
  change e.time+reserve z.after≤reserve s.frame+100000*j at bonus
  change time+(applyRows hp b.decode j r.index e).time+owner+3+(after_.balance+reserve z.after)≤_
  rw [r.projection,applied]
  simp only [Added.execute,(z.data.emit_ok b.tag).1] at raw
  unfold credit
  nlinarith only [raw,bonus,amount,Nat.zero_le (z.data.emit b.tag).time,Nat.zero_le (symbolicFee hs hp)]

def eraseWork (hp : VerticalHeap V E) (decode : ℕ→Point) (j : ℕ) (t : Table) (idx : Sentinels.Symbolic.RecordKeys.Mutable V)
    (powers : Powers) (tree : Tree) (base : ℕ) (p : Row) (stream : List Ticket.Named) (hit : Bool) : TimeM ℕ (Applied V) :=
  let typed := rows powers stream
  let receipts := eraseRows t tree base (rankBudget j) p typed.ret hit
  let a := applyRows hp decode j idx receipts
  ⟨a.ret,typed.time+a.time⟩

def Receipt {s : TaggedPhase hs hp b j} (p : Point) (big : 256≤j) (mem : p∈s.live) :=
  let k := checkedRun (s.hit p) (s.LiveHit p) (s.actual_hit p mem)
  s.frame.erase k.ret.1.1 k.ret.1.2 k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono

theorem Receipt.line {s : TaggedPhase hs hp b j} (p : Point) (big mem) : (Receipt (s:=s) p big mem).data.primary.point=p := by
  let k := checkedRun (s.hit p) (s.LiveHit p) (s.actual_hit p mem)
  exact (Receipt (s:=s) p big mem).line.trans k.ret.2.2.2

end DCH.Parametric.Outer.Catalog.RecordCatalog
