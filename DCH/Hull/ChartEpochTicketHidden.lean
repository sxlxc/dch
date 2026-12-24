module

public import DCH.Hull.ChartEpochTicketRoute
public import DCH.Hull.ChartEpochTicketOne
import Mathlib.Tactic

/-! Run the ticket search, retirement, rank dispatch and complete journal for a hidden deletion. The same memory and cost witnesses cover all four stages. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {scope : Option (Finset ℕ)}

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Slot.Primary.Lift
open Buckets (Config)
open Buckets.Lines (Bench)
variable {W : Epoch.Registry.Wiring K} {a : State hs hp j} {cr : ℕ}
  {s t : Memory K 6} {h frame : Rows 6} {p : Point}


variable {Z : Bank P.wiring} {m : Store K 6}


open Buckets.Lines (Outside Contacts)
open Epoch.Group
variable {full : Bench} {after : Rows 6}


variable {cmd : SCall} {cs : List SCall} {links : Buckets.Lines.Links}
  {G : Driver K} {Y : Bank W} {idx : IndexState hp}

open Buckets (Fleet)
open IntervalTree.BucketMemory.Native (Joint Aligned Transition roomPeak roomCost)
open IntervalTree.BucketMemory (Valid Distinct)
variable {c : Config} {i l : ℕ} {f g : Fleet} {k : Rows 6} {r : Driver.Row}

variable {S : Scratch Y} {v : Roster.Image a} {addr : Address → ℕ} {td : TicketTree.Directory}

theorem Registered.finish (ok : Registered Y a a.data.idx [] m c f)
    (header : W.header.Stored j a.data.scan.ret m) :
    m.reg (Y.saved 19)=.nil ∧ Y.Equipped a m c f := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,fb,book,owner,tracked,lay,away,cells,
    remote,fixed,_⟩ := ok.queue
  obtain ⟨all_,release,nodup,cover,head⟩ := header.records
  let z : Roster.Image a := {v with all_:=all_}
  have index := tracked.indexed
  exact ⟨ok.stop,z,addr,td,dir,table,ids,x,w,H,mate,some fb,book,owner,
    ⟨⟨tracked.level,tracked.count,tracked.roster,release,nodup,cover,tracked.first,head⟩,
      ⟨index.index,index.unique,index.matches_,index.separate,index.names.below,index.names.read⟩,
      tracked.book⟩,⟨lay,away,cells⟩,fixed,ok.joint,ok.align,ok.valid,ok.distinct,remote⟩

set_option maxRecDepth 4096 in
theorem Bank.Equipped.erase_choice {A : ArchiveRows} (prior : Y.Equipped a ⟨s.extra,h⟩ c f scope A)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (alt : Routine 37 6) (permitted : Owner.Allows alt a p live) :
    let b := (a.erase p big live).ret
    let plan := emitErase a p big live
    ∃r after,(handoff W.erase (Y.branchWith alt)).Runs s r
      (Epoch.Registry.rate*(j+1)+8*j+157) (s.size+5) ∧
      r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      (∀i,(∀l,Y.saved l≠i) → W.Outside i → i≠W.header.live → i≠W.header.points →
        i≠W.header.arena → r.extra i=s.extra i) ∧
      ((Registered Y b a.data.idx plan.journal.ret ⟨r.extra,after⟩ c f A ∧
        (∀i∈c.area f,after.lookup i=h.lookup i) ∧
        (Visible a p live → Owner.rankZero a p live)) ∨
       Y.Higher a p big live r after scope) := by
  obtain ⟨v,addr,d,entry,_⟩ := prior.ready
  obtain ⟨t,k,run,heap,away,_,pres,_,_,output⟩ := W.erase_detail s eq dis entry p big live arg
  obtain ⟨q,read_,same,regs,_⟩ := recover_runs t heap output
  have ok : Passed Y a p q k frame c f scope A :=
    ⟨same.trans heap,away,s,h,t,eq,dis,prior,arg,run.mono le_rfl (Nat.le_add_right ..),pres,same,regs⟩
  obtain ⟨r,after,go,stored,sep,keep,post⟩ := ok.choice_runs big live alt permitted
  have full := Routine.seq_runs (port 0) run (Routine.seq_runs (port 0) read_ go)
  have := run.output_size
  have := read_.output_size
  refine ⟨_,_,full.mono (by omega) (by omega),stored,sep,
    fun i off tree live points arena => (keep i off).trans (by rw [regs];exact pres i tree live points arena),
    (post.imp_left ?_).imp_right (fun v => v.2)⟩
  rintro ⟨reg_,kept,low⟩
  refine ⟨reg_,?_,low⟩
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,start,_,_,fleet⟩ := prior
  obtain ⟨l,z,i,eq',dis',_,ext,_⟩ := W.erase_ticket s eq dis start p big live arg run
  have same_ : k=l := (Finmap.union_cancel away dis').mp (heap.symm.trans eq')
  subst l
  intro i hi
  exact (kept i hi).trans (ext.outside i (fleet.joint.live hi)
    (fun hit => fleet.away i (.inr (.inr (.inl hit))) hi)
    (fun hit => fleet.away i (.inr (.inr (.inr hit))) hi)).1

set_option maxRecDepth 4096 in
theorem Bank.Equipped.erase_prefix {A : ArchiveRows} (prior : Y.Equipped a ⟨s.extra,h⟩ c f scope A)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p) :
    let b := (a.erase p big live).ret
    let plan := emitErase a p big live
    ∃r after,(handoff W.erase Y.branch).Runs s r
      (Epoch.Registry.rate*(j+1)+8*j+157) (s.size+5) ∧
      r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      (∀i,(∀l,Y.saved l≠i) → W.Outside i → i≠W.header.live → i≠W.header.points →
        i≠W.header.arena → r.extra i=s.extra i) ∧
      ((Registered Y b a.data.idx plan.journal.ret ⟨r.extra,after⟩ c f A ∧
        (∀i∈c.area f,after.lookup i=h.lookup i) ∧
        (Visible a p live → Owner.rankZero a p live)) ∨
       Y.Higher a p big live r after scope) :=
  prior.erase_choice eq dis p big live arg (Owner.openOccurrence.code 0) (fun _ => .inr rfl)

theorem Bank.Equipped.occupancy {A : ArchiveRows} (prior : Y.Equipped a m c f scope A) :
    c.area f⊆m.heap.keys ∧ m.heap.keys.card≤c.space m.heap f := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,fleet⟩ := prior
  exact ⟨fleet.joint.live,fleet.joint.space⟩

theorem Bank.Equipped.growth {A : ArchiveRows} (prior : Y.Equipped a ⟨s.extra,h⟩ c f scope A)
    (eq : s.heap=h ∪ frame) (out : t.heap=k ∪ frame) (sep : k.Disjoint frame)
    (active : c.area f⊆k.keys) {n : ℕ} (bound : t.size≤s.size+n) :
    c.space k f≤c.space h f+n := by
  have right : s.size≤h.keys.card+frame.keys.card := by
    unfold Store.size
    rw [eq,Finmap.keys_union];exact Finset.card_union_le ..
  have left : t.size=k.keys.card+frame.keys.card := by
    unfold Store.size
    have apart : Disjoint k.keys frame.keys := Finset.disjoint_left.mpr (fun {_} hit => sep _ hit)
    rw [out,Finmap.keys_union,Finset.card_union_of_disjoint apart]
  have live : c.area f⊆h.keys := prior.occupancy.1
  unfold Config.space BucketMemory.Native.overhead
  rw [Finset.card_sdiff_of_subset active,Finset.card_sdiff_of_subset live]
  omega

set_option maxRecDepth 4096 in
theorem Bank.Equipped.erase_hidden (S : Scratch Y) (pub : Routine (9+K) 6)
    (prior : Y.Equipped a ⟨s.extra,h⟩ c f scope) (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (p : Point) (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (miss : ¬Visible a p live) :
    let b := (a.erase p big live).ret
    let dest := a.data.idx.db.links.actual.owner (a.book.tag p)
    ∃u k g n,(Routine.seq (port 0) (handoff W.erase Y.branch) (S.driver pub).program).Runs
      s u n (s.size+5+roomPeak f c.page dest) ∧ u.heap=k ∪ frame ∧ k.Disjoint frame ∧
      Registered Y b b.data.idx [] ⟨u.extra,k⟩ c g ∧ u.extra (Y.saved 19)=.nil ∧
      c.space k g≤c.space h f+5 ∧
      n+c.assets g≤c.assets f+Epoch.Registry.rate*(j+1)+8*j+383+roomCost f c.page true dest := by
  let b := (a.erase p big live).ret
  obtain ⟨r,after,go,heap,sep,_,post⟩ := prior.erase_prefix eq dis p big live arg
  rcases post with ⟨old,_⟩|high
  · have journal := hidden_journal a p big live miss
    rw [journal] at old
    have idxEq : b.data.idx=(one b a.data.idx (.erase (a.book.tag p))).ret.data := by
      have id := (erase_exact a p big live).index
      unfold Journal.publish at id
      rw [journal] at id
      exact id
    obtain ⟨u,k,g,n,loop,he,ds,result,space,bound⟩ := old.one_erase S pub heap sep
    have full := Routine.seq_runs (port 0) go loop
    have := go.output_size
    refine ⟨u,k,g,_,full.mono le_rfl (by omega),he,ds,?_,result.stop,
      space.trans (prior.growth eq heap sep old.joint.live go.output_size),by omega⟩
    change Registered Y b b.data.idx _ _ _ _
    rw [idxEq]
    exact result
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,seen,_⟩ := high
    exact (miss seen.seen).elim

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
