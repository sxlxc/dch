module

public import DCH.Hull.ChartEpochTicketIssued
public import DCH.Hull.ChartEpochTicketPromoteRows
public import DCH.Hull.ChartEpochTicketBorrow
import Mathlib.Tactic

/-! Physical insertion through the start of the ordered publication queue. The primary work leaves the resident credit unchanged. -/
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

open IntervalTree.Incidence (Ref)

/-- Information used to transport the routing and endpoint records on
registration of a point. Fresh line registers are allowed. -/
structure Admission (c d : Config) (f : Fleet) (h k : Rows 6) : Prop where
  pages : d.pages=c.pages
  page : d.page=c.page
  root : d.root=c.root
  exponent : d.exponent=c.exponent
  active : ∀u,d.active u ↔ c.active u
  head : ∀u,c.active u → d.registry.nodes.address (.head u)=c.registry.nodes.address (.head u)
  line : ∀i,c.line i → d.extra .actual (.line i)=c.extra .actual (.line i)
  rows : ∀i∈c.area f,k.lookup i=h.lookup i

variable {A : ArchiveRows}

theorem Admission.before {d : Config} (now : Admission c d f k after)
    (same : ∀i∈c.area f,k.lookup i=h.lookup i) : Admission c d f h after :=
  ⟨now.pages,now.page,now.root,now.exponent,now.active,now.head,now.line,
    fun i hi => (now.rows i hi).trans (same i hi)⟩

theorem admission {b : Config} {old_ new_ : Rows 6} {B : TicketBook}
    (add : Buckets.Lines.Change c b old_ new_ links i l p)
    (same : ∀i∈c.area f,k.lookup i=h.lookup i) : Admission c (withBook b B) f h k := by
  refine ⟨add.pages.1,add.pages.2,?_,?_,add.active,add.heads,?_,same⟩
  · rcases add.result with ⟨rfl,_⟩|⟨_,rfl,_⟩ <;> rfl
  · rcases add.result with ⟨rfl,_⟩|⟨_,rfl,_⟩ <;> rfl
  · intro u hu
    rcases add.result with ⟨rfl,_⟩|⟨d,rfl,absent,_⟩
    · rfl
    · have ne : Ref.line u≠Ref.line l := fun eq => absent ((Ref.line.inj eq) ▸ hu)
      exact Function.update_of_ne ne _ _

set_option maxRecDepth 4096 in
theorem Issued.insert_with (big room fresh) {src₀ dst₀ : Shape j}
    (ok : Issued Y a p t h frame c f scope A src₀) (carry : Carries a p big room fresh src₀ dst₀) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    ∃r after d,Y.insert.Runs t r (2169*(j+1)+80075*plan.primary+1583)
      (t.size+334*plan.primary+35) ∧ r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Buffered Y b a.data.idx plan.journal.ret ⟨r.extra,after⟩ d f A (BlockImage.satisfies dst₀) ∧ Admission c d f h after ∧
      (∀i,(∀j,Y.saved j≠i) → r.extra i=t.extra i) := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,i,post,hit,coord,old,safe,fleet,protect,marked,input⟩ :=
    ok.ranks big room fresh
  obtain ⟨u,b,full,k,z,M,mate',d',e,js,held,next,inner_,owner,run,advanced,out,queue,_,spare,_,_,same,change,
    ext,cells,eq,_,_,heap,split_,dis,_⟩ :=
    registeredInsert_with a p big room fresh carry marked old.ranks input
  have away := (post.indexed.locate hit).2
  obtain ⟨after,cut,contacts,stable⟩ := safe.complete (h:=(Y.gather t).heap)
    ok.heap ok.disjoint (area post) hit away coord old.contacts same change ext cells eq heap split_ dis
  let y := (a.add p big room fresh).ret
  have part : Buckets.Lines.Restored (withBook b y.book) after full.heap frame z next td v.live :=
    ⟨cut.split,cut.apart,cut.read,cut.away,cut.tickets⟩
  obtain ⟨trim,apart⟩ := out.trim (Y.save_retained t full after) part
  have track := Y.track post stable (level_of_layout out.layout)
  obtain ⟨now,rows⟩ := fleet.promote safe hit ok.heap ok.disjoint old.ranks.stored old.ranks.names.decode
    change ext eq heap split_ dis cut.split trim.stored trim.cells trim.off apart
  have retained := protect.promote safe hit ok.heap ok.disjoint change ext eq heap split_ dis cut.split spare y.book
  have extra := retained.borrow trim.read trim.apart apart now.away
  let fb := ensureRow (withBook b y.book) p r
  have actual : ReadyQueue (withBook b y.book) (fixedRows M z mate') fb
      ((Y.save t full).extra (Y.saved 19)) (emitAdd a p big room fresh).journal.ret := by
    rw [Y.save_private _ (by decide) (by decide) (by decide)]
    exact ReadyQueue.of_ready queue
  have readable := actual.more (Buckets.PairPage.mask_keep z (packedRows M mate'))
  refine ⟨Y.save t full,after,withBook b y.book,Y.store_runs run,cut.split,cut.apart,
    ⟨⟨now.joint,now.align,now.valid,now.distinct,v,addr,td,d',e,js,k,z,M,mate',fb,next,
      owner,track,trim,apart,contacts,now.away,retained,advanced,readable⟩,
      borrowed A (fixedRows M z mate') fb,fb,?_,rfl,fun x hx => Option.some.inj (retained.cut x hx),
      ⟨now.joint,now.align,now.valid,now.distinct,v,addr,td,d',e,js,k,z,M,mate',fb,next,
        owner,track,trim,apart,contacts,now.away,extra,advanced,readable⟩,
      actual.more (Buckets.First.retain _ _)⟩,
    admission change rows,fun i ne => Y.save_kept i ne⟩
  intro i hi
  exact Finmap.mem_union.mpr (.inr hi)

set_option maxRecDepth 4096 in
theorem Issued.insert_runs (big room fresh) (ok : Issued Y a p t h frame c f scope A) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    ∃r after d,Y.insert.Runs t r (2169*(j+1)+80075*plan.primary+1583)
      (t.size+334*plan.primary+35) ∧ r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Buffered Y b a.data.idx plan.journal.ret ⟨r.extra,after⟩ d f A ∧ Admission c d f h after ∧
      (∀i,(∀j,Y.saved j≠i) → r.extra i=t.extra i) :=
  by
  obtain ⟨r,after,d,run,heap,sep,ready,post⟩ :=
    ok.insert_with big room fresh (carries_any a p big room fresh)
  exact ⟨r,after,d,run,heap,sep,ready.forget,post⟩

set_option maxRecDepth 4096 in
theorem Bank.Staged.add_with {src₀ dst₀ : Shape j}
    (prior : Y.Staged a ⟨s.extra,h⟩ c f scope A (BlockImage.satisfies src₀))
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big room fresh) (arg : Argument s p) (carry : Carries a p big room fresh src₀ dst₀) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    ∃r after d,(handoff W.add Y.insert).Runs s r
      ((Epoch.Registry.rate+2169)*(j+1)+80075*plan.primary+1591) (s.size+334*plan.primary+38) ∧
      r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Buffered Y b a.data.idx plan.journal.ret ⟨r.extra,after⟩ d f A (BlockImage.satisfies dst₀) ∧ Admission c d f h after ∧
      (∀i,(∀l,Y.saved l≠i) → W.Outside i → i≠W.header.live → i≠W.header.points →
        i≠W.header.arena → r.extra i=s.extra i) := by
  obtain ⟨v,addr,td,entry,_⟩ := prior.equipped.ready
  obtain ⟨t,k,run,heap,away,_,pres,_,output⟩ := W.add_detail s eq dis entry p big room fresh arg
  obtain ⟨q,read_,same,regs,point⟩ := recover_runs t heap output
  have ok : Issued Y a p q k frame c f scope A src₀ :=
    ⟨same.trans heap,away,point,s,h,t,eq,dis,prior,arg,run,pres,read_,same,regs⟩
  obtain ⟨r,after,d,go,stored,sep,post,step,keep⟩ := ok.insert_with big room fresh carry
  have full := Routine.seq_runs (port 0) run (Routine.seq_runs (port 0) read_ go)
  have := run.output_size
  have := read_.output_size
  refine ⟨r,after,d,full.mono ?_ (by omega),stored,sep,post,step.before ?_,
    fun i off tree live points arena => (keep i off).trans (by rw [regs];exact pres i tree live points arena)⟩
  · rw [Nat.add_mul]
    omega
  · obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,start,_,_,fleet,_⟩ := prior
    obtain ⟨l,_,_,_,_,_,_,_,eq',dis',_,ext,_⟩ := W.add_ticket s eq dis start p big room fresh arg run
    have same_ : k=l := (Finmap.union_cancel away dis').mp (heap.symm.trans eq')
    subst l
    intro i hi
    exact (ext.outside i (fleet.joint.live hi)
      (fun hit => fleet.away i (.inr (.inr (.inl hit))) hi)
      (fun hit => fleet.away i (.inr (.inr (.inr hit))) hi)).1

set_option maxRecDepth 4096 in
theorem Bank.Equipped.add_prefix (prior : Y.Equipped a ⟨s.extra,h⟩ c f scope A)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big room fresh) (arg : Argument s p) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    ∃r after d,(handoff W.add Y.insert).Runs s r
      ((Epoch.Registry.rate+2169)*(j+1)+80075*plan.primary+1591) (s.size+334*plan.primary+38) ∧
      r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Buffered Y b a.data.idx plan.journal.ret ⟨r.extra,after⟩ d f A ∧ Admission c d f h after ∧
      (∀i,(∀l,Y.saved l≠i) → W.Outside i → i≠W.header.live → i≠W.header.points →
        i≠W.header.arena → r.extra i=s.extra i) :=
  by
  obtain ⟨r,after,d,run,heap,sep,ready,post⟩ :=
    prior.staged.add_with eq dis p big room fresh arg (carries_any a p big room fresh)
  exact ⟨r,after,d,run,heap,sep,ready.forget,post⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
