module

public import DCH.Hull.ChartEpochTicketStampIssue
public import DCH.Hull.ChartSlotGroveEntry
import Mathlib.Tactic

/-! Insert into a fully current forest, latching every new point before publishing any reports. -/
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


open Slot.Primary.Grove (original Cover)
variable {A : ArchiveRows}

set_option maxRecDepth 4096 in
theorem Bank.Staged.add_stamped {past target : Slot.Primary.Grove.Archived rep j}
    (prior : Y.Staged a ⟨s.extra,h⟩ c f scope A (StoredMarks a past))
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big room fresh) (arg : Argument s p)
    (promote : ArchiveStep a p big room fresh past target) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    ∃r after d,(handoff W.add Y.insertStamped).Runs s r
      ((Epoch.Registry.rate+2169)*(j+1)+80075*plan.primary+1606) (s.size+334*plan.primary+38) ∧
      r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Buffered Y b a.data.idx plan.journal.ret ⟨r.extra,after⟩ d f A (StoredMarks b target) ∧ Admission c d f h after ∧
      (∀i,(∀l,Y.saved l≠i) → W.Outside i → i≠W.header.live → i≠W.header.points →
        i≠W.header.arena → r.extra i=s.extra i) := by
  obtain ⟨t,q,qrows,issue,read_,pres,arrived,free,unchanged,v,addr,td,dir,table,ids,
    x,w,H,mate,r,book,g,i,post,hit,coord,old,safe,fleet,protect,trees,marks,input⟩ :=
    prior.issue_stamp eq dis p big room fresh arg
  obtain ⟨u,b,full,k,z,M,mate',d',e,js,held,next,inner_,owner,run,advanced,out,queue,_,spare,_,_,same,change,
    ext,cells,eq,_,_,heap,split_,dis,flags⟩ :=
    registeredAdvance a p big room fresh promote trees marks old.ranks input
  have away := (post.indexed.locate hit).2
  obtain ⟨after,cut,contacts,stable⟩ := safe.complete (h:=(Y.gather q).heap)
    arrived free (area post) hit away coord old.contacts same change ext cells eq heap split_ dis
  let y := (a.add p big room fresh).ret
  have part : Buckets.Lines.Restored (withBook b y.book) after full.heap frame z next td v.live :=
    ⟨cut.split,cut.apart,cut.read,cut.away,cut.tickets⟩
  obtain ⟨trim,apart⟩ := out.trim (Y.save_retained q full after) part
  have track := Y.track post stable (level_of_layout out.layout)
  obtain ⟨now,rows⟩ := fleet.promote safe hit arrived free old.ranks.stored old.ranks.names.decode
    change ext eq heap split_ dis cut.split trim.stored trim.cells trim.off apart
  have retained := protect.promote safe hit arrived free change ext eq heap split_ dis cut.split spare y.book
  have extra := retained.borrow trim.read trim.apart apart now.away
  let fb := ensureRow (withBook b y.book) p r
  have actual : ReadyQueue (withBook b y.book) (fixedRows M z mate') fb
      ((Y.save q full).extra (Y.saved 19)) (emitAdd a p big room fresh).journal.ret := by
    rw [Y.save_private _ (by decide) (by decide) (by decide)]
    exact ReadyQueue.of_ready queue
  have readable := actual.more (Buckets.PairPage.mask_keep z (packedRows M mate'))
  have cert : StoredMarks y target ⟨d',e,js,k,z,M,mate',next,owner⟩ :=
    ⟨advanced,flags⟩
  have code := Routine.seq_runs (port 0) issue (Routine.seq_runs (port 0) read_ (Y.store_stamped run))
  have top := issue.output_size
  have sett : (Y.gather q).size≤t.size := read_.output_size
  refine ⟨Y.save q full,after,withBook b y.book,code.mono ?_ (by omega),cut.split,cut.apart,
    ⟨⟨now.joint,now.align,now.valid,now.distinct,v,addr,td,d',e,js,k,z,M,mate',fb,next,
      owner,track,trim,apart,contacts,now.away,retained,cert,readable⟩,
      borrowed A (fixedRows M z mate') fb,fb,?_,rfl,fun x hx => Option.some.inj (retained.cut x hx),
      ⟨now.joint,now.align,now.valid,now.distinct,v,addr,td,d',e,js,k,z,M,mate',fb,next,
        owner,track,trim,apart,contacts,now.away,extra,cert,readable⟩,
      actual.more (Buckets.First.retain _ _)⟩,
    (admission change rows).before unchanged,
    fun i off tree live points arena => (Y.save_kept i off).trans (pres i tree live points arena)⟩
  · rw [Nat.add_mul];omega
  intro i hi
  exact Finmap.mem_union.mpr (.inr hi)


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
