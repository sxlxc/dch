module

public import DCH.Hull.ChartEpochTicketHidden
public import DCH.Hull.ChartSlotArchivePrune
public import DCH.Hull.ChartEpochTicketCleanImage
import Mathlib.Tactic

/-! Keep every archived block and update its membership test on the same hidden erasure. -/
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

variable {past : Slot.Primary.Grove.Archived rep j}

set_option maxRecDepth 4096 in
theorem Bank.Staged.erase_stamped {A : ArchiveRows} (prior : Y.Staged a ⟨s.extra,h⟩ c f scope A (StoredMarks a past))
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (p : Point)
    (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (alt : Routine 37 6) (miss : ¬Visible a p live) :
    let b := (a.erase p big live).ret
    let plan := emitErase a p big live
    ∃r after,(handoff W.erase (Y.branchCases Owner.hidden alt)).Runs s r
      (Epoch.Registry.rate*(j+1)+62) (s.size+1) ∧
      r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      (∀i,(∀l,Y.saved l≠i) → W.Outside i → i≠W.header.live → i≠W.header.points →
        i≠W.header.arena → r.extra i=s.extra i) ∧
      Registered Y b a.data.idx plan.journal.ret ⟨r.extra,after⟩ c f A (StoredMarks b past) ∧
      (∀i∈c.area f,after.lookup i=h.lookup i) := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,old,guard_,fleet,trees,marks⟩ := prior
  obtain ⟨t,k,run,heap,away,_,pres,_,_,output⟩ := W.erase_detail s eq dis entry p big live arg
  obtain ⟨q,read_,same,regs,_⟩ := recover_runs t heap output
  obtain ⟨l,image,i,eq',dis',post,ext,ptr,hit,coord⟩ :=
    W.erase_ticket s eq dis entry p big live arg run
  have same_ : k=l := (Finmap.union_cancel away dis').mp (heap.symm.trans eq')
  subst l
  have held : W.Preserved s (loaded W q) := by
    intro l out count points arena
    rw [extra_loaded,regs];exact pres l out count points arena
  let u := Y.gather (loaded W q)
  have moved := old.move (Y.retain held h) (same.trans heap) ext
  have input : u.reg 38=.ptr i := by
    change (loaded W q).reg (port 4)=.ptr i
    simp only [loaded,Store.put,Function.update_self,regs,ptr]
  rw [←regs] at post
  obtain ⟨full,row,z,inner_,next,call,num,priorCut,lay,before,_,split_,delivered,added,edit,kept,queue,pins⟩ :=
    registeredStampedHidden_runs a p big live alt moved post.indexed.unique hit coord input miss
  have body := Y.branchCases_runs (t:=q) Owner.hidden alt call
  have code := Routine.seq_runs (port 0) run (Routine.seq_runs (port 0) read_ body)
  have safe := (old.separate.survive ext).1
  have first := same.trans heap
  have reps := Repointed.of_split before delivered added edit.rewrite.keys
  obtain ⟨after,cut,contacts,stable⟩ := reps.restore safe first away (area post) hit moved.contacts
  have transfer := reps.trim first away cut.split
  have update := moved.ranks.stamped (y:=(a.erase p big live).ret) priorCut rfl num lay before
    split_ delivered added pins edit
  obtain ⟨trim,separate⟩ := update.trim (Y.save_retained q full after) cut
  obtain ⟨now,stable_⟩ := transfer.residents (fleet.uptake ext)
  have spare : Spared H w mate H z mate := ⟨(outside_more kept H mate).spare⟩
  have protected_ := transfer.archive (guard_.uptake ext) first away before delivered cut.split spare
  rw [priorCut] at protected_
  have track := Y.track post stable (level_of_layout lay)
  have updated := (marks.clear trees.1 old.ranks.cells live edit).hidden big live kept
  refine ⟨_,after,code.mono (by omega) ?_,cut.split,cut.apart,?_,
    ⟨now.joint,now.align,now.valid,now.distinct,image,addr,td,dir,table,ids,x,z,H,mate,
      row,next,g,track,trim,separate,contacts,now.away,protected_,⟨trees.hidden p big live miss,updated⟩,?_⟩,?_⟩
  · have a := run.output_size
    have b := read_.output_size
    change max s.size (max t.size (max q.size (q.size+1)))≤_
    omega
  · intro i off tree live points arena
    rw [Y.save_kept i off,regs];exact pres i tree live points arena
  · change ReadyQueue _ _ _ ((Y.save q full).extra (Y.saved 19)) _
    rw [Y.save_private _ (by decide) (by decide) (by decide)]
    exact queue
  intro i hi
  exact (stable_ i hi).trans (ext.outside i (fleet.joint.live hi)
    (fun hit => fleet.away i (.inr (.inr (.inl hit))) hi)
    (fun hit => fleet.away i (.inr (.inr (.inr hit))) hi)).1

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
