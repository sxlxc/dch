module

public import DCH.Hull.ChartEpochTicketBranch
import Mathlib.Tactic

/-! The physical deletion branch returns either the exact queue for the updated state or the same owned heap with the selected root and occurrence loaded for descent. -/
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


theorem Bank.entry (Z : Bank W) {v : Roster.Image a} {addr td}
    (old : W.Entry a v addr td a.book ⟨t.extra,h⟩ scope) (level : Header.Level (full.reg 5) j) :
    W.Entry a v addr td a.book ⟨(Z.save t full).extra,h⟩ scope := by
  have same : Buckets.Lines.Intact h h td v.live := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  have ready := Z.track old same level
  exact ⟨⟨ready.level,ready.count,ready.roster,old.mounted.release,old.mounted.unique,
    old.mounted.cover,ready.first,(Z.save_kept _ Z.release).trans old.mounted.chain⟩,
    ready.indexed,ready.book⟩


variable {Y : Bank W} {c : Config} {f : Buckets.Fleet}
set_option maxRecDepth 4096 in
theorem Passed.choice_runs {A : ArchiveRows} (big : 256≤j) (live : p∈a.data.live)
    (alt : Routine 37 6) (permitted : Owner.Allows alt a p live)
    (ok : Passed Y a p t h frame c f scope A) :
    let b := (a.erase p big live).ret
    let plan := emitErase a p big live
    ∃r after,(Y.branchWith alt).Runs t r (8*j+149) (t.size+5) ∧ r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      (∀i,(∀l,Y.saved l≠i) → r.extra i=t.extra i) ∧
      ((Registered Y b a.data.idx plan.journal.ret ⟨r.extra,after⟩ c f A ∧
        (∀i∈c.area f,after.lookup i=h.lookup i) ∧
        (Visible a p live → Owner.rankZero a p live)) ∨
       (after=h ∧ Y.Higher a p big live r after scope)) := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,fb,book,g,i,post,hit,coord,old,safe,kept,fleet,input⟩ :=
    ok.erase_ranks big live
  let u := Y.gather (loaded W t)
  obtain ⟨full,run,num,result⟩ := registeredChoice_runs a p big live alt permitted old
    post.indexed.unique hit coord input
  have go := (Y.branchWith_runs (t:=t) alt run).mono (show _≤8*j+149 by omega)
    (max_le (Nat.le_add_right ..) (le_refl (t.size+5)))

  rcases result with
    ⟨row,k,z,M,next,inner_,priorCut,lay,heap,_,dis,eq,apart,spare,queue,pins,low⟩|⟨high,lay,heap,inc⟩
  · obtain ⟨after,cut,contacts,stable⟩ := safe.delete (h:=u.heap) ok.heap ok.disjoint
      (area post) hit old.contacts heap eq apart
    have update := old.ranks.prune (y:=(a.erase p big live).ret) priorCut rfl num lay heap dis eq apart pins
    obtain ⟨trim,separate⟩ := update.trim (Y.save_retained t full after) cut
    obtain ⟨now,stable_⟩ := fleet.retire ok.heap ok.disjoint heap eq apart cut.split
    have protected_ := kept.retire ok.heap ok.disjoint heap eq apart cut.split spare
    rw [priorCut] at protected_
    have track := Y.track post stable (level_of_layout lay)
    refine ⟨_,after,go,cut.split,cut.apart,fun i hi => Y.save_kept i hi,.inl
      ⟨⟨now.joint,now.align,now.valid,now.distinct,v,addr,td,dir,table,ids,k,z,M,next,
        row,book,g,track,trim,separate,contacts,now.away,protected_,trivial,?_⟩,stable_,low⟩⟩
    change ReadyQueue _ _ _ ((Y.save t full).extra (Y.saved 19)) _
    rw [Y.save_private _ (by decide) (by decide) (by decide)]
    exact queue
  · refine ⟨_,h,go,heap.trans ok.heap,ok.disjoint,fun i hi => Y.save_kept i hi,.inr ⟨rfl,?_⟩⟩
    have same : Y.gather (Y.save t full)=full := RegisterMap.gather_store ..
    refine ⟨v,addr,td,c,dir,table,ids,x,w,H,mate,fb,book,g,Y.entry post (level_of_layout lay),
      ?_,safe,?_,?_⟩
    · rw [same]
      have prior := old.ranks
      refine ⟨⟨lay,prior.tag,num.symm ▸ prior.count,?_,prior.off,prior.apart,prior.old,?_,?_,prior.names⟩,?_,?_⟩
      all_goals rw [heap]
      · exact prior.read
      · exact prior.cells
      · exact prior.stored
      · exact old.separate
      · exact old.contacts
    · rw [same];exact high
    · rw [same];exact inc

set_option maxRecDepth 4096 in
theorem Passed.branch_runs {A : ArchiveRows} (big : 256≤j) (live : p∈a.data.live)
    (ok : Passed Y a p t h frame c f scope A) :
    let b := (a.erase p big live).ret
    let plan := emitErase a p big live
    ∃r after,Y.branch.Runs t r (8*j+149) (t.size+5) ∧ r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      (∀i,(∀l,Y.saved l≠i) → r.extra i=t.extra i) ∧
      ((Registered Y b a.data.idx plan.journal.ret ⟨r.extra,after⟩ c f A ∧
        (∀i∈c.area f,after.lookup i=h.lookup i) ∧
        (Visible a p live → Owner.rankZero a p live)) ∨
       (after=h ∧ Y.Higher a p big live r after scope)) :=
  ok.choice_runs big live (Owner.openOccurrence.code 0) (fun _ => .inr rfl)

set_option maxRecDepth 4096 in
theorem Delivered.branch_runs (big live) (ok : P.Delivered X mono P.wiring.erase
    a (a.erase p big live).ret p cr t h frame)
    (ready : ∀m,P.Current X mono a cr m → ∃c f,Z.Equipped a m c f ∧ c.assets f≤cr) :
    let b := (a.erase p big live).ret
    let plan := emitErase a p big live
    ∃r after,Z.branch.Runs t r (8*j+149) (t.size+5) ∧ r.heap=after ∪ frame ∧ after.Disjoint frame ∧
      (((∃c f,Registered Z b a.data.idx plan.journal.ret ⟨r.extra,after⟩ c f ∧ c.assets f≤cr) ∧
        (Visible a p live → Owner.rankZero a p live)) ∨
       (after=h ∧ Z.Higher a p big live r after)) := by
  obtain ⟨c,f,start,credit⟩ := ok.passed big live ready
  obtain ⟨r,k,go,heap,dis,_,post⟩ := start.branch_runs big live
  refine ⟨_,_,go,heap,dis,post.imp_left ?_⟩
  exact fun ⟨registered,_,low⟩ => ⟨⟨c,f,registered,credit⟩,low⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
