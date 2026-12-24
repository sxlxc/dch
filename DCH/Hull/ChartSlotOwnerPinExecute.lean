module

public import DCH.Hull.ChartSlotOwnerPinDone
import Mathlib.Tactic

/-! Start at the tagged erase interface. The visibility read, first-rank scan, bottom publication and complete vertical walk execute on one packed machine. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
variable {fb : Fallback} {archive : Rows 6} {t : Desk}

def enterVia (code : Code37) : Code37 := .seq 0 (openOccurrence.code 0) code
def eraseVia (code : Code37) : Code37 := remove (enterVia code)
def enterVertical : Code37 := enterVia Descent.program
def eraseVertical : Code37 := remove enterVertical

set_option maxRecDepth 4096 in
theorem eraseVia_runs (v : Tagged hs hp j) (p : Point) (big live)
    (s : Desk) (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (eq : s.heap=w ∪ (book ∪ frame)) (dis : w.Disjoint (book ∪ frame))
    (apart : book.Disjoint frame) (old : Pins v db g book m H d) (origin : Origin c g frame p)
    (stored : Registry.Native.At c.registry c.extra archive v.data.idx.db.links)
    (reads : Preserves archive s.heap)
    (arg : s.reg 33=incidence c p) (tag : c.tag=v.book.tag)
    (code : Code37) (stage : Rows 9 → Desk → Prop)
    (issued : ∀a,Positive v p big live db m H d a →
      Lift.Layout c v d db ids a m w H mate (some fb) →
      a.heap=w ∪ (book ∪ frame) → w.Disjoint (book ∪ frame) →
      ∃t z K time, code.Runs a t time a.size ∧ (∀i : Fin 37, 33 ≤ i.val → t.reg i=a.reg i) ∧
        Descent.Ready t K mate z (book ∪ frame) ∧ Kept H w mate K z mate ∧ stage K t ∧
        time+15*reserve z K d (v.erase p big live).ret.data.live ≤
          15*reserve w H d v.data.live+180) :
    let b := (v.erase p big live).ret
    ∃t z K cost, (eraseVia code).Runs s t cost (s.size+5) ∧
      cost+15*reserve z K d b.data.live ≤ 15*reserve w H d v.data.live+8*j+218 ∧
      (Returned v p big live db ids c fb d g book frame w z H K mate t ∨
       (stage K t ∧
         Descent.Ready t K mate z (book ∪ frame) ∧ Kept H w mate K z mate ∧
         t.reg 33=incidence c p ∧ t.reg 35=s.reg 35 ∧ t.reg 36=s.reg 36)) := by
  dsimp only
  obtain ⟨_,_,state⟩ := ok.ranks
  by_cases seen : Visible v p live
  · let u := unpacked s (ownerAt c v p)
    have prior : Lift.Layout c v d db ids u m w H mate (some fb) := marked_layout ok
    have lay : Layout book w frame u := Layout.opened eq dis apart
    obtain ⟨x,run,hold,ptr,test_⟩ := probe_runs v p live big u prior.ranks lay (old.position state)
      origin arg seen
    have size : x.size=s.size := congrArg (fun h : Rows 6 => h.keys.card) hold.heap
    have handle : x.reg 33=incidence c p := (hold.same 33 (by decide) (by decide)).trans arg
    have finish {t : Desk} {time peak : ℕ}
        (entry : (Routine.branch atZero leaf (enterVia code)).Runs x t time peak)
        (space : peak≤x.size+5) :
        (eraseVia code).Runs s t (8*j+23+time) (s.size+5) := by
      have call := Routine.seq_runs 0 run entry
      have full := eraseEntry_runs v p live s stored reads arg (ok.points _ live).active
        (congrFun tag p) retireTicket (mainBranch (enterVia code))
        (t:=t) (time:=8*j+15+time) (peak:=s.size+5) (by
          rw [ite_eq_left seen]
          exact call.mono (by omega) (by change max s.size peak≤_;omega))
      exact full.mono (by omega) (max_le (Nat.le_add_right ..) le_rfl)
    by_cases bottom : rankZero v p live
    · obtain ⟨t,k,z,K,mate',call,heap,free,result,spare,⟨J,ext,safe⟩,queue,links⟩ :=
        leafPinned_safe v p big live x (hold.reuse prior) old (hold.heap.trans eq) dis ptr handle tag bottom
      have yes : atZero.target x=some true := test_.trans (by simp [bottom])
      have enter := Routine.branch_runs (Q:=(enterVia code)) yes call
      have full := finish enter (by omega)
      have done_ : Returned v p big live db ids c fb d g book frame w z H K mate t :=
        ⟨queue,heap,free,⟨k,mate',result,links,spare⟩,
          fun _ _ _ occ => safe.vertical.occurrence ((Above.extend ext).occurrence occ),fun _ => bottom⟩
      have cap := done_.prepaid eq dis full.output_size
      exact ⟨t,z,K,_,full,by omega,.inl done_⟩
    · obtain ⟨a,call,heap,kept,entry⟩ := openOccurrence_runs v p live x (hold.reuse prior).ranks
        (hold.layout lay) old origin handle ptr seen
      have use_ : Chosen x a := ⟨heap,fun i h _ => kept i h⟩
      have pos : Positive v p big live db m H d a := ⟨seen,bottom,entry,traversal v p big live seen⟩
      obtain ⟨t,z,K,time,go,fixed,ready,retain,reach,budget⟩ :=
        issued a pos (use_.reuse (hold.reuse prior)) (heap.trans (hold.heap.trans eq)) dis
      have walk := Routine.seq_runs 0 call go
      have no : atZero.target x=some false := test_.trans (by simp [bottom])
      have enter := Routine.branch_runs (P:=leaf) (Q:=(enterVia code)) no walk
      have full := finish enter (by have cap := call.output_size;omega)
      have saved (i : Fin 37) (h : 33 ≤ i.val) : t.reg i=s.reg i := by
        rw [fixed i (by omega),kept i (by omega),hold.same i (by omega) (by omega)]
        simp [u,unpacked,Store.put,Function.update_of_ne (show i≠8 by omega),
          Function.update_of_ne (show i≠9 by omega)]
      exact ⟨t,z,K,_,full,by omega,.inr
        ⟨reach,ready,retain,(saved 33 (by decide)).trans arg,saved 35 (by decide),
          saved 36 (by decide)⟩⟩
  · obtain ⟨t,k,run,wait,heap,free,same,top,bot,cards,queue⟩ :=
      eraseAndPublish_hidden (mainBranch (enterVia code)) v p big live s ok.ranks eq dis ok.points
        stored reads fb arg tag seen
    have protected_ : Spared H w mate H k mate := ⟨(outside_more same H mate).spare⟩
    obtain ⟨h,fixed,cuts⟩ := ok.cuts
    have done_ : Returned v p big live db ids c fb d g book frame w k H H mate t :=
      ⟨queue,heap,free,⟨m,mate,⟨wait,⟨h,fixed.kept protected_,cuts.change top bot⟩,cards⟩,
        old.hidden _ _ _ seen,protected_⟩,fun _ _ _ occ => occ,fun h => (seen h).elim⟩
    have cap := done_.prepaid eq dis (run.output_size.trans (by omega))
    exact ⟨t,k,H,41,run.mono le_rfl (by omega),by omega,.inl done_⟩

set_option maxRecDepth 4096 in
theorem eraseVertical_runs (v : Tagged hs hp j) (p : Point) (big live)
    (s : Desk) (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (eq : s.heap=w ∪ (book ∪ frame)) (dis : w.Disjoint (book ∪ frame))
    (apart : book.Disjoint frame) (old : Pins v db g book m H d) (origin : Origin c g frame p)
    (stored : Registry.Native.At c.registry c.extra archive v.data.idx.db.links)
    (reads : Preserves archive s.heap)
    (arg : s.reg 33=incidence c p) (tag : c.tag=v.book.tag) :
    let b := (v.erase p big live).ret
    ∃t z K cost, eraseVertical.Runs s t cost (s.size+5) ∧
      cost+15*reserve z K d b.data.live ≤ 15*reserve w H d v.data.live+8*j+218 ∧
      (Returned v p big live db ids c fb d g book frame w z H K mate t ∨
       (∃n,Reached v p big live db m H K d n t ∧
         Descent.Ready t K mate z (book ∪ frame) ∧ Kept H w mate K z mate ∧
         Backlinks H K n ∧ t.reg 33=incidence c p ∧ t.reg 35=s.reg 35 ∧ t.reg 36=s.reg 36)) := by
  obtain ⟨t,z,K,cost,run,budget,out⟩ := eraseVia_runs v p big live s ok eq dis apart old origin
    stored reads arg tag Descent.program
    (fun K t => ∃n,Reached v p big live db m H K d n t ∧ Backlinks H K n) (by
      intro a pos prior heap free
      obtain ⟨t,z,K,n,go,fixed,ready,retain,change,reach,budget⟩ := descent_prepaid pos prior heap free
      exact ⟨t,z,K,_,go,fun i h => fixed i (by omega),ready,retain,⟨n,reach,change⟩,by omega⟩)
  refine ⟨t,z,K,cost,run,budget,?_⟩
  rcases out with complete|⟨⟨n,reach,links⟩,ready,keep,regs⟩
  · exact .inl complete
  · exact .inr ⟨n,reach,ready,keep,links,regs⟩

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
