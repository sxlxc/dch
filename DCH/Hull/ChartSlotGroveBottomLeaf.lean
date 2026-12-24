module

public import DCH.Hull.ChartSlotGroveBottomWrite
import Mathlib.Tactic

/-! The bottom-rank branch restores the entire forest after allocating an empty node, committing the slot and publishing the retirement packets. -/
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

variable {J K : Rows 9} {k z : Rows 6}

open Grove
variable {fb : Fallback} {past : Archived rep j}

theorem clear_forest (v : Tagged hs hp j) (p : Point) (big live) (s : Desk)
    (wait : Waiting v d db ids (handles (ports s)) m w H mate)
    (pins : Pins v db g book m H d)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame)
    (ptr : s.reg 8=.ptr (db.addr (Slot.target v p live)))
    (bottom : rankZero v p live) (prior : ArchivedForest v past d db m H) :
    ∃t k z K mate',clearSlot.Runs s t 27 (s.size+2) ∧ t.heap=z ∪ frame ∧ z.Disjoint frame ∧
      Waiting (v.erase p big live).ret d db ids (handles (ports t)) k z K mate' ∧
      Pins (v.erase p big live).ret db g book k K d ∧
      ArchivedForest (v.erase p big live).ret (retireArchive v past p big live) d db k K ∧
      Kept H w mate K z mate' ∧ (∃J,Extends H J ∧ Shield J K) ∧ (∀q,Located d H q → Located d K q) ∧
      ∀i : Fin 37, 26 ≤ i.val → t.reg i=s.reg i := by
  obtain ⟨u,x,a,b,run,split_,sep,rel,new_⟩ := mint_runs s eq dis wait.release
  obtain ⟨more,ext,off⟩ := new_.waiting wait rel
  have root : Rooted hs m.keys d (H.insert a blankNode) (u.reg 7)
      ((v.erase p big live).ret.data.frame.epoch.head.blocks.get (Slot.target v p live)) := by
    rw [new_.addr]
    exact retired_root prior big bottom off
  obtain ⟨t,k,z,K,last,regs,heap,free,done_,held,safe,covered,retained⟩ :=
    submit_forest v p big live u more split_ sep (new_.slot.trans ptr) ⟨prior.1,fun i hi => (prior.2 i hi).more ext⟩ bottom root
  have both := Routine.seq_runs 0 run last
  obtain ⟨_,_,orig⟩ := wait
  refine ⟨t,k,z,K,_,both.mono le_rfl (max_le le_rfl run.output_size),heap,free,done_,
    pins.retain p big live orig ext safe retained (fun _ _ _ _ _ => rfl) ?_,covered,
    (new_.kept H mate).trans held,⟨_,ext,safe⟩,fun _ loc => safe.located (loc.more ext),
    fun i h => (congrFun regs i).trans (new_.extra _ h)⟩
  dsimp only
  intro q x hx
  have mem := List.mem_map_of_mem (f:=Merger.Physical.Cell.point) hx
  rw [q.hull.points,bottom_empty v p big live bottom,
    show UpperChain ∅=[] from (empty_rep 1).1.symm] at mem
  cases mem

set_option maxRecDepth 4096 in
theorem leaf_forest (v : Tagged hs hp j) (p : Point) (big live) (s : Desk)
    (ok : Lift.Layout c v d db ids s m w H mate (some fb))
    (pins : Pins v db g book m H d)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame)
    (ptr : s.reg 8=.ptr (db.addr (Slot.target v p live)))
    (arg : s.reg 33=incidence c p) (tag : c.tag=v.book.tag)
    (bottom : rankZero v p live) (prior : ArchivedForest v past d db m H) :
    let b := (v.erase p big live).ret
    let job := Journal.emitErase v p big live
    ∃t k z K mate',leaf.Runs s t 119 (s.size+5) ∧ t.heap=z ∪ frame ∧ z.Disjoint frame ∧
      Lift.Layout c b d db ids t k z K mate' (some fb) ∧ Kept H w mate K z mate' ∧
      ReadyQueue c z fb (t.reg 19) job.journal.ret ∧ Pins b db g book k K d ∧ ArchivedForest b (retireArchive v past p big live) d db k K := by
  obtain ⟨u,k,y,K,mate',step_,split_,sep,wait,named,covered,held,_,loc,same⟩ :=
    clear_forest v p big live s ok.ranks pins eq dis ptr bottom prior
  obtain ⟨t,z,run,heap,apart,ext,rel,regs,top,bot,queue⟩ :=
    leafPackets_runs u split_ sep wait.release ((same 33 (by decide)).trans arg)
      (ok.points _ live).active fb
  obtain ⟨h,fixed,cuts⟩ := ok.cuts
  have protected_ : Spared H w mate K z mate' := Spared.more ⟨held.spare⟩ ext
  have cap := step_.output_size
  refine ⟨t,k,z,K,mate',(Routine.seq_runs 0 step_ run).mono le_rfl (by omega),
    heap,apart,⟨regs.symm ▸ wait.more ext rel,
      ⟨h,fixed.kept protected_,cuts.change (top.trans (same 35 (by decide)))
        (bot.trans (same 36 (by decide)))⟩,?_⟩,held.trans (outside_more ext _ _),?_,named,covered⟩
  · intro q hq
    rw [erased_live] at hq
    have old := ok.points _ (Finset.mem_erase.mp hq).2
    exact (old.grow held (loc _ old.1) rfl).more ext
  · rw [bottom_journal _ _ _ _ bottom]
    rw [tag] at queue;exact queue

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
