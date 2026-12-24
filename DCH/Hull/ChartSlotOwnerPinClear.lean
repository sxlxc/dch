module

public import DCH.Hull.ChartSlotOwnerPinInsert
import Mathlib.Tactic

/-! Owner pointers survive every deferred deletion, and every bottom-rank deletion preserves the exact occurrences of other roots. -/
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

theorem Pins.hidden (old : Pins v db g book m H d) (p : Point) (big live)
    (off : ¬ Visible v p live) : Pins (v.erase p big live).ret db g book m H d := by
  obtain ⟨ranks,_,others⟩ := erase_order v p big live
  intro u hu
  rw [ranks] at hu
  by_cases same : u=Slot.target v p live
  · subst u
    intro q
    exact old _ hu ⟨q.node,q.cells,q.handle,q.thread,
      ⟨q.hull.chain,q.hull.points.trans (hidden_chain v p big live off),q.hull.handles⟩,q.count,q.vertical⟩
  · rw [others _ same];exact old _ hu

theorem Pins.retain {t : Host 24}
    (old : Pins v db g book m H d) (p : Point) (big live)
    (ok : Occupied v d db ids t m w frame H mate)
    (ext : Extends H J) (shield : Shield J K)
    (retained : ∀u∈v.data.frame.epoch.head.ranks.flatten,u≠Slot.target v p live →
      content k db u=content m db u)
    (mutations : ∀u∈v.data.frame.epoch.head.ranks.flatten,u≠Slot.target v p live →
      ∀a∈chain v u,next.lookup (g a)=book.lookup (g a))
    (selected : let r := Slot.target v p live
                ∀q : Root d K ((v.erase p big live).ret.data.frame.epoch.head.blocks.get r).lines
                  (content k db r).block,∀x∈q.cells,∃row,next.lookup (g x.point)=some row ∧
                    row 0=.ptr (db.addr r) ∧ row 1=.ptr x.addr) :
    Pins (v.erase p big live).ret db g next k K d := by
  obtain ⟨ranks,_,others⟩ := erase_order v p big live
  intro u hu
  rw [ranks] at hu
  by_cases same : u=Slot.target v p live
  · subst u;exact selected
  · rw [others _ same,retained _ hu same]
    obtain ⟨_,⟨prior⟩⟩ := ok.roots u hu
    intro q x hx
    have points := kept_cells prior q rfl rfl ext shield
    rw [←points] at hx
    have mem : x.point∈chain v u := by
      unfold chain;rw [←prior.hull.points];exact List.mem_map_of_mem hx
    rw [mutations _ hu same _ mem]
    exact old u hu prior _ hx

theorem clearPinned_safe (v : Tagged hs hp j) (p : Point) (big live) (s : Desk)
    (wait : Waiting v d db ids (handles (ports s)) m w H mate)
    (pins : Pins v db g book m H d)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame)
    (ptr : s.reg 8=.ptr (db.addr (Slot.target v p live)))
    (bottom : rankZero v p live) :
    ∃t k z K mate',clearSlot.Runs s t 27 (s.size+2) ∧ t.heap=z ∪ frame ∧ z.Disjoint frame ∧
      Waiting (v.erase p big live).ret d db ids (handles (ports t)) k z K mate' ∧
      Pins (v.erase p big live).ret db g book k K d ∧
      Kept H w mate K z mate' ∧ (∃J,Extends H J ∧ Shield J K) ∧ (∀q,Located d H q → Located d K q) ∧
      ∀i : Fin 37, 26 ≤ i.val → t.reg i=s.reg i := by
  obtain ⟨u,x,a,b,run,split_,sep,rel,new_⟩ := mint_runs s eq dis wait.release
  obtain ⟨more,ext,off⟩ := new_.waiting wait rel
  have root : PointsTo d (H.insert a blankNode) (u.reg 7)
      ((v.erase p big live).ret.data.frame.epoch.head.blocks.get (Slot.target v p live)) := by
    rw [new_.addr]
    exact empty_root (erased_present v p big live) (bottom_empty v p big live bottom)
  obtain ⟨t,k,z,K,last,regs,heap,free,done_,held,safe,retained⟩ :=
    submit_retaining v p big live u more split_ sep (new_.slot.trans ptr) root
      (fun _ i id => (Word.ptr.inj (new_.addr.symm.trans id)) ▸ off)
  have both := Routine.seq_runs 0 run last
  obtain ⟨_,_,orig⟩ := wait
  refine ⟨t,k,z,K,_,both.mono le_rfl (max_le le_rfl run.output_size),heap,free,done_,
    pins.retain p big live orig ext safe retained (fun _ _ _ _ _ => rfl) ?_,
    (new_.kept H mate).trans held,⟨_,ext,safe⟩,fun _ loc => safe.located (loc.more ext),
    fun i h => (congrFun regs i).trans (new_.extra _ h)⟩
  dsimp only
  intro q x hx
  have mem := List.mem_map_of_mem (f:=Merger.Physical.Cell.point) hx
  rw [q.hull.points,bottom_empty v p big live bottom,
    show UpperChain ∅=[] from (empty_rep 1).1.symm] at mem
  cases mem

theorem clearPinned_runs (v : Tagged hs hp j) (p : Point) (big live) (s : Desk)
    (wait : Waiting v d db ids (handles (ports s)) m w H mate)
    (pins : Pins v db g book m H d)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame)
    (ptr : s.reg 8=.ptr (db.addr (Slot.target v p live)))
    (bottom : rankZero v p live) :
    ∃t k z K mate',clearSlot.Runs s t 27 (s.size+2) ∧ t.heap=z ∪ frame ∧ z.Disjoint frame ∧
      Waiting (v.erase p big live).ret d db ids (handles (ports t)) k z K mate' ∧
      Pins (v.erase p big live).ret db g book k K d ∧
      Kept H w mate K z mate' ∧ (∀q,Located d H q → Located d K q) ∧
      ∀i : Fin 37, 26 ≤ i.val → t.reg i=s.reg i := by
  obtain ⟨t,k,z,K,mate',run,heap,free,done_,pins_,keep,_,loc,held⟩ :=
    clearPinned_safe v p big live s wait pins eq dis ptr bottom
  exact ⟨t,k,z,K,mate',run,heap,free,done_,pins_,keep,loc,held⟩

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
