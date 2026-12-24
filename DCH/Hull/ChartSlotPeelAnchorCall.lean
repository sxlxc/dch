module

public import DCH.Hull.ChartSlotPeelAnchorLedger
import Mathlib.Tactic

/-! A manager stays attached to the same surviving handles, independent of the ambient caller heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
open PointerMachine Merger Merger.Physical Merger.Physical.BridgeCode FingerTree.Code
open Merger.Physical.SourceSplice
open scoped Classical

variable {h k : Storage} {w : Word} {ids xs : List ℕ}

open JoinDelete.Physical.ForkPath.Borrowed
open JoinDelete.Physical.ExtractorMove (Local)
open Merger.Physical.SharedHandle.Alignment (locate Item)
open Merger.Physical.SharedHandle.Creation (Ready)
open JoinDelete.Physical.ForkPath (Packet)
open JoinDelete.Physical.ForkPath.Borrowed.Compact
variable {D : JoinDelete.Physical.Directory} {s t : Store 16 9}
    {m : FingerTree.Code.Memory} {dir l r i : ℕ} {A B : List Cell} {es : List Item}
    {I : Inputs} {p : Point} {d : Bool} {L : List Point} {loc : Point → ℕ}


variable {P Q Y : List Cell} {first : Word}


namespace Charged
open PaperReplace.Direct.Junction.Gaps
open PaperReplace.Direct
open Merger.Physical.SharedHandle
variable {start : Point → ℕ}

variable {e e' : Ledger} {ticks high : ℕ}
local notation "fresh_" => (I.report (I.replace d p L))
open Zig.Port.Anchor (capacity rate)
theorem call (valid : e.valid I (locate es)) (s : Store 16 9) (source : Merger.Physical.SharedHandle.Creation.Ready m I dir l r A B es) (same : m.heap=s.heap)
    (warm : Compact.Stored D dir l r A B I (locate es) s.heap)
    (slot : s.reg 0=.ptr i) (entry : FingerTree.Code.read s.heap i 3=some (.ptr (locate es p)))
    (packet : Packet D s.heap L (s.reg 1)) (fresh : ∀q∈L,q∉I.points)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive (I.replace d p L))
    (feed : Feed s.heap A B P Q p d L first)
    (addr : FingerTree.Code.read s.heap i 2=some (s.reg 15))
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃e' skipped t loc ticks high,JoinCall e s d p L first I e' t ticks high ∧
      e'.valid (I.replace d p L) loc ∧
      ticks+e'.phi≤e.phi+(Zig.Port.Anchor.rate Books.rate+5)*(1+L.length+(fresh_).length) ∧
      high≤s.size+Zig.Port.Anchor.capacity Books.rate*(1+Zig.RimDelete.count I+L.length) ∧
      Issued D s t dir l r A B es I d p L skipped loc ∧
      ∃xs ys,Compact.Stored D dir l r xs ys (I.replace d p L) loc t.heap ∧
        Operand.Index.Anchors t.heap xs ys P Q := by
  obtain ⟨u,send,hp,src,slot_,pkt,save⟩ := supply_runs (s.put 15 first)
    (s:=s) (first:=first) slot addr ⟨rfl,rfl,rfl,rfl⟩
  change u.heap=s.heap at hp
  change u.reg 0=s.reg 0 at slot_
  change u.reg 1=s.reg 1 at pkt
  have eq := public_current source (same ▸ warm.1.neighbors) (same ▸ warm.1.bridges)
  rw [same] at eq
  have heap := hp.trans eq.symm
  have house : Compact.Stored D dir l r A B I (locate es) u.heap := hp.symm ▸ warm
  have rev : Merger.Physical.SharedHandle.Creation.Ready ⟨m.regs,u.heap⟩ I dir l r A B es := by
    rw [hp,←same];exact source
  have arg : (sector u).reg 0=.ptr i := slot_.trans slot
  have field : FingerTree.Code.read u.heap i 3=some (.ptr (locate es p)) := by
    rw [heap,PaperReplace.public_frame _ _ _ _ _ (.inr (by decide))];exact entry
  have transfer : Packet D u.heap L (u.reg 1) := by
    rw [heap,pkt]
    exact packet_active packet fresh (heap ▸ house)
  obtain ⟨skipped,path⟩ := Zig.Trim.receipt rev legal away dis
  have gone : p∉L := fun h => fresh p h (upperVertices_subset _ (mem_upperChain.mp legal.exposed))
  obtain ⟨ans,links,v,loc,go⟩ := Zig.Port.Anchor.runs valid house rev rfl (fun _ _ => rfl)
    arg field transfer legal gone away dis private_ (feed.positions fresh src heap house)
  have order : u.heap.keys=s.heap.keys := by rw [heap];simp [publicFields]
  have sz : (sector u).size=s.size := congrArg Finset.card order
  obtain ⟨xs,ys,stored,attached,_⟩ := go.children
  have out := go.result
  have returned := go.owned
  refine ⟨nextLedger e I (I.replace d p L) ans links,skipped,v.extend (hold u),loc,_,_,
    ⟨u,send,ans,links,v,⟨_,_,_,_,_,_,_,_,_,_,go⟩,rfl,rfl,rfl,rfl⟩,go.routing,?_,?_,
    ⟨path,save.trans ⟨rfl,rfl,rfl,rfl⟩,?_,?_,?_,?_,sector u,heap,?_⟩,xs,ys,stored,attached⟩
  · have cost := go.paid
    unfold nextLedger Ledger.phi
    rw [Nat.add_mul];dsimp only
    omega
  · rw [←sz];exact go.space
  · intro a ha outside
    have held := out.frame a (show a∈u.heap.keys from order.symm ▸ ha) outside
    change v.heap.lookup a=u.heap.lookup a at held
    exact held.trans (congrArg (fun h => h.lookup a) hp)
  · intro c base
    exact out.coords c (hp.symm ▸ base)
  · rw [←sz];exact out.size
  · unfold sector;rw [Store.base_extend]
    intro ys hd ch j hj
    have present := returned ys hd ch j hj
    change j∉u.heap.keys ∨ _ at present
    rw [order] at present
    exact present
  · unfold sector;rw [Store.base_extend];exact out



end Charged
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
