module

public import DCH.Hull.ChartSlotPeelAnchorPatch
import Mathlib.Tactic

/-! End-to-end ascent on the same two-level pair, with physical relay, routed manager, upper edit, patch and maintained vertical links. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

local notation "left_" => (v.leftBlock.lines.erase p)
local notation "right_" => (v.rightBlock.lines.erase p)

open Merger.Physical.SharedHandle.Alignment (locate)
open JoinDelete (inputsAt)
open Charged (Ledger JoinCall)
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
variable {e e' : Ledger} {ticks high : ℕ}
local notation "input_" => (packet v.chosen.lines p)
local notation "lowerRate" => (Compact.Zig.Port.Anchor.rate Books.rate)
local notation "lowerSpace" => (Compact.Zig.Port.Anchor.capacity Books.rate)

open JoinDelete.Physical.ReplyCopy (Passed)
open JoinDelete.Physical.ForkPath (Packet)
variable {first : Word}
def Climb (v : Layer hs ranks d p H) (e : Ledger) (s : Store 16 9)
    (e' : Ledger) (c : Store 16 9) (ticks high : ℕ) :=
  let L := packet v.chosen.lines p
  ∃t cost,
    relay.Runs s (t.put 15 (s.reg 0)) (8*L.length+32) (s.size+L.length) ∧
    PatchTrace v e t (s.reg 0) e' c cost high ∧ ticks=cost+8*L.length+33

private theorem accounting {x y z a b r : ℕ}
    (h : x+y≤z+(r+1360)*(1+a+b)) :
    x+8*a+33+y≤z+(r+1400)*(1+a+b) := by
  rw [Nat.add_mul] at h ⊢
  omega

theorem ascend_managed (ledger : Managed v.pair e) (linked : Online v.pair)
    (pending : Dormant v s.heap w) (curr : s.reg 8=.ptr v.y.addr)
    (win : Window d p v.chosen.lines v.nodeOf s)
    (active : Preserved s.heap v.nodeOf (pair v.leftCells v.rightCells v.side) p) (old : Old v) :
    ∃e' skip c ticks high,Climb v e s e' c ticks high ∧
      ticks+e'.phi≤e.phi+(lowerRate+1400)*(1+(input_).length+(report_).length) ∧
      high≤max (s.size+(input_).length+lowerSpace*(1+Compact.Zig.RimDelete.count v.before+
        (input_).length)) c.size ∧
      Went v w s c skip ∧ Scratch v c.heap ∧ Renewed v e' c.heap := by
  obtain ⟨Y,t,thread,go,fresh,pkt,more,arg,parent,feed⟩ := relay_args pending curr win active old
  obtain ⟨next,skip,c,cost,cap,run,paid,limit,done_,after_,scratch,again⟩ :=
    back ledger linked parent arg pkt feed
  have sz : t.size=s.size+(input_).length := by
    obtain ⟨cells,alloc,_,_,points,_⟩ := fresh
    have len : cells.length=(input_).length := by rw [←points,List.length_map]
    simpa only [Store.size,List.length_map,len] using alloc.size
  have room := done_.repaired.size
  rw [sz] at limit
  refine ⟨next,skip,c,_,_,⟨t,cost,go,run,rfl⟩,accounting paid,limit,
    ⟨done_.repaired.receipt,done_.repaired.window,done_.repaired.parent,
    retained done_,?_,⟨Y,t,thread,fresh,more,after_⟩,Y,t,thread,fresh,more,done_⟩,scratch,again⟩
  unfold volume at room
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
