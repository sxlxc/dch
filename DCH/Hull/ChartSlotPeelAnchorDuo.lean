module

public import DCH.Hull.ChartSlotPeelAnchorLower
import Mathlib.Tactic

/-! The caller passes the uncopied lower report to the upper cache and restores the vertical links. -/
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
def Duo (v : Layer hs ranks d p H) (e : Ledger) (s : Store 16 9) (first : Word)
    (e' : Ledger) (u : Store 16 9) (ticks high : ℕ) :=
  let L := packet v.chosen.lines p
  let R := packet v.lines p
  ∃a t b cost cap,
    JoinCall e s v.side p L first v.before e' a cost cap ∧
    traverse.Runs a t (21*R.length+13) a.size ∧
    (routing.code 0).Runs t b 10 t.size ∧
    linkedCall.Runs b u (linkedCost R R []) (b.size+2*R.length+R.length) ∧
    ticks=cost+21*R.length+13+10+linkedCost R R []+3 ∧
    high=max cap u.size

def Pin (v : Layer hs ranks d p H) (e : Ledger) (w : Word) (s u : Store 16 9)
    (skip : List Point) (P Q : List Vertex) :=
  ∃a t b : Store 16 9,∃loc name X,Lower v s t skip loc ∧ b.heap=t.heap ∧
    Upper v b u name ∧ Carry v w (t.reg 0) u ∧
    Backing v a loc P Q ∧ Scanned a.heap t.heap X ∧ e.valid v.after loc

theorem Pin.anchors (h : Pin v e w s u skipped P Q) : Anchored v w s u skipped P Q := by
  obtain ⟨a,t,b,loc,name,X,low,same,high,carry,back,scan,_⟩ := h
  exact ⟨a,t,b,loc,name,X,low,same,high,carry,back,scan⟩

theorem duplex (ledger : Managed v.pair e) (active : Online v.pair) (pending : Dormant v s.heap w)
    (passed : Passed s v.y.addr v.x.addr v.child w (head v.pair.fork.lower))
    (pkt : Packet d s.heap input_ (s.reg 1)) (feed : Fresh v s P Q first) :
    ∃e' skip u ticks high,Duo v e s first e' u ticks high ∧
      ticks+e'.phi≤e.phi+(lowerRate+1210)*(1+(input_).length+(report_).length) ∧
      high≤max (s.size+lowerSpace*(1+Compact.Zig.RimDelete.count v.before+(input_).length)) u.size ∧
      Resolved v w s u skip ∧ Attached v u P Q ∧ Pin v e' w s u skip P Q := by
  obtain ⟨e',skip,a,loc,cost,cap,lower,next,paid,space,src,xs,ys,stored,anchors⟩ :=
    managed_lower ledger active pending passed pkt feed
  obtain ⟨X,piece⟩ := lower_piece src
  obtain ⟨t,wiring,low,part,below,scan⟩ := traverse_runs src piece (hops stored anchors piece)
  obtain ⟨b,send,heap,carry,slot,arg,front⟩ := routing_runs pending low passed
  obtain ⟨u,name,second,high⟩ := linkedUpper_runs active pending low heap slot arg
  have sz : b.size=t.size := congrArg (fun h : Rows 9 => h.keys.card) heap
  have left := low.size
  rw [v.lower.2.1,v.lower.2.2.2.2] at left
  have right := high.size
  rw [(extractor v.hit).2.1,(extractor v.hit).2.2.2.2] at right
  have stable := carry.saved high.saved
  refine ⟨e',skip,u,_,_,⟨a,t,b,cost,cap,lower,wiring,send,second,rfl,rfl⟩,?_,
    max_le_max space le_rfl,
    ⟨pending,low.receipt,?_,t,b,loc,name,low,heap,high,stable⟩,
    ⟨X,loc,?_,through_upper pending low heap high part below⟩,
    a,t,b,loc,name,X,low,heap,high,stable,⟨xs,ys,stored,anchors⟩,scan,next⟩
  · simp only [linkedCost,List.length_nil]
    rw [Nat.add_mul] at paid ⊢
    omega
  · unfold volume;omega
  rw [stable.reply];exact lower_through pending low heap high part

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
