module

public import DCH.Hull.ChartSlotGrovePairPatch
import Mathlib.Tactic

/-! One upward recursion step, including both Replace calls and publication of the exact output window in the parent. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

open SingletonEdit (Counted)
open SingletonEdit.Upper (scope)
open SingletonEdit.Patch (Installed)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload firstWord ptr headAddr)
open Merger.Physical.SharedHandle (base_copy)

variable {pre post Xs Ys : List Merger.Physical.Cell} {ls : List Point}

open Merger.Physical.BridgeCode (Script Atom ops)
variable {Y E F : List Merger.Physical.Cell}

local notation "old_" => (v.pair.fork.lower)
local notation "top_" => (v.pair.fork.upper)

open JoinDelete.Physical.JoinVisibility (HullList)

theorem hull_splice (old : HullList d H S X) (cut : X=A++x::B) (at_ : x.point=p)
    (next_ : SingletonEdit.Counted K node (A++Y++B))
    (order : Y.map Merger.Physical.Cell.point=packet S p)
    (bases : ∀c∈Y,c.base=d.base c.point) : HullList d K (S.erase p) (A++Y++B) := by
  have split := old.points.symm
  rw [cut,List.map_append,List.map_cons,at_] at split
  have out := JoinDelete.chain_splice (Finset.notMem_erase p S)
    (upperClosure_mono (show (↑(S.erase p) : Set Point) ⊆ ↑S from Finset.erase_subset _ _))
    (fun a h ne => Finset.mem_erase.mpr ⟨ne,upperVertices_subset _ (mem_vertexFinset.mp h)⟩) split
  refine ⟨next_.chain.cells,?_,?_⟩
  · rw [List.map_append,List.map_append,order];exact out.symm
  · intro c hc
    simp only [List.mem_append] at hc
    rcases hc with (left|fresh)|right
    · exact old.handles _ (by rw [cut];simp [left])
    · exact bases _ fresh
    · exact old.handles _ (by rw [cut];simp [right])

theorem Patched.window (done_ : Patched v w s u t X Y loc name A B E F K) :
    Window d p v.lines v.root t :=
  let cnt : SingletonEdit.Counted t.heap v.root (E++Y++F) :=
    ⟨done_.upper.thread,done_.upper.count⟩
  ⟨done_.root,E,Y,F,cnt,hull_splice v.pair.fork.upperHull done_.input.top v.px cnt
    done_.input.returned.high.order done_.input.returned.high.base,
    done_.input.returned.high.order,done_.left,done_.right⟩

theorem Patched.both (done_ : Patched v w s u t X Y loc name A B E F K) :
    SingletonEdit.Counted t.heap v.child (A++X++B) ∧ SingletonEdit.Counted t.heap v.root (E++Y++F) :=
  ⟨done_.input.lower_ready done_.lower done_.upper,done_.upper.thread,done_.upper.count⟩

theorem Patched.frame (done_ : Patched v w s u t X Y loc name A B E F K)
    (res : Resolved v w s u skipped) (live : i∈s.heap.keys)
    (off : i∉v.pair.issued.ownedRows) : t.heap.lookup i=s.heap.lookup i := by
  have safe : shield v s i := ⟨live,fun h => off (v.pair.private_ h)⟩
  have prior := res.frame live safe.2
  have active : i∉publicNodes v := fun h => off (categories v h).1
  have new_ := done_.input.returned.fresh i safe
  rw [publicNodes,done_.input.bottom,done_.input.top] at active
  have bottom := done_.lower.away i (fun h => active (List.mem_append_left _ h))
    (fun h => new_ (List.mem_append_left _ h))
  have top := done_.upper.away i (fun h => active (List.mem_append_right _ h))
    (fun h => new_ (List.mem_append_right _ h))
  obtain ⟨row,lk⟩ := Finmap.mem_iff.mp live
  have eq (f) : FingerTree.Code.read t.heap i f=some (row f) :=
    (top f).trans ((bottom f).trans (Option.map_eq_some_iff.mpr ⟨_,prior.trans lk,rfl⟩))
  obtain ⟨r,hit,_⟩ := Option.map_eq_some_iff.mp (eq 0)
  have id : r=row := funext fun f => by simpa [FingerTree.Code.read,hit] using eq f
  rw [hit,lk,id]

def step : Routine 16 9 := .seq 0 resolve patch
def stepCost (v : Layer hs ranks d p H) (skipped : List Point) :=
  work v skipped+48*(packet v.lines p).length+133

structure Step (v : Layer hs ranks d p H) (w : Word) (s t : Store 16 9)
    (skipped : List Point) : Prop where
  receipt : Receipt v.before v.side p (packet v.chosen.lines p) skipped
  window : Window d p v.lines v.root t
  parent : t.reg 8=w
  frame : ∀i∈s.heap.keys,i∉v.pair.issued.ownedRows → t.heap.lookup i=s.heap.lookup i
  records : ∃u X Y loc name A B E F K,Resolved v w s u skipped ∧
    Patched v w s u t X Y loc name A B E F K

theorem step_runs (pending : Dormant v s.heap w)
    (passed : Passed s v.y.addr v.x.addr v.child w (head v.pair.fork.lower))
    (pkt : Packet d s.heap input_ (s.reg 1)) :
    ∃skipped t,step.Runs s t (stepCost v skipped) (s.size+volume v) ∧ Step v w s t skipped := by
  obtain ⟨skip,u,first,res⟩ := resolve_runs pending passed pkt
  obtain ⟨X,Y,loc,name,A,B,E,F,edits⟩ := res.edits
  obtain ⟨t,K,last,done_⟩ := patch_runs res edits
  exact ⟨skip,t,(Routine.seq_runs 0 first last).mono
    (by unfold stepCost;omega) (max_le le_rfl first.output_size),
    res.path,done_.window,done_.parent,fun _ hi off => done_.frame res hi off,
    u,X,Y,loc,name,A,B,E,F,K,res,done_⟩

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
