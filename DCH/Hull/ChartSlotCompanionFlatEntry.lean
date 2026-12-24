module

public import DCH.Hull.ChartSlotCompanionFlatAttach
import Mathlib.Tactic

/-! Recover the exact extractor entry from the indexed Join and the private continuation. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
open PointerMachine HeapFrame JoinDelete JoinDelete.Physical ExtractorGate
open Merger.Physical (Cell Extends)
open Merger.Physical.SourceSplice (setField set_read set_keys Thread)
open Merger.Physical.SharedHandle (Creation.Ready)
open Merger.Physical.SharedHandle.Alignment (Item locate addresses)
open scoped Classical

variable {H K J L : Rows 9} {A B : List Cell} {d : JoinDelete.Physical.Directory}
  {S T : Finset Point} {l r child leaf root : ℕ} {m : ExtractorMove.Mem}
variable (q : Mounted H K d S T A B l r child leaf root)

open Merger.Physical (head Chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {X : List Cell} {s : ExtractorMove.Mem} {pivot : Cell}

open Grove.Prepare (PublicHeader)
variable {i : ℕ} {c : Cell}

open Grove.Prepare (PayloadAt TaggedRow)
open Grove.Prepare.Operand.Index (Indexed cache_address)
open JoinDelete.Physical.ForkPath (Detached Packet)
variable {p : Point} {w : Word} {ps : List Point}

open Paper
variable {a b : Tree} {send : Bool} {rep : Rows 9 → Tree → Prop}
  {budget : ℕ} {Q : Routine 16 9} {step : PhysicalStep Paper.Cache} {live : Point → Bool}

open Paper.Refresh (Placed Origin operation run_origin)
variable {cache : Paper.Cache} {table : Merger.LocatorTable} {f : Form}

open Lift (Start Kept reg directory)
open Lift.Companion (Packed native pin packed packed_runs withMarker)
variable {s_ : Lift.Companion.Packed 16} {arena frame : Rows 6} {heap : Rows 9}
  {mate : ℕ → ℕ} {g : Names}


open Lift.Companion (allocate allocated growing_allocate)
open Grove.Upward (readable External)
open PointerMachine.RecordFields
open FingerTree.Code.Link
variable {u v : Lift.Raw 26} {base : ℕ}

variable {t : Lift.Companion.Packed 16} {back : Rows 6} {next : ℕ → ℕ}

open Grove (Family)

variable {src : Driver}

open Grove Grove.Prepare Grove.Prepare.Operand.Index
open Parametric Kinetic
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rel : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rel φ C} {ranks : Finset ℕ}
  {x y : Cell} {node n : ℕ} {xs : List (Finset Point)} {work : ℕ}
  {before after_ : Descent.Machine} {last_ : Destination hs ranks d p K}
  {mid dst : ExtractorMove.Mem} {out : Block rel}

open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.SourceSplice (Extends.read)

variable {left right : Block rel} {Y : List Cell}

open Grove.Upward (Shipment roundPacket reports prepaid)
open JoinDelete.ReplyPath (remaining)


variable {dst_ : Driver}

variable {obj : Bearing hs ranks d K out root}
  {deck : Bearing hs ranks d K ((BlockState.primary hs).erase out p).ret root}

open Paper.Refresh (LowerTree)
open Lift.Companion (launch)
variable {target : Driver} {used : ℕ} {end_ : ExtractorMove.Mem}
local notation "halo" => native (fetch dst_) heap
local notation "delta" => Grove.packet out.lines p


namespace Flat

open Paper.Refresh (Promote.Leaf Promote.Stacks)
open Merger.Physical.SourceSplice (Chain.hasPayload build_chain chain_fields)
open Merger.Physical (Base)
variable {z : Cell} {f₀ : Fin 9}

variable {q}

variable (setup : Setup q m s) (ext : Extends K m.heap) (own : Owners H d leaf (S∪T))

open Paper.Refresh

variable (count : Counted H l)

open Merger.Physical.SourceSplice (shell_same base_not_shell ptr)
variable (index : Grove.Prepare.Operand.Index.Indexed q)

open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit₀" => (Merger.Physical.Handle.potential (Uniform.potential meter))
local notation "rate₀" => (Uniform.rate meter+412+437)
local notation "leafStep" => (CheckedRun.atForm publicOps (fun _ => true) Form.leaf)
variable {sib : Node Paper.Cache} {ys : List Point} {cm : Paper.Cache} {tab : Merger.LocatorTable}

variable {n_ : ExtractorMove.Mem}

open Lift.Companion (Open launch_runs finish finish_runs)

variable {area : Rows 6} {final : ℕ → ℕ}

open ForkPath
open Merger (LocatorTable CallResult)
variable {take : Bool}

variable {first : First q pivot ps cache table n_ b} {M : Rows 9}

variable {call : ActiveCall q pivot ps cache table n_ b (fetch target) heap J back frame next used}

open Lift (translated window renamed_read)
open Grove.Prepare.Operand.Index (create_runs join_growing)
local notation "indexJoin" => Grove.Prepare.Operand.Index.join

open JoinDelete.Physical.JoinLevel (rootOf blank)
variable {j : ℕ}

structure Entry (obj : Bearing hs ranks d K out root) (t : Lift.Companion.Packed 16) (J : Rows 9) where
  private_ : JoinDelete.Physical.Directory
  fixed : ∀p∈out.lines,private_.base p=d.base p
  pivot : Cell
  sub : Extends K J
  pair : Mounted obj.sub K private_ obj.left.lines obj.right.lines obj.A obj.B obj.i obj.j obj.child obj.owner root
  upper : pair.fork.upper=obj.pair.fork.upper
  before : pair.Entered (fun _ _ => True) (native t J) pivot true [] (lowerState pair)

theorem enter_reserved (obj : Bearing hs ranks d K out root)
    (canonical : vertexFinset out.lines=out.lines)
    (more : out.lines.Nonempty) (sub : Extends K J)
    (top : t.reg 12=.ptr root) (arg : t.reg 2=.ptr j) (empty_ : t.reg 0=.nil)
    (det : Detached (guest d (lifted p) i) J (lifted p) j) (hit : p∈UpperChain out.lines) :
    Nonempty (Entry obj t J) := by
  let e := guest d (lifted p) i
  have same (z) (hz : z∈out.lines) : e.base z=d.base z :=
    Function.update_of_ne (show z≠lifted p from fun eq => fresh_above hit (eq ▸ hz)) ..
  let pair := obj.pair.change (e:=e)
    (fun z hz => same z (by rw [obj.points];exact upperVertices_subset _ (mem_upperChain.mp hz)))
  have eq := obj.points
  rw [eq] at canonical more

  refine ⟨e,same,dead j e (lifted p),sub,pair,rfl,sub.trans (marker_ext _),obj.index,
    ?_,obj.counted,arg,top,more,lowerState_eq canonical,
    Detached.more det (marker_ext _),?_,?_,trivial⟩
  · intro z hz
    rw [same _ (by rw [eq];exact hz)]
    exact obj.owners_ z hz
  · rw [←eq]
    exact fresh_above hit
  intro _
  exact ⟨[],empty_,trivial,rfl,by simp,by simp⟩

theorem attach_runs (obj : Bearing hs ranks d K out root)
    (start : Start s_ arena frame K mate) (top : s_.reg 13=.ptr root)
    (canonical : vertexFinset out.lines=out.lines) (more : out.lines.Nonempty) :
    ∃t k J next, reserve.Runs s_ t 224 (s_.size+4) ∧ Start t k frame J next ∧
      Lift.Kept K arena mate J k next ∧ Nonempty (Entry obj t J) := by
  have head_ := thread_head obj.current.thread
  have ch := obj.current.thread.cells
  have points := obj.current.hull.points
  rw [←obj.points] at points
  generalize obj.pair.fork.upper=X at head_ ch points
  cases X with
  | nil =>
    have eq : (UpperChain out.lines).length=0 := by rw [←points];rfl
    rw [chain_length,canonical] at eq
    exact (Nat.ne_of_gt (Finset.card_pos.mpr more) eq).elim

  | cons x xs =>
    have hit : x.point∈UpperChain out.lines := by rw [←points];simp
    obtain ⟨edge,payload⟩ := Merger.Physical.SourceSplice.Chain.hasPayload ch List.mem_cons_self
    obtain ⟨t,k,J,next,i,j,go,after,held,sub,empty_,arg,root_,det⟩ :=
      reserve_runs (x:=x) start top head_ edge payload d
    exact ⟨t,k,J,next,go,after,held,enter_reserved obj canonical more sub root_ arg empty_ det hit⟩

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
