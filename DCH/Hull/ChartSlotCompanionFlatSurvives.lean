module

public import DCH.Hull.ChartSlotCompanionFlatRate
import Mathlib.Tactic

/-! Every surviving occurrence keeps its physical address on the rebuilt extractor. -/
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

variable {entry : Entry obj s_ heap}

variable {created : Created hs ranks d out cache table (fetch target) J back frame next used}

structure Survives (d : JoinDelete.Physical.Directory) (M : Rows 9) (root : ℕ)
    (S : Finset Point) (X : List Cell) (v : Cell) : Prop where
  live_ : ∃pre post,X=pre++v::post ∧ Thread M root (pre++post) ∧
    JoinVisibility.HullList d M (S.erase v.point) (pre++post)
  count : FingerTree.Code.read M root 2=some (.scalar (UpperChain (S.erase v.point)).length)

theorem thin {pre post : List Cell}
    (canonical : vertexFinset b.store=b.store) (hit : p∈b.store)
    (old : X.map Cell.point=UpperChain b.store)
    (split : X=pre++x::post)
    (after_ : (pre++Y++post).map Cell.point=UpperChain (b.store.erase p)) :
    Y=[] := by
  have one := congrArg List.length old
  have two := congrArg List.length after_
  rw [split] at one
  simp only [List.length_map,List.length_append,List.length_cons,chain_length,canonical] at one two
  have sub : vertexFinset (b.store.erase p) ⊆ b.store.erase p :=
    fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h)
  have bound := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem hit] at bound
  exact List.eq_nil_of_length_eq_zero (by omega)

theorem Created.survives
    (c : Created hs ranks d out cache table (fetch target) J back frame next used)
    (hit : p∈out.lines) (V : Second c.issue.native p take)
    (answer : Answer V c.heap src M) :
    Survives d M c.root out.lines c.obj.pair.fork.upper V.v := by
  obtain ⟨h,pre,post,split,more,active,_⟩ := V.active
  obtain ⟨ys,th,points,_⟩ := active.segment
  obtain ⟨g,L,ext,image,fixed,_⟩ := answer.copy
  have gone := V.erased
  rw [c.entry.upper] at split
  rw [gone] at points
  have old := c.public_.hull.points
  rw [←c.points] at old
  have empty_ := thin c.canonical (c.points.symm ▸ hit) old split points
  rw [empty_,List.append_nil] at th points
  rw [c.points] at points gone
  have held (i) (hi : i∈c.K.keys) := fixed i (JoinFork.extends_mem c.entry.sub hi)
  have top := held _ (Finmap.mem_of_lookup_eq_some c.obj.pair.parent.data)
  have sub (x) (hx : x∈pre++post) : x∈c.obj.pair.fork.upper := by
    rw [split]
    simp only [List.mem_append,List.mem_cons] at hx ⊢
    tauto

  have same : (pre++post).map (Lift.moved g)=pre++post := by
    refine Eq.trans (List.map_congr_left (g:=id) ?_) (List.map_id _)
    intro x hx
    have old := c.obj.pair.parent.level.cells
    have live := old.live x.addr (List.mem_map_of_mem (sub _ hx))
    obtain ⟨_,here,_,_⟩ := (Merger.Physical.SourceSplice.Chain.hasPayload old (sub _ hx)).2
    rw [Lift.moved,held _ live,held _ (Finmap.mem_of_lookup_eq_some here)]
    rfl
  have live := (Lift.renamed_thread image (th.extend more)).extend ext
  rw [top,same] at live
  have count := Extends.read ext (Lift.renamed_read image (Extends.read more active.count))
  rw [top,gone] at count
  refine ⟨⟨pre,post,split,live,live.cells,?_,fun x hx => c.public_.hull.handles x (sub _ hx)⟩,?_⟩
  · rw [V.point]
    exact points
  rw [V.point]
  exact count

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
