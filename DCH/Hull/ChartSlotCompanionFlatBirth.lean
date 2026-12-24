module

public import DCH.Hull.ChartSlotCompanionFlatBudget
import Mathlib.Tactic

/-! Run the indexed Join on the chart and preserve its fresh owner. -/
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

theorem vacant_copy (old : Vacant d J root S) (emb : Embeds g ∅ J K)
    (key : root∈J.keys) (fixed : ∀p∈S,g (d.base p)=d.base p) :
    Vacant d K (g root) S := by
  intro p hp
  obtain ⟨⟨x,y⟩,off⟩ := old p hp
  have ox := renamed_read emb x
  have oy := renamed_read emb y
  rw [fixed _ hp] at ox oy
  refine ⟨⟨ox,oy⟩,?_⟩
  intro i hi eq
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp key
  obtain ⟨t,lk,_⟩ := Option.map_eq_some_iff.mp x
  have mapped := emb.localRow _ _ lk
  rw [fixed _ hp] at mapped
  rw [FingerTree.Code.read,emb.localRow _ _ rd,Option.map_some,row_apply] at hi
  rw [FingerTree.Code.read,mapped,Option.map_some,row_apply] at eq
  cases l₁ : r 4 <;> cases l₂ : t 2 <;> simp [l₁,l₂,HeapFrame.word] at hi eq
  have same := g.injective (hi.trans eq.symm)
  exact off _ (Option.map_eq_some_iff.mpr ⟨_,rd,l₁⟩)
    (Option.map_eq_some_iff.mpr ⟨_,lk,l₂.trans (congrArg Word.ptr same.symm)⟩)

def birth : Routine 28 6 := Lift.program ((indexJoin).bank 10)

def inputJoin (s_ : Lift.Companion.Packed 16) (H : Rows 9) :=
  PointerMachine.Store.base (R:=16) (K:=10) (window s_ H)

theorem birth_runs (start : Start s_ arena frame H mate)
    (dis : Disjoint left.lines right.lines)
    (lhs : Family hs ranks ∅ d H left l A) (rhs : Family hs ranks ∅ d H right r B)
    (first : s_.reg 12=.ptr l) (second : s_.reg 15=.ptr r) (balanced : left.weight=right.weight) :
    ∃t k K next root,
      birth.Runs s_ t (2926*span left.lines right.lines) (s_.size+18*span left.lines right.lines) ∧
      Start t k frame K next ∧ Lift.Kept H arena mate K k next ∧ Extends H K ∧
      t.reg 13=.ptr root ∧ Nonempty (Bearing hs ranks d K ((BlockState.primary hs).join left right).ret root) := by
  let s := inputJoin s_ H
  obtain ⟨u,child,leaf,root,run,⟨q,links⟩,more,top⟩ :=
    joined_native s dis (lhs.current.rootAt rfl) (rhs.current.rootAt rfl) first second
  have tree := lhs.combine rhs dis q links balanced
  let old := window s_ H
  let extra := PointerMachine.Store.extra (R:=16) (K:=10) old
  have go := (indexJoin).bank_runs extra run
  have eq : s.extend extra=old := Store.extend_base old
  rw [eq] at go

  obtain ⟨t,k,g,K,next,sim,out⟩ := translated (join_growing.bank 10) go start.ready start.data
  have fixed : ∀i∈H.keys,g i=i := out.held
  have hold (p) (hp : p∈left.lines∪right.lines) : g (d.base p)=d.base p :=
    fixed _ ((Finset.mem_union.mp hp).elim (fun h => lhs.base h) (fun h => rhs.base h))
  have points : ((BlockState.primary hs).join left right).ret.lines=left.lines∪right.lines :=
    (BlockState.primary hs).join_set _ _ dis
  have count : ((BlockState.primary hs).join left right).ret.weight=left.weight+right.weight :=
    (BlockState.primary hs).join_weight _ _
  have fresh := vacant_copy (empty_owner q lhs rhs start.ready.1) out.image
    (Finmap.mem_of_lookup_eq_some q.parent.data) hold
  have family := (tree.rename out.image (fun _ h => fixed _ (lhs.controller h))).change
    (e:=d) (by rw [points];exact fun p hp => (hold p hp).symm)
  have live := Lift.renamed_opened (a:=u.extend extra)
    (Lift.opened_out go start.ready (join_growing.bank 10)) out.image
  have ports : t.reg ∘ reg=HeapFrame.row g (u.extend extra).reg := funext out.heap.ports
  have key : t.reg 13=HeapFrame.word g ((u.extend extra).reg (Fin.castAdd 10 (13 : Fin 16))) :=
    out.heap.ports (Fin.castAdd 10 (13 : Fin 16))

  have sharp := lhs.positive
  have pos := rhs.positive
  refine ⟨t,k,K,next,g root,sim.mono (by omega) ?_,⟨?_,?_⟩,out.retains,
    Lift.retained out.image more start.ready.1 fixed,?_,
    bearing family (by omega) (by rw [points];exact fresh)⟩
  · change s_.size+2*(s.size+9*span left.lines right.lines-s.size)≤_
    omega
  · rw [ports];exact live
  · rw [ports];exact out.heap
  simp only [Store.extend,Fin.addCases_left,top] at key
  exact key

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
