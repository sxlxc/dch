module

public import DCH.Hull.ChartSlotCompanionFlatSecond
import Mathlib.Tactic

/-! Translate the next actual deletion with its public reply and cache locator. -/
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

structure Answer (V : Second first p take) (heap : Rows 9) (t : Driver) (M : Rows 9) : Prop where
  copy : ∃(g : Names) (L : Rows 9), Extends L M ∧ Embeds g ∅ V.dest.heap L ∧
    (∀i∈heap.keys,g i=i) ∧ (∀i : Fin 16,t.reg (layout (reg (pin i)))=HeapFrame.word g (V.dest.reg i))
  parent : t.reg 4=.ptr root
  locator : t.reg 37=.ptr V.v.addr
  output : take=true → Packet d M (report_ b p) (t.reg 2)
  detached : Detached d M p V.v.addr

theorem ActiveCall.announced
    (call : ActiveCall q pivot ps cache table n_ b t heap J back frame next used)
    (canonical : vertexFinset b.store=b.store)
    (fixed : ∀i∈heap.keys,g i=i) (news : Packet (directory g d) L (report_ b p) w) :
    Packet d L (report_ b p) w := by
  obtain ⟨cs,hd,thread,seq,base⟩ := news.contents
  refine ⟨cs,hd,thread,seq,?_⟩
  intro c hc
  have hit : c.point∈report_ b p := seq ▸ List.mem_map_of_mem hc
  have member := Finset.mem_of_mem_erase
    (upperVertices_subset _ (mem_upperChain.mp (List.mem_filter.mp hit).1))
  have live := call.handle (mem_upperChain.mpr (mem_vertexFinset.mp
    (show c.point∈vertexFinset b.store by rw [canonical];exact member)))
  exact (base _ hc).trans (fixed _ live)

theorem ActiveCall.resume
    (call : ActiveCall q pivot ps cache table n_ b (fetch target) heap J back frame next used)
    (canonical : vertexFinset b.store=b.store) (hit : p∈UpperChain b.store)
    (V : Second call.native p take) :
    ∃t w M final spent,
      (later take).Runs (nextInput target d p) t (7*(27*spent+16*(used+spent)+8))
        (target.size+2*spent) ∧
      Descent.Ready (local37 t) M final w frame ∧ Lift.Kept J back next M w final ∧
      Grove.Hands (local37 (nextInput target d p)) (local37 t) ∧
      Answer V heap t M ∧ used+spent≤44*(effort (S∪T).card b+V.ticks)+9 := by
  have live := call.handle hit
  obtain ⟨t,w,M,final,g,L,spent,run,done_,pres,paid,ext,image,fixed,ports⟩ :=
    finish_runs (call.packed.put 0 live) V.go
  let start := nextInput target d p
  let dst := sendBack start t
  have regs (j : Fin 16) :
      dst.reg (layout (reg (pin j)))=HeapFrame.word g (V.dest.reg j) :=
    (RegisterMap.inside _ _ _ _).trans (ports j)
  have arg := fixed _ (Finmap.mem_of_lookup_eq_some (call.sub _ _ q.parent.data))
  have addr := fixed _ (JoinFork.extends_mem call.sub
    (q.parent.level.cells.live _ (List.mem_map_of_mem V.addr)))
  change (Lift.Companion.finish _).Runs (choose (fetch target) d p) _ _ _ at run
  rw [←nextInput_fetch] at run

  refine ⟨dst,w,M,final,spent,through run,restored _ done_,pres,backed _ _,
    ⟨⟨g,L,ext,image,fixed,regs⟩,?_,?_,?_,?_⟩,paid⟩
  · have eq : dst.reg 4=HeapFrame.word g (V.dest.reg 12) := regs 12
    rw [eq,V.parent,HeapFrame.word,arg]
  · have eq : dst.reg 37=HeapFrame.word g (V.dest.reg 2) := regs 2
    rw [eq,V.slot,HeapFrame.word,addr]
  · intro yes
    have eq : dst.reg 2=HeapFrame.word g (V.dest.reg 0) := regs 0
    rw [eq]
    exact call.announced canonical fixed (Lift.Companion.packet image ext (V.output yes))
  obtain ⟨k,pre,post,_,incl,active,_⟩ := V.active
  have old := Lift.Companion.detached image ext (Detached.more active.detached incl)
  rw [V.point,addr] at old
  obtain ⟨⟨link,cell⟩,nil_⟩ := old
  rw [directory] at link cell
  simp only [Function.comp_apply,fixed _ live] at link cell
  exact ⟨⟨link,cell⟩,nil_⟩

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
