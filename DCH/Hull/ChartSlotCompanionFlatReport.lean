module

public import DCH.Hull.ChartSlotCompanionFlatExterior
import Mathlib.Tactic

/-! The detached point and freshly copied report remain accessible on the exterior frame. -/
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

include setup ext own count index in
theorem Setup.detached (det : Detached d m.heap p i) (gone : p∉S∪T) :
    Detached d (held q s) p i ∧ i≠root ∧ i≠leaf := by
  have off : Off q.fork.lower i := by
    intro x hx
    have actual := Chain.hasPayload (ext.chain q.lowerLevel.level.cells) hx
    have hit : x.point∈S∪T := upperVertices_subset _ (mem_upperChain.mp
      (q.fork.lowerHull.points ▸ List.mem_map_of_mem hx))
    exact ⟨fun eq => gone ((show p=x.point from shell_same det.payload actual eq).symm ▸ hit),
      (base_not_shell actual.2 det.payload).symm⟩
  have away : i∉removed q := by
    intro h
    rcases List.mem_cons.mp h with eq|mem
    · have point := det.payload.1
      have dir : FingerTree.Code.read m.heap child 0=some (.ptr q.fork.childDir) :=
        Option.map_eq_some_iff.mpr ⟨_,ext _ _ q.lowerLevel.data,rfl⟩
      change FingerTree.Code.read m.heap i 0=some (.ptr (d.base p)) at point
      rw [eq,dir] at point
      have nil_ := Extends.read ext (index.lower_zero _ List.mem_cons_self)
      rw [Word.ptr.inj (Option.some.inj point)] at nil_
      obtain ⟨r,rd,a,_⟩ := det.payload.2
      rw [FingerTree.Code.read,rd,Option.map_some,a] at nil_
      cases nil_
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
    exact (off _ hx).1 eq.symm

  have keep (f) := setup.stable ext own away f (fun x hx =>
    ⟨fun e => ((off x hx).1 e).elim,fun e => ((off x hx).2 e).elim⟩)
  obtain ⟨saved,nr,no⟩ := q.detached_kept ext index det gone
  exact ⟨⟨⟨(keep _).trans saved.payload.1,setup.point_ ext own count saved.payload.2⟩,
    (keep _).trans saved.bottom⟩,nr,no⟩

include setup ext own count index in
theorem Setup.report (old : Separate d K m.heap ps w)
    {low : Cell → Option ℕ} (below : ∀c∈q.fork.upper,ExtractorInstall.Lower (held q s) c (low c)) :
    ExtractorInstall.HeldPacket d (held q s) root leaf q.fork.upper low ps w := by
  obtain ⟨xs,hd,chain,points,bases,fresh⟩ := old
  have keep (i) (hi : i∈xs.map Cell.addr) (f : Fin 9) (lt : f<2) :
      FingerTree.Code.read (held q s) i f=FingerTree.Code.read m.heap i f := by
    have off : i∉q.gone := fun e => fresh _ hi (q.upper_live (q.gone_subset e))
    have away : i∉removed q := fun e => fresh _ hi (removed_sub e)
    rw [setup.stable ext own away f (fun _ _ => by unfold Away;omega),q.kept_read ext off]
    simp [show f≠5 by omega,show f≠6 by omega,show f≠7 by omega]
  have links := (chain_fields chain).copy (fun i hi => keep i hi 1 (by decide))
  refine ⟨xs,hd,build_chain xs links ?_,points,bases,?_⟩

  · intro c hc
    have payload := Chain.hasPayload chain hc
    exact ⟨(keep _ (List.mem_map_of_mem hc) 0 (by decide)).trans payload.1,
      setup.point_ ext own count (q.base_kept ext index payload.2)⟩
  intro c hc
  have absent := fresh _ (List.mem_map_of_mem hc)
  have outside (i) (live : i∈K.keys) : c.addr≠i := fun e => absent (e.symm ▸ live)
  refine ⟨outside _ (Finmap.mem_of_lookup_eq_some q.parent.data),
    outside _ (Finmap.mem_of_lookup_eq_some q.extractor.header),?_⟩
  intro x hx
  have live := q.parent.level.cells.live _ (List.mem_map_of_mem hx)
  obtain ⟨r,rd,_⟩ := (Chain.hasPayload q.parent.level.cells hx).2
  refine ⟨outside _ live,outside _ (Finmap.mem_of_lookup_eq_some rd),?_⟩
  have zero := (setup.low ext own below x hx).downward
  rw [q.kept_read ext (q.upper_off hx)] at zero
  intro eq
  simp [List.mem_map_of_mem (f:=Cell.addr) hx,eq,Merger.Physical.SourceSplice.ptr] at zero

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
