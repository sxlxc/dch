module

public import DCH.Hull.ChartSlotCompanionReplied
import Mathlib.Tactic

/-! The primitive still needed of a nonterminal child is precisely a promotion routine, with a frame for the upper report. -/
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

open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "visitCredit" => (Merger.Physical.Handle.potential (Uniform.potential meter))
local notation "visitRate" => (Uniform.rate meter+412+437+2114)

def firstRequest (Q : Routine 16 9) : Stage :=
  .seq 0 arrive (RegisterMap.program (launch (rebuild Q)) layout)

def secondRequest (take : Bool) (E : Routine 16 9) : Stage :=
  RegisterMap.program (Lift.Companion.finish (inspect take E)) layout

def nextInput (s : Driver) (d : JoinDelete.Physical.Directory) (p : Point) : Driver :=
  s.put 2 (.ptr (d.base p))

theorem nextInput_fetch (s : Driver) :
    fetch (nextInput s d p)=choose (fetch s) d p := by
  simp only [fetch,nextInput,choose,RegisterMap.gather,Store.put,
    PointerMachine.Store.mk.injEq,and_true]
  funext j
  change Function.update s.reg (layout 0) (.ptr (d.base p)) (layout j)=
    Function.update (s.reg ∘ layout) 0 (.ptr (d.base p)) j
  by_cases eq : j=0
  · subst j
    simp
  rw [Function.update_of_ne (layout.injective.ne eq),Function.update_of_ne eq]
  rfl

structure Promotion (deck : Bearing hs ranks d K out root) (m : ExtractorMove.Mem)
    (i : ℕ) (p : Point) (ps : List Point) (live : Point → Bool)
    (Q : Routine 16 9) (step : PhysicalStep Paper.Cache) where
  rep : Rows 9 → Tree → Prop
  a : Tree
  budget : ℕ
  points : a.store=out.lines
  resident : Remaining deck (deck.pair.kept m) → rep (deck.pair.kept m) a
  recurse : deck.pair.Recurse rep m (dead i d p) true ps Q step live budget
  below : ∀k z,deck.pair.Framed rep m (dead i d p) true ps k z →
    LowerTree d live root deck.owner k z.store

structure Pending (d : JoinDelete.Physical.Directory) (live : Point → Bool)
    (step : PhysicalStep Paper.Cache) (root leaf child : ℕ) (above : List Cell)
    (n : ExtractorMove.Mem) (a b : Tree) (heap : Rows 9) (target : Driver)
    (J : Rows 9) (back frame : Rows 6) (next : ℕ → ℕ) (used : ℕ) : Prop where
  invoke : ∀p∈UpperChain b.store,(∀x∈report_ b p,live x=true) →
      ∀(take : Bool) (E : Routine 16 9),
      ∃V : Visit d live step root leaf child above n b p take E,
      ∃t w M last_ spent,
        (secondRequest take E).Runs (nextInput target d p) t
          (7*(27*spent+16*(used+spent)+8)) (target.size+2*spent) ∧
        Descent.Ready (local37 t) M last_ w frame ∧ Lift.Kept J back next M w last_ ∧
        Observed V heap (fetch t) M ∧

        used+spent≤44*(charge a b+(V.ticks+21))+9 ∧
        bill used spent + 13244*visitCredit V.ans.state ≤
          13244*(charge a b+visitCredit V.cm+visitRate*(1+(newlyVisible b.store (b.store.erase p)).length))+2814

theorem again
    (request : Promotion obj (native s_ heap) i p ps live Q step)
    (sub : Extends K heap)
    (called : obj.pair.Reopened request.rep (dead i d p) true ps step request.a cache table f end_ b
      (fetch target) back frame J next used s_ heap) :
    Pending d live step root obj.owner obj.child obj.pair.fork.upper end_ request.a b heap
      target J back frame next used := by
  constructor
  intro z hz living take E
  obtain ⟨V⟩ := called.visit request.recurse request.below hz living take E
  obtain ⟨t,w,M,last_,spent,go,done_,pres,paid,out⟩ := called.inspect_runs sub V
  rw [←nextInput_fetch] at go
  refine ⟨V,sendBack (nextInput target d z) t,w,M,last_,spent,through go,restored _ done_,pres,?_,
    paid,sum_paid paid V.fee⟩
  simpa only [fetch,sendBack,RegisterMap.gather_store] using out

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
