module

public import DCH.Hull.ChartBucketRiseEntry
public import DCH.Hull.ChartBucketFitFeed
import Mathlib.Tactic

/-! Lift a height-changing endpoint call into the report traversal. The
extra bank is disjoint from the original packet and document cursor. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


variable {A : Finset ℕ} {frame own after : Rows 6}

namespace Rise
open NavigationPublishSplit (footprint)
open Shield (More marker)
open NavigationCommit (higher)
open Merger.Physical.BridgeCode (Script Atom ops)
variable {k' : Side} {ord' nav' : List ℕ} {p hd hd' : ℕ}

open Enrol (Book Added Vacant expand)
variable {P : Config} {w' : Fin 6→Word} {book : Book} {s' t' : PairPage.Mem}

variable {P' : Config} {m' b' : Fleet} {src dst after_ : Split.Log.Mem}
    {id_ : Branch→ℕ} {node other : Branch} {pick : Branch→ℕ}

open Split.Log (high)
variable {ev : Sentinels.Symbolic.Event} {N M : ℕ}

open Arena (clearedRows)
open Split.Log (estimate Raw)
variable {view : Rows 6}

variable {u' v' : Device} {e₀ : Fin width_→Word}

open Perturb Filter IntervalTree.BTree
variable {ticket : Point→ℕ} {ids : List ℕ} {rs : List Sentinels.Symbolic.Report} {η : ℝ}

local notation "ρ" => NavigationRoute.port
variable {before_ found : Full}

open Maintenance
open Sentinels.Symbolic (powers)
variable {xs : List Leaf} {rep : Sentinels.Symbolic.Report}

namespace Adapter
open Renew (Cursor)
open Feed (Pins)
variable {before afterM : Renew.Mem} {row : Batch.Cell}


abbrev W := PageKeyMachine.Width+47+16
abbrev L := Renew.width+width_
abbrev State := PointerMachine.Store L 6
abbrev Program := Routine L 6
def pin (i : Fin Renew.width) := Fin.castAdd width_ i
def aux (i : Fin width_) := Fin.natAdd Renew.width i
def small_ (i : Fin W) := pin (Fin.castAdd 7 (Fin.castAdd 2 i))
def index : Fin R ↪ Fin L where
  toFun := Fin.addCases (motive:=fun _ => Fin L) small_ aux
  inj' := by
    intro a b
    refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;>
      simp only [Fin.addCases_left,Fin.addCases_right] <;>
      intro eq <;> have same := congrArg Fin.val eq <;>
      simp [small_,pin,aux,Renew.width,Carry.size] at same <;>
      first | exact congrArg _ (Fin.ext same) | omega

theorem inside (j : Fin W) : index (Fin.castAdd width_ j)=small_ j := by simp [index]

theorem outside (j : Fin 7) (i : Fin R) : index i≠pin (Renew.high j) := by
  refine Fin.addCases (fun n h => ?_) (fun n h => ?_) i <;>
    have same := congrArg Fin.val h <;>
    simp [index,small_,pin,aux,Renew.high,Renew.width,Carry.size] at same <;> omega

theorem loc (j : Fin 47) : index (regs (slot_ (Fin.castAdd 16 j)))=pin (Renew.low j) := by
  have eq : regs (slot_ (Fin.castAdd 16 j))=Fin.castAdd width_ (port j) := rfl
  rw [eq,inside];rfl

def input (src : State) := RegisterMap.gather index src
def wide (src : State) := (input src).base (K:=width_)
def base (src : State) := (wide src).base (K:=16)
def degreeReg := small_ (Fin.natAdd (PageKeyMachine.Width+47) 15)
def lane (j : Fin 7) := pin (Renew.high j)
def key (j : Fin 47) := pin (Renew.low j)

theorem low (src : State) (j : Fin 47) : (base src).reg (ρ j)=src.reg (key j) := by
  change src.reg (index (Fin.castAdd width_ (port j)))=_
  rw [inside];rfl

theorem deg (src : State) : (wide src).extra (K:=16) 15=src.reg degreeReg := by
  change src.reg (index (Fin.castAdd width_ (Fin.natAdd (PageKeyMachine.Width+47) 15)))=_
  rw [inside];rfl

def bridge := RegisterMap.program execute index

theorem bridge_runs (s : State) {t : Machine} {time space}
    (exec : execute.Runs (((base s).extend ((wide s).extra (K:=16))).extend ((input s).extra (K:=width_))) t time space) :
    ∃u,bridge.Runs s u time space ∧ u.heap=t.heap ∧
      u.reg (key 0)=t.reg (regs (slot_ 0)) ∧ u.reg (key 1)=t.reg (regs (slot_ 1)) ∧
      ∀j,u.reg (lane j)=s.reg (lane j) := by
  unfold base at exec;rw [Store.extend_base] at exec
  unfold wide at exec;rw [Store.extend_base] at exec
  unfold input at exec
  have run := RegisterMap.runs execute index s.reg exec
  rw [RegisterMap.store_gather] at run
  have at_ (j : Fin 47) := RegisterMap.inside index s.reg t.reg (regs (slot_ (Fin.castAdd 16 j)))
  simp only [loc] at at_
  exact ⟨_,run,rfl,at_ 0,at_ 1,fun j => RegisterMap.outside index s.reg t.reg (outside j)⟩

end Adapter

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
