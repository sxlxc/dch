module

public import DCH.Hull.ChartBucketRiseLocal
import Mathlib.Tactic

/-! Costed height-one endpoint installation, directly from the input
registers. The machine chooses between hit, ordinary insertion and
splitting a full parent. All three results can be searched again. -/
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


abbrev R := PageKeyMachine.Width+47+16+width_
abbrev Machine := PointerMachine.Store R 6
def regs : Fin (63+width_) ↪ Fin R where
  toFun r := ⟨PageKeyMachine.Width+r.val,by unfold R;omega⟩
  inj' := by intro i j eq;ext;exact Nat.add_left_cancel (congrArg Fin.val eq)
def invoke := RegisterMap.program localEdit regs
def execute := Routine.seq (regs (slot_ 62)) ((descend.bank 16).bank width_) invoke

theorem mapped (s : Full) (e : Fin 16→Word) (extra : Fin width_→Word) :
    RegisterMap.gather regs ((s.extend e).extend extra)=(take s e).extend extra := by
  refine congrArg₂ PointerMachine.Store.mk ?_ rfl
  funext j
  refine Fin.addCases (m:=63) (n:=width_) (fun i => ?_) (fun i => ?_) j
  · have eq : regs (slot_ i)=Fin.castAdd width_ (mapRegs i) := rfl
    change ((s.extend e).extend extra).reg (regs (slot_ i))=((take s e).extend extra).reg (slot_ i)
    rw [eq,←Up.view]
    simp only [Store.extend,slot_,Fin.addCases_left];rfl
  · have eq : regs (Fin.natAdd 63 i)=Fin.natAdd (PageKeyMachine.Width+47+16) i := by
      ext
      change PageKeyMachine.Width+(63+i.val)=PageKeyMachine.Width+47+16+i.val
      omega
    change ((s.extend e).extend extra).reg (regs (Fin.natAdd 63 i))=((take s e).extend extra).reg (Fin.natAdd 63 i)
    rw [eq]
    simp only [Store.extend,Fin.addCases_right]

theorem invoke_runs {e : Fin 16→Word} {extra : Fin width_→Word} {time space : ℕ}
    (run : localEdit.Runs ((take found e).extend extra) v' time space) :
    ∃t,invoke.Runs ((found.extend e).extend extra) t time space ∧ t.heap=v'.heap ∧
      t.reg (regs (slot_ 0))=v'.reg (slot_ 0) ∧ t.reg (regs (slot_ 1))=v'.reg (slot_ 1) := by
  rw [←mapped] at run
  have call := RegisterMap.runs localEdit regs ((found.extend e).extend extra).reg run
  rw [RegisterMap.store_gather] at call
  exact ⟨_,call,rfl,RegisterMap.inside regs _ _ _,RegisterMap.inside regs _ _ _⟩

def budget (N M : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) :=
  (factor N+31000)*keyTime c epoch x+Seek.base+M+66600

theorem bound (N M : ℕ) (c : Config) (x : Leaf) (root : epoch.tree.root=.live 1 z) (size work : ℕ) :
    steps N M c x z+1+work+(price c epoch x+311)≤work+budget N M c epoch x ∧
    size+1+count c x 1 z≤peak size c epoch x := by
  have seek := expense_le (c:=c) N x root
  have len := count_le (c:=c) x root
  unfold steps price budget searchTime Seek.price peak cap
  rw [Nat.add_mul (factor N)]
  constructor <;> omega

theorem execute_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (logical : Packet.Current c epoch)
    (union : before_.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Ready c m own epoch fb source z a w) (e : Fin 16→Word) (extra : Fin width_→Word)
    (cached : Cached epoch.tree.extents 1 z) (finite : ∀j,c.active j → j<epoch.tree.fresh)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x))) (query : before_.reg (ρ 22)=.ptr i)
    (page : before_.reg (ρ 20)=c.root) (side_ : before_.reg (ρ 21)=w)
    (degree_ : e 15=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃t P b' n,execute.Runs ((before_.extend e).extend extra) t n (peak before_.size c epoch x) ∧
      t.reg (regs (slot_ 0))=P.root ∧
      Finished c P b' epoch x fb source frame before_.heap t.heap (t.reg (regs (slot_ 1))) ∧
      Charged M c P epoch x m b' n (budget N M c epoch x) := by
  have wide := old.attach (k:=before_.heap) (by rw [union];exact First.retain _ _)
  obtain ⟨found,seek,heap,args⟩ := descend_runs limit compareTime wide input query page side_
  have split_ : (small found).heap=own ∪ frame := heap.trans union
  obtain ⟨v,P,b',n,go,ptr,done,paid⟩ := localEdit_runs compareTime large logical split_ dis old
    e extra cached finite input args degree_
  obtain ⟨t,run,eq,root_,side⟩ := invoke_runs (found:=found) go
  have all_ := Routine.seq_runs (regs (slot_ 62)) ((descend.bank 16).bank_runs extra (descend.bank_runs e seek)) run
  have size : (small found).size=before_.size := congrArg (fun h => h.keys.card) heap
  obtain ⟨fee,enough⟩ := bound N M c x old.root_ before_.size n
  rw [size] at all_
  refine ⟨t,P,b',_,all_.mono le_rfl (max_le enough le_rfl),root_.trans ptr,?_,paid.more fee⟩
  rw [eq,side,←heap];exact done

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
