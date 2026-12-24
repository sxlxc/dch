module

public import DCH.Hull.ChartBucketRiseSmall
import Mathlib.Tactic

/-! The equality and capacity tests are real machine branches. The
capacity comparison uses the arity recovered from the saved descent
frame and the current degree. -/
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


def hit_ : Comparison (63+width_) := .equal (slot_ 2) (slot_ 46)
def over_ : Comparison (63+width_) := .less (slot_ 41) (slot_ 40)
def capacity : DeviceCode := .branch over_ fullMiss (repair.bank width_)
def choose : DeviceCode := .branch hit_ (repair.bank width_) capacity

theorem tests (e : Fin 16→Word) (extra : Fin width_→Word)
    (args : LocalInput c x z i s) (twice : s.reg 41=.scalar ((2*degree c.exponent:ℕ):ℝ)) :
    hit_.target ((s.extend e).extend extra)=some (decide (order c x 1 z=.eq)) ∧
    over_.target ((s.extend e).extend extra)=some (decide (2*degree c.exponent≤z.2.arity)) := by
  simp only [hit_,over_,Comparison.target,slot_,Store.extend,Fin.addCases_left]
  change some (decide ((s.extend e).reg 2=(s.extend e).reg 46))=_ ∧
    (Comparison.less 41 40).target (s.extend e)=_
  have r (j : Fin 47) : (s.extend e).reg (Fin.castAdd 16 j)=s.reg j := Flat.low s e j
  have reg₂ : (s.extend e).reg 2=s.reg 2 := r 2
  have reg₄₀ : (s.extend e).reg 40=s.reg 40 := r 40
  have reg₄₁ : (s.extend e).reg 41=s.reg 41 := r 41
  have reg₄₆ : (s.extend e).reg 46=s.reg 46 := r 46
  constructor
  · rw [reg₂,reg₄₆,args.sign,args.zero]
    cases order c x 1 z <;> norm_num [Perturb.Sparse.Physical.encode]
  · simp only [Comparison.target,reg₄₁,reg₄₀,twice,args.arity ]
    change some (decide (((2*degree c.exponent:ℕ):ℝ)<((z.2.arity+1:ℕ):ℝ)))=_
    simp only [Nat.cast_lt,Nat.lt_succ_iff]

private theorem addtwo (n f : ℕ) : (n+2)+(f+304)≤n+(f+306) := by omega

theorem choose_runs (compareTime : NavigationCompare.clock=M) (large : 256≤c.exponent)
    (logical : Packet.Current c epoch) (union : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Ready c m own epoch fb source z a w) (e : Fin 16→Word) (extra : Fin width_→Word)
    (cached : Cached epoch.tree.extents 1 z) (finite : ∀j,c.active j → j<epoch.tree.fresh)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x))) (args : LocalInput c x z i s)
    (degree_ : s.reg 26=.scalar ((degree c.exponent:ℕ):ℝ))
    (twice : s.reg 41=.scalar ((2*degree c.exponent:ℕ):ℝ)) :
    ∃t P b' n,choose.Runs ((s.extend e).extend extra) t n (peak s.size c epoch x) ∧
      t.reg (slot_ 0)=P.root ∧ Finished c P b' epoch x fb source frame s.heap t.heap (t.reg (slot_ 1)) ∧
      Charged M c P epoch x m b' n (price c epoch x+306) := by
  obtain ⟨hit,capacityTest⟩ := tests e extra args twice
  let arg := (s.extend e).extend extra
  have bounded : arg.size≤peak s.size c epoch x := by change s.size≤_;unfold peak;omega
  by_cases fits : order c x 1 z=.eq ∨ z.2.arity<2*degree c.exponent
  · obtain ⟨t,P,b',n,go,ptr,done,paid⟩ := small_runs M union dis old e extra cached fits finite input args
    refine ⟨t,P,b',n+2,?_,ptr,done,paid.more (addtwo n (price c epoch x))⟩
    by_cases same : order c x 1 z=.eq
    · rw [decide_eq_true_eq.mpr same] at hit
      exact (Routine.branch_runs (P:=repair.bank width_) (Q:=capacity) hit go).mono (Nat.le_succ _) (max_le bounded le_rfl)
    rw [decide_eq_false_iff_not.mpr same] at hit
    rw [decide_eq_false_iff_not.mpr (Nat.not_le.mpr (fits.resolve_left same))] at capacityTest
    have skip := Routine.branch_runs (P:=fullMiss) (Q:=repair.bank width_) capacityTest go
    exact (Routine.branch_runs (P:=repair.bank width_) (Q:=capacity) hit skip).mono
      le_rfl (max_le bounded (max_le bounded le_rfl))
  · obtain ⟨different,no⟩ := not_or.mp fits
    have full := Nat.le_of_not_lt no
    rw [decide_eq_false_iff_not.mpr different] at hit
    rw [decide_eq_true_eq.mpr full] at capacityTest
    obtain ⟨t,P,b',n,go,ptr,done,paid⟩ := fullMiss_runs compareTime large logical union dis old e extra
      cached full finite input args different degree_
    have split_ := Routine.branch_runs (P:=fullMiss) (Q:=repair.bank width_) capacityTest go
    have both := Routine.branch_runs (P:=repair.bank width_) (Q:=capacity) hit split_
    exact ⟨t,P,b',_,both.mono le_rfl (max_le bounded (max_le bounded le_rfl)),ptr,done,paid.more (addtwo n (price c epoch x))⟩

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
