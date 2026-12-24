module

public import DCH.Hull.ChartBucketRiseFullMiss
public import DCH.Hull.ChartBucketFitExecute
import Mathlib.Tactic

/-! Hits are permitted even at capacity. Both hits and nonoverflowing
misses can supply the same framed output contract as a true split. -/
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


theorem Charged.more {fee time₁ time₂ fee' : ℕ}
    (bill : Charged M c post epoch x m b time₁ fee) (bound : time₂+fee≤time₁+fee') :
    Charged M c post epoch x m b time₂ fee' := by
  filter_upwards [bill] with η pay
  intro p sep
  have := pay p sep
  dsimp only at this ⊢
  omega

theorem hit_runs (union : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Ready c m own epoch fb source z a w) (e : Fin 16→Word)
    (cached : Cached epoch.tree.extents 1 z) (hit : order c x 1 z=.eq)
    (args : LocalInput c x z i s) :
    ∃v,repair.Runs (s.extend e) v (price_ c epoch x+8) (s.size+Flat.cap c epoch x) ∧
      v.reg 0=c.root ∧ Preserves frame v.heap ∧ Retained c s.heap v.heap ∧
      Done c c m m epoch fb x source z z a (mask v.heap frame.keys) (v.reg 1) := by
  have wide := old.attach (k:=s.heap) (by rw [union];exact First.retain _ _)
  have check : equal_.target (s.extend e)=some true := by
    have two : (s.extend e).reg 2=s.reg 2 := Flat.low s e 2
    have zero : (s.extend e).reg 46=s.reg 46 := Flat.low s e 46
    simp [equal_,Comparison.target,two,zero,args.sign,args.zero,hit,Perturb.Sparse.Physical.encode]
  have branch := Routine.branch_runs (P:=Routine.skip _ _) (Q:=add) check (Routine.skip_runs _)
  obtain ⟨v,back,heap,root_,link⟩ := output_runs (u:=s.extend e) wide ((Flat.low s e 45).trans args.head)
  have both := Routine.seq_runs 62 branch back
  refine ⟨v,both.mono (by omega) (by rw [show (s.extend e).size=s.size from rfl];omega),root_,?_⟩
  rw [link,heap]
  change Preserves frame s.heap ∧ Retained c s.heap s.heap ∧ Done c c m m epoch fb x source z z a (mask s.heap frame.keys) w
  rw [masked_frame union dis]
  refine ⟨by rw [union];exact First.recover dis,fun _ _ => rfl,?_⟩
  refine ⟨?_,Continuation.id ..,?_,fun _ h => Or.inl h,fun _ h => ⟨h,rfl,rfl⟩,rfl,by omega⟩
  · rw [inserted_hit old.root_ cached hit];exact old.hit
  · rw [inserted_hit old.root_ cached hit];exact le_rfl

theorem next_fresh {a' : Layout} {z' : Parent} {w' : Word}
    (old : Ready c m own epoch fb source z a w)
    (cached : Cached epoch.tree.extents 1 z) (fits : order c x 1 z=.eq ∨ z.2.arity<2*degree c.exponent)
    (finite : ∀j,c.active j → j<epoch.tree.fresh)
    (done : Done c post m b epoch fb x source z z' a' k w') :
    ∀j,post.active j → j<(Split.inserted c epoch x).tree.fresh := by
  intro j hj
  by_cases hit : order c x 1 z=.eq
  · rw [inserted_hit old.root_ cached hit]
    have live := (done.fresh _ hj).resolve_right (fun h => h.2 hit)
    exact (finite _ live).trans_le (Nat.le_succ _)
  obtain ⟨l,one,_⟩ := single epoch x (order c x 1 z) (fits.resolve_left hit)
  obtain ⟨_,seat⟩ := old.seat x
  have ne : (site c x z).entry.data.1≠epoch.tree.fresh+1 := by have := finite _ seat.live;omega
  rw [inserted old.root_ cached ne rfl hit one]
  change j<epoch.tree.fresh+2
  rcases done.fresh _ hj with live|⟨eq,_⟩
  · have := finite _ live;omega
  · omega

theorem small_runs (M : ℕ) (union : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Ready c m own epoch fb source z a w) (e : Fin 16→Word) (extra : Fin width_→Word)
    (cached : Cached epoch.tree.extents 1 z)
    (fits : order c x 1 z=.eq ∨ z.2.arity<2*degree c.exponent)
    (finite : ∀j,c.active j → j<epoch.tree.fresh)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x))) (args : LocalInput c x z i s) :
    ∃t P b' n,(repair.bank width_).Runs ((s.extend e).extend extra) t n (peak s.size c epoch x) ∧
      t.reg (slot_ 0)=P.root ∧ Finished c P b' epoch x fb source frame s.heap t.heap (t.reg (slot_ 1)) ∧
      Charged M c P epoch x m b' n (price c epoch x+304) := by
  have unused : ¬c.active (epoch.tree.fresh+1) := fun live => by have := finite _ live;omega
  have step : ∃v post b y a',repair.Runs (s.extend e) v (price_ c epoch x+8) (s.size+Flat.cap c epoch x) ∧
      v.reg 0=post.root ∧ Preserves frame v.heap ∧ Retained c s.heap v.heap ∧
      Done c post m b epoch fb x source z y a' (mask v.heap frame.keys) (v.reg 1) := by
    rcases fits with hit|room
    · obtain ⟨v,run,out⟩ := hit_runs union dis old e cached hit args
      exact ⟨v,c,m,z,a,run,out⟩
    · exact repair_framed union dis old e cached room unused input args
  obtain ⟨v,P,b',y,a',run,root_,saved,keep,done⟩ := step
  refine ⟨v.extend extra,P,b',_,(repair.bank_runs extra run).mono le_rfl ?_,?_,?_,?_⟩
  · unfold peak cap Flat.cap;omega
  · simp only [slot_,Store.extend,Fin.addCases_left];exact root_
  · simp only [slot_,Store.extend,Fin.addCases_left]
    have checked : Checked P (Split.inserted c epoch x) y := by
      rcases fits with hit|room
      · apply ChildEdit.check done.ready.tab _ (next_fresh old cached (Or.inl hit) finite done)
        have next := done.ready.root_
        rw [inserted_hit old.root_ cached hit] at next ⊢
        have eq : z=y := eq_of_heq (Sentinels.Symbolic.Root.live.inj (old.root_.symm.trans next)).2
        rw [←eq]
        exact cached
      · exact done.checked old (ChildEdit.check old.tab cached finite) room
    exact ⟨Or.inl ⟨_,_,done.ready,checked⟩,done.ready.archive,done.ready.stable,saved,done.ready.payload,done.ready.keys_,done.resume,keep,
      next_fresh old cached fits finite done,done.old⟩
  · apply Eventually.of_forall
    intro η p sep
    have := done.potential
    dsimp only
    unfold price_ price
    omega

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
