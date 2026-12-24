module

public import DCH.Hull.ChartSlotVerticalCut
import Mathlib.Tactic

/-! A return path is a stack of live parent occurrences. The terminal removal leaves the stack intact and returns the empty replacement list expected by the next merger. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical.SourceSplice (setField set_keys set_read)
open scoped Classical
variable {H K J : Rows 9} {base node i j n : ℕ}

namespace Descent
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Lift (Kept)

variable {s t u : Machine} {m k z frame : Rows 6} {mate : ℕ → ℕ}
  {b parent child leaf last : ℕ}

open Merger.Physical (Cell Base)
open Merger.Physical.SourceSplice (Thread HasPayload)
variable {p : Point} {d : JoinDelete.Physical.Directory}

inductive ReturnStack (H : Rows 9) (base : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | here {node i : ℕ} (at_ : Occurrence H base node i) :
      ReturnStack H base node i 0 node i
  | more {node i n child j leaf last : ℕ}
      (at_ : Occurrence H base node i) (alive : node∈H.keys)
      (link : FingerTree.Code.read H i 5=some (.ptr j))
      (ticket : Portal H node i child)
      (ret : FingerTree.Code.read H j 4=some (.ptr i))
      (tail : ReturnStack H base child j n leaf last) :
      ReturnStack H base node i (n+1) leaf last

theorem Installed.transfer (chain : Installed H base node i n leaf last)
    (keep : ∀a b i, Occurrence H a b i → Occurrence K a b i)
    (keys : K.keys=H.keys)
    (carry : ∀a i j,Portal H a i j → Portal K a i j)
    (links : ∀i f,f=4 ∨ f=5 → FingerTree.Code.read K i f=FingerTree.Code.read H i f) :
    ReturnStack K base node i n leaf last := by
  induction chain with
  | stop now => exact .here (keep _ _ _ now.origin.1)
  | more at_ top link portal ret tail ih =>
    obtain ⟨_,num⟩ := top.count
    obtain ⟨_,rd,_⟩ := Option.map_eq_some_iff.mp num
    exact .more (keep _ _ _ at_) (keys.symm ▸ Finmap.mem_of_lookup_eq_some rd)
      ((links _ _ (by decide)).trans link) (carry _ _ _ portal) ((links _ _ (by decide)).trans ret) ih

theorem Installed.after (chain : Installed H base node i n leaf last) :
    ReturnStack (unlink H leaf base) base node i n leaf last := by
  have bottom := chain.bottom
  have top := Vertical.bottom bottom
  apply chain.transfer (fun _ _ _ occ => kept_others bottom.origin.1 top occ)
  · simp [unlink,popped,set_keys]
  · rintro a i j ⟨loc,dir,b,x,side,tag,owner,back,base_,pos,down⟩
    have diff : loc≠leaf := by
      intro eq;rw [eq,top.empty] at base_;cases base_
    have rd := unlink_read bottom.origin.1 top
    refine ⟨loc,dir,b,x,side,?_,?_,?_,?_,?_,?_⟩
    · rw [rd];simpa using tag
    · rw [rd];simpa using owner
    · rw [rd];simpa [diff] using back
    · rw [rd];simpa using base_
    · rw [rd];simpa using pos
    · rw [rd];cases side <;> simpa using down
  intro a f hf
  rcases hf with rfl|rfl <;> rw [unlink_read bottom.origin.1 top] <;> simp

structure Popped (d : JoinDelete.Physical.Directory) (p : Point) (H K : Rows 9)
    (node i n leaf last : ℕ) (s : Machine) : Prop where
  updated : K=unlink H leaf (d.base p)
  source : Thread H leaf [⟨last,d.base p,p⟩]
  initial : FingerTree.Code.read H leaf 2=some (.scalar 1)
  cut : CountedLeaf.Cut H K leaf [] [] ⟨last,d.base p,p⟩
  ret : ReturnStack K (d.base p) node i n leaf last
  detached : ForkPath.Detached d K p last
  packet : ForkPath.Packet d K [] (s.reg 0)
  prior : s.reg 2=.ptr last
  header : s.reg 1=.ptr leaf
  closed : Lift.Closed H → Lift.Closed K
  occ : ∀a b i, Occurrence H a b i → Occurrence K a b i

theorem unlink_closed (old : Lift.Closed H) : Lift.Closed (unlink H node base) := by
  unfold unlink popped
  repeat' first | apply field_closed | exact old | simp [Lift.Live]

theorem cut_runs (ok : Ready s H mate m frame)
    (chain : Installed H (d.base p) node i n leaf last)
    (search : Search s H (d.base p) leaf last) (end_ : s.reg 3=.nil)
    (src : Base H ⟨last,d.base p,p⟩) :
    ∃t k K,leafCode.Runs s t 23 s.size ∧ Ready t K mate k frame ∧
      Kept H m mate K k mate ∧ Popped d p H K node i n leaf last t ∧
      ∀r : Fin 37,r≠0 → r≠4 → r≠7 → t.reg r=s.reg r := by
  have bottom := chain.bottom
  have top := Vertical.bottom bottom
  obtain ⟨t,k,run,done_,keep,nil_,regs⟩ := leafCode_runs ok search end_ bottom
  have cut := terminal_cut bottom p
  refine ⟨t,k,_,run,done_,keep,⟨rfl,terminal_thread bottom src,top.one,cut,chain.after,
    ⟨cut.payload _ ⟨bottom.origin.1.payload,src⟩,?_⟩,⟨[],nil_,trivial,rfl,by simp⟩,
    (regs 2 (by decide) (by decide) (by decide)).trans search.cell,
    (regs 1 (by decide) (by decide) (by decide)).trans search.at_,
    unlink_closed,fun _ _ _ occ => kept_others bottom.origin.1 top occ⟩,regs⟩
  rw [unlink_read bottom.origin.1 top];simpa using top.end_

end Descent

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
