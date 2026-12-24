module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.JoinedPack
public import DCH.Unified.Merger.PhysMergerFinal.Trim.DualOpen
import Mathlib.Tactic

/-! The trim on a closed splitter touches only splitter cells. Its allowance includes
repacking and the constant overhead of empty transfers. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Trim.Joined
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Split)
open FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep)
open SplitterFast
open Splitter.Full (Side protect overlay protect_runs flip_runs)
open scoped Classical

variable {s t : Mem} {xs ys zs : List Item} {p q : ℕ} {a g b f : Rows}
  {es : Entries} {c : ProtectedColoring es.length}
open DisjointCoreTwoPhase (traversal)

open DisjointCoreTwoPhase (State Machine port saved low lift_runs)
open ColumnRay (high laneReg)
variable {x : ℝ × Word} {pre rest : Entries} {back : Bool} {far credit : ℕ}

def setup (back : Bool) : ClosedTree.Program :=
  seq (bothPrepare back) (liftCode ((Step.clear (R:=32) (F:=10) 30).toRoutine 27))

def code (back : Bool) : Machine :=
  .seq (port 27) ((setup back).bank R_core)
    (.seq (port 27) (walk back) ((finish back).bank R_core))

theorem unpack_cost : ∃ w : ℕ, rate_sp * (fee+guardFee) ≤ w := ⟨_,le_rfl⟩

def unpackFee := unpack_cost.choose
def overhead := unpackFee + 120

theorem setup_runs {h : Rows} {phi : ℕ}
    (tree : Tree (s.reg 0) es c phi h) (sp : Split s.heap h f)
    (back : Bool) :
    ∃ t far credit w, Run (setup back) s t w (s.size+2*es.length+1) ∧
      Two t back (traversal back es) far credit f ∧ t.reg 30 = .nil ∧ Guards back c far ∧
      (es.map Prod.fst).Pairwise (· < ·) ∧
      w + credit ≤ total es phi + unpackFee + 42 := by
  obtain ⟨v,n,b,w,go,pair,valid,ord,bill⟩ := bothPrepare_runs tree sp back
  let t := v.put 30 .nil
  have clear_ : ((Step.clear (R:=32) (F:=10) 30).toRoutine 27).Runs v t 1 v.size :=
    (Step.sound _ _ rfl).1
  refine ⟨t,n,b,_,(go.seq (lifted clear_)).mono le_rfl (max_le le_rfl (Full.Run.output go)),
    ?_,by simp [t,Store.put],valid,ord,by have := unpack_cost.choose_spec;unfold unpackFee;omega⟩
  simpa +decide [Two,t,Store.put] using pair

theorem code_runs {s : State} {h : Rows} {phi : ℕ}
    (tree : Tree ((low s).reg 0) es c phi h) (sp : Split s.heap h f)
    (cut : es = traversal back (pre ++ x :: rest))
    (target : s.reg (high 6) = x.2) (live : x.2 ≠ .nil)
    (first : ∀ y ∈ pre, y.2 ≠ x.2) :
    ∃ t w phi' h' far cl, (code back).Runs s t w (s.size + 2 * es.length + 9) ∧
      saved t = saved s ∧ Split t.heap h' f ∧
      Packed (low t) back (traversal back rest) far phi' h' cl ∧
      (cl = true → Guards back c far) ∧
      w + coreOracleCost * (pre.length+1) + total (traversal back rest) phi' ≤
        total es phi + overhead := by
  obtain ⟨u,n,b,w,go,pair,nil,valid,ord,bill⟩ := setup_runs tree sp back
  obtain ⟨v,start,eq,keep⟩ := lift_runs go
  rw [←eq,cut,show traversal back (traversal back (pre ++ x::rest)) = pre ++ x::rest by
    cases back <;> simp [traversal]] at pair
  have key : v.reg (high 6) = s.reg (high 6) := congrFun keep (laneReg 6)
  have off : v.reg (port 30) ≠ x.2 := by
    change (low v).reg 30 ≠ _
    rwa [eq,nil,ne_comm]
  obtain ⟨r,m,d,k,run,trees,len,safe,fee'⟩ := walk_runs pair (key.trans target) off first
  have sub : (traversal back rest).Sublist es := by
    have sm : rest.Sublist (pre ++ x::rest) :=
      (List.Sublist.cons _ (List.Sublist.refl _)).trans (List.sublist_append_right ..)
    rw [cut]
    cases back
    · exact sm
    exact sm.reverse
  obtain ⟨y,z,g,cl,last,split,packed,pos,price⟩ := finish_runs trees (ord.sublist (sub.map _))
  obtain ⟨t,done,end_,bank⟩ := lift_runs last
  have hp : (low t).heap = y.heap := congrArg Store.heap end_
  refine ⟨t,_,z,g,m,cl,(Routine.seq_runs (port 27) start (Routine.seq_runs (port 27) run done)).mono
    le_rfl ?_,bank.trans (safe.trans keep),?_,by rw [end_];exact packed,
    by intro h;rw [len.resolve_right (pos h)];exact valid,?_⟩
  · have one : v.size ≤ s.size+2*es.length+1 := start.output_size
    have two := run.output_size
    have sz : (low r).size = r.size := rfl
    have sz' : (low s).size = s.size := rfl
    have bound : f.keys.card ≤ s.size := by rw [Store.size,sp.eq,rows_union_card sp.sep];omega
    have count : rest.length ≤ es.length := by
      have := sub.length_le
      cases back <;> simpa [traversal] using this
    omega
  · change Split (low t).heap _ _
    rwa [hp]
  unfold overhead
  omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Trim.Joined
