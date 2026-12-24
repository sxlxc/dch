module
public import DCH.Unified.Merger.DisjointCoreCreate.CellPort
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Bridge SymbolicCreate Archive Anchors Back MergerBands.Gaps
namespace Cell

variable {s : State} {x : Data} {I J : Inputs} {t : Params} {d : Bool} {g : SymGap}
  {n : ℕ} {h : Heap}

structure Input (I : Inputs) (t : Params) (x : Data) (d : Bool) (s : State) (g : SymGap) (n : ℕ) : Prop where
  sources : Sources I x
  cursors : Tracks t x d (s.reg 35) (s.reg 36) (g.hi.evalX t) n
  low : Located (x.lane d) (x.lane (!d)) g.lo
  high : Located (x.lane d) (x.lane (!d)) g.hi
  width : Anchors.lt t g
  lo : MergerInit.Retain.Col (Origins.book I x d) s.heap (s.reg 22) g.lo
  hi : MergerInit.Retain.Col (Origins.book I x d) s.heap (s.reg 1) g.hi

structure Ready (I : Inputs) (x : Data) (d : Bool) (t : Params) (g : SymGap)
    (s u : State) (a b : EndSpec) (vs : List Loc) (m : ℕ) : Prop where
  same : u.heap = s.heap
  args : Parameters (lower u) a b
  path : Payload.Path u.heap (u.reg 20) (u.reg 19) vs
  radius : u.reg 21 = s.reg 37
  head : u.reg 34 = s.reg 0
  flags : u.reg 22 = .scalar a.kind.code ∧ u.reg 23 = .scalar b.kind.code ∧ u.reg 24 = .scalar 0
  saved : u.reg 37 = s.reg 37
  cursors : Tracks t x d (u.reg 35) (u.reg 36) (g.lo.evalX t) m
  window : ∃ p q, Back.Window I x d g a b p q vs

theorem prepare_runs (pr : Projection x I J t) (body : Assembled x h) (inc : HeapSub h s.heap)
    (input : Input I t x d s g n) :
    ∃ u a b vs m, prepare.Runs s u (28*(n-m)+238) s.size ∧ m ≤ n ∧
      Ready I x d t g s u a b vs m := by
  let y := (((s.put 34 (s.reg 0)).put 0 (s.reg 35)).put 2 (s.reg 36)).put 21 (s.reg 37)
  have one : (beginCell.toRoutine 8).Runs s y 7 s.size := (Step.sound _ _ rfl).1
  have lane_ (b) := (body.lanes b).extend inc
  obtain ⟨r,b,q,k,two,hp,hb,track,le,v,i,j,stop,flag,bx,bY,save⟩ :=
    load_runs (s:=y) input.sources pr lane_ input.cursors input.high true input.hi
  let w := (((((((r.put 16 (r.reg 1)).put 17 (r.reg 3)).put 18 (r.reg 4)).put 19
    (r.reg 5)).put 23 (r.reg 6)).put 1 (r.reg 22)).put 25 (r.reg 10)).put 26 (r.reg 11)
  have three : (middle.toRoutine 8).Runs r w 15 r.size := (Step.sound _ _ rfl).1
  have wh : w.heap = s.heap := hp
  have col : MergerInit.Retain.Col (Origins.book I x d) w.heap (w.reg 1) g.lo := by
    rw [wh,show w.reg 1 = s.reg 22 from save 6];exact input.lo
  obtain ⟨l,a,p,m,four,hq,ha,after_,lim,o,e,f,end_,kind,ax,ay,keep⟩ :=
    load_runs (s:=w) input.sources pr (by rw [wh];exact lane_) (track.lower input.width.le) input.low false col
  let u := (((((((l.put 35 (l.reg 0)).put 36 (l.reg 2)).put 0 (l.reg 1)).put 1 (l.reg 3)).put
    2 (l.reg 4)).put 20 (l.reg 5)).put 22 (l.reg 6)).put 24 (.scalar 0)
  have five : (arrange.toRoutine 8).Runs l u 15 l.size := (Step.sound _ _ rfl).1
  obtain ⟨vs,win,path⟩ := Back.payload pr body ha hb input.width
  have eq : u.heap = s.heap := hq.trans wh
  have sr : r.size = s.size := by rw [Store.size,hp];rfl
  have sy : y.size = s.size := rfl
  have sw : w.size = r.size := rfl
  have sl : l.size = s.size := by rw [Store.size,hq,wh];rfl
  have src : ∀ b, Lane x u.heap b := by rw [eq];exact lane_
  refine ⟨u,a,b,vs,m,(Routine.seq_runs 8 one (Routine.seq_runs 8 two
    (Routine.seq_runs 8 three (Routine.seq_runs 8 four five)))).mono (by omega) (by omega),
    lim.trans le,eq,⟨ready src ha.mem,ready src hb.mem,o,e,f,(keep 0).trans v,(keep 1).trans i,
      (keep 2).trans j,ax,ay,(keep 9).trans bx,(keep 10).trans bY⟩,?_,(keep 5).trans (save 5),(keep 18).trans (save 18),
    ⟨kind,(keep 7).trans flag,rfl⟩,(keep 21).trans (save 21),after_,_,_,win⟩
  rw [eq,show u.reg 20 = .ptr p.addr from end_,show u.reg 19 = .ptr q.addr from (keep 3).trans stop]
  exact path.mono inc

end Cell
end DCH.Unified.Merger.DisjointCoreCreate
