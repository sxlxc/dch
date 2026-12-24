module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Gate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}


open Start
open MergerCharges CertRefine
variable {x : Data} {sd : Bool} {h base : Heap} {loc : Point → Loc}
  {v t : State} {m B limit k : ℕ} {a b : Contact.Bank} {z : Forward.Aux} {r : Forward.Scratch}

open SplitterFast (fastSplitter)
open FingerTree24Mut (Step)
open Forward (columns)
variable {lo hi : Loc} {g : Heap} {z₀ : SiteData}
  {l d : BoundRec} {vs : List Loc} {handle : Word} {phi : ℕ}

def heads (l d : BoundRec) :=
  [l.addr,d.addr] ++ (l.line.map Line.addr).toList ++ (d.line.map Line.addr).toList

structure Ports (v : State) (l d : BoundRec) (lo hi : Loc) (root : Word) : Prop where
  left : saved v (arg 0) = .ptr l.addr
  right : saved v (arg 1) = .ptr d.addr
  west : saved v (arg 2) = .ptr lo.addr
  east : saved v (arg 3) = .ptr hi.addr
  empty : saved v (arg 4) = .nil
  tree : v.reg (port 0) = root

structure Payload (v : State) (base : Heap) (l d : BoundRec) (g : Heap) : Prop where
  space : Region v.heap base (heads l d ++ g.keys.toList)
  storage : Seed.Contains g v.heap
  low : ∃ a, v.heap.lookup l.addr = some (boundRow l a)
  high : ∃ b, v.heap.lookup d.addr = some (boundRow d b)

def prime (sd : Bool) : Step R_tp 10 := .seqList [
  .copy (port 1) (port 0),
  .const (Candidate.closedCode sd) (slot (arg 1)),
  .const (Candidate.openCode sd) (slot (arg 4)),
  .clear (slot (arg 3)),.clear (slot (arg 9)),.clear (slot (Emit.source 3))]

structure Boot (v : State) (z : SiteData) : Prop where
  ptr : v.reg (port 0) = .ptr z.addr
  flags : FlagsAt v z
  zero : saved v (arg 9) = .nil
  hd : saved v (Emit.source 3) = .nil
  start : saved v (arg 3) = .nil

theorem prime_runs (v : State) (sd : Bool) {i : ℕ} (ptr : v.reg (port 1) = .ptr i) :
    ∃ t, ((prime sd).toRoutine (port 27)).Runs v t 11 v.size ∧ t.heap = v.heap ∧
      Boot t (Candidate.header sd i l d vs handle phi g) := by
  let t := (((((v.put (port 0) (v.reg (port 1))).put (slot (arg 1)) (.scalar (Candidate.closedCode sd))).put
    (slot (arg 4)) (.scalar (Candidate.openCode sd))).put (slot (arg 3)) .nil).put
    (slot (arg 9)) .nil).put (slot (Emit.source 3)) .nil
  refine ⟨t,(Step.sound _ _ (show (prime sd).exec v = some t by rfl)).1,rfl,?_,
    ⟨?_,?_⟩,?_,?_,?_⟩
  all_goals simp (disch := first | exact Fusion.separate _ _ | apply slots_ne;decide) only [t,reg_saved,Store.put,Function.update_of_ne,Function.update_self,
    Candidate.header,SiteData.flags,Candidate.closedCode,Candidate.openCode,ptr]

def prepare (sd : Bool) : Machine := .seq (port 27)
  ((Candidate.pushSite sd).toRoutine (port 27)) ((prime sd).toRoutine (port 27))

structure Packed (base : Heap) (v t : State) (z : SiteData) (lo hi : Loc) : Prop where
  boot : Boot t z
  hdr : Header t.heap z lo hi
  layout : Region t.heap base z.ids
  keep : Seed.Contains v.heap t.heap
  storage : Seed.Contains z.storage t.heap

theorem prepare_runs (sd : Bool) (bank : Ports v l d lo hi handle)
    (data : Payload v base l d g) (vs : List Loc) (phi : ℕ) :
    ∃ t i, (prepare sd).Runs v t 29 (v.size+1) ∧
      Packed base v t (Candidate.header sd i l d vs handle phi g) lo hi := by
  obtain ⟨u,i,run,off,hp,pos,kept⟩ := Candidate.pushSite_runs sd bank.left bank.right vs phi g
  obtain ⟨t,go,eq,boot⟩ := prime_runs (l:=l) (d:=d) (vs:=vs) (handle:=handle) (phi:=phi)
    (g:=g) u sd pos
  have base_ : (low v).reg 0 = handle := bank.tree
  rw [base_,Candidate.workRow,bank.west,bank.east,bank.empty] at hp
  have inc : Seed.Contains v.heap t.heap := by
    rw [eq,hp]
    exact Divide.include_insert off _
  obtain ⟨a,left⟩ := data.low
  obtain ⟨b,right⟩ := data.high
  refine ⟨t,i,(Routine.seq_runs (port 27) run go).mono (by decide) (max_le le_rfl run.output_size),
    boot,⟨⟨.nil,.nil,?_⟩,⟨a,inc _ _ left⟩,⟨b,inc _ _ right⟩⟩,?_,inc,
    fun _ _ m => inc _ _ (data.storage _ _ m)⟩
  · rw [eq,hp]
    exact Finmap.lookup_insert ..
  rw [eq,hp,site_parts]
  simpa only [descriptors,Candidate.header,Option.map_none,Option.toList_none,List.append_nil,
    heads] using data.space.insert off (siteRow (Candidate.header sd i l d vs handle phi g)
      .nil .nil (.ptr lo.addr) (.ptr hi.addr) .nil)

end DCH.Unified.Merger.PhysMergerFinal.Border
