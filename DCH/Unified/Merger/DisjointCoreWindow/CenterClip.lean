module
public import DCH.Unified.Merger.DisjointCoreWindow.ProbeSign
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing
variable {s t : Store R_win 10} {x : Data} {r : ℕ} {a : Anchors} {lo hi : Loc}
  {core h f : Heap} {alive b : Bool} {B : Inputs} {params : Params} {view : SpliceView}
  {U : Finset Point} {c : Cut}
open Filter

def removal (x : Data) (b : Bool) (a : Anchors) (lo hi : Loc) (alive : Bool) :=
  (x.cuts b).toFinset.filter fun c => a.pivot.shortcut = some c.addr ∧ Needed a lo hi alive

theorem TestCase.removal_eq (tst : TestCase x b a lo hi params B U view)
    (graph : Graph x r h) (flag : alive = true ↔ FreshHit x b a params view) :
    removal x b a lo hi alive = expired x params b U := by
  ext c
  rw [removal,Finset.mem_filter,List.mem_toFinset]
  constructor
  · rintro ⟨m,owner,yes⟩
    exact (tst.expiry graph flag m owner).mpr yes
  intro hit
  obtain ⟨m,k,ev,off⟩ := Finset.mem_filter.mp hit
  have mc := List.mem_toFinset.mp m
  have mp := tst.lane (by simp : a.pivot ∈ [lo,a.pivot,hi])
  have owner := ((expires_iff tst.direction mp tst.old tst.valid mc ev).mp off).1
  exact ⟨mc,owner,(tst.expiry graph flag mc owner).mp hit⟩

def centerClipRoutine : Routine R_win 10 := .seq (win 8) packetProbe retireMarked

theorem centerClip_runs {D : DCH.JoinDelete.Physical.Directory} {cost : ℕ}
    {I J : Inputs} {K G : Finset Point} {u : Name} {p : Point} {xs : List Point}
    {flip : Bool} {pkt : Word} {v : Store R_win 10} {zs : List SiteData} {saved : Heap}
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi v)
    (q : Queued x r b flip a lo hi v s f zs)
    (edit : PerturbedEdit I K b p xs J G flip)
    (part : Split s.heap core (saved ∪ f)) (frame : QueueFrame x r b flip a lo hi s core saved) :
    ∃ t g gone, centerClipRoutine.Runs s t (probeCost * xs.length + 53) s.size ∧
      Split t.heap g (saved ∪ f) ∧ Clipped r x b gone s t core g ∧
      ∀ᶠ τ in levels, gone = expired x τ b ((painted τ J G).side b).toFinset := by
  obtain ⟨_,_,_,_,_,_,st,_⟩ := out.state
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  obtain ⟨_,_,_,_,_,_,_,live,_⟩ := st.history
  have rd := ready out q part frame
  obtain ⟨choice,model,stored⟩ := candidate_stored out q part rd
  obtain ⟨y,probeRun,heap,keep,bit⟩ := packetProbe_runs (q.packetSpan out) stored
  let alive := detected choice (packet flip b xs)
  let gone := removal x b a lo hi alive
  have geom := (splice_geometry out edit).and
    (candidate_sign (lo:=lo) (hi:=hi) live.graph prep.logic model flip xs)
  have exact_ : ∀ᶠ τ in levels, gone = expired x τ b ((painted τ J G).side b).toFinset := by
    filter_upwards [geom] with τ pair
    obtain ⟨⟨view,tst,fresh⟩,sign⟩ := pair
    exact tst.removal_eq live.graph (sign _ _ _ tst fresh)
  obtain ⟨τ,⟨⟨view,tst,fresh⟩,sign⟩,eq⟩ := (geom.and exact_).exists
  have sp : Split y.heap core (saved ∪ f) := by rw [heap];exact part
  obtain ⟨t,g,release,final,res⟩ := retireMarked_runs (rd.move keep) sp live.graph tst
    (sign _ _ _ tst fresh) bit
  have sz : y.size = s.size := congrArg (fun k : Heap => k.keys.card) heap
  rw [← eq] at res
  refine ⟨t,g,gone,(Routine.seq_runs (win 8) probeRun release).mono (by omega)
    (max_le le_rfl sz.le),final,⟨?_,?_,?_,res.released,res.size.trans sz,
      fun i => (res.regs i).trans (keep i),res.away,fun e => (res.unchanged e).trans heap⟩,exact_⟩
  · rw [← scrub_eq keep];exact res.survivors
  · rw [cleanedCuts,← scrub_eq keep];exact res.opposite
  rw [← heap];exact res.keys

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
