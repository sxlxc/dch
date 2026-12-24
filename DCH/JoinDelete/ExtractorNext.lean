module

public import DCH.JoinDelete.ExtractorUnique
import Mathlib.Tactic

/-! The same public addresses and the same reply as the native allocation.
The potential includes the cost of the first certificate initialization. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Paper
open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit_" => (Handle.potential (Uniform.potential meter))
local notation "rate_" => (Uniform.rate meter+412)
local notation "engine_" => (Uniform.ops meter)
local notation "after_" => I.replace d p L
local notation "news_" => I.report (I.replace d p L)

variable {s : Cache} {v : Core} {raw : LocatorTable} {g : Point → ℕ}

/-- A concrete allocator chooses the names of the next table. The
execution retains the internal path witnessing both certificate phases. -/
structure Edited (s : Cache) (I : Inputs) (loc : LocatorTable) (d : Bool)
    (p : Point) (L : List Point) (ans : CallResult Cache) (g : Point → ℕ) : Prop where
  runs : impl.replace s d (loc.locate p) L ans
  source : ∃raw out next,PaperReplace.Direct.Symbolic.Rep s.core I raw ∧
    Online.Search.Returned s.core I d p L raw out next ∧ ans.state.core=out.state ∧
    ans.time=out.time+s.reserve ∧ ans.output=out.output.map ans.state.names
  ready : layout ans.state (I.replace d p L) ⟨g,impl.read ans.state⟩
  output : ans.output=(I.report (I.replace d p L)).map g
  decoded : ans.output.map (impl.read ans.state)=(I.report (I.replace d p L)).map some
  kept : ∀q∈I.visible,q∈(I.replace d p L).visible → g q=loc.locate q
  time : ans.time+credit_ ans.state≤credit_ s+rate_*(1+L.length+(I.report (I.replace d p L)).length)
  peak : ans.peak≤rate_*(1+I.left.length+I.right.length+L.length)
  live : impl.space ans.state≤rate_*(1+(I.replace d p L).left.length+(I.replace d p L).right.length)

theorem rename (old : layout s I loc) (legal : LegalReplace I d p L)
    (good : Set.InjOn g {q | q∈(after_).visible})
    (fixed : ∀q∈I.visible,q∈(after_).visible → g q=loc.locate q) :
    ∃ans,Edited s I loc d p L ans g := by
  have found := (verified.locators _ _ _ old).2 p legal.exposed
  have represented := old
  obtain ⟨id,_,raw,ok,names⟩ := old
  obtain ⟨out,next,done_⟩ := Online.Search.one_call ok legal
  obtain ⟨π,agree⟩ := Handle.align next done_.ready.locators.1 good
  let ans := Handle.make (after_) out π (out.time+s.reserve) (Handle.charge I+4*L.length) 0
  have kept : Handle.Kept engine_ s (after_) π := by
    intro i q value vis still
    rw [id] at vis
    rw [unique ok vis value,←names q vis,←fixed q vis still,←agree q still,done_.kept q vis still]

  have run : impl.replace s d (loc.locate p) L ans := by
    refine ⟨p,out,π,found,?_,?_,?_⟩
    · rw [names p legal.exposed,Equiv.symm_apply_apply];exact done_.ran
    · rw [id];exact kept
    · rw [id]
  have ready : layout ans.state (after_) ⟨g,impl.read ans.state⟩ :=
    ⟨rfl,rfl,next,done_.ready,fun q vis => (agree q vis).symm⟩
  have order : ans.output=(news_).map g := by
    change out.output.map π=_
    rw [done_.ordered,List.map_map]
    exact List.map_congr_left fun q m => agree q (List.mem_filter.mp m).1
  have read_ := (verified.locators _ _ _ ready).2
  obtain ⟨_,_,_,_,work,space⟩ := verified.replace_correct _ _ _ represented d p L legal ans run
  rw [order,List.length_map] at work
  refine ⟨ans,run,⟨raw,out,next,ok,done_,rfl,rfl,rfl⟩,ready,order,?_,fixed,work,space,verified.live _ _ _ ready⟩
  rw [order,List.map_map]
  exact List.map_congr_left fun q m => read_ q (List.mem_filter.mp m).1

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
