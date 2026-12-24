module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactLanes
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open DisjointCoreWindow DisjointCoreCreate.Bridge Refine Filter Set
variable {x : Data} {sd : Bool} {T : Finset Point} {H : Finset Shortcut}
  {a b v w : Loc} {k : Cut}

def Guards (x : Data) (sd : Bool) (f : Heap) (τ : Params) :=
  ∀ k ∈ x.cuts sd, ∃ a b, SpineFront.Bracket (x.lane sd) k a b ∧
    (∀ w ∈ x.lane sd, w.shortcut = some k.addr ↔
      (w.eval τ).1 ∈ Ioo (a.eval τ).1 (b.eval τ).1) ∧
    ∃ row, f.lookup k.addr = some row ∧ row 8 = .ptr a.cache ∧ row 9 = .ptr b.cache

theorem guards (pins : SpineFront.SurvivingCutPins x f) (sd : Bool) :
    ∀ᶠ τ in levels, Guards x sd f τ := by
  unfold Guards
  apply (eventually_all_finite (x.cuts sd).finite_toSet).mpr
  intro k mk
  obtain ⟨_,a,b,br,_,_,lk,_,_,l,r⟩ := pins sd k mk
  filter_upwards [br.run] with τ ok using ⟨a,b,br,ok.2,_,lk,l,r⟩

theorem arrive (lane : LaneAccess x sd f τ T)
    (move : DirectLink f east a v) (mv : v ∈ x.lane sd)
    (clear : a.shortcut = none)
    (adj : Consecutive (x.lane sd) a v ∨ Consecutive (x.lane sd) v a)
    (route : (v.shortcut = none ∧ v = b) ∨ ∃ k ∈ x.cuts sd, v.shortcut = some k.addr ∧
      ∃ row, f.lookup k.addr = some row ∧ row (Wing.target east) = .ptr b.cache) :
    Wing.Hop f east a b := by
  obtain ⟨_,_,_,cache,back,rd,next,lk,addr⟩ := move
  obtain ⟨_,_,eq⟩ := List.append_of_mem mv
  obtain ⟨_,rv,_,_,_,cut⟩ := lane.pin.links _ _ _ eq
  have nd : (x.lane sd).Nodup := by
    have inc := upperChain_increasing T
    rw [←lane.chain.order,List.pairwise_map] at inc
    exact inc.imp (fun lt eq => lt.ne (congrArg (fun v : Loc => (v.eval τ).1) eq))
  have cut := adj.elim (fun e => cut.from_left nd e clear) (fun e => cut.from_right nd e clear)
  cases Option.some.inj (rv.symm.trans lk)
  refine ⟨_,_,_,_,cache,back,rd,next,lk,?_⟩
  rcases route with ⟨clear,rfl⟩|⟨k,_,owner,row,read,ptr⟩
  · rw [clear] at cut
    exact .inl ⟨cut,addr⟩
  rw [owner] at cut
  exact .inr ⟨_,_,cut,read,ptr⟩

theorem physical_chain (lane : LaneAccess x sd f τ T)
    (owners : CutList.CurrentOwners τ x sd) (m : a ∈ x.lane sd) :
    a.eval τ ∈ ClippedChain T (x.family τ sd) ↔ a.shortcut = none := by
  have vertex : a.eval τ ∈ upperVertices T := by
    rw [←mem_upperChain,←lane.chain.order];exact List.mem_map_of_mem m
  constructor
  · intro clipped
    by_contra ne
    obtain ⟨i,eq⟩ := Option.ne_none_iff_exists'.mp ne
    obtain ⟨k,mk,rfl⟩ := lane.pin.owner a m i eq
    obtain ⟨c,ev,lt⟩ := (owners _ m _ mk).mp eq
    exact lt.not_ge ((mem_clippedRegion.mp clipped.1).2 c
      (List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨k,mk,ev⟩)))
  intro clear
  apply SourceFace.real_mem vertex
  intro c mc
  obtain ⟨k,mk,ev⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp mc)
  exact le_of_not_gt fun lt => by
    have eq := (owners _ m _ mk).mpr ⟨_,ev,lt⟩
    rw [clear] at eq
    contradiction

end DCH.Unified.Merger.TwoPhaseEngine.Contact
