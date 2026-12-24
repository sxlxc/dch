module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Range.Surface
import Mathlib.Tactic

/-! Field nine of a shortcut leads directly to the next unmarked vertex, even for a historical line. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Range
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine
open DCH.Unified.JoinDelete Cleanup
open Refine MergerCharges
open FingerTree24Mut (Step)
open SymbolicApply
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
variable {f g u o base h : Heap} {i n : ℕ} {r : TieBookWrapper.Row}
    {ptr stop next : Word} {s t : State} {low mid up : ℝ}
    {x : Data} {sd : Bool} {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
    {w : Loc} {loc : Point → Loc} {vs : List Loc} {z : Point}
    {j : Refine.Job S T H} {js : List (Refine.Job S T H)}

open Wing DisjointCoreCreate.Bridge
variable {l a b : Loc}

theorem gap (surf : ClippedSurface x sd f τ T H) (ma : a ∈ x.lane sd)
    (mb : b ∈ x.lane sd)
    (adj : Adjacent (ClippedChain (visible T H) ∅) (a.eval τ) (b.eval τ)) :
    ClearGap (x.lane sd) τ a b :=
  ⟨(clear surf ma).mp adj.1,(clear surf mb).mp adj.2.1,adj.2.2.1,
    fun _ m h => adj.2.2.2 _ ((clear surf m).mpr h)⟩

theorem east (surf : ClippedSurface x sd f τ T H) (ma : a ∈ x.lane sd)
    (mb : b ∈ x.lane sd) (e : ClearGap (x.lane sd) τ a b) :
    Hop f true a b := by
  obtain ⟨mid,pre,post,eq,_⟩ := surf.lane.pin.between surf.lane.chain ma mb e.2.2.1
  obtain ⟨_,ca,_,_,_,addr⟩ := surf.lane.cache _ ma
  obtain ⟨_,rd,link,_⟩ := surf.lane.pin.links _ _ _ eq
  cases mid with
  | nil =>
    obtain ⟨_,rb,_,cb,_,own⟩ := surf.lane.pin.links (pre ++ [a]) b post
      (by simpa using eq)
    have own := own.clear e.2.1
    rw [e.2.1] at own
    exact ⟨_,_,b.addr,_,ca,addr,rd,link,rb,.inl ⟨own,cb⟩⟩
  | cons v vs =>
    have pair : Consecutive (x.lane sd) a v := ⟨_,vs ++ b::post,eq⟩
    have lt : (v.eval τ).1 < (b.eval τ).1 := by
      have ord := upperChain_increasing T
      rw [←surf.lane.chain.order,List.pairwise_map,eq] at ord
      have right := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).2
      exact (List.pairwise_cons.mp right).1 _ (by simp)
    obtain ⟨k,mk,own⟩ := guards surf pair.mem.2 fun cl => lt.not_ge
      (e.2.2.2 _ pair.mem.2 cl (pair.eval surf.lane.chain.order).2.2.1)
    obtain ⟨l,r,br,scope,_,cut,_,target⟩ := surf.guards _ mk
    have same := cut_guard_eq (back:=false) surf pair e.1 own br scope
    change a = l at same
    have le := e.2.2.2 _ br.right br.clearRight (by
      rw [same];exact ((scope _ pair.mem.2).mp own).1.trans ((scope _ pair.mem.2).mp own).2)
    have un : (b.eval τ).1 = (r.eval τ).1 := le_antisymm le (le_of_not_gt fun lt' => by
      have := (scope _ mb).mpr ⟨by rw [←same];exact e.2.2.1,lt'⟩
      rw [e.2.1] at this; contradiction)
    obtain rfl := Contact.lane_inj surf.lane mb br.right un
    obtain ⟨_,rv,_,_,_,mark⟩ := surf.lane.pin.links (pre ++ [a]) v (vs ++ b::post)
      (by simpa using eq)
    have nd : (x.lane sd).Nodup := by
      have inc := upperChain_increasing T
      rw [←surf.lane.chain.order,List.pairwise_map] at inc
      exact inc.imp (fun lt eq => lt.ne (congrArg (fun v : Loc => (v.eval τ).1) eq))
    have mark := mark.from_left nd pair e.1
    rw [own] at mark
    exact ⟨_,_,v.addr,_,ca,addr,rd,link,rv,.inr ⟨k.addr,_,mark,cut,target⟩⟩

theorem path (surf : ClippedSurface x sd f τ T H) (fallback : Loc) :
    ∃ loc : Point → Loc, (∀ v ∈ x.lane sd, loc (v.eval τ) = v) ∧
      (∀ z ∈ ClippedChain (visible T H) ∅, loc z ∈ x.lane sd) ∧
      Wing.Path true (visible T H) ∅ τ f loc := by
  let loc (z : Point) := if m : ∃ p ∈ x.lane sd, p.eval τ = z then m.choose else fallback
  have inv (p) (m : p ∈ x.lane sd) : loc (p.eval τ) = p := by
    have yes : ∃ q ∈ x.lane sd, q.eval τ = p.eval τ := ⟨_,m,rfl⟩
    rw [show loc (p.eval τ) = yes.choose from dite_eq_left yes]
    exact Contact.lane_inj surf.lane yes.choose_spec.1 m (congrArg Prod.fst yes.choose_spec.2)
  have info (a) (ma : a ∈ ClippedChain (visible T H) ∅) :
      loc a ∈ x.lane sd ∧ (loc a).eval τ = a := by
    obtain ⟨_,m,rfl⟩ := locate surf (visible_chain.mp ma).1
    rw [inv _ m];exact ⟨m,rfl⟩
  refine ⟨loc,inv,fun _ m => (info _ m).1,fun _ m => (info _ m).2,
    fun _ m => surf.lane.pin.caches _ (info _ m).1,?_⟩
  intro a b arc
  change Adjacent (ClippedChain (visible T H) ∅) a b at arc
  have p := info _ arc.1
  have q := info _ arc.2.1
  exact east surf p.1 q.1 (gap surf p.1 q.1 (by rw [p.2,q.2];exact arc))

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Range
