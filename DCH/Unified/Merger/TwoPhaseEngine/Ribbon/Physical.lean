module
public import DCH.Unified.Merger.TwoPhaseEngine.Ribbon.Climb
import Mathlib.Tactic

/-! Lane and cut records realize both directed representative walks. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Ribbon
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase PerturbCmp Overlay DisjointCoreCreate.Anchors Set
open TieBookWrapper (Heap)
open ColumnRay Wing
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {x : Data} {sd : Bool} {f : Heap} {τ : Params} {S T : Finset Point} {H : Finset Shortcut}
  {a b c d : Loc} {k j : Cut}

open FingerTree24Mut
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {back : Bool} {cert : PointCertificate S T H} {j₀ : ColumnRay.Shot}
  {P Q : Point} {s t : State} {r r' : Fin 32}

open DisjointCoreCreate.Bridge (Consecutive)
variable {u v w m n : Loc} {R : State → Prop}

open SymbolicApply
open TieBookWrapper (Row)
variable {h : Heap} {east : Bool} {row : Row} {i : ℕ}

variable (srf : Surface x sd f τ T H)

include srf
theorem Pair.direct (adj : Pair (x.lane sd) back a b) (rd : f.lookup a.addr = some row) :
    DirectHop f (!back) row b := by
  obtain ⟨pre,post,e⟩ := List.append_of_mem adj.mem.2
  obtain ⟨_,rb,_,cb,_⟩ := srf.lane.pin.links pre b post e
  refine ⟨_,_,?_,rb,cb⟩
  cases back
  · obtain ⟨p,q,eq⟩ := adj
    obtain ⟨_,r,ln,_⟩ := srf.lane.pin.links p a (b::q) eq
    obtain rfl := Option.some.inj (r.symm.trans rd)
    exact ln
  obtain ⟨p,q,eq⟩ := adj
  obtain ⟨_,r,_,_,ln,_⟩ := srf.lane.pin.links (p ++ [b]) a q (by simpa using eq)
  obtain rfl := Option.some.inj (r.symm.trans rd)
  simpa [Wing.link,DisjointCoreTwoPhase.Direct.last,JoinDelete.optPtr] using ln

theorem Run.remote (run : Run x sd back τ f k a u v b) :
    Remote f (!back) k.addr v.cache := by
  obtain ⟨cut,r,left,right⟩ := run.row
  obtain ⟨_,c,_,_,_,ca⟩ := srf.lane.cache b run.last.mem.2
  obtain ⟨pre,post,e⟩ := List.append_of_mem run.last.mem.2
  obtain ⟨_,rd,_⟩ := srf.lane.pin.links pre b post e
  have pr : Pair (x.lane sd) (!back) b v := by cases back <;> exact run.last
  obtain ⟨_,_,ln,rv,cv⟩ := pr.direct srf rd
  refine ⟨_,_,_,_,_,_,_,r,?_,c,ca,rd,ln,rv,cv⟩
  cases back
  · exact right
  exact left

theorem Arrow.climb (step : Arrow x sd τ back a b) : Climb f (!back) a b := by
  obtain ⟨_,rc,_,_,_,ac⟩ := srf.lane.cache _ step.left
  obtain ⟨_,ra,mark⟩ := srf.read step.left step.lo
  refine ⟨_,_,rc,ac,ra,?_⟩
  cases own : a.shortcut with
  | none =>
    rw [own] at mark
    exact .inl ⟨mark,(step.clear srf own).direct srf ra⟩
  | some i =>
    obtain ⟨k,mk,rfl⟩ := srf.lane.pin.owner _ step.left _ own
    obtain ⟨m,u,v,n,run⟩ := srf.run back mk
    rw [own] at mark
    refine .inr ⟨_,_,mark,run.remote srf,?_⟩
    rcases step.advance srf own run with ⟨rfl,rfl⟩|⟨ne,rfl⟩
    · exact .inl ⟨rfl,run.last.direct srf ra⟩
    refine .inr ⟨?_,rfl⟩
    intro eq
    have he := Scan.cache_eq (srf.lane.pin.caches _ step.left) (v:=b.point)
      (by rw [←eq];exact srf.lane.pin.caches _ step.right)
    exact ne (Contact.lane_inj srf.lane step.left step.right (by simp [Loc.eval,he]))

end DCH.Unified.Merger.TwoPhaseEngine.Ribbon
