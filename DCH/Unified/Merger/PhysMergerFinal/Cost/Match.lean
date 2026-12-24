module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.MatchPlan
import Mathlib.Tactic

/-! The geometric search used for departure charging follows exactly the physical query and returns its two pointers. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Cost
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical.BridgeCode
open DisjointCore DisjointCoreFront PerturbCmp Filter
open BypassTable Overlay Set
open TieBookWrapper (Heap Row)
open GuardWindowBridge Schedule
open Start.Bridge (ask align vals piece)
open PointerBridgeSearch (Links)
open SymbolicBridgeSearch (symBridgeLoop symBridgeLoop_agrees)
open MergerReplace.Search (model)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {τ : Params} {bank bank' : List Saved} {vs ws L R : List Loc} {a c : Links}
  {S T : Finset Point} {A : Inputs} {base : Heap} {pool : Finset Point} {d : Bool}
  {item : Event} {answer : SearchResult} {p q u v : Loc}

open MergerReplace.Search (atAddr)

theorem matching (valid : Schedule.Valid base pool [] item)
    (hit : symBridgeLoop item.query.A item.query.B item.query.z item.query.jump
      (item.query.start.size+1) item.query.start = some answer) :
    ∀ᶠ τ in levels, ∀ {A : Inputs} {d : Bool} {vs ws L R : List Loc}
        {a c : Links} {bank bank' : List Saved} {p q u v : Loc},
      let S := (A.side d).toFinset
      let T := (A.side (!d)).toFinset
      ChainAt vs τ S → ChainAt ws τ T → (vs.map Loc.node).Nodup → (ws.map Loc.node).Nodup →
      p ∈ vs → q ∈ ws → u ∈ vs → v ∈ ws →
      Start.Bridge.Left vs L p.node → Start.Bridge.Right ws R q.node →
      item.query = ask L R a c item.query.z item.query.sep →
      (∀ z ∈ L, (z.eval τ).1 < item.query.z.evalX τ) →
      (∀ z ∈ R, item.query.z.evalX τ < (z.eval τ).1) →
      On τ bank L a → On τ bank' R c →
      DisjointCoreBack.contacts item = some (u.node,v.node) →
      ∃ e : ExecutedSearch, Pass e S T (p.eval τ) (q.eval τ)
          (savedLookups S T (p.eval τ) (q.eval τ) bank bank') ∧
        e.result = answer ∧ e.finish = (u.eval τ,v.eval τ) := by
  filter_upwards [coherent valid hit] with τ ok
  intro A d vs ws L R a c bank bank' p q u v S T ys zs nd md mp mq mu mv
    left right eq lo hi source target pair
  let X := chainL S (p.eval τ)
  let Y := chainR T (q.eval τ)
  let jumps := savedLookups S T (p.eval τ) (q.eval τ) bank bank'
  obtain ⟨l,lTip⟩ := left_cut ys nd mp left
  obtain ⟨r,rTip⟩ := right_cut zs md mq right
  have west : ∀ x ∈ (cutL S (p.eval τ)).toFinset, x.1 < item.query.z.evalX τ := by
    rw [l.range]
    simpa [vals] using lo
  have east : ∀ x ∈ (cutR T (q.eval τ)).toFinset, item.query.z.evalX τ < x.1 := by
    rw [r.range]
    simpa [vals] using hi
  obtain ⟨w,gi,gj⟩ := planned ok.solved l r eq west east
  have start : item.query.start = facing X.length Y.length := by
    unfold X Y; rw [eq,l.length,r.length];rfl
  refine ⟨w.execution jumps,⟨⟨_,w,rfl⟩,lTip,rTip⟩,?_,?_⟩
  · have run := ok.exact_ X Y (by rw [eq];exact l.matchesAt) (by rw [eq];exact r.matchesAt)
      west east w start
    have same := plan_loop (jump:=item.query.jump) (actual:=jumps) w
      (fun i hi b => by rw [eq]; exact source.lookup_eq X l.length l.point i hi b)
      (fun i hi b => by rw [eq]; exact target.lookup_eq Y r.length r.point i hi b)
      ((facing X.length Y.length).size+1) _ w.valid
    rw [start,same] at run
    exact Option.some.inj ((w.execution jumps).result_spec.1.symm.trans run)
  have lb := ok.solved.left
  have rb := ok.solved.right
  obtain ⟨le,re⟩ := Prod.mk.inj (Option.some.inj (ok.solved.pair.symm.trans pair))
  rw [eq] at lb rb le re
  simp [ask,model] at lb rb
  simp [ask,atAddr,lb,rb] at le re
  have sameL := List.inj_on_of_nodup_map nd (left.sub.subset (List.getElem_mem lb)) mu le
  have sameR := List.inj_on_of_nodup_map md (right.sub.subset (List.getElem_mem rb)) mv re
  change ((X.node w.gi).point,(Y.node w.gj).point) = _
  unfold X Y
  rw [gi,gj,l.point _ lb,r.point _ rb,sameL,sameR]

end DCH.Unified.Merger.PhysMergerFinal.Cost
