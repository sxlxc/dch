module
public import DCH.Unified.Merger.TwoPhaseEngine.FrontEntry
public import DCH.Unified.Merger.TwoPhaseEngine.StableOrder
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f owned ext : Heap}
  {s t : SpineFront.FrontMem} {a : Anchors} {x data : Data} {lo hi : Loc}
  {rows : List (Bool × SiteData)} {l right : List ℕ} {vs : List Loc}
  (post : SpineFront.PostFront r I J K G u u' b flip p xs h f s t owned ext x data
    a lo hi rows l right vs)

open ColumnRay MergerBands RetireQueue SideQueue Opening

def frontRoute (t : SpineFront.FrontMem) : Opening.Mem :=
  ⟨fun i => if i = win 1 then t.reg (SpineFront.arg 1) else .nil,t.heap⟩

def frontSweep (t : SpineFront.FrontMem) (west east : Loc) : SweepState :=
  let v := frontState t
  let regs := ((v.put (port 31) (.ptr west.node)).put (port 30) (.ptr east.node)).reg
  Banks.store (Banks.store (frontRoute t).reg v.reg t.heap).reg regs t.heap

include post
/-- All machine states, heaps, addresses and charges are chosen once.
Only the interpretation of the mixed queue depends on the level. -/
theorem frontOrderedPatch_runs (legal : J.Legal) :
    let patch := (frontSource post).patch
    let start := frontSweep t patch.west patch.east
    let cap := t.size + C_col_space*(3+xs.length)
    ∃ (v : Opening.Mem) (y z : State), ∃ hist m gone g o q k,
      let out := Banks.store (Banks.store v.reg y.reg y.heap).reg z.reg z.heap
      (orderedPatch b).Runs start out k cap ∧ SweepAudit (orderedPatch b) start out k cap ∧
      ReleasesAll (openStationary b) (frontRoute t) v 4667 t.size gone ∧
      Split z.heap o y.heap ∧ Padded z patch.rows q o ∧
      Split y.heap g (ext ∪ f) ∧ SpineFront.SurvivingCutPins data z.heap ∧
      g.keys = ((hist.map Prod.snd).flatMap SiteData.ids).toFinset ∧
      ((hist.map Prod.snd).flatMap SiteData.ids).Nodup ∧ Worklist z.heap (hist.map Prod.snd) ∧
      k + reserve (2+xs.length) q + archiveReserve (stream false hist) ≤
        archiveReserve (stream false rows) + surcharge m + 4945 + TaggedBuild.rate*(3+xs.length) ∧
      ∀ᶠ τ in levels, ∃ e : Stage2Input τ (frontSource post),
        e.state = frontState t ∧ e.rows = rows ∧ e.owned = owned ∧ e.ext = ext ∧
        e.frame = ext ∪ f ∧ OpenOrder e.toEngineInput v y hist m gone ∧
        (JoinedColors e.w.faces.part.live (e.sites.map reset) →
          OpeningHistory τ e.w.faces.part.live (hist.map Prod.snd)) := by
  intro patch start cap
  have entry := Stage2Input.ofPostFront post legal
  obtain ⟨τ,e,state,eq,_,ex,_⟩ := entry.exists
  obtain ⟨v,y,z,hist,m,gone,g,o,q,k,run,audit,rel,order,sp,pad,part,pins,keys,nd,work,bill⟩ :=
    e.orderedPatch_runs legal
  have route : routeStart e.toEngineInput = frontRoute t := by
    unfold routeStart
    rw [state]
    simp only [frontRoute,frontState,Fusion.reg_low,Store.put,Function.update_self]
    rfl
  have init : sweepStart e.toEngineInput = start := by
    unfold sweepStart orderStart taggedPorts
    rw [route,state]
    rfl
  rw [init,state] at run audit
  rw [route,state] at rel
  rw [ex] at part
  rw [eq] at bill
  refine ⟨v,y,z,hist,m,gone,g,o,q,k,run,audit,rel,sp,pad,part,pins,keys,nd,work,bill,?_⟩
  filter_upwards [entry] with σ ready
  obtain ⟨e',st,rs,own,ext',frame⟩ := ready
  exact ⟨e',st,rs,own,ext',frame,order.transfer e'.toEngineInput
    (eq.trans rs.symm) (state.trans st.symm)⟩

end DCH.Unified.Merger.TwoPhaseEngine
