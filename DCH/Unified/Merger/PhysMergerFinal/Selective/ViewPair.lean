module
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Pair
public import DCH.Unified.Merger.PhysMergerFinal.Selective.ViewSweep
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Sweep
import Mathlib.Tactic

/-! Successive passes publish upper-lane pins. Every previously valid exterior pin remains usable. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Selective.Visible
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}
  {w : SpineBack.Window}
open Pin
variable {s y : Machine} {v : Loc} {z : SiteData} {vs more : List Loc} {zs l post : List SiteData}

def both := Banks.join (sweep false) (sweep true) 20

theorem both_runs (live : ViewGraph x r base g tab) (m : Cross.Model τ A I x c)
    (ok : Compare.Uniform x τ) (a : Ready x tab w I G r g h)
    {j} (pub : Published x tab r g h j) (sp : Split k j f)
    (start : ∀ d, Start x τ c d w.sites.mid (w.limit d)) (plain : ∀ d, Direct x g (w.limit d))
    (high : ∀ z ∈ w.sites.mid, z.hi.kind = .equality → z.hi.vertex.addr ∈ x.all.map Loc.addr → ¬scalarTag g z.hi.vertex.addr) :
    ∃ y b, both.Runs ⟨pair w,k⟩ y (pairCost x τ c w.sites.mid) k.keys.card ∧
      Split y.heap b f ∧ Done x tab w r g h b τ c := by
  have sv := surveyView live m.cert m.pad ok m.shape
  have chain : spine x = w.sites.pre ++ (w.sites.mid ++ w.sites.post) := a.order
  have cursor (d) (k : Heap) : Port ⟨lane w d,k⟩ (w.limit d) w.sites.mid w.sites.post :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,mid,one,p,st,ep,left⟩ :=
    sweep_runs live m sv chain pub.toState pub.ends sp (cursor false k) (start false) (fun _ _ _ => plain false) high
  obtain ⟨y,b,two,q,res,ends,right⟩ :=
    sweep_runs (s:=⟨lane w true,t.heap⟩) live m sv chain st ep p (cursor true t.heap) (start true) (fun _ _ _ => plain true) high
  have away_ (i) (n : i ∉ x.all.map Loc.cache) : b.lookup i = j.lookup i :=
    (right.off i n).trans (left.off i n)
  refine ⟨_,_,(Banks.runs 20 one two).mono le_rfl (max_le le_rfl one.output_size),q,
    res,?_,ends,?_,fun prior => right.assign (left.assign (prior.move pub.kept)),?_,?_⟩
  · rw [away_,pub.header]
    intro hit
    obtain ⟨_,mv,e⟩ := List.mem_map.mp hit
    exact (Pin.away live.graph mv).1 e
  · intro o mo
    rw [away_ _ (Cross.outside live.graph ⟨o,mo,rfl⟩).2.1]
    exact pub.owners o mo
  · intro v mv z mz pos pin
    apply right.carry _ mv _ mz pos
    apply left.carry _ mv _ mz pos
    unfold Extract.Pin
    rw [pub.kept v mv]
    exact pin
  intro d v mv active z mz pos ne
  cases d
  · exact right.carry _ (inAll mv) _ (by simp [chain,mz]) pos (left.written _ mv active _ mz pos ne)
  exact right.written _ mv active _ mz pos ne

end DCH.Unified.Merger.PhysMergerFinal.Selective.Visible
