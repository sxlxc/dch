module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Sweep
import Mathlib.Tactic

/-! Successive passes publish upper-lane pins. Every previously valid exterior pin remains usable. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Selective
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

def pairCost (x : Data) (τ : Params) (c : Columns) (zs : List SiteData) :=
  ticks x τ c false zs + 1 + ticks x τ c true zs

structure Done (x : Data) (tab : IncidentTable) (w : SpineBack.Window) (r : ℕ)
    (g h j : Heap) (τ : Params) (c : Columns) : Prop extends Pin.State x g j where
  header : j.lookup r = some (headerRow x)
  ends : CutEndpoints x j
  owners : Cross.Written x tab j
  assign : Assigned x τ c h → Assigned x τ c j
  carry : ∀ v ∈ x.all, ∀ z ∈ spine x, Located τ c v z →
    Extract.Pin h v (.ptr z.addr) → Extract.Pin j v (.ptr z.addr)
  written : ∀ d, ∀ v ∈ x.lane d, Enabled x v → ∀ z ∈ w.sites.mid,
    Located τ c v z → v.side ≠ z.polarity → Extract.Pin j v (.ptr z.addr)

theorem both_runs (live : LiveGraph x r base g tab) (m : Cross.Model τ A I x c)
    (ok : Compare.Uniform x τ) (a : Ready x tab w I G r g h)
    {j} (pub : Published x tab r g h j) (sp : Split k j f)
    (start : ∀ d, Start x τ c d w.sites.mid (w.limit d)) :
    ∃ y b, both.Runs ⟨pair w,k⟩ y (pairCost x τ c w.sites.mid) k.keys.card ∧
      Split y.heap b f ∧ Done x tab w r g h b τ c := by
  have sv := survey live m.cert m.pad ok m.shape
  have chain : spine x = w.sites.pre ++ (w.sites.mid ++ w.sites.post) := a.order
  have cursor (d) (k : Heap) : Port ⟨lane w d,k⟩ (w.limit d) w.sites.mid w.sites.post :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,mid,one,p,st,ep,left⟩ :=
    sweep_runs live m sv chain pub.toState pub.ends sp (cursor false k) (start false)
  obtain ⟨y,b,two,q,res,ends,right⟩ :=
    sweep_runs (s:=⟨lane w true,t.heap⟩) live m sv chain st ep p (cursor true t.heap) (start true)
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

open Axis Overlay Historical Set
variable {j : Heap}

theorem pinned (g : Graph x r base) (cert : BareCertificate τ A x) (pad : TieBookWrapper.Padded I A)
    (s : Shape τ A x c)
    (frame : PinFrame x w τ A c h) {core}
    (pins : Done x tab w r core h j τ c)
    (local_ : ∀ d, ∀ v ∈ w.clipped d, ∃ z ∈ w.sites.mid, Located τ c v z)
    (order : spine x = w.sites.full) (d : Bool) : Pinned τ A x j c d := by
  intro P v mv eligible pos zone
  have dir := cert.directions d
  have m : v.eval τ ∈ upperVertices (A.side d).toFinset := by
    rw [←mem_upperChain,←pad.legal.side_canonical,←dir.source]
    exact List.mem_map_of_mem mv
  have ne (a : EdgeEquality (A.side (!d)).toFinset (A.side d).toFinset (x.family τ d)) :
      (v.eval τ).1 ≠ a.point.1 := by
    obtain ⟨b,e⟩ := P.strip.toGeometry.cross P.strip.lo P.strip.hi a (P.range a)
    rw [←e]
    exact b.no_vertex m
  obtain ⟨a,ld,z,mz,eq,lt⟩ := landing P.archive P.ordinary (s.bounds d)
    ⟨pos.1,pos.2.lt_of_ne (ne P.f)⟩ zone ne
  rw [←s.streams] at mz
  have hit := (List.mem_filter.mp mz).1
  have where_ : Located τ c v z := ⟨eq.le.trans ld.le,lt⟩
  refine ⟨_,ld,_,hit,eq,lt,?_⟩
  rcases frame d P v mv eligible pos zone z hit where_ with ⟨n,_⟩|⟨_,p⟩
  · obtain ⟨u,mu,at_⟩ := local_ d v n
    obtain rfl : u = z := same_column s.order hit (by simp [order,Slice.full,mu]) where_ at_
    apply pins.written d v mv (enabled_of_pin g dir mv eligible) _ mu where_
    have side := beq_iff_eq.mp (List.mem_filter.mp mz).2
    rw [DisjointCoreFront.lane_side g mv,side]
    cases d <;> decide
  exact pins.carry v (inAll mv) _ hit where_ p

end DCH.Unified.Merger.PhysMergerFinal.Selective
