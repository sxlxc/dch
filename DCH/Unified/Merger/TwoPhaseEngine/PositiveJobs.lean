module
public import DCH.Unified.Merger.TwoPhaseEngine.CellInvariant
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace Refine
variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
    {x : Data} {b : Bool} {τ : Params} {base : Heap} {limit : ℕ} {P : Context S T H}
    {js : List (Job S T H)} {s : State} {fuel : ℕ}

theorem Positive.split {j : Job S T H} {c : PointCertificate S T H} {i : ℕ}
    {n : i < j.state.rows.size} (pos : Positive U (j::js)) (fits : Fits j c i n)
    (y z : SiteData) : Positive U (eastJob j c i n z :: westJob j c i n y :: js) := by
  obtain ⟨roof,above⟩ := pos _ List.mem_cons_self
  have lo : j.a.point.1 < c.origin.1 := fits.2.1.1
  have hi : c.origin.1 < j.d.point.1 := fits.2.2.1
  intro k m
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨roof.restrict lo.le le_rfl,fun u h => above _ ⟨lo.trans h.1,h.2⟩⟩
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨roof.restrict le_rfl hi.le,fun u h => above _ ⟨h.1,h.2.trans hi⟩⟩
  exact pos _ (.tail _ m)

/-- Geometry is propagated by the actual child intervals independently of
the cursor, memory and work invariants of the current implementation. -/
theorem Maintains.stable (h : Maintains x b τ base limit P) (pre : P s js [] fuel)
    (pos : Positive U js) (W : EdgeWindows S U) :
    ∃ Q, Stable W x b τ base limit Q ∧ Q s js [] fuel := by
  let Q : Context S T H := fun v jobs done m => P v jobs done m ∧ Positive U jobs
  refine ⟨Q,⟨⟨fun hq => h.layout hq.1,fun hq => h.ready hq.1,?_,?_⟩,fun hq => hq.2⟩,pre,pos⟩
  · intro v j jobs done m w g n t k y q stop hq src go parked
    exact ⟨h.pause hq.1 src go parked,fun a ha => hq.2 _ (.tail _ ha)⟩
  intro v j jobs done m w g n t k i l r c q hq src go fork free fits
  obtain ⟨cost,le,left,right,aim,keep⟩ := h.route hq.1 src go fork free fits
  refine ⟨cost,le,left,right,aim,?_⟩
  intro u a d reg run land guards wl wr
  obtain ⟨y,z,west,east,hi,lo,ry,rz,more⟩ := keep u a d reg run land guards wl wr
  refine ⟨y,z,west,east,hi,lo,ry,rz,?_⟩
  intro v' swap head bank lk next
  exact ⟨more v' swap head bank lk next,hq.2.split fits y z⟩

end Refine

end DCH.Unified.Merger.TwoPhaseEngine
