module
public import DCH.Unified.Merger.TwoPhaseEngine.PhysicalCursors
public import DCH.Unified.Merger.TwoPhaseEngine.GuardSwap
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Second
open PointerMachine DCH.Unified.JoinDelete DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase ColumnRay MergerBands MergerCharges
open TieBookWrapper (Heap)
open PerturbCmp Overlay CertRefine Fusion Refine ArchiveWindow SplitterFast
open scoped Classical

variable {S T : Finset Point} {L : Finset Shortcut} {b : Bool} {τ : Params} {base f : Heap}
  {x : Data} {s t u v : State} {j : Refine.Job T S L} {js : List (Refine.Job T S L)}
  {w : Word} {g : Heap} {n i : ℕ} {l r : ColumnRay.Shot} {done : List SiteData}
  {c : PointCertificate T S L} {y z : SiteData} {q : PayloadQuery j.state j.a j.d}

def Bracketed (x : Data) (b : Bool) (τ : Params) (v : State) (js : List (Refine.Job T S L)) :=
  ∀ j ∈ js, Cursors x b τ v j

theorem Cursors.move (cur : Cursors x b τ s j)
    (eq : t.heap.lookup j.z.addr = s.heap.lookup j.z.addr) : Cursors x b τ t j := by
  simpa only [Cursors,field,eq] using cur

theorem Bracketed.pause (all : Bracketed x b τ s (j::js))
    (pre : Refine.Layout base s (j::js) done) {stop : PayloadPause q}
    (park : Parked x b τ (Phase.ready s w) t j w z stop) : Bracketed x b τ t js := by
  intro a ma
  exact (all a (.tail _ ma)).move ((pre.pause_kept park).2 _
    (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem ma,by simp [site_parts]⟩))

theorem Bracketed.split (all : Bracketed x b τ s (j::js))
    (pre : Refine.Layout base s (j::js) done) (chain : ChainAt (x.lane (!b)) τ S)
    (gp : GeneralPosition (T ∪ S : Finset Point)) (dis : Disjoint T S)
    (src : Source x b τ s j w g n) (fork : Fork s t j w g n i l r)
    (reg : v.reg = t.reg) (land : Landed x (!b) τ c t.heap l r v.heap)
    (west : Written v.heap l true y) (east : Written v.heap r false z)
    (guards : Guarded x (!b) τ c l r v.heap)
    (go : swapTop.Runs v u 9 v.size) (head : u.reg (port 0) = .ptr r.site.addr)
    (bank : saved u = saved v) (hi : i < j.state.rows.size) :
    Bracketed x b τ u (eastJob j c i hi z :: westJob j c i hi y :: js) := by
  obtain ⟨win,guard,ml,mr,edge,br⟩ := guards
  have after := (fork.swapped reg west east go).2.2.2 guard
  obtain ⟨ya,za,_⟩ := west.headers east
  obtain ⟨a,ma,d,md,low,high,va,vd,lt,gt,tight⟩ := (all _ List.mem_cons_self).fork src fork
  have strict : (win.l.eval τ).1 < c.origin.1 := by
    apply lt_of_le_of_ne br.left
    intro eq
    have m := List.mem_map_of_mem (f:=Loc.eval τ) ml
    rw [chain.order] at m
    have ms := upperVertices_subset _ (mem_upperChain.mp m)
    have mt := upperVertices_subset _ c.rays.vertex
    have same := gp.columns (Finset.mem_union_right T ms) (Finset.mem_union_left S mt) eq
    exact Finset.disjoint_left.mp dis mt (same ▸ ms)
  have tightE : ∀ p ∈ UpperChain (discretize S L), (win.l.eval τ).1 < p.1 → c.origin.1 < p.1 := by
    intro p mp hlt
    have m : p ∈ ClippedChain S L := by
      simpa only [ClippedChain,upperVertices,discretize_exact] using mem_upperChain.mp mp
    exact br.right.trans_le (edge.2.2.2 p m hlt)
  intro a' mem
  rcases List.mem_cons.mp mem with rfl|mem
  · refine ⟨_,ml,_,md,?_,?_,edge.1,vd,strict,gt,tightE⟩
    · simpa only [eastJob,za] using after.left
    simpa only [eastJob,za] using after.east.trans high
  rcases List.mem_cons.mp mem with rfl|mem
  · refine ⟨_,ma,_,mr,?_,?_,va,edge.2.1,lt,br.right,tight⟩
    · simpa only [westJob,ya] using after.west.trans low
    simpa only [westJob,ya] using after.right
  exact (all _ (.tail _ mem)).move ((pre.split_kept src fork reg land west east go head bank hi).2 _
    (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem mem,by simp [site_parts]⟩))

end DCH.Unified.Merger.TwoPhaseEngine.Second
