module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Marked.Fire
import Mathlib.Tactic

/-! Both children keep raw bracket endpoints. No clipped intersection needs to be stored as a lane vertex. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Marked
open TwoPhaseEngine
open PointerMachine DCH.Unified.JoinDelete DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open DisjointCoreTwoPhase ColumnRay MergerBands MergerCharges
open TieBookWrapper (Heap)
open PerturbCmp Overlay CertRefine Fusion Refine ArchiveWindow SplitterFast
open scoped Classical

variable {S T : Finset Point} {L : Finset Shortcut} {b : Bool} {τ : Params} {base f : Heap}
  {x : Data} {s t u v : State} {j : Refine.Job T S L} {js : List (Refine.Job T S L)}
  {w : Word} {g : Heap} {n i : ℕ} {l r : ColumnRay.Shot} {done : List SiteData}
  {c : PointCertificate T S L} {y z : SiteData} {q : PayloadQuery j.state j.a j.d}

theorem fork_scope (cur : Straddles x b τ s.heap j) (src : Source x b τ s j w g n)
    (fork : Fork s t j w g n i l r) :
    ∃ a ∈ x.lane (!b), ∃ d ∈ x.lane (!b), l.l = .ptr a.addr ∧ r.r = .ptr d.addr ∧
      (a.eval τ).1 ≤ j.a.point.1 ∧ j.d.point.1 ≤ (d.eval τ).1 := by
  obtain ⟨_,_,_,br,_,p,q,u,z,hdr,cut⟩ := fork
  have nd := src.nd
  rw [site_parts] at nd
  have off : j.z.addr ∉ j.z.storage := fun m => (List.nodup_cons.mp nd).1
    (List.mem_append_right _ (Finset.mem_toList.mpr (Finmap.mem_keys.mpr m)))
  have rd : g.lookup j.z.addr = some (siteRow j.z p q u z) := by
    rw [←Finmap.lookup_union_right off,←cut.eq,Finmap.lookup_insert]
  obtain ⟨a,ma,d,md,west,east,rest⟩ := cur
  refine ⟨a,ma,d,md,br.west.trans ((detached_cursor rd hdr).trans west),br.east.trans ?_,rest⟩
  simp [field,hdr,siteRow] at east
  simpa [field,rd,siteRow] using east

theorem move_scope (cur : Straddles x b τ s.heap j)
    (eq : t.heap.lookup j.z.addr = s.heap.lookup j.z.addr) : Straddles x b τ t.heap j := by
  simpa only [Straddles,field,eq] using cur

theorem Ranged.pause (all : Ranged x b τ s (j::js))
    (pre : Refine.Layout base s (j::js) done) {stop : PayloadPause q}
    (park : Parked x b τ (Phase.ready s w) t j w z stop) : Ranged x b τ t js := by
  intro a ma
  exact move_scope (all a (.tail _ ma)) ((pre.pause_kept park).2 _
    (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem ma,by simp [site_parts]⟩))

theorem Ranged.split (all : Ranged x b τ s (j::js))
    (pre : Refine.Layout base s (j::js) done)
    (src : Source x b τ s j w g n) (fork : Fork s t j w g n i l r)
    (reg : v.reg = t.reg) (land : Landed x (!b) τ c t.heap l r v.heap)
    (west : Refine.Written v.heap l true y) (east : Refine.Written v.heap r false z)
    (guards : Routed x (!b) τ c l r v.heap)
    (go : swapTop.Runs v u 9 v.size) (head : u.reg (port 0) = .ptr r.site.addr)
    (bank : saved u = saved v) (hi : i < j.state.rows.size) :
    Ranged x b τ u (eastJob j c i hi z :: westJob j c i hi y :: js) := by
  obtain ⟨win,guard,ml,mr,br⟩ := guards
  have after := (fork.swapped reg west east go).2.2.2 guard
  obtain ⟨ya,za,_⟩ := west.headers east
  obtain ⟨a,ma,d,md,low,high,lt,gt⟩ := fork_scope (all _ List.mem_cons_self) src fork
  intro a' mem
  rcases List.mem_cons.mp mem with rfl|mem
  · refine ⟨_,ml,_,md,?_,?_,br.left,gt⟩
    · simpa only [eastJob,za] using after.left
    simpa only [eastJob,za] using after.east.trans high
  rcases List.mem_cons.mp mem with rfl|mem
  · refine ⟨_,ma,_,mr,?_,?_,lt,br.right.le⟩
    · simpa only [westJob,ya] using after.west.trans low
    simpa only [westJob,ya] using after.right
  exact move_scope (all _ (.tail _ mem)) ((pre.split_kept src fork reg land west east go head bank hi).2 _
    (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem mem,by simp [site_parts]⟩))


end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse.Marked
