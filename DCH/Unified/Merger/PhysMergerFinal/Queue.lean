module
public import DCH.Unified.Merger.PhysMergerFinal.Prepare
public import DCH.Unified.Merger.TwoPhaseEngine.StampOrder
import Mathlib.Tactic

/-! Ownership after cursor initialization. The column tree and the two
lanes remain in the same records. The only changed records belong to the
opened worklist. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work r I J K G u b flip p xs h f s out} (a : Enclosed w t)

include a
theorem Enclosed.frame :
    ∃ rest core, Split t.heap w.o rest ∧ Split rest core (w.ext ∪ f) ∧
      core.keys = (w.sites.flatMap SiteData.ids).toFinset ∧
      Stamped w.g core w.addresses (.ptr a.left.addr) (.ptr a.right.addr) ∧
      Padded {w.z with heap := t.heap} (frontSource w.post).patch.rows w.q w.o ∧
      SpineFront.SurvivingCutPins w.data t.heap ∧ Worklist t.heap w.sites := by
  have log := a.writes.stamped
  rw [w.heap] at log
  obtain ⟨rest,core,patch,split,dom,_,edit,pins,work⟩ :=
    log.reassemble w.patch w.frame w.keys w.post.pins w.queue
  exact ⟨_,_,patch,split,dom.trans w.keys,edit,w.tree,pins,work⟩

theorem Enclosed.head : t.base.reg (reg 1) = front w.addresses := by
  rw [a.writes.keep,w.head]

/-- Both resulting pointers refer to real locator records in the preserved
exterior. They bound the whole slab at once. -/
theorem Enclosed.live {z : SiteData} (mem : z ∈ w.sites) :
    field t.heap z.addr 7 = .ptr a.left.addr ∧ field t.heap z.addr 8 = .ptr a.right.addr ∧
    a.left.addr ∈ w.ext ∧ a.right.addr ∈ w.ext ∧
    a.left.addr ∈ t.heap ∧ a.right.addr ∈ t.heap ∧
    ∀ᶠ τ in levels, ∀ e : Slab τ (frontSource w.post),
      (a.left.eval τ).1 < e.w.faces.p.point.1 ∧ e.w.faces.q.point.1 < (a.right.eval τ).1 := by
  obtain ⟨l,r⟩ := a.writes.cursors w mem
  obtain ⟨_,wl,_⟩ := w.post.nodes _ _ a.west
  obtain ⟨_,er,_⟩ := w.post.nodes _ _ a.east
  have sub (i) (m : i ∈ w.ext) : i ∈ t.heap := by
    obtain ⟨_,_,tree,frame,_⟩ := a.frame
    rw [tree.eq,frame.eq]
    exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl m)))))
  have west := Finmap.mem_of_lookup_eq_some wl
  have east := Finmap.mem_of_lookup_eq_some er
  exact ⟨l,r,west,east,sub _ west,sub _ east,a.bounds⟩

theorem Enclosed.changed (edit : PerturbedEdit I K b p xs J G flip) :
    ∃ z ∈ w.sites, field out.heap z.addr 7 = .nil ∧ field out.heap z.addr 8 = .nil ∧
      field t.heap z.addr 7 = .ptr a.left.addr ∧ field t.heap z.addr 8 = .ptr a.right.addr := by
  obtain ⟨z,m,left,right⟩ := w.vacant edit
  exact ⟨z,m,left,right,a.writes.cursors w m⟩

end DCH.Unified.Merger.PhysMergerFinal.Start
