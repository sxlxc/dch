module
public import DCH.Unified.Merger.SpineFront.WashLoad
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

namespace Sweep
open ArchivePath Crossing
open FingerTree24Mut (Step)
variable {x : Data} {tab : IncidentTable} {s t : State} {h g k f : Heap}
  {p v : Loc} {flip : Bool} {z : SiteData} {q : Port} {high hit : Bool}

open CutList Extract
variable {root : ℕ} {o : OwnerRec} {zs : List SiteData} {owned : Heap}

theorem queue_entry (rows : WindowQueue.Rows h zs) (m : z ∈ zs) (cl : ClosedSite x h z) :
    Entry x h z := by
  induction zs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨⟨_,_,lk,_⟩,tail⟩ := rows
    rcases List.mem_cons.mp m with rfl|m
    · intro high
      cases high
      · exact ⟨cl.lo,_,lk,rfl⟩
      exact ⟨cl.hi,_,lk,rfl⟩
    exact ih tail m

theorem owner_entry (box : Box x z o h) : Entry x h z := by
  obtain ⟨body,cl,eq⟩ := box.body
  obtain ⟨_,lk,_,fields⟩ := box.sealedRow
  intro high
  refine ⟨?_,_,lk,(fields _ (by cases high <;> decide) (by cases high <;> decide)).trans
    (by cases high <;> rfl)⟩
  have bd : (z.endAt high).stored x body := by cases high;exact cl.lo;exact cl.hi
  refine ⟨bd.1,(eq _ (by cases high <;> simp [SiteData.endAt,contentKeys])).trans bd.2.1,?_⟩
  intro l ml
  obtain ⟨a,b,rd,src⟩ := bd.2.2 _ ml
  refine ⟨a,b,(eq _ ?_).trans rd,src⟩
  change (z.endAt high).line = some l at ml
  cases high <;> simp [SiteData.endAt] at ml <;> simp [contentKeys,ml]

theorem Entry.embed (entry : Entry x h z) (sp : Split g h f) : Entry x g z := by
  intro high
  obtain ⟨⟨m,lk,line⟩,_,rd,ptr⟩ := entry high
  refine ⟨⟨m,sp.read lk,?_⟩,_,sp.read rd,ptr⟩
  intro l ml
  obtain ⟨a,b,read,src⟩ := line _ ml
  exact ⟨a,b,sp.read read,src⟩

def Want (x : Data) (lo p hi : Loc) (ids : List ℕ) (i : ℕ) :=
  i ∈ Crossing.selected x lo p hi ∨ i ∈ ids

theorem loaded {lo hi} {ws : Port → Word}
    (snap : Snapshot x lo p hi root ws)
    (sp : Split s.heap owned (h ∪ f)) (sep : h.Disjoint f)
    (rows : WindowQueue.Rows owned zs) (sub : zs ⊆ x.both)
    (closed : ∀ z ∈ zs, ClosedSite x owned z)
    (stock : ArchiveState x root h (zs.map SiteData.addr))
    (eq : sitePorts.map s.reg = Crossing.slots.map ws ++ words (zs.map SiteData.addr) ++ [.nil,.nil]) :
    InputsAt x s.heap s.reg ∧ ∀ i, Word.ptr i ∈ sitePorts.map s.reg ↔
      Want x lo p hi (zs.map SiteData.addr) i := by
  constructor
  · intro j m
    have hit := List.mem_map_of_mem (f:=s.reg) m
    rw [eq] at hit
    simp only [words,List.mem_append,List.mem_replicate,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with (hit|hit|⟨_,hit⟩)|hit|hit
    · obtain ⟨i,mi,ptr⟩ := List.mem_map.mp hit
      rw [←ptr]
      rcases snap.inputs i mi with nil|⟨u,e⟩
      · exact .inl nil
      obtain ⟨z,mz,o,own,_,rfl⟩ := ownerSites_iff.mp ((snap.image u).mp
        (List.mem_map.mpr ⟨_,mi,e⟩))
      exact .inr ⟨_,mz,e,(owner_entry (stock.stock _ mz _ own)).embed (sp.swap sep).1⟩
    · obtain ⟨_,hit,e⟩ := List.mem_map.mp hit
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp hit
      exact .inr ⟨_,sub mz,e.symm,(queue_entry rows mz (closed _ mz)).embed sp⟩
    all_goals exact .inl hit
  intro i
  simp [eq,words,List.mem_replicate,snap.image,Want]

end Sweep

end DCH.Unified.Merger.SpineFront
