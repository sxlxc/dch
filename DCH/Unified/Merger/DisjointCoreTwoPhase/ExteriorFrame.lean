module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ReversalRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open scoped Classical

variable {s t : State} {x : Data} {d : WindowData} {root : ℕ} {caller : Heap} {xs : List SiteData}

/-- Remove the full worklist footprint, keeping each exterior row,
the saved directory and the caller frame at its original address. -/
theorem WindowPartition.after_release (layout : WindowPartition s d x root caller xs)
    (gone : ∀ i ∈ xs.flatMap SiteData.ids, i ∉ t.heap)
    (keep : ∀ i ∉ xs.flatMap SiteData.ids, t.heap.lookup i = s.heap.lookup i) :
    ∃ resident, Split t.heap d.directory (resident ∪ caller) ∧ resident.Disjoint caller ∧
      resident.keys = (exteriorIds x root d).toFinset ∧
      (∀ i ∈ resident, resident.lookup i = s.heap.lookup i) ∧
      ∀ z ∈ d.exteriorSites false ++ d.exteriorSites true, Clean resident z := by
  obtain ⟨core,f,whole,dir,keys,nd,_,clean⟩ := layout.layout
  have ext (i : ℕ) : i ∈ f ↔ i ∈ exteriorIds x root d ∨ i ∈ xs.flatMap SiteData.ids := by
    rw [← Finmap.mem_keys,keys,List.mem_toFinset,List.mem_append]
  have sub : Seed.Contains d.directory t.heap := by
    intro i r lk
    have bad := dir.sep _ (Finmap.mem_of_lookup_eq_some lk)
    rw [keep _ (fun m => bad ((ext i).mpr (.inr m)))]
    exact whole.read (dir.read lk)
  obtain ⟨g,sp,read⟩ := DisjointCoreFront.separate sub
  have other : Seed.Contains caller g := by
    intro i r lk
    have off : i ∉ core := (swapSplit whole).sep _ (Finmap.mem_of_lookup_eq_some lk)
    rw [dir.eq,Finmap.mem_union,not_or] at off
    rw [read _ (fun m => off.1 (Finmap.mem_keys.mp m)),keep _
      (fun m => off.2 ((ext i).mpr (.inr m)))]
    exact (swapSplit whole).read lk
  obtain ⟨res,sep,same⟩ := DisjointCoreFront.separate other
  have split := swapSplit sep
  have frame (i) (m : i ∈ f) : i ∉ d.directory ∧ i ∉ caller :=
    ⟨(swapSplit dir).sep _ m,whole.sep _ (by rw [dir.eq,Finmap.mem_union];exact .inr m)⟩
  have move (i) (m : i ∈ exteriorIds x root d) :
      res.lookup i = s.heap.lookup i ∧ s.heap.lookup i = f.lookup i := by
    have ok := (ext i).mpr (.inl m)
    have far := frame i ok
    have safe : i ∉ xs.flatMap SiteData.ids := fun h => (List.nodup_append.mp nd).2.2 _ m _ h rfl
    refine ⟨?_,?_⟩
    · rw [same _ (fun h => far.2 (Finmap.mem_keys.mp h)),read _ (fun h => far.1 (Finmap.mem_keys.mp h)),keep _ safe]
    rw [whole.eq,Finmap.lookup_union_left (show i ∈ core by rw [dir.eq,Finmap.mem_union];exact .inr ok),
      dir.eq,Finmap.lookup_union_right far.1]
  have domain : res.keys = (exteriorIds x root d).toFinset := by
    ext i
    rw [Finmap.mem_keys,List.mem_toFinset]
    constructor
    · intro m
      have live : i ∈ t.heap := by
        rw [sp.eq,Finmap.mem_union,split.eq,Finmap.mem_union];exact .inr (.inl m)
      have off := (swapSplit sp).sep i (by rw [split.eq,Finmap.mem_union];exact .inl m)
      have safe : i ∉ xs.flatMap SiteData.ids := fun h => gone _ h live
      obtain ⟨r,lk⟩ := Finmap.mem_iff.mp live
      rw [keep i safe,whole.eq,dir.eq] at lk
      have mem := Finmap.mem_of_lookup_eq_some lk
      simp only [Finmap.mem_union] at mem
      exact ((ext i).mp ((mem.resolve_right (split.sep _ m)).resolve_left off)).resolve_right safe
    intro m
    obtain ⟨r,lk⟩ := Finmap.mem_iff.mp ((ext i).mpr (.inl m))
    exact Finmap.mem_of_lookup_eq_some ((move i m).1.trans ((move i m).2.trans lk))
  refine ⟨res,by rwa [← split.eq],split.sep,domain,fun i m => (move i
    (by rwa [← List.mem_toFinset,← domain,Finmap.mem_keys])).1,?_⟩
  intro z m
  apply (clean _ m).move
  intro i h
  have a : i ∈ exteriorIds x root d := .tail _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨z,m,h⟩))
  exact (move i a).1.trans (move i a).2

end DCH.Unified.Merger.DisjointCoreTwoPhase
