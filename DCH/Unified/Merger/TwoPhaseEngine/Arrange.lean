module
public import DCH.Unified.Merger.TwoPhaseEngine.Layout
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}

open CutList SideQueue RetireQueue ArchivePath
variable {h k : Heap} {a : Slab τ (ofScan scan)}

theorem ext_source (m : ∀ d, scan.data.archive d = exterior scan.v (scan.x.archive d))
    {d : Bool} {z : SiteData} (hit : z ∈ a.ext d) : z ∈ scan.x.both := by
  have n := (List.mem_filter.mp hit).1
  rw [m] at n
  exact both_mem (List.mem_filter.mp n).1

theorem lookup_same {i : ℕ} (sub : CertRefine.Seed.Contains h k) (m : i ∈ h) :
    k.lookup i = h.lookup i := by
  obtain ⟨row,lk⟩ := Finmap.mem_iff.mp m
  exact (sub _ _ lk).trans lk.symm

theorem Slab.layout (a : Slab τ (ofScan scan)) : ∃ g, Layout a g := by
  obtain ⟨_,k,dir,_,sp,sep,_,_,_,queue,sta,ext,paths,decks,es,_,_,_,tape,_⟩ :=
    scan.scan.edit.station.frame
  have arch := scan.scan.edit.edit.routed.archives
  have chain : Chains k (archives scan.data) := by
    unfold archives
    simp only [arch]
    exact paths
  have resident := a.resident chain queue sta ext
  obtain ⟨g,keys,away,c,line,ready⟩ := a.arrange chain resident
  let h := g ∪ (dir ∪ f)
  have part : Split h g (dir ∪ f) := ⟨rfl,TieBookWrapper.sepKeys keys sp.sep⟩
  have inc : CertRefine.Seed.Contains g h := fun _ _ => part.read
  have same (i) (off : i ∉ scan.x.both.map SiteData.addr) : h.lookup i = scan.s.heap.lookup i := by
    rw [part.eq,sp.eq]
    by_cases m : i ∈ g
    · rw [Finmap.lookup_union_left m,Finmap.lookup_union_left
        (show i ∈ k by rwa [←Finmap.mem_keys,←keys,Finmap.mem_keys]),away _ off]
    rw [Finmap.lookup_union_right m,Finmap.lookup_union_right
      (show i ∉ k by rwa [← Finmap.mem_keys,←keys,Finmap.mem_keys])]
  have move {z : SiteData} (m : z ∈ scan.x.both) (cl : ClosedSite scan.x k z) :
      ClosedSite scan.x h z := by
    apply closed_transfer (a.move_site m cl away)
    exact fun _ hit => lookup_same inc (content_live (a.move_site m cl away) hit)
  have live (z) (n : z ∈ a.sites) := move (a.original n).1 (resident _ n).2
  have walk {j is} (w : Walk g j is) : Walk h j is :=
    w.move fun _ _ _ lk => ⟨_,part.read lk,rfl⟩
  refine ⟨h,⟨g,dir,es,part,sep,tape,?_⟩,?_,same,
    ⟨fun d => ⟨walk (c.path d).1,walk (c.path d).2⟩,c.unique⟩,
    ⟨walk line.1,walk line.2⟩,fun _ m => part.read (ready _ m),?_,live,?_,?_⟩
  · intro i m
    rw [←Finmap.mem_keys,keys,Finmap.mem_keys]
    exact a.content resident _ m
  · simp only [part.eq,sp.eq,Finmap.keys_union,keys]
  · intro z m
    have lk := ready z m
    refine ⟨⟨_,_,part.read lk⟩,?_⟩
    intro y hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl
    · exact (live _ m).lo.2.1
    exact (live _ m).hi.2.1
  · exact fun d z hit => move (ext_source arch hit) (ext d z (List.mem_filter.mp hit).1)
  intro d
  have deck := a.transportDeck away d (decks d)
  obtain ⟨_,rd,hd⟩ := deck.header
  refine deck.move ?_ ⟨_,part.read rd,hd⟩
  intro i m
  apply lookup_same inc
  obtain ⟨z,n,pos⟩ := List.mem_flatMap.mp m
  obtain ⟨_,_,lk⟩ := deck.payload z n
  have pts := deck.points z n
  simp only [Cut.ids,List.mem_cons,List.not_mem_nil,or_false] at pos
  rcases pos with rfl|rfl|rfl
  · exact Finmap.mem_of_lookup_eq_some lk
  · exact Finmap.mem_of_lookup_eq_some pts.1
  exact Finmap.mem_of_lookup_eq_some pts.2

end DCH.Unified.Merger.TwoPhaseEngine
