module
public import DCH.Unified.Merger.SpineFront.SlabCut
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open CutList
namespace Release
variable {g h f : Heap} {r : ℕ} {l u : List Cut} {c : Cut} {d : Bool} {row : Row}

theorem frame (sp : Split g h f) (hd : h.lookup r = some row)
    (mem : ∀ {i}, i ∈ l.map Cut.addr ++ c.addr :: u.map Cut.addr → i ∈ h)
    (nd : c.ids.Nodup) (defs : Definitions h c) :
    Split (CutList.drop g r d l c u) (CutList.drop h r d l c u) f := by
  obtain ⟨left,right⟩ := defs
  let p := (l.map Cut.addr).getLast?
  let q := (u.map Cut.addr).head?
  have one : Split (bypassCut g r d p q) (bypassCut h r d p q) f := by
    cases e : p with
    | none =>
      exact sp.poke (n:=some r) (by rintro _ ⟨⟩;exact Finmap.mem_of_lookup_eq_some hd) _ _
    | some i =>
      exact sp.poke (n:=some i) (by rintro _ ⟨⟩;exact mem (List.mem_append_left _
        (List.mem_of_getLast? e))) _ _
  have keys : (bypassCut h r d p q).keys = h.keys := by cases p <;> simp [bypassCut]
  have two := one.poke (n:=q) (by
    intro i e
    rw [← Finmap.mem_keys,keys,Finmap.mem_keys]
    exact mem (List.mem_append_right _ (.tail _ (List.mem_of_head? e)))) 7 (optPtr p)
  have three := two.erase (i:=c.addr) (by
    rw [← Finmap.mem_keys,updField_keys,keys,Finmap.mem_keys]
    exact mem (by simp))
  simp [Cut.ids] at nd
  have four := three.erase (i:=c.left.cache) (by
    rw [← Finmap.mem_keys,Finmap.keys_erase,updField_keys,keys]
    exact Finset.mem_erase.mpr ⟨Ne.symm nd.1.1,Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some left)⟩)
  exact four.erase (by
    rw [← Finmap.mem_keys,Finmap.keys_erase,Finmap.keys_erase,updField_keys,keys]
    exact Finset.mem_erase.mpr ⟨Ne.symm nd.2,Finset.mem_erase.mpr
      ⟨Ne.symm nd.1.2,Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some right)⟩⟩)


end Release
open CutList Extract
variable {state : ArchivePath.State} {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : Machine}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f state owned ext x a lo hi rows l r)

include post
theorem PostSlab.release {g : Heap} (part₀ : Split s.heap owned (g ∪ f))
    (apart : g.Disjoint f)
    (rootRow : g.lookup root = ext.lookup root)
    (cutRows : ∀ i ∈ cutKeys x, g.lookup i = ext.lookup i)
    {pre tail : List Cut} {c : Cut} (eq : x.cuts b = pre ++ c :: tail)
    (top : s.reg 31 = .ptr root) (cur : s.reg 132 = .ptr c.addr) :
    ∃ t, Release.releasePinned.Runs s t 28 s.size ∧
      Split t.heap owned (CutList.drop g root b pre c tail ∪ f) ∧
      (CutList.drop g root b pre c tail).Disjoint f ∧
      t.heap.keys = c.eraseKeys s.heap.keys ∧ t.size + 3 = s.size ∧ Release.Preserved s t := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨part,dis⟩ := part₀.swap apart
  change Split s.heap g (owned ∪ f) at part
  have mc : c ∈ x.cuts b := by simp [eq]
  have mem {i} (m : i ∈ pre.map Cut.addr ++ c.addr :: tail.map Cut.addr) : i ∈ g := by
    have hit : i ∈ (x.cuts b).map Cut.addr := by simpa [eq] using m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp hit
    obtain ⟨_,_,rd,_⟩ := post.definitions mz
    exact Finmap.mem_of_lookup_eq_some ((cutRows _ (List.mem_flatMap.mpr ⟨_,Cut.both mz,List.mem_cons_self⟩)).trans rd)
  have full {i} (m : i ∈ pre.map Cut.addr ++ c.addr :: tail.map Cut.addr) : i ∈ s.heap := by
    rw [part.eq];exact Finmap.mem_union.mpr (.inl (mem m))
  obtain ⟨_,rd,links,pts⟩ := post.cut_links eq
  have lift {i row} (m : i ∈ c.ids) (lk : ext.lookup i = some row) :
      g.lookup i = some row := (cutRows _ (List.mem_flatMap.mpr ⟨_,Cut.both mc,m⟩)).trans lk
  obtain ⟨l,r⟩ := (post.definitions mc).1
  have defs : Definitions g c := ⟨lift (by simp [Cut.ids]) l,lift (by simp [Cut.ids]) r⟩
  have header := rootRow.trans post.exterior.header
  have rd' := lift List.mem_cons_self rd
  have nd := live.graph.cut_unique mc
  obtain ⟨t,go,hp,keys,_,sz,save⟩ := Release.releasePinned_runs cur top
    (part.read header) (part.read rd') links pts
    (fun _ e => full (List.mem_append_left _ (List.mem_of_getLast? e)))
    (fun _ e => full (List.mem_append_right _ (.tail _ (List.mem_of_head? e))))
    nd (Finmap.mem_of_lookup_eq_some (part.read defs.1)) (Finmap.mem_of_lookup_eq_some (part.read defs.2))
  have he : t.heap = CutList.drop s.heap root b pre c tail := hp.trans (post.choose_side eq s.heap)
  have sp := Release.frame (d:=b) (l:=pre) (u:=tail) part header mem nd defs
  rw [←he] at sp
  exact ⟨t,go,(sp.swap dis).1,(sp.swap dis).2,keys,sz,save⟩

end DCH.Unified.Merger.SpineFront
