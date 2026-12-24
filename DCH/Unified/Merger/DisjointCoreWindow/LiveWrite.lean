module
public import DCH.Unified.Merger.DisjointCoreFront
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open TaggedBridgeSearch PointerBridgeSearch

variable {x : Data} {r i : ℕ} {h g f : Heap} {tab : IncidentTable}
  {I : Inputs} {K : Finset Point} {u : Name} {b : Bool}

/-- Mirrored updates to a search node preserve all mounted index rows. -/
theorem placeNode (a : LiveGraph x r h g tab) {j : ℕ} (m : j ∈ x.all.map Loc.node)
    (old : j ∈ h) (row : Row) :
    Placement (h.insert j row) (g.insert j row) x.all.toFinset tab := by
  have p := a.placed
  have nd := a.graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have off (v) (n : v ∈ x.all.toFinset) : v.addr ≠ j ∧ v.cache ≠ j := by
    have q := List.mem_toFinset.mp n
    have sep := nd.2.1.1.2.2
    exact ⟨sep _ (List.mem_append_left _ (List.mem_map_of_mem q)) _ m,
      sep _ (List.mem_append_right _ (List.mem_map_of_mem q)) _ m⟩
  have fresh (v) (n : v ∈ x.all.toFinset) : (tab v).addr ≠ j :=
    fun e => p.fresh _ n (e.symm ▸ old)
  constructor
  · rw [keys_insert_eq,keys_insert_eq,p.keys,Finset.insert_union]
  · intro v n;simpa [Finmap.mem_insert] using And.intro (fresh v n) (p.fresh v n)
  · exact p.inj
  · intro v n;rw [Finmap.lookup_insert_of_ne _ (fresh v n),p.rows v n]
  · intro v n q lk
    rw [Finmap.lookup_insert_of_ne _ (off v n).1] at lk ⊢
    exact p.loc v n q lk
  · intro v n;rw [Finmap.lookup_insert_of_ne _ (off v n).2,p.cache v n]
  intro k n away
  by_cases e : k = j
  · subst k;rw [Finmap.lookup_insert,Finmap.lookup_insert]
  rw [Finmap.lookup_insert_of_ne _ e,Finmap.lookup_insert_of_ne _ e]
  exact p.keep k ((Finmap.mem_insert.mp n).resolve_left e) away

theorem nodeAll (hi : i < (path x b).length) : addr x b i ∈ x.all.map Loc.node := by
  obtain ⟨v,m,e⟩ := List.mem_map.mp (node_mem hi)
  exact List.mem_map.mpr ⟨v,inAll m,e⟩

theorem liveClearSlot_runs {s : Wide} (a : LiveGraph x r h g tab) (l : Logical x I K u)
    (sp : Split s.heap g f) (hi : i < (path x b).length) (d : Bool) (src nil : Fin 35)
    (node : s.reg src = .ptr (addr x b i)) (zero : s.reg nil = .nil) :
    ∃ t h' g', (rWrite src (bypassField d) nil).Runs s t 1 s.size ∧ t.reg = s.reg ∧
      Split t.heap g' f ∧ g'.keys = g.keys ∧ LiveGraph (cleared x b i d) r h' g' tab ∧
      Logical (cleared x b i d) I K u := by
  have chain : Index x b (x.jump b) h := (a.graph.lanes b).tagged
  have lk := chain.nodeRow i hi
  have mem := Finmap.mem_of_lookup_eq_some lk
  have live := Placement.internal a.graph a.placed (.inl (nodeAll hi)) lk
  have run := rWrite_runs s src (bypassField d) nil node (sp.read live)
  rw [zero] at run
  obtain ⟨out,_,frame,_⟩ := ptrChainTagged_set_bypass chain hi d none (by simp)
  have graph := rewired_graph a.graph out (fun j m => frame j (fun e => m (e.symm ▸ node_mem hi)))
  refine ⟨_,_,_,run,rfl,sp.insert (sp.sep _ (a.placed.old mem)) _,?_,
    ⟨graph,placeNode a (nodeAll hi) mem _,fun v m => let s := a.owners v m;
      ⟨s.left,s.right,s.before,s.after⟩,a.origins,⟨a.hits.segment,a.hits.shortcut⟩⟩,cleared_logical l _ _ _⟩
  rw [keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (a.placed.old mem))]

theorem liveOwner (a : LiveGraph x r h g tab) {z : SiteData} {o : OwnerRec}
    (m : z ∈ x.both) (own : z.owner = some o) :
    (∃ p q, g.lookup z.addr = some (siteRow z p q)) ∧
    g.lookup o.addr = some (ownerRow o z.addr) ∧ ∀ d, o.src d ∈ x.all := by
  obtain ⟨⟨p,q,site⟩,rd,src⟩ := owner_access a.graph m own
  exact ⟨⟨p,q,Placement.internal a.graph a.placed
    (.inr (List.mem_flatMap.mpr ⟨z,m,by simp [SiteData.ids]⟩)) site⟩,
    Placement.internal a.graph a.placed
      (.inr (List.mem_flatMap.mpr ⟨z,m,by simp [SiteData.ids,own]⟩)) rd,src⟩

end DCH.Unified.Merger.DisjointCoreWindow
