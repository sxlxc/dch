module
public import DCH.Unified.Merger.DisjointCoreWindow.Retiring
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

variable {x : Data} {r : ℕ} {h g f k : Heap} {tab : IncidentTable}
  {z : SiteData} {o : OwnerRec} {dead : Finset ℕ}

theorem retire_paths (graph : Graph x r h) (fresh : ∀ v ∈ x.all, (tab v).addr ∉ h)
    (st : Retiring x g tab dead) (m : z ∈ x.both) (n : z.owner = some o) :
    Retiring x (retire g tab z o) (wipe tab o) (insert o.addr dead) := by
  refine ⟨fun v mv => ?_,fun w mw q eq => retire_site graph fresh st m n mw eq⟩
  obtain ⟨⟨⟨a,loc,idx,cut⟩,inc⟩,b,node,back⟩ := st.paths v mv
  obtain ⟨⟨_,_,sz⟩,so,_⟩ := owner_access graph m n
  have own : o ∈ owners x := List.mem_filterMap.mpr ⟨z,m,n⟩
  have away {i} (mem : i ∈ h) : (tab v).addr ≠ i := fun e => fresh _ mv (e.symm ▸ mem)
  have record : (retire g tab z o).lookup (tab v).addr = some (incidentRow (wipe tab o v)) := by
    rw [retire,Finmap.lookup_erase_ne (away (Finmap.mem_of_lookup_eq_some so)),
      updField_lookup_ne _ _ (mt Option.some.inj (away (Finmap.mem_of_lookup_eq_some sz)).symm)]
    exact eraseSlots_read inc
  have sep := (List.nodup_append.mp (List.nodup_cons.mp graph.unique).2).2.2
  have old (i) (mi : i ∈ x.all.map Loc.addr ++ x.all.map Loc.cache ++ x.all.map Loc.node) :
      (retire g tab z o).lookup i = g.lookup i := by
    have mem : i ∈ h := by
      rw [← Finmap.mem_keys,graph.cover,List.mem_toFinset]
      exact .tail _ (List.mem_append_left _ (List.mem_append_left _ mi))
    have off (j) (mj : j ∈ z.ids) :=
      sep _ (List.mem_append_left _ mi) j (List.mem_flatMap.mpr ⟨z,m,mj⟩)
    have site := off z.addr (by simp [SiteData.ids])
    rw [retire,Finmap.lookup_erase_ne (off o.addr (by simp [SiteData.ids,n])),
      updField_lookup_ne _ _ (mt Option.some.inj site.symm),eraseIndex_keep graph fresh own g i mem]
  exact ⟨⟨⟨a,(old _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem mv)))).trans loc,idx,cut⟩,record⟩,
    b,(old _ (List.mem_append_right _ (List.mem_map_of_mem mv))).trans node,back⟩

theorem retire_frame (graph : Graph x r h) (st : Retiring x g tab dead)
    (m : z ∈ x.both) (n : z.owner = some o) (alive : o.addr ∉ dead)
    (sp : Split k g f) : Split (retire k tab z o) (retire g tab z o) f := by
  obtain ⟨⟨_,_,site⟩,row⟩ := st.sites z m o n
  obtain ⟨l,r,a,b⟩ := Placement.ownerEnds graph o (List.mem_filterMap.mpr ⟨z,m,n⟩)
  have keys (v) (mv : v ∈ x.all) := Finmap.mem_of_lookup_eq_some (st.paths _ mv).record
  have strip : Split (eraseIndex k tab o) (eraseIndex g tab o) f :=
    (((sp.poke (n:=some (tab o.left).addr) (by rintro _ ⟨⟩;exact keys _ l) 0 .nil).poke
      (n:=some (tab o.right).addr) (by rintro _ ⟨⟩;simpa [← Finmap.mem_keys] using keys _ r)
      1 .nil).poke (n:=some (tab o.leftSrc).addr)
      (by rintro _ ⟨⟩;simpa [← Finmap.mem_keys] using keys _ a) 2 .nil).poke
      (n:=some (tab o.rightSrc).addr) (by rintro _ ⟨⟩;simpa [← Finmap.mem_keys] using keys _ b) 3 .nil
  refine (strip.poke (n:=some z.addr) ?_ 5 .nil).erase ?_
  · rintro _ ⟨⟩
    simpa [← Finmap.mem_keys,eraseIndex,eraseSlots] using Finmap.mem_of_lookup_eq_some site
  simpa [← Finmap.mem_keys,eraseIndex,eraseSlots] using Finmap.mem_of_lookup_eq_some (row alive)

theorem path_frame {v : Loc} {a : IncidentRec} (sp : Split k g f) (p : OwnerPath g v a) :
    OwnerPath k v a := by
  obtain ⟨⟨⟨u,loc,idx,cut⟩,inc⟩,w,node,back⟩ := p
  exact ⟨⟨⟨u,sp.read loc,idx,cut⟩,sp.read inc⟩,w,sp.read node,back⟩

end DCH.Unified.Merger.DisjointCoreWindow
