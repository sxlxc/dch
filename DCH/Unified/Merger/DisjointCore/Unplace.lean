module
public import DCH.Unified.Merger.DisjointCore.Place
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Placement
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

variable {x : Data} {root : ℕ} {h g : Heap} {vs : Finset Loc} {tab : IncidentTable}
  {v : Loc} {r : Row}

def unmount (g : Heap) (v : Loc) (r : Row) (u : IncidentRec) :=
  ((g.insert v.cache (cacheRow v)).insert v.addr r).erase u.addr

theorem remove (a : Placement h g (insert v vs) tab) (graph : Graph x root h)
    (sub : ∀ w ∈ vs, w ∈ x.all) (m : v ∈ x.all) (out : v ∉ vs) (lk : h.lookup v.addr = some r) :
    Placement h (unmount g v r (tab v)) vs tab := by
  have loc := Finmap.mem_of_lookup_eq_some lk
  have ca := Finmap.mem_of_lookup_eq_some (graph.baseRows m).1
  have fr := a.fresh v (Finset.mem_insert_self ..)
  have off {k} (mk : k ∈ h) : k ≠ (tab v).addr := fun e => fr (e ▸ mk)
  have keep {k} (d : k ≠ (tab v).addr) (b : k ≠ v.addr) (c : k ≠ v.cache) :
      (unmount g v r (tab v)).lookup k = g.lookup k := by
    rw [unmount,Finmap.lookup_erase_ne d,Finmap.lookup_insert_of_ne _ b,Finmap.lookup_insert_of_ne _ c]
  have inc {w} (n : w ∈ vs) : w ∈ insert v vs := Finset.mem_insert_of_mem n
  have diff (w) (n : w ∈ vs) : (tab w).addr ≠ (tab v).addr :=
    fun e => out (a.inj _ (inc n) _ (Finset.mem_insert_self ..) e ▸ n)
  constructor
  · have fresh : (tab v).addr ∉ h.keys ∪ incidentIds vs tab := by
      rw [Finset.mem_union,not_or]
      refine ⟨fun e => fr (Finmap.mem_keys.mp e),?_⟩
      intro e
      obtain ⟨w,n,k⟩ := Finset.mem_image.mp e
      exact diff w n k
    rw [unmount,Finmap.keys_erase,keys_insert_eq,keys_insert_eq,
      Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (a.old ca)),
      Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (a.old loc)),a.keys,incidentIds,
      Finset.image_insert,Finset.union_insert]
    exact Finset.erase_insert fresh
  · exact fun w n => a.fresh w (inc n)
  · exact fun w n z q => a.inj w (inc n) z (inc q)
  · intro w n
    have fresh := a.fresh w (inc n)
    rw [keep (diff w n) (fun e => fresh (e.symm ▸ loc)) (fun e => fresh (e.symm ▸ ca)),
      a.rows _ (inc n)]
  · intro w n t rd
    have z := away graph sub m out w n
    rw [keep (off (Finmap.mem_of_lookup_eq_some rd)) z.1.1.symm z.2.1.symm,a.loc _ (inc n) _ rd]
  · intro w n
    have z := away graph sub m out w n
    rw [keep (off (Finmap.mem_of_lookup_eq_some (graph.baseRows (sub w n)).1))
      z.1.2.symm z.2.2.symm,a.cache _ (inc n)]
  intro j n d
  by_cases b : j = v.addr
  · subst j;rw [unmount,Finmap.lookup_erase_ne (off loc),Finmap.lookup_insert,lk]
  by_cases c : j = v.cache
  · subst j;rw [unmount,Finmap.lookup_erase_ne (off ca),Finmap.lookup_insert_of_ne _ b,
      Finmap.lookup_insert,(graph.baseRows m).1]
  refine (keep (off n) b c).trans (a.keep j n ?_)
  intro w k
  rcases Finset.mem_insert.mp k with rfl|l
  · exact ⟨b,c⟩
  exact d w l

end DCH.Unified.Merger.DisjointCore.Placement
