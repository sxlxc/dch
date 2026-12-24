module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SiteBoth
import Mathlib.Tactic

/-! The two archive operations mutate only the neighbor links of the concrete payloads. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate SpineCore DisjointCoreWindow ArchivePath
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

namespace GraphRows
variable {x : Data} {root : ℕ} {h g k : Heap} {i : ℕ} {b d : Bool}
  {z y : SiteData} {s : List SiteData} {r : Row} {ns : List ℕ}
  {tab : IncidentTable} {j : Fin 10} {o : OwnerRec}

open Indexing DisjointCoreBack
variable {p : Option ℕ} {w : Word}
  {us : List Reindex.Update} {P : ℕ → Prop} {ls : List ℕ}

theorem local_unique (nd : x.bodyIds.Nodup) (m : z ∈ x.both) : z.ids.Nodup :=
  (List.nodup_flatMap.mp (List.nodup_append.mp nd).2.1).1 _ m

theorem local_off (nd : x.bodyIds.Nodup) (m : z ∈ x.both)
    (mi : i ∈ z.ids.tail) (key : i ∈ x.both.map SiteData.addr) : False := by
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp key
  obtain rfl := site_eq nd m (List.mem_of_mem_tail mi) my List.mem_cons_self
  exact (List.nodup_cons.mp (local_unique nd m)).1 mi

theorem Concrete.rewire (live : Concrete h z) (nd : x.bodyIds.Nodup) (m : z ∈ x.both)
    (p : Option ℕ) (ptr : ∀ i, p = some i → i ∈ x.both.map SiteData.addr)
    (j : Fin 10) (pos : j = 0 ∨ j = 1) (w : Word) : Concrete (updField h p j w) z := by
  apply live.replace (Indexing.Reads.relink p w j pos live.linked.header)
  · intro r rd
    obtain ⟨_,lk,eq⟩ := SpineFront.read_update rd p j w
    refine ⟨_,lk,?_⟩
    intro k hk
    exact (eq k).trans (ite_eq_right (by omega))
  exact fun i mi => updField_lookup_ne _ _ (fun e => local_off nd m mi (ptr _ e))

theorem site_protected (nd : (x.liveIds root tab).Nodup) (m : z ∈ x.both) (mi : i ∈ z.ids) :
    (¬ (Indexing.layout x tab).mutable i) ∧ i ≠ root ∧ i ∉ x.all.map Loc.addr := by
  obtain ⟨main,_,off⟩ := List.nodup_append.mp nd
  obtain ⟨top,others⟩ := List.nodup_cons.mp main
  obtain ⟨_,_,dis⟩ := List.nodup_append.mp others
  have here := site_key m mi
  refine ⟨?_,fun e => top (List.mem_append_right _ (e ▸ here)),?_⟩
  · rintro (n|n)
    · exact dis _ (List.mem_append_right _ ((Cut.addr_sub _).subset n)) _ here rfl
    exact off _ (List.mem_cons_of_mem _ (List.mem_append_right _ here)) _ n rfl
  intro n
  exact dis _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ n))) _ here rfl

theorem Concrete.splice (live : Concrete h z) (nd : (x.liveIds root tab).Nodup) (m : z ∈ x.both)
    (shape : s.map SiteData.addr ++ ls ⊆ x.both.map SiteData.addr)
    (run : Audit (Indexing.layout x tab) P (Previous.splice root ls s) h j us) :
    Concrete ((replaces (Previous.splice root ls s) us).result j h) z := by
  have init : Concrete (Reindex.apply h us) z :=
    live.move fun i mi => (run.only.keeps _).2 i (site_protected nd m mi).1
  have body : x.bodyIds.Nodup := (List.nodup_cons.mp (List.nodup_append.mp nd).1).2
  let ends := (Previous.splice root ls s).ends
  have a := init.rewire body m ls.head?
    (fun _ e => shape (List.mem_append_right _ (List.mem_of_head? e))) 0 (.inl rfl) (optPtr ends.right)
  have b := a.rewire body m (s.map SiteData.addr).head?
    (fun _ e => shape (List.mem_append_left _ (List.mem_of_head? e))) 0 (.inl rfl) .nil
  have c := b.rewire body m (s.map SiteData.addr).getLast?
    (fun _ e => shape (List.mem_append_left _ (List.mem_of_getLast? e))) 1 (.inr rfl) (optPtr ls.head?)
  refine c.move ?_
  intro i mi
  exact updField_lookup_ne (optA:=some root) _ _ (fun e => (site_protected nd m mi).2.1 (Option.some.inj e).symm)
end GraphRows

end DCH.Unified.Merger.PhysMergerFinal.Finish
