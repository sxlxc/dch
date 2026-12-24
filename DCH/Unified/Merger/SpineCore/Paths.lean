module
public import DCH.Unified.Merger.SpineCore.Routes
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Placement

variable {x : Data} {root : ℕ} {base g : Heap} {tab : IncidentTable} {p : Phase}

private theorem of_index {α : Type} (entry : α → Entry) (addr : α → ℕ)
    (same : ∀ a, (entry a).1 = addr a) (xs : List α)
    (ok : ∀ i (hi : i < xs.length), Ready g p (entry xs[i]) (next (xs.map addr) i)) :
    Path g p (xs.map entry) := by
  induction xs with
  | nil => constructor
  | cons z zs ih =>
    have one := ok 0 (by simp)
    have e : next ((z::zs).map addr) 0 = head (zs.map entry) := by
      simp [head,front,next,List.head?_eq_getElem?,Function.comp_def,same]
    rw [e] at one
    refine ⟨one,ih fun i hi => ?_⟩
    exact ok (i+1) (by simpa)

private theorem cut_lookup (live : LiveGraph x root base g tab) {b : Bool} {c : Cut}
    (m : c ∈ x.cuts b) {r : Row} (rd : base.lookup c.addr = some r) :
    g.lookup c.addr = some r := by
  have nd := live.graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have mc : c ∈ x.cuts false ++ x.cuts true := by cases b <;> simp [m]
  have id_ : c.addr ∈ (x.cuts false ++ x.cuts true).flatMap Cut.ids :=
    List.mem_flatMap.mpr ⟨_,mc,List.mem_cons_self⟩
  refine (live.placed.keep _ (Finmap.mem_of_lookup_eq_some rd) ?_).trans rd
  intro v n
  have mv := List.mem_toFinset.mp n
  have off := nd.2.1.2.2
  exact ⟨(off _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem mv)))
    _ id_).symm,(off _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mv)))
    _ id_).symm⟩

theorem paths (live : LiveGraph x root base g tab) (b : Bool) (mode : Phase) :
    Path g mode (jobs x b mode) := by
  cases mode with
  | lane =>
    apply of_index laneEntry Loc.addr (fun _ => rfl)
    intro i hi
    obtain ⟨_,_,_,_,_,_,rd⟩ := (live.graph.lanes b).cells i hi
    have m := List.mem_toFinset.mpr (inAll (x:=x) (b:=b) (List.getElem_mem hi))
    exact ⟨⟨_,live.placed.loc _ m _ rd,rfl,rfl⟩,_,live.placed.cache _ m,rfl,rfl⟩
  | site =>
    apply of_index siteEntry SiteData.addr (fun _ => rfl)
    intro i hi
    let z := (x.archive b)[i]
    have m : z ∈ x.both := by
      have mem : z ∈ x.archive b := List.getElem_mem hi
      cases b
      · exact List.mem_append_left _ mem
      exact List.mem_append_right _ mem
    obtain ⟨rd,_,_,_,owners⟩ := (live.graph.resident b).rows i hi
    have lk := internal live.graph live.placed
      (.inr (List.mem_flatMap.mpr ⟨z,m,by simp [SiteData.ids,z]⟩)) rd
    refine ⟨⟨_,lk,rfl,rfl⟩,?_⟩
    change (Phase.site.patch (z.addr,z.owner.map OwnerRec.addr)).Vacant g
    cases eq : z.owner with
    | none => exact ⟨_,lk,rfl,rfl⟩
    | some o =>
      have mo : o.addr ∈ z.ids := by simp [SiteData.ids,eq]
      exact ⟨_,internal live.graph live.placed (.inr (List.mem_flatMap.mpr ⟨z,m,mo⟩))
        (owners o eq).1,rfl,rfl⟩
  | cut =>
    apply of_index cutEntry Cut.addr (fun _ => rfl)
    intro i hi
    have lk := cut_lookup live (b:=b) (List.getElem_mem hi) ((live.graph.lanes b).cut i hi).2.2
    exact ⟨⟨_,lk,rfl,rfl⟩,_,lk,rfl,rfl⟩

end DCH.Unified.Merger.SpineCore
