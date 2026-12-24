module
public import DCH.Unified.Merger.DisjointCoreCreate.IncidentAssemble
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Archive SymbolicCreate Bridge Relabel
namespace Incident

variable {x : Data} {b : Bool} {f h g k : Heap} {z : SiteData}
  {ss : List SiteData} {p q v : Loc} {vs : List Loc} {o : OwnerRec}
  {w : Word} (a : Links)

theorem contact {S T : Finset Point} {G : Finset Shortcut} {t : Params} {d : BoundRec}
    {e : SiteEnd S T G} (m : d.matches t b e) : (bound a d).matches t b e := by
  cases e with
  | equality e =>
    obtain ⟨i,k,l,n,e,y⟩ := m
    exact ⟨i,k,line a l,Option.map_eq_some_iff.mpr ⟨_,n,rfl⟩,e,y⟩
  | selected c =>
    obtain ⟨i,k,l,n,e,y,q,mq,hit⟩ := m
    refine ⟨i,k,line a l,Option.map_eq_some_iff.mpr ⟨_,n,rfl⟩,e,y,loc a q,
      Option.map_eq_some_iff.mpr ⟨_,mq,rfl⟩,?_⟩
    cases hB : l.hitB <;> rw [hB] at hit <;> simp only [line,hB] <;> exact hit

theorem rows {S T G t} {gs : List ColumnBand} (ok : List.Forall₂ (Matches t S T G) gs ss) :
    List.Forall₂ (Matches t S T G) gs (ss.map (site a)) := by
  induction ok with
  | nil => exact .nil
  | cons m _ ih =>
    exact .cons ⟨fun _ e => contact a (m.1 _ e),fun _ e => contact a (m.2.1 _ e),
      by rw [site,List.map_map];exact m.2.2⟩ ih

theorem filter (ss : List SiteData) :
    ordinary (ss.map (site a)) = (ordinary ss).map (site a) := by
  induction ss with
  | nil => rfl
  | cons z ss ih =>
    rw [ordinary,List.map_cons,List.filter_cons,ordinary,List.filter_cons]
    cases e : z.owner <;> simp [site,ordinary,e] at ih ⊢ <;> exact ih

theorem pairs (ss : List SiteData) :
    Log.pairs (ss.map (site a)) = (Log.pairs ss).map (Prod.map (loc a) (loc a)) := by
  induction ss with
  | nil => rfl
  | cons z ss ih =>
    cases e : z.owner <;> simp [Log.pairs,site,e,owner] at ih ⊢ <;> exact ih

theorem perm (ok : (ownerPairs x).Perm (mixed x.hull)) :
    (ownerPairs (data a x)).Perm (mixed (data a x).hull) := by
  change (Log.pairs (data a x).both).Perm (mixed (x.hull.map (loc a)))
  rw [allSites,pairs,Relabel.transitions]
  exact ok.map _

theorem marks (ok : Cuts.Marked x b) : Cuts.Marked (data (label x) x) b := by
  intro v m c n
  obtain ⟨w,l,rfl⟩ := List.mem_map.mp m
  obtain ⟨u,k,rfl⟩ := List.mem_map.mp n
  obtain ⟨hit,left,right⟩ := ok w l u k
  have eq : ((data (label x) x).lane b).map Loc.point = (x.lane b).map Loc.point := Relabel.point (label x) x b
  rw [eq]
  exact ⟨hit,left,right⟩

theorem linked (s : Log.Files x h) (z : SiteData) (m : z ∈ (data (fullLabel x) x).both)
    (v : Loc) (n : v ∈ points z) : v.incident.isSome := by
  rw [allSites] at m
  obtain ⟨y,l,rfl⟩ := List.mem_map.mp m
  obtain ⟨d,k⟩ := Log.group l
  change v ∈ (points y).map (loc (fullLabel x)) at n
  obtain ⟨w,p,rfl⟩ := List.mem_map.mp n
  exact lookup_some w.incident (ws:=batch x.both) (List.mem_flatMap.mpr
    ⟨_,l,covers (s.facts _ _ k) p⟩)

end Incident
end DCH.Unified.Merger.DisjointCoreCreate
