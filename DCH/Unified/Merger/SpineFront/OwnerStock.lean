module
public import DCH.Unified.Merger.SpineFront.OwnerSeal
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)

open Crossing ArchivePath
variable {z : SiteData} {o : OwnerRec}

theorem viewOwner {base g : Heap} {tab : IncidentTable} (a : ViewGraph x root base g tab) {z : SiteData} {o : OwnerRec}
    (m : z ∈ x.both) (own : z.owner = some o) :
    (∃ p q, g.lookup z.addr = some (siteRow z p q)) ∧
    g.lookup o.addr = some (ownerRow o z.addr) ∧ ∀ d, o.src d ∈ x.all := by
  obtain ⟨⟨p,q,site⟩,rd,src⟩ := owner_access a.graph m own
  exact ⟨⟨p,q,ViewPlacement.internal a.graph a.placed
    (.inr (List.mem_flatMap.mpr ⟨z,m,by simp [SiteData.ids]⟩)) site⟩,
    ViewPlacement.internal a.graph a.placed
      (.inr (List.mem_flatMap.mpr ⟨z,m,by simp [SiteData.ids,own]⟩)) rd,src⟩

include post
theorem PostSlab.owner_outside (m : z ∈ x.both) (own : z.owner = some o) :
    z.addr ∈ both (outside (archives x) (ids rows)) ∧
    ∀ i ∈ z.ids, i ∉ (rows.map Prod.snd).flatMap SiteData.ids := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  have apart (w) (mw : w ∈ rows.map Prod.snd) : z ≠ w := by
    rintro rfl
    rw [(post.plain _ mw).2] at own;contradiction
  have off (i) (mem : i ∈ z.ids) : i ∉ (rows.map Prod.snd).flatMap SiteData.ids := by
    intro hit
    obtain ⟨w,mw,n⟩ := List.mem_flatMap.mp hit
    exact (site_unique live.graph m).2 _ (post.plain w mw).1 (apart _ mw) mem n
  have mem : z.addr ∈ both (archives x) := by rw [both_eq];exact List.mem_map_of_mem m
  obtain ⟨d,md⟩ := member_iff.mp mem
  refine ⟨member_iff.mpr ⟨d,(Extract.exterior ..).mpr ⟨md,?_⟩⟩,off⟩
  change z.addr ∉ (rows.map Prod.snd).map SiteData.addr
  intro hit
  obtain ⟨w,mw,e⟩ := List.mem_map.mp hit
  exact off z.addr (by simp [SiteData.ids]) (List.mem_flatMap.mpr
    ⟨_,mw,by rw [←e];simp [SiteData.ids]⟩)

theorem PostSlab.owner_box (m : z ∈ x.both) (own : z.owner = some o) :
    Box x z o ext := by
  obtain ⟨_,_,_,live,ov⟩ := post.input
  obtain ⟨_,log,div⟩ := post.detached
  obtain ⟨⟨_,_,rd⟩,lk,_⟩ := viewOwner live m own
  have pos (i) (mi : i ∈ z.ids) : i ∈ x.both.flatMap SiteData.ids :=
    List.mem_flatMap.mpr ⟨z,m,mi⟩
  have head := pos z.addr (by simp [SiteData.ids])
  obtain ⟨q,read,stop,fields⟩ := ninth live.graph ov head rd
  obtain ⟨w,ctrl,last,bits⟩ := ninth live.graph ov (pos _ (by simp [SiteData.ids,own])) lk
  obtain ⟨inList,off⟩ := post.owner_outside m own
  have listed : z ∈ remainder x (rows.map Prod.snd) := by
    obtain ⟨d,mz⟩ := member_iff.mp inList
    exact List.mem_filter.mpr ⟨m,decide_eq_true ((Extract.exterior ..).mp mz).2⟩
  refine ⟨own,?_,?_,⟨_,div.rest _ listed,fun _ _ => rfl⟩,_,
    (post.exterior.owner _ m o own).trans ctrl,last,bits⟩
  · obtain ⟨τ,cert⟩ := post.logical.cert.exists
    rcases List.mem_append.mp m with a|a
    · exact ((cert.directions false).crossings z a o own).1
    exact ((cert.directions true).crossings z a o own).1
  have old : Sealed h z := by
    refine ⟨_,read,stop,fun i l r => ?_⟩
    rw [fields i (by omega)]
    fin_cases i <;> first | rfl | contradiction
  obtain ⟨_,tr,eq⟩ := log.log
  have after : Sealed (gap h l r) z := (old.update _ _ _ (by decide)).update _ _ _ (by decide)
  obtain ⟨v,ptr,nil,same⟩ := after.trim tr
  have ne : z.addr ≠ root := fun e => (List.nodup_cons.mp live.graph.unique).1
    (List.mem_append_right _ (e ▸ head))
  exact ⟨v,(div.away _ (off _ (by simp [SiteData.ids]))).trans
    (by rw [eq,Finmap.lookup_insert_of_ne _ ne];exact ptr),nil,same⟩

end DCH.Unified.Merger.SpineFront
