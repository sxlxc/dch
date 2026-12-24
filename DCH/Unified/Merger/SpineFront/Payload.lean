module
public import DCH.Unified.Merger.SpineFront.Partition
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath Extract CutList
variable {x : Data} {base g h out : Heap} {root : ℕ} {tab : IncidentTable}
  {p : Patch} {l xs r : List ℕ}

def controls (x : Data) := x.all.map Loc.cache ++ (x.cuts false ++ x.cuts true).flatMap Cut.ids ++
  x.both.flatMap controlKeys

theorem job_controls (b : Bool) (d : SpineCore.Phase) (arg : p ∈ (jobs x b d).map d.patch) : p.addr ∈ controls x := by
  obtain ⟨e,n,rfl⟩ := List.mem_map.mp arg
  cases d with
  | lane =>
    obtain ⟨w,m,rfl⟩ := List.mem_map.mp n
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (inAll m)))
  | site =>
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp n
    have mem : z ∈ x.both := by cases b <;> simp [Data.both,m]
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨z,mem,?_⟩
    cases e : z.owner <;> simp [siteEntry,Phase.patch,controlKeys,e]
  | cut =>
    obtain ⟨c,m,rfl⟩ := List.mem_map.mp n
    have mem : c ∈ x.cuts false ++ x.cuts true := by cases b <;> simp [m]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,mem,List.mem_cons_self⟩))


theorem payload (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (log : Unlinked x root h out l xs r) : Contents x base out := by
  intro i m
  obtain ⟨pos,off,sites⟩ := content_off live.graph m
  have key : i ∈ base := by
    rw [←Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
    exact .tail _ (List.mem_append_right _ pos)
  have nd := List.nodup_cons.mp live.graph.unique
  have rootOff : i ≠ root := fun e => nd.1 (List.mem_append_right _ (e ▸ pos))
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp key
  have lk := ViewPlacement.internal live.graph live.placed (.inr pos) rd
  obtain ⟨q,read,fields⟩ := ov.rows _ _ lk
  rw [log.same _ rootOff sites,read,rd]
  apply congrArg some
  funext j
  rcases fields j with same|⟨_,_,_,p,mp,addr,_⟩
  · exact same
  have hit : p.addr ∈ controls x := by
    simp only [schedule,List.mem_append,List.not_mem_nil,or_false] at mp
    rcases mp with mp|mp|mp|mp|mp|mp <;> exact job_controls _ _ mp
  rw [addr] at hit
  have dis := (List.nodup_append.mp nd.2).2.2
  rcases List.mem_append.mp hit with left|right
  · exfalso
    apply dis i _ i pos rfl
    rcases List.mem_append.mp left with cache|cut
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ cache))
    exact List.mem_append_right _ cut
  exact (off right).elim

/-- Archive and overlay updates may change the links, leaving the descriptor intact. -/
def Descriptor (h : Heap) (z : SiteData) :=
  ∃ row, h.lookup z.addr = some row ∧ ∀ j : Fin 10, 2 ≤ j.val → j.val ≤ 6 →
    row j = siteRow z .nil .nil .nil .nil .nil j

theorem Descriptor.update {z : SiteData} (d : Descriptor h z) (p : Option ℕ)
    (j : Fin 10) (w : Word) (safe : j.val < 2 ∨ 6 < j.val) :
    Descriptor (updField h p j w) z := by
  obtain ⟨row,lk,same⟩ := d
  by_cases eq : p = some z.addr
  · subst p
    refine ⟨_,updField_lookup_self _ _ lk,fun k lo hi => ?_⟩
    rw [Function.update_of_ne (show k ≠ j by omega),same k lo hi]
  exact ⟨_,(updField_lookup_ne _ _ eq).trans lk,same⟩

theorem descriptor {z : SiteData} (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (log : Unlinked x root h out l xs r) (m : z ∈ x.both) : Descriptor out z := by
  obtain ⟨p,q,rd⟩ := (Scrubbing.site_old live.graph m).1
  have pos : z.addr ∈ x.both.flatMap SiteData.ids :=
    List.mem_flatMap.mpr ⟨z,m,by simp [SiteData.ids]⟩
  obtain ⟨row,lk,fields⟩ := ov.rows _ _ (ViewPlacement.internal live.graph live.placed (.inr pos) rd)
  have old : Descriptor h z := by
    refine ⟨_,lk,fun j lo hi => ?_⟩
    have same : row j = siteRow z p q .nil .nil .nil j := by
      rcases fields j with e|⟨ge,nil,_⟩
      · exact e
      obtain rfl : j = 6 := by omega
      contradiction
    rw [same];fin_cases j <;> first | rfl | contradiction
  have trim {a b : Lists} {u v : Heap} (tr : Trail u a v b) (d : Descriptor u z) :
      Descriptor v z := by
    induction tr with
    | start => exact d
    | cut _ _ _ ih => exact ih.update _ _ _ (by decide) |>.update _ _ _ (by decide)
  obtain ⟨_,tr,rfl⟩ := log.log
  have ne : z.addr ≠ root := fun e => (List.nodup_cons.mp live.graph.unique).1
    (List.mem_append_right _ (e ▸ pos))
  obtain ⟨_,read,eq⟩ := trim tr ((old.update _ _ _ (by decide)).update _ _ _ (by decide))
  exact ⟨_,(Finmap.lookup_insert_of_ne _ ne).trans read,eq⟩

end DCH.Unified.Merger.SpineFront
