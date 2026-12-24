module
public import DCH.Unified.Merger.SpineFront.ArchiveSafety
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane Crossing
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s t : Full}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
  (out : GuardedEdit root I J K G u u' b flip p xs h f s t owned ext x data a lo hi rows l r vs)

include out
theorem GuardedEdit.locations (edit : PerturbedEdit I K b p xs J G flip)
    {v : Loc} {d} (m : v ∈ data.lane d) :
    archiveOff x root v.cache ∧ archiveOff x root v.addr ∧ archiveOff x root v.node := by
  obtain ⟨_,_,post,_⟩ := out.slab
  obtain ⟨_,_,_,live,_⟩ := post.input
  by_cases fresh : v ∈ vs
  · exact (out.fresh edit).2 v fresh
  have mv : v ∈ x.all := by
    by_cases e : d = b
    · subst d
      obtain ⟨_,_,span,now⟩ := out.model.span
      apply inAll (b:=b)
      simp [now] at m
      simp [span];tauto
    have ne : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
    rw [ne,out.model.other] at m
    exact inAll m
  exact ⟨archiveOff.old live.graph (List.mem_append_left _ (cache_key mv)),
    archiveOff.old live.graph (List.mem_append_left _ (loc_key mv)),
    archiveOff.old live.graph (List.mem_append_left _ (node_key mv))⟩

theorem GuardedEdit.retain (edit : PerturbedEdit I K b p xs J G flip) {k : Heap}
    (same : ∀ i, archiveOff x root i → k.lookup i = ext.lookup i) :
    SurvivingCutPins data k ∧ ∀ q ∈ I.visible, q ≠ p → u' q = u q ∧ u' q ∈ k := by
  obtain ⟨_,_,post,_⟩ := out.slab
  obtain ⟨_,_,_,live,_⟩ := post.input
  constructor
  · intro d c m
    obtain ⟨z,mz,addr,left,right⟩ := out.model.cuts d c m
    have carry (i) (n : i ∈ z.ids) : k.lookup i = ext.lookup i :=
      same i (archiveOff.old live.graph (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨_,Cut.both (retained_mem.mp mz).1,n⟩)))
    obtain ⟨⟨l,r⟩,u,v,br,⟨_,_,lu,lv,a,b⟩,_,rd,fields⟩ := out.pins d c m
    exact ⟨⟨(carry _ (by rw [left];simp [Cut.ids])).trans l,
      (carry _ (by rw [right];simp [Cut.ids])).trans r⟩,_,_,br,⟨_,_,
      (same _ (out.locations edit br.left).1).trans lu,(same _ (out.locations edit br.right).1).trans lv,
      a,b⟩,_,(carry _ (by rw [addr];simp [Cut.ids])).trans rd,fields⟩
  intro q mq ne
  obtain ⟨eq,mem⟩ := out.names.survivor q mq ne
  obtain ⟨v,mv,_,addr⟩ := post.logical.names _ mq
  have off := archiveOff.old live.graph (List.mem_append_left _ (loc_key (inAll mv)))
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp mem
  exact ⟨eq,Finmap.mem_of_lookup_eq_some ((same _ (by rw [eq,←addr];exact off)).trans rd)⟩

def ext_plain (x : Data) (rows : List (Bool × SiteData)) :=
  (remainder x (rows.map Prod.snd)).filter fun z => z.owner.isNone

theorem GuardedEdit.credit :
    archiveReserve (ext_plain x rows) + archiveReserve (rows.map Prod.snd) ≤ x.reserve := by
  have sub : archiveReserve (ext_plain x rows) ≤ archiveReserve (remainder x (rows.map Prod.snd)) :=
    List.Sublist.sum_le_sum (List.filter_sublist.map siteReserve) (by intros;omega)
  have := out.reserve
  omega

end DCH.Unified.Merger.SpineFront
