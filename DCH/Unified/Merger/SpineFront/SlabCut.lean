module
public import DCH.Unified.Merger.SpineFront.ReleaseBank
public import DCH.Unified.Merger.SpineFront.Signals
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

open ArchivePath
variable {pre tail : List Cut} {c : Cut}

include post
theorem PostSlab.cut_links (eq : x.cuts b = pre ++ c :: tail) :
    ∃ row, ext.lookup c.addr = some row ∧
      (row 7 = optPtr (pre.map Cut.addr).getLast? ∧ row 2 = front (tail.map Cut.addr)) ∧
      row 0 = .ptr c.left.cache ∧ row 1 = .ptr c.right.cache := by
  obtain ⟨_,_,_,live,ov⟩ := post.input
  have mc : c ∈ x.cuts b := by simp [eq]
  have lt : pre.length < (x.cuts b).length := by simp [eq]
  have e : (x.cuts b)[pre.length] = c := by simp [eq]
  have before : prev ((x.cuts b).map Cut.addr) pre.length = optPtr (pre.map Cut.addr).getLast? :=
    by simp [eq,prev]
  have after : next ((x.cuts b).map Cut.addr) pre.length = front (tail.map Cut.addr) := by
    simp [eq,next,List.getElem?_append_right,front,List.head?_eq_getElem?]
  obtain ⟨_,_,rd⟩ := (live.graph.lanes b).cut _ lt
  rw [e,before,after] at rd
  have key : c.addr ∈ cutKeys x := List.mem_flatMap.mpr ⟨_,Cut.both mc,List.mem_cons_self⟩
  obtain ⟨row,lk,fields⟩ := ov.rows _ _ (live.cut_keep key rd)
  refine ⟨_,(post.keep _ (List.mem_append_right _ key)).trans lk,
    ⟨?_,(fields 2).resolve_right (by simp)⟩,(fields 0).resolve_right (by simp),
    (fields 1).resolve_right (by simp)⟩
  rcases fields 7 with same|⟨_,_,_,q,m,addr,port⟩
  · exact same
  have no (d : Bool) (mode : SpineCore.Phase) (hit : q ∈ (jobs x d mode).map mode.patch) :
      False := by
    obtain ⟨e,y,rfl⟩ := List.mem_map.mp hit
    cases mode with
    | cut => simp +decide [Phase.patch] at port
    | lane => simp +decide [Phase.patch] at port
    | site =>
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp y
      have mb : z ∈ x.both := by cases d <;> simp [Data.both,mz]
      have pos : (Phase.site.patch (siteEntry z)).addr ∈ x.both.flatMap SiteData.ids :=
        List.mem_flatMap.mpr ⟨z,mb,by cases e : z.owner <;> simp [Phase.patch,siteEntry,SiteData.ids,e]⟩
      rw [addr] at pos
      exact (SpineCore.Init.Ends.reserved live.graph).2 _ pos (List.mem_map_of_mem (Cut.both mc))
  simp only [schedule,List.mem_append,List.not_mem_nil,or_false] at m
  rcases m with m|m|m|m|m|m <;> exact (no _ _ m).elim

theorem PostSlab.choose_side (eq : x.cuts b = pre ++ c :: tail) (g : Heap) :
    let row := writeHeads (headerRow x) (outside (archives x) (ids rows))
    CutList.drop g root (decide (Word.ptr c.addr ≠ row 6)) pre c tail =
      CutList.drop g root b pre c tail := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  have mc : c ∈ x.cuts b := by simp [eq]
  change CutList.drop g root (decide (Word.ptr c.addr ≠ front ((x.cuts false).map Cut.addr)))
    pre c tail = _
  cases pre with
  | cons z zs =>
    unfold CutList.drop unlinkedCut erasedHead bypassCut
    cases e : ((z::zs).map Cut.addr).getLast? with
    | none => simp at e
    | some => rfl
  | nil =>
    cases b
    · simp [eq,front,optPtr]
    have diff : Word.ptr c.addr ≠ front ((x.cuts false).map Cut.addr) := by
      intro hit
      have mem : c.addr ∈ (x.cuts false).map Cut.addr := by
        generalize (x.cuts false).map Cut.addr = js at hit ⊢
        cases js with
        | nil => contradiction
        | cons => exact List.mem_cons.mpr (.inl (Word.ptr.inj hit))
      exact Bool.noConfusion (cut_side live.graph mc mem)
    rw [decide_eq_true diff]

end DCH.Unified.Merger.SpineFront
