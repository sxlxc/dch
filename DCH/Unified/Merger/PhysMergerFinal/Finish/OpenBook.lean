module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenKnot
import Mathlib.Tactic

/-! A common frame for the two archives and their interleaved spine. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open TwoPhaseEngine Fusion MergerBands
open Refine (StackRows stackHead)
open DCH.Unified.JoinDelete
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace WingChain
variable {s t : Small} {f g h : Heap} {z y : SiteData} {p q r : Word}
  {xs ys zs : List SiteData}

open CutList
variable {i j : Fin 10}

variable {ls le lm rs re rm : List SiteData}

structure Book (h : Heap) (xs ys zs : List SiteData) : Prop where
  perm : zs.Perm (xs ++ ys)
  sites : ∀ z ∈ xs ++ ys, LinkedSite h z
  sta : Chain h 0 1 xs
  edit : Chain h 0 1 ys
  spine : Chain h 7 8 zs

theorem empty_chain (h : Heap) (i j) : Chain h i j [] := by
  intro pre z post eq
  simp at eq

theorem Stored.book (a : Stored h ys) : Book h [] ys ys :=
  ⟨.refl _,a.sites,empty_chain h 0 1,a.edited,a.spine⟩

theorem Book.move (a : Book h xs ys zs)
    (keep : ∀ i ∈ (xs ++ ys).flatMap SiteData.ids, g.lookup i = h.lookup i) :
    Book g xs ys zs := by
  have read {i j} {as : List SiteData} (seq : Chain h i j as) (inc : as ⊆ xs ++ ys) :
      Chain g i j as := by
    intro pre z post eq
    obtain ⟨_,rd,h₁,h₂⟩ := seq _ _ _ eq
    have mem : z ∈ as := by rw [eq];simp
    exact ⟨_,(keep _ (Normal.member (inc mem) _ List.mem_cons_self)).trans rd,h₁,h₂⟩
  refine ⟨a.perm,?_,read a.sta (List.subset_append_left ..),
    read a.edit (List.subset_append_right ..),read a.spine a.perm.subset⟩
  intro z mz
  have fixed (i) (m : i ∈ z.ids) := keep i (Normal.member mz i m)
  have old := a.sites z mz
  obtain ⟨l,r,p,q,lk⟩ := old.header

  refine ⟨⟨_,_,_,_,(fixed _ List.mem_cons_self).trans lk⟩,
    (fixed _ (by simp [SiteData.ids])).trans old.low,
    (fixed _ (by simp [SiteData.ids])).trans old.high,?_,?_,old.closed,old.splitter⟩
  · intro line m
    refine (fixed _ ?_).trans (old.lines _ m)
    rcases m with lo|hi
    · simp [SiteData.ids,show z.lo.line = some line from lo]
    simp [SiteData.ids,show z.hi.line = some line from hi]
  intro i r read
  exact (fixed _ (List.mem_append_right _ (Finset.mem_toList.mpr
    (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some read))))).trans (old.tree _ _ read)

theorem joined_perm (left : Book h ls le lm) (right : Book h rs re rm) :
    (lm ++ rm).Perm ((ls ++ rs) ++ (le ++ re)) := by
  apply (left.perm.append right.perm).trans
  simpa only [List.append_assoc] using
    ((List.perm_append_comm (l₁:=le) (l₂:=rs)).append_right re |>.append_left ls)

structure Joined (h g : Heap) (xs ys zs : List SiteData) : Prop where
  book : Book g xs ys zs
  keys : g.keys = h.keys
  away : ∀ i ∉ (xs ++ ys).map SiteData.addr, g.lookup i = h.lookup i

theorem Joined.restore (a : Joined h g xs ys zs) (reg : Region h f ((xs ++ ys).flatMap SiteData.ids)) :
    Region g f ((xs ++ ys).flatMap SiteData.ids) :=
  reg.update a.keys (fun _ m => a.away _ (fun hit => reg.free _ ((headers _).subset hit) m))


theorem stitch (left : Book h ls le lm) (right : Book h rs re rm) (empty : ls = [] ∨ rs = [])
    (nd : (((ls ++ rs) ++ (le ++ re)).flatMap SiteData.ids).Nodup)
    (edit : Touch h f 0 1 (le ++ re)) (edited : Chain f 0 1 (le ++ re))
    (mixed : Touch f g 7 8 (lm ++ rm)) (spine : Chain g 7 8 (lm ++ rm)) :
    Joined h g (ls ++ rs) (le ++ re) (lm ++ rm) := by
  have sta : Chain h 0 1 (ls ++ rs) := by
    rcases empty with rfl|rfl
    · exact right.sta
    simpa using left.sta
  have old : List.Disjoint ((ls++rs).map SiteData.addr) ((le++re).map SiteData.addr) := by
    have nd' := (headers _).nodup nd
    rw [List.map_append] at nd'
    exact fun _ ml mr => (List.nodup_append.mp nd').2.2 _ ml _ mr rfl
  have seq := joined_perm left right
  have all := mixed.extend seq.subset
  have new := edit.extend (List.subset_append_right (ls ++ rs) _)
  refine ⟨⟨seq,?_,all.chain (edit.still sta old) (by decide) (by decide) (by decide) (by decide),
    all.chain edited (by decide) (by decide) (by decide) (by decide),spine⟩,
    all.keys.trans new.keys,fun k m => (all.away k m).trans (new.away k m)⟩
  intro z mz
  apply all.site nd (by simp [Allowed]) (by simp [Allowed]) mz
  apply new.site nd (by simp [Allowed]) (by simp [Allowed]) mz
  have cases : z ∈ ls ++ le ∨ z ∈ rs ++ re := by
    simp only [List.mem_append] at mz ⊢
    tauto
  exact cases.elim (left.sites z) (right.sites z)

end WingChain
end DCH.Unified.Merger.PhysMergerFinal.Finish
