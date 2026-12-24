module

public import DCH.Merger.Machine.LostEqualityMarkedSites

/-! The detached interval remains traversable after the directory is
spliced. Its predecessor is outside that interval; sweep and owner
stamping leave its internal links and facing records available. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open Historical PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode
open scoped Classical

theorem retired_segment {h k : Storage} {P : Set ℕ} (root : ℕ) (pre old post : List SiteRow)
    (st : Segment h (rowHead post) old) (data : ∀v∈old,v.Private P)
    (unique : (root::(pre++old++post).map SiteRow.addr).Nodup)
    (keep : ∀i f,(i∉P ∨ f.val<4 ∨ 7<f.val) → (i≠predecessor root pre ∨ f≠1) → f≠8 →
      read k i f=read h i f) : Segment k (rowHead post) old := by
  have nd : ((root::pre.map SiteRow.addr)++(old.map SiteRow.addr++post.map SiteRow.addr)).Nodup := by
    simpa only [List.map_append,List.cons_append,List.append_assoc] using unique
  have off (r : SiteRow) (m : r∈old) : r.addr≠predecessor root pre := fun eq =>
    (List.nodup_append.mp nd).2.2 _ (predecessor_mem root pre) _ (List.mem_append_left _ (List.mem_map_of_mem (f:=SiteRow.addr) m)) eq.symm
  have face {e : EndRow} (outside : e.addr∉P) (head : e.Stored h) : e.Stored k := by
    obtain ⟨den,pos,num,div⟩ := head.column
    exact ⟨⟨den,pos,(keep _ 0 (.inl outside) (.inr (by decide)) (by decide)).trans num,
      (keep _ 7 (.inl outside) (.inr (by decide)) (by decide)).trans div⟩,fun g =>
      (keep _ _ (.inl outside) (.inr (by cases g <;> decide)) (by cases g <;> decide)).trans (head.shells g)⟩
  have transfer {vs : List SiteRow} (sep : ∀v∈vs,v.addr≠predecessor root pre) (cells : ∀v∈vs,v.Private P)
      (seg : Segment h (rowHead post) vs) : Segment k (rowHead post) vs := by
    induction vs with
    | nil => trivial
    | cons row vs ih =>
      have area := cells row List.mem_cons_self
      refine ⟨⟨(keep _ 1 (.inr (.inl (by decide))) (.inl (sep _ List.mem_cons_self)) (by decide)).trans seg.1.1,
        (keep _ 0 (.inr (.inl (by decide))) (.inr (by decide)) (by decide)).trans seg.1.2.1,?_⟩,seg.2.1,
        ih (fun v m => sep v (.tail _ m)) (fun v m => cells v (.tail _ m)) seg.2.2⟩
      intro a b hit
      obtain ⟨rd,one,two⟩ := seg.1.2.2 a b hit
      exact ⟨(keep _ 2 (.inr (.inl (by decide))) (.inr (by decide)) (by decide)).trans rd,
        face (area _ _ hit).1 one,face (area _ _ hit).2 two⟩
  exact transfer off data st

end DCH.Merger.Physical.PaperReplace.EqualityIndex
