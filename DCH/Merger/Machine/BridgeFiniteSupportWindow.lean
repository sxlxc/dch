module

public import DCH.Merger.Machine.BridgeFiniteSupportSeek

/-! The part of the new source walked from the saved crossing anchor.
Removing the anchor starts the walk at its predecessor, or at the head
when the predecessor is absent. All additional visits come from the packet. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
open PointerMachine FingerTree.Code SourceSplice Capture RayScan CertificateDifference
open scoped Classical

def start {α : Type*} [DecidableEq α] (anchor pivot : α) (pre xs : List α) : Option α :=
  if anchor=pivot then pre.getLast?.or xs.head? else some anchor

theorem low_parts {α : Type*} (key : α→ℝ) (x : ℝ) (l h : α) (as bs : List α)
    (order : (as++l::h::bs).Pairwise fun a b => key a<key b) (below : key l<x) (above : x<key h) :
    (as++l::h::bs).filter (fun a => decide (key a<x))=as++[l] := by
  have front := (List.pairwise_append.mp order).2.2
  have back := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).2).1
  have small : as.filter (fun a => decide (key a<x))=as := List.filter_eq_self.mpr
    (fun a m => decide_eq_true ((front a m l List.mem_cons_self).trans below))
  have large : bs.filter (fun a => decide (key a<x))=[] := List.filter_eq_nil_iff.mpr
    (fun a m => by simp [(above.trans (back a m)).not_gt])
  simp [List.filter_append,small,large,below,above.not_gt]

theorem short_window {α : Type*} [DecidableEq α] (key : α→ℝ) (x : ℝ)
    (pre packet post : List α) (pivot anchor past lo hi : α) (oa ob na nb : List α)
    (old : pre++pivot::post=oa++anchor::past::ob) (new_ : pre++packet++post=na++lo::hi::nb)
    (order : (pre++pivot::post).Pairwise fun a b => key a<key b)
    (order' : (pre++packet++post).Pairwise fun a b => key a<key b)
    (side : key anchor<x ∧ x<key past) (side' : key lo<x ∧ x<key hi) :
    ∃discard visit,na++[lo]=discard++visit ∧ visit.head?=start anchor pivot pre (pre++packet++post) ∧
      visit≠[] ∧ visit.length≤packet.length+1 := by
  let test (a : α) := decide (key a<x)
  have was : pre.filter test ++ ((if test pivot then [pivot] else []) ++ post.filter test)=oa++[anchor] := by
    have h := low_parts key x anchor past oa ob (old ▸ order) side.1 side.2
    rw [←old,List.filter_append,List.filter_cons] at h
    split <;> split at h <;> simp_all [test]
  have now : pre.filter test ++ packet.filter test ++ post.filter test=na++[lo] := by
    have h := low_parts key x lo hi na nb (new_ ▸ order') side'.1 side'.2
    simpa only [←new_,List.filter_append] using h
  have bound := List.length_filter_le test packet
  by_cases tail : post.filter test=[]
  · simp only [tail,List.append_nil] at was now
    by_cases p : key pivot<x
    · have on_ : test pivot=true := decide_eq_true p
      have all_ : pre.filter test=pre := List.filter_eq_self.mpr (fun a m => decide_eq_true
        (((List.pairwise_append.mp order).2.2 a m pivot List.mem_cons_self).trans p))
      simp only [on_,ite_true,all_] at was
      have last_ : pivot=anchor := by simpa using congrArg List.getLast? was
      subst anchor
      rw [all_] at now
      cases preEnd : pre.getLast? with
      | none =>
        have empty := List.getLast?_eq_none_iff.mp preEnd
        subst pre
        simp only [List.nil_append] at now new_ ⊢
        refine ⟨[],packet.filter test,now.symm,?_,fun no => by simp [no] at now,bound.trans (Nat.le_succ _)⟩
        have h := congrArg List.head? now
        have prefix_ : (na++[lo]).head?=(na++lo::hi::nb).head? := by cases na <;> rfl
        simpa only [start,ite_eq_left rfl,ite_true,List.getLast?_nil,Option.none_or,new_] using h.trans prefix_
      | some t =>
        obtain ⟨headPre,eq⟩ := List.getLast?_eq_some_iff.mp preEnd
        refine ⟨headPre,t::packet.filter test,by simpa [eq,List.append_assoc] using now.symm,?_,List.cons_ne_nil _ _,by simpa using bound⟩
        simp [start,preEnd]
    · have off : test pivot=false := decide_eq_false p
      simp only [off,Bool.false_eq_true,ite_false,List.append_nil] at was
      have notPivot : anchor≠pivot := fun e => p (e ▸ side.1)
      refine ⟨oa,anchor::packet.filter test,by simpa [was,List.append_assoc] using now.symm,by simp [start,notPivot],
        List.cons_ne_nil _ _,by simpa using bound⟩
  · obtain ⟨z,ez⟩ := Option.isSome_iff_exists.mp ((List.getLast?_isSome.mpr tail))
    obtain ⟨front,fmt⟩ := List.getLast?_eq_some_iff.mp ez
    have ended := congrArg List.getLast? was
    have eq : z=anchor := by simpa [fmt] using ended
    subst z
    have mem := (List.mem_filter.mp (List.mem_of_getLast? ez)).1
    have notPivot : anchor≠pivot := fun e => (lt_irrefl (key anchor)) (e ▸ (List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1 anchor mem)
    refine ⟨pre.filter test++packet.filter test++front,[anchor],by simpa [fmt,List.append_assoc] using now.symm,by simp [start,notPivot],by simp,by simp⟩

end DCH.Merger.Physical.BridgeCode.RepairBatch.SupportSeek
