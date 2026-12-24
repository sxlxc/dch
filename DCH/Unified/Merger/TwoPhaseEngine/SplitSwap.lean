module
public import DCH.Unified.Merger.TwoPhaseEngine.SplitFields
public import DCH.Unified.Merger.TwoPhaseEngine.SameRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay FingerTree24Mut
open scoped Classical

variable {s u : State} {f : Heap} {y z : SiteData} {xs : List ℕ} {w : Word}
  {p q a b c d e g : Word}

/-- The exchange only changes field nine of the two new headers. -/
theorem swap_rows (go : swapTop.Runs s u 9 s.size)
    (ptr : s.reg (port 0) = .ptr y.addr) (ne : y.addr ≠ z.addr)
    (hd : s.heap.lookup y.addr = some (siteRow y p q a b (.ptr z.addr)))
    (tail : s.heap.lookup z.addr = some (siteRow z c d e g w)) :
    u.heap.lookup y.addr = some (siteRow y p q a b w) ∧
    u.heap.lookup z.addr = some (siteRow z c d e g (.ptr y.addr)) ∧
    Changes [y.addr,z.addr] s.heap u.heap := by
  let L := siteRow y p q a b (.ptr z.addr)
  let R := siteRow z c d e g w
  have left : L 9 = .ptr z.addr := rfl
  have right : R 9 = w := rfl
  have lo : Function.update L 9 w = siteRow y p q a b w := by funext i;fin_cases i <;> rfl
  have hi : Function.update R 9 (.ptr y.addr) = siteRow z c d e g (.ptr y.addr) := by
    funext i;fin_cases i <;> rfl
  let H := (s.heap.insert z.addr (Function.update R 9 (.ptr y.addr))).insert y.addr (Function.update L 9 w)
  let regs := ((s.put (port 1) (.ptr z.addr)).put (port 2) w).put (port 0) (.ptr z.addr)
  let t : State := ⟨regs.reg,H⟩
  change s.heap.lookup y.addr = some L at hd
  change s.heap.lookup z.addr = some R at tail
  have ev : exchange.exec s = some t := by
    simp (disch := apply Fusion.ports;decide) [exchange,Step.exec,Step.seqList,Store.put,
      ptr,hd,tail,left,right,Finmap.lookup_insert_of_ne _ ne,t,H,regs]
  have run : swapTop.Runs s t 9 s.size := (Step.sound _ _ ev).1
  rw [Replay.output go run]
  change H.lookup _ = _ ∧ H.lookup _ = _ ∧ Changes _ _ H
  exact ⟨by unfold H;rw [Finmap.lookup_insert,lo],
    by unfold H;rw [Finmap.lookup_insert_of_ne _ ne.symm,Finmap.lookup_insert,hi],
    .write (.write .refl (by simp) (Finmap.mem_of_lookup_eq_some tail) _)
      (by simp) (Finmap.mem_of_lookup_eq_some hd) _⟩

theorem swap_worklist {zs : List SiteData}
    (live : Region s.heap f (z.ids ++ (y.ids ++ xs)))
    (go : swapTop.Runs s u 9 s.size) (ptr : s.reg (port 0) = .ptr y.addr)
    (work : Worklist s.heap (y::z::zs)) (sub : zs.flatMap SiteData.ids ⊆ xs) :
    Region u.heap f (z.ids ++ (y.ids ++ xs)) ∧ Worklist u.heap (z::y::zs) ∧
    ∀ j ∈ xs, u.heap.lookup j = s.heap.lookup j := by
  obtain ⟨⟨_,_,_,_,yls,yhs,hd,yl,yh⟩,⟨_,_,_,_,zls,zhs,tail,zl,zh⟩,rest⟩ := work
  have nd := live.unique
  rw [site_parts,site_parts,List.cons_append,List.cons_append] at nd
  obtain ⟨off,nd⟩ := List.nodup_cons.mp nd
  obtain ⟨_,yn,sep⟩ := List.nodup_append.mp nd
  obtain ⟨away,_⟩ := List.nodup_cons.mp yn
  have ne : y.addr ≠ z.addr := fun eq => off (List.mem_append_right _ (by rw [←eq];exact List.mem_cons_self))
  obtain ⟨lo,hi,changes⟩ := swap_rows go ptr ne hd tail
  have keep (j) (m : j ∈ descriptors z ∨ j ∈ descriptors y ∨ j ∈ xs) :
      u.heap.lookup j = s.heap.lookup j := by
    apply changes.read
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    constructor
    · rintro rfl
      rcases m with m|m|m
      · exact sep _ (List.mem_append_left _ m) _ List.mem_cons_self rfl
      · exact away (List.mem_append_left _ (List.mem_append_left _ m))
      exact away (List.mem_append_right _ m)
    rintro rfl
    apply off
    simp only [List.mem_append,List.mem_cons]
    tauto
  refine ⟨live.update (by ext;rw [Finmap.mem_keys,Finmap.mem_keys,changes.mem]) ?_,
    ⟨⟨_,_,_,_,zls,zhs,hi,?_,?_⟩,⟨_,_,_,_,yls,yhs,lo,?_,?_⟩,Phase.worklist_move rest
      (fun j m _ lk => (keep j (.inr (.inr (sub m)))).trans lk)⟩,fun j m => keep j (.inr (.inr m))⟩
  · intro j m
    exact changes.read (fun hit => live.free _ (by simp [site_parts] at hit ⊢;tauto) m)
  all_goals rwa [keep _ (by simp [descriptors])]

end DCH.Unified.Merger.TwoPhaseEngine.Refine
