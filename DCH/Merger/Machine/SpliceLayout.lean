module

public import DCH.Merger.Machine.SourceLinks
import Mathlib.Tactic

/-! Verify the link equations of the complete updated source in both
directions, including the two extrema stored at the header. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SourceSplice
open PointerMachine FingerTree.Code

def headAddr (xs : List Cell) := xs.head?.map Cell.addr

theorem head_eq (xs : List Cell) : head xs=ptr (headAddr xs) := by cases xs <;> rfl

theorem split_guard (root : ℕ) (pre : List ℕ) : ∃ front, root::pre=front++[pre.getLast?.getD root] := by
  cases z : pre.getLast? with
  | none =>
    obtain rfl := List.getLast?_eq_none_iff.mp z
    exact ⟨[],rfl⟩
  | some g =>
    obtain ⟨f,rfl⟩ := List.getLast?_eq_some_iff.mp z
    exact ⟨root::f,rfl⟩

theorem replace_links {h k : Storage} (f : Fin 9) (root old : ℕ) (pre post fresh : List ℕ)
    (run : Links h f ((root::pre)++old::post) .nil) (unique : ((root::pre)++old::post).Nodup)
    (keep : ∀ a∈(root::pre)++post, a ≠ pre.getLast?.getD root → FingerTree.Code.read k a f=FingerTree.Code.read h a f)
    (guard : FingerTree.Code.read k (pre.getLast?.getD root) f=some (nextAt fresh (nextAt post .nil)))
    (block_ : Links k f fresh (nextAt post .nil)) :
    Links k f ((root::pre)++fresh++post) .nil := by
  obtain ⟨front,eq⟩ := split_guard root pre
  rw [eq,List.append_assoc,List.singleton_append] at run unique
  have un := List.nodup_append.mp unique
  have no := (List.nodup_cons.mp un.2.1).1
  have outside (a : ℕ) (hm : a∈front++post) : FingerTree.Code.read k a f=FingerTree.Code.read h a f := by
    apply keep
    · rw [eq]; simp only [List.mem_append,List.mem_singleton] at hm ⊢; tauto
    intro e
    subst a
    rcases List.mem_append.mp hm with h|h
    · exact un.2.2 _ h _ List.mem_cons_self rfl
    · exact no (.tail old h)
  simpa only [eq,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using
    links_splice f front _ old post fresh .nil run outside guard block_

theorem lastWord_head (post : List Cell) : nextAt (post.map Cell.addr) .nil=ptr (headAddr post) := by cases post <;> rfl

theorem reverseLast (xs : List Cell) : nextAt (xs.map Cell.addr).reverse .nil=ptr (lastAddr xs) := by
  simp [nextAt,ptr,lastAddr,List.head?_reverse,List.getLast?_map,Option.map_map]

theorem last_head (xs : List Cell) : (xs.map Cell.addr).reverse.getLast?=headAddr xs := by
  simp [headAddr,List.getLast?_reverse,List.head?_map]

theorem links_change_tail {h k : Storage} {f : Fin 9} {xs : List ℕ} {v w : Word} (old : Links h f xs v) (nd : xs.Nodup)
    (keep : ∀ a∈xs, a∉xs.getLast? → FingerTree.Code.read k a f=FingerTree.Code.read h a f)
    (tail : ∀ a∈xs.getLast?, FingerTree.Code.read k a f=some w) : Links k f xs w := by
  cases pos : xs.getLast? with
  | none => obtain rfl := List.getLast?_eq_none_iff.mp pos; trivial
  | some a =>
    obtain ⟨front,rfl⟩ := List.getLast?_eq_some_iff.mp pos
    obtain ⟨pre,_⟩ := (links_append front [a] v).mp old
    apply (links_append front [a] w).mpr
    refine ⟨pre.copy (fun x h => keep x (List.mem_append_left _ h) ?_),tail a pos,trivial⟩
    intro eq
    have same : a=x := by simpa [pos] using eq
    exact (List.nodup_append.mp nd).2.2 x h a (by simp) same.symm

theorem fresh_links {h k : Storage} {root : ℕ} {prev after : Option ℕ} {xs : List Cell} {d : Bool}
    (hsrc : Chain h 1 xs) (frame : SourceRows.Frame h k xs) (rows : SourceRows.Rows k d (ptr prev) xs)
    (noL : prev.getD root∉xs.map Cell.addr) (noR : after.getD root∉xs.map Cell.addr)
    (lh : prev.getD root ∈ h.keys) (rh : after.getD root ∈ h.keys) :
    Links (linked k root prev after xs) 1 (xs.map Cell.addr) (ptr after) ∧
    Links (linked k root prev after xs) 8 (xs.map Cell.addr).reverse (ptr prev) := by
  have read_ := linked_read (h:=k) root prev after xs (frame.keys ▸ lh) (frame.keys ▸ rh)
    (fun a ha => frame.keys ▸ hsrc.live _ (lastAddr_mem ha))
  have forward := chain_fields (frame.chain (by decide) hsrc)
  have back := rows_fields rows
  constructor
  · apply links_change_tail forward hsrc.nodup
    · intro a ha nlast
      have ng : a≠prev.getD root := fun eq => noL (eq ▸ ha)
      have nz : a∉lastAddr xs := by simpa only [lastAddr,List.getLast?_map] using nlast
      simp [read_,ng,nz]
    · intro a ha
      have nz : a∈lastAddr xs := by simpa only [lastAddr,List.getLast?_map] using ha
      have ng : a≠prev.getD root := fun eq => noL (eq ▸ lastAddr_mem nz)
      simp [read_,ng,nz]
  · apply back.copy
    intro a ha
    have ne : a≠after.getD root := fun eq => noR (eq ▸ List.mem_reverse.mp ha)
    simp [read_,ne]

theorem thread_links {d : Bool} {m n : Memory} {root : ℕ} {pre post fresh : List Cell} {old : Cell}
    (src : Thread m.heap root (pre++old::post))
    (packet : Chain m.heap 1 fresh) (apart : (fresh.map Cell.addr).Disjoint (root::(pre++old::post).map Cell.addr))
    (res : Result d m n root old.addr (lastAddr pre) (headAddr post) fresh) :
    Links n.heap 1 (root::(pre++fresh++post).map Cell.addr) .nil ∧
    Links n.heap 8 (root::((pre++fresh++post).map Cell.addr).reverse) .nil := by
  let P := pre.map Cell.addr
  let Q := post.map Cell.addr
  let F := fresh.map Cell.addr
  let l := lastAddr pre
  let r := headAddr post
  have prior : ((root::P)++old.addr::Q).Nodup := by simpa [P,Q] using src.unique
  have priorR : ((root::Q.reverse)++old.addr::P.reverse).Nodup := by
    have n := List.nodup_cons.mp src.unique
    apply List.nodup_cons.mpr
    constructor
    · simpa [P,Q,or_assoc,or_comm,or_left_comm] using n.1
    · simpa [P,Q,List.reverse_append,List.append_assoc] using (List.nodup_reverse.mpr n.2)
  have present (a : ℕ) (h : a∈(root::P)++Q) : a∈root::(pre++old::post).map Cell.addr := by
    simp only [P,Q,List.mem_append,List.mem_cons,List.map_append,List.map_cons] at h ⊢; tauto
  have smaller (a : ℕ) (h : a∈(root::Q.reverse)++P.reverse) : a∈(root::P)++Q := by
    simp only [List.mem_append,List.mem_cons,List.mem_reverse] at h ⊢; tauto
  have rootLive : root∈m.heap.keys := by
    obtain ⟨_,lk,_⟩ := fetch src.forward.1
    exact Finmap.mem_of_lookup_eq_some lk
  have live (a : ℕ) (h : a∈root::(pre++old::post).map Cell.addr) : a∈m.heap.keys :=
    (List.mem_cons.mp h).elim (fun eq => eq ▸ rootLive) (src.cells.live a)
  have lin : l.getD root∈(root::P)++Q := by
    apply List.mem_append_left; cases eq : lastAddr pre with
    | none => simp [l,eq]
    | some a => simpa [l,eq,P] using (List.mem_cons_of_mem root (lastAddr_mem eq))
  have rin : r.getD root∈(root::P)++Q := by
    cases post with
    | nil => simp [r,headAddr]
    | cons q qs => exact List.mem_append_right _ List.mem_cons_self
  have no (a : ℕ) (ha : a∈(root::P)++Q) : a∉F := fun h => apart h (present a ha)
  obtain ⟨k,frame,rows,eq⟩ := res.written
  have read_ := linked_read (h:=k) root l r fresh (frame.keys ▸ live _ (present _ lin))
    (frame.keys ▸ live _ (present _ rin)) (fun i hi => frame.keys ▸ packet.live _ (lastAddr_mem hi))
  have freshLinks := fresh_links packet frame rows (no _ lin) (no _ rin) (live _ (present _ lin)) (live _ (present _ rin))
  constructor
  · simp only [List.map_append]
    change Links n.heap 1 ((root::P)++F++Q) .nil
    have oldF : Links m.heap 1 ((root::P)++old.addr::Q) .nil := by simpa [P,Q] using src.forward
    apply replace_links 1 root old.addr P Q F oldF prior
    · intro a ha diff
      have ne : a≠l.getD root := by simpa only [l,lastAddr,P,List.getLast?_map] using diff
      have nlast : a∉lastAddr fresh := fun h => no _ ha (lastAddr_mem h)
      rw [eq,read_]
      simpa only [ne,nlast,false_and,ite_false,reduceCtorEq,Fin.isValue,show (1:Fin 9)≠8 by decide,and_false] using
        frame.field a 1 (.inl (no _ ha))
    · rw [eq,read_,lastWord_head,nextAt_head]
      simp [l,r,lastAddr,P,List.getLast?_map]
    · rw [eq,lastWord_head]
      exact freshLinks.1
  · have oldR : Links m.heap 8 ((root::Q.reverse)++old.addr::P.reverse) .nil := by
      simpa [P,Q,List.reverse_append,List.append_assoc] using src.backward
    suffices post_ : Links n.heap 8 ((root::Q.reverse)++F.reverse++P.reverse) .nil by
      simpa [Q,F,P,List.reverse_append,List.append_assoc] using post_
    apply replace_links 8 root old.addr Q.reverse P.reverse F.reverse oldR priorR
    · intro a mem diff
      have ha := smaller _ mem
      have ne : a≠r.getD root := by simpa only [r,Q,last_head] using diff
      rw [eq,read_]
      simpa [ne] using frame.field a 8 (.inl (no _ ha))
    · rw [eq,read_,reverseLast,nextAt_rev]
      simp [Q,headAddr,r,l]
    · rw [eq,reverseLast]
      exact freshLinks.2

end DCH.Merger.Physical.SourceSplice
