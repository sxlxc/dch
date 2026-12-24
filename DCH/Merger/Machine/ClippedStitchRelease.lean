module

public import DCH.Merger.Machine.ClippedJoinedChain
public import DCH.Merger.Machine.ClippedSampleRelease
import Mathlib.Tactic

/-! Release both sample streams after installing the new middle.
All second-scan addresses dropped by the strict hull scan are freed.
The first sample stream is then reclaimed in full. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Capture

theorem SampleRows.links {h rows} (stored : SampleRows h rows) : Links h 7 (rows.map Prod.fst) .nil := by
  induction rows with
  | nil => trivial
  | cons p ps ih =>
    exact ⟨by cases ps <;> exact stored.2.1,ih stored.2.2⟩

theorem next_sample (xs : List HullScan.Row) : nextAt (xs.map Prod.fst) .nil=sampleHead xs := by cases xs <;> rfl

private theorem same_sample {h k i p} (s : Sample h i p) (eq : ∀f,read k i f=read h i f) : Sample k i p := by
  obtain ⟨v,pt,x,y,d⟩ := s
  exact ⟨v,pt,(eq _).trans x,(eq _).trans y,(eq _).trans d⟩

theorem JoinedChain.copy {s t : Mem} {base l c r loc} (built : JoinedChain s base l c r loc)
    (frame : ∀i∈l.reverse.map loc++built.middle.map Prod.fst++r.map loc,∀f,read t.heap i f=read s.heap i f) :
    ∃out : JoinedChain t base l c r loc,out.middle=built.middle := by
  let ids := l.reverse.map loc++built.middle.map Prod.fst++r.map loc
  refine ⟨⟨built.middle,built.values,built.private_,fun q qm => same_sample (built.samples q qm)
    (frame _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem qm)))),?_,built.unique,
      ⟨built.threads.forward.copy (fun i m => frame i m 6),built.threads.backward.copy (fun i m => frame i (List.mem_reverse.mp m) 1)⟩⟩,rfl⟩
  intro p pm
  apply same_sample (built.exterior p pm)
  apply frame;rcases List.mem_append.mp pm with left|right
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_reverse.mpr left)))
  · exact List.mem_append_right _ (List.mem_map_of_mem right)

theorem erase_read {h : Storage} {dead : List ℕ} {i : ℕ} (ne : i∉dead) (f : Fin 9) :
    read (eraseAll h dead) i f=read h i f := by simp [FingerTree.Code.read,eraseAll_lookup,ne]

private theorem outside_tip {raw : List ℕ} {l : List ℕ} (sep : ∀i∈raw,i∉l) :
    ∀i∈raw,Word.ptr i≠name l.head? := by
  intro i m
  cases l with
  | nil => exact Word.noConfusion
  | cons k ks =>
    intro eq
    exact sep i m ((Word.ptr.inj eq) ▸ List.mem_cons_self)

theorem reclaim_stitch (s t : Mem) {base points l c r loc} (sc : ScannedStitch s base points) (trim : Trimmed sc.result l c r)
    (built : JoinedChain t base l c r loc) (middle : built.middle=trim.middle) (old : ∀p∈l++r,loc p∈base)
    (heap : t.heap=applyEdits s.heap (stitch (l.map loc).head? (r.map loc).head? (trim.middle.map Prod.fst)))
    (tip : t.reg 164=name ((trim.middle.map Prod.fst).getLast?.or (l.map loc).head?))
    (head : t.reg 149=sampleHead sc.inputs) (nil_ : t.reg 5=.nil) (zero : t.reg 19=.scalar 0) :
    let raw := sc.inputs.map Prod.fst
    let kept := (trim.middle.map Prod.fst).reverse
    let dead := garbage raw kept
    ∃u,(reclaim 149 true).Runs t u ((reclaimStart 149 true).cost+1+reclaimCost raw.length) t.size ∧
      u.heap=eraseAll t.heap dead ∧ (∃chain : JoinedChain u base l c r loc,chain.middle=trim.middle) ∧
      (∀i∈dead,i∉base) ∧ ∀j : Reg,j.val<160 → u.reg j=t.reg j := by
  let L := l.map loc
  let M := trim.middle.map Prod.fst
  let R := r.map loc
  let raw := sc.inputs.map Prod.fst
  have sub : trim.middle.Sublist sc.result := by
    conv => rhs; rw [trim.split]
    exact (List.sublist_append_right trim.leftClone.toList trim.middle).trans (List.sublist_append_left _ trim.rightClone.toList)
  have ordered : M.reverse.Sublist raw := by
    simpa only [M,raw,List.map_reverse,List.reverse_reverse] using ((sub.trans sc.ordered).map Prod.fst).reverse
  have back := built.threads.backward
  rw [middle,List.reverse_append,List.reverse_append,List.map_reverse,List.reverse_reverse,links_append,links_append] at back
  have bound : nextAt L .nil=name L.head? := by cases L <;> rfl
  have path : Links t.heap 1 M.reverse (name L.head?) := bound ▸ back.2.1
  have top : nextAt M.reverse (name L.head?)=name (M.getLast?.or L.head?) := by rw [nextAt_name,List.head?_reverse]
  have oldAddr (i : ℕ) (m : i∈L++R) : i∈base := by
    obtain ⟨p,pm,rfl⟩ := List.mem_map.mp (show i∈(l++r).map loc by simpa [L,R] using m)
    exact old p pm
  have sep (i : ℕ) (m : i∈raw) : i∉L := fun hit => sc.separate i m (oldAddr i (List.mem_append_left _ hit))
  have chain : Links t.heap 7 raw .nil := sc.inputList.links.copy (fun i _ => heap ▸ stitch_frame _ _ _ _ i 7 (by intro e;contradiction) (by intro e;contradiction) (by intro e;contradiction))
  obtain ⟨u,exec,new_,_,ports⟩ := reclaim_rows t 149 true raw M.reverse (name L.head?) ordered chain path sc.unique (outside_tip sep)
    (head.trans (next_sample _).symm) (top ▸ tip) nil_ zero
  have freed (i : ℕ) (m : i∈garbage raw M.reverse) : i∈raw ∧ i∉M := by simpa only [garbage,List.mem_filter,decide_eq_true_eq,List.mem_reverse] using m
  have frame (i : ℕ) (mem : i∈l.reverse.map loc++built.middle.map Prod.fst++r.map loc) (f : Fin 9) : read u.heap i f=read t.heap i f := by
    rw [new_]
    apply erase_read;intro bad
    obtain ⟨cell,unused⟩ := freed i bad
    rw [middle,List.map_reverse] at mem
    rcases List.mem_append.mp mem with left|right
    · rcases List.mem_append.mp left with x|x
      · exact sep i cell (List.mem_reverse.mp x)
      · exact unused x
    · exact sc.separate i cell (oldAddr _ (List.mem_append_right _ right))
  obtain ⟨out,id⟩ := built.copy frame
  exact ⟨u,exec,new_,⟨out,id.trans middle⟩,fun i m => sc.separate i (freed i m).1,ports⟩

end DCH.Merger.Physical.PaperReplace.ClippedLookup
