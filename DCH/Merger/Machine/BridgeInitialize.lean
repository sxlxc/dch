module

public import DCH.Merger.Machine.BridgeInitial

/-! Both public list fields and every incoming mixed edge can be
initialized directly on the creation packet. Releasing that packet
leaves the permanent source/handle rows, with no extra allocation. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open Publish (Allocated)
open scoped Classical

def clearGuards : Code := ops [.assignment (.clear 1),.assignment (.clear 3),.assignment (.clear 5),.assignment (.constant 0 19)]
def initPublic : Routine R F := .seq 5 (clearGuards.code 5) (.seq 5 sew setIncoming)
def initCost (n : ℕ) := clearGuards.cost+1+(sewCost n+1+(enterMark.cost+1+markCost n))

theorem allocated_read {h k ids} (al : Allocated h k ids) {i f w} (rd : read h i f=some w) : read k i f=some w := by
  obtain ⟨row,lk,eq⟩ := fetch rd
  simp [FingerTree.Code.read,al.lookup lk,eq]

theorem links_lift {h k ids} (al : Allocated h k ids) {f xs w} (ls : Links h f xs w) : Links k f xs w := by
  induction xs with
  | nil => trivial
  | cons p ps ih => exact ⟨allocated_read al ls.1,ih ls.2⟩

def publicFields (h : Storage) (I : Inputs) (loc : Point→ℕ) :=
  applyEdits (applyEdits h (stitch none none (I.visible.map loc))) (marks I loc none I.visible)

theorem initialize_packet (I : Inputs) (loc : Point→ℕ) (s : Mem) (base : Storage) {P : Routine R F} {ids : List ℕ}
    (al : Allocated base s.heap ids) (packet : Nodes (interface P) s.heap (s.reg 2) ids (I.visible.map loc))
    (owns : Membership base I loc) (nd : (I.visible.map loc).Nodup) (live : ∀ q∈I.visible,loc q∈base.keys) :
    ∃ u,initPublic.Runs s u (initCost I.visible.length) s.size ∧ Allocated (publicFields base I loc) u.heap ids ∧
      Nodes (interface P) u.heap (u.reg 2) ids (I.visible.map loc) ∧
      Doubly (publicFields base I loc) (I.visible.map loc) ∧ Incoming (publicFields base I loc) I loc ∧
      ∀ q∈I.visible,read (publicFields base I loc) (loc q) 2=some (.ptr (loc q)) := by
  let t := (((s.put 1 .nil).put 3 .nil).put 5 .nil).put 19 (.scalar 0)
  have prep : clearGuards.exec s=some t := by simp [clearGuards,t,ops,Script.exec,Atom.exec,Assignment.eval]
  have ⟨first,sz⟩ := clearGuards.sound 5 prep
  let v := I.visible.map loc
  have liveV (a) (ha : a∈v) : a∈base.keys := by obtain ⟨q,m,rfl⟩ := List.mem_map.mp ha;exact live q m
  have alive : ∀ a∈(none : Option ℕ).toList++v++(none : Option ℕ).toList,a∈base.keys := by simpa using liveV
  obtain ⟨m,sew_,newBase,nodes⟩ := sew_runs (s:=t) al packet alive rfl rfl rfl rfl
  let h := applyEdits base (stitch none none v)
  have retained (i f) (f1 : f≠1) (f2 : f≠2) (f6 : f≠6) : read h i f=read base i f :=
    stitch_frame base none none v i f (fun bad => (f1 bad).elim) (fun bad => (f6 bad).elim) (fun bad => (f2 bad).elim)
  have mem : Membership m.heap I loc := by
    intro q hq d;obtain ⟨w,rd,iff⟩ := owns q hq d
    exact ⟨w,allocated_read newBase ((retained _ _ (by cases d <;> decide) (by cases d <;> decide) (by cases d <;> decide)).trans rd),iff⟩
  obtain ⟨dbl,flag⟩ := stitch_initial base v nd liveV
  have liveH (q) (hq : q∈I.visible) : loc q∈h.keys := by simpa [h] using live q hq
  obtain ⟨u,mark_,heap,_,_,out⟩ := mark_initial mem ⟨links_lift newBase dbl.forward,links_lift newBase dbl.backward⟩ nodes nd
    (fun q hq => base_live newBase (liveH q hq))
  obtain ⟨final,unchanged⟩ := mirror_list newBase (marks I loc none I.visible) (fun e he i inside => by
    obtain ⟨q,m,at_⟩ := mark_owner he;rw [at_] at inside;exact Option.mem_some_iff.mp inside ▸ liveH q m)
  have finish := Routine.seq_runs 5 first (Routine.seq_runs 5 sew_ mark_)
  refine ⟨u,finish.mono ?_ ?_,heap ▸ final,?_,?_,marks_incoming nd liveH,?_⟩
  · simp [initCost]
  · rw [sz];exact max_le le_rfl (max_le le_rfl (sz ▸ sew_.output_size))
  · rw [heap,out];exact nodes_same P nodes unchanged
  · refine ⟨dbl.forward.copy (fun _ _ => mark_frame _ _ _ _ _ _ _ (.inr (by decide))),
      dbl.backward.copy (fun _ _ => mark_frame _ _ _ _ _ _ _ (.inr (by decide)))⟩
  · intro q m;exact (mark_frame h I loc none I.visible (loc q) 2 (.inr (by decide))).trans (flag _ (List.mem_map_of_mem m))

end DCH.Merger.Physical.BridgeCode
