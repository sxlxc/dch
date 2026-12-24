module

public import DCH.Merger.Machine.LostEqualityDraft

/-! As each phase site closes, push its incoming edge information
onto the guard of its right end. This uses no auxiliary heap cells.
The directional links in field three and directory in eight survive. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open scoped Classical
variable {h k : Storage} {P : Set ℕ} {pub : Point→EndRow} {owner : SiteKey→ℕ}
  {ds : List Draft} {d : Draft} {xs : List SiteRow} {rs : Stamps} {stop : Word}

def pushGuard : Code := .seq (putField 72 6 70) <| .seq (putField 72 1 80) <|
  .seq (putField 72 2 71) <| .seq (putField 72 4 73) (assign (.copy 72 80))

theorem Pending.kept {i} (old : Pending h owner pub ds) (off : ∀d∈ds,owner d.key≠i)
    (frame : ∀j,j≠i → ∀f,read k j f=read h j f) : Pending k owner pub ds := by
  induction ds with
  | nil => trivial
  | cons d ds ih =>
    have same := frame (owner d.key) (off _ List.mem_cons_self)
    exact ⟨⟨(same 6).trans old.1.first,(same 1).trans old.1.prev,(same 2).trans old.1.last,
      (same 4).trans old.1.tag⟩,ih old.2 (fun _ m => off _ (.tail _ m))⟩

theorem push_guard (s : Mem) (d : Draft) (old : Pending s.heap owner pub ds)
    (bound : owner d.key∈s.heap.keys) (off : ∀a∈ds,owner a.key≠owner d.key)
    (first : s.reg 70=d.left) (last : s.reg 71=d.right) (guard : s.reg 72=.ptr (owner d.key))
    (tag : s.reg 73=crossingWord pub d.key) (top : s.reg 80=guardHead owner ds) :
    ∃t : Mem,(pushGuard.code 5).Runs s t 9 s.size ∧ Pending t.heap owner pub (d::ds) ∧
      t.reg 80=guardHead owner (d::ds) ∧ t.heap.keys=s.heap.keys ∧
      (∀j f,j≠owner d.key ∨ f∉[6,1,2,4] → read t.heap j f=read s.heap j f) ∧
      ∀j : Reg,j≠80 → t.reg j=s.reg j := by
  let j := owner d.key
  let a : Mem := {s with heap:=setField s.heap j 6 (s.reg 70)}
  let b : Mem := {s with heap:=setField a.heap j 1 (s.reg 80)}
  let c : Mem := {s with heap:=setField b.heap j 2 (s.reg 71)}
  let u : Mem := {s with heap:=setField c.heap j 4 (s.reg 73)}
  let t := u.put 80 (s.reg 72)
  have ma : j∈a.heap.keys := by simpa only [a,set_keys] using bound
  have mb : j∈b.heap.keys := by simpa only [b,set_keys] using ma
  have mc : j∈c.heap.keys := by simpa only [c,set_keys] using mb
  have ea : (putField 72 6 70).exec s=some a := putField_exec guard bound
  have eb : (putField 72 1 80).exec a=some b := putField_exec (s:=a) guard ma
  have ec : (putField 72 2 71).exec b=some c := putField_exec (s:=b) guard mb
  have eu : (putField 72 4 73).exec c=some u := putField_exec (s:=c) guard mc
  have move : (assign (.copy 72 80)).exec u=some t := rfl
  have step : pushGuard.exec s=some t := by simp only [pushGuard,Script.exec,ea,eb,ec,eu,move,Option.bind_some]
  have frame (i f) (away : i≠j ∨ f∉[6,1,2,4]) : read t.heap i f=read s.heap i f := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at away
    exact (read_set_other _ _ _ _ _ _ (away.imp_right (fun n => n.2.2.2))).trans
      ((read_set_other _ _ _ _ _ _ (away.imp_right (fun n => n.2.2.1))).trans
        ((read_set_other _ _ _ _ _ _ (away.imp_right (fun n => n.2.1))).trans
          (read_set_other _ _ _ _ _ _ (away.imp_right And.left))))
  have ms : j∈s.heap.keys := bound
  refine ⟨t,(pushGuard.sound 5 step).1,⟨⟨?_,?_,?_,?_⟩,old.kept off (fun i ne f => frame i f (.inl ne))⟩,
    guard,by simp [t,Store.put,u,c,b,a,set_keys],frame,fun i ne => Function.update_of_ne ne ..⟩
  · change read u.heap j 6=_
    simp [u,set_read mc]
    simp [c,set_read mb]
    simp [b,set_read ma]
    simp [a,set_read ms,first]
  · change read u.heap j 1=_
    simp [u,set_read mc]
    simp [c,set_read mb]
    simp [b,set_read ma,top]
  · change read u.heap j 2=_
    simp [u,set_read mc]
    simp [c,set_read mb,last]
  · change read u.heap j 4=_
    simp [u,c,set_read mc,tag]

end DCH.Merger.Physical.PaperReplace.EqualityIndex
