module

public import DCH.Merger.Machine.BridgeMembership

/-! One constant-work step initializes the partner field of the
current public handle and advances along its new successor link. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

def markStep : Code := .seq lookupPartner (.seq (putField 0 5 35)
  (.seq (assign (.copy 0 33)) (.seq (load 0 6 0) checkEnd)))

def marks (I : Inputs) (loc : Point→ℕ) : Option Point→List Point→List Edit
  | _,[] => []
  | prev,q::qs => ⟨some (loc q),5,Publish.encode loc (mixed I prev q)⟩::marks I loc (some q) qs

theorem mark_field {I loc prev xs e} (in_ : e∈marks I loc prev xs) : e.field=5 := by
  induction xs generalizing prev with
  | nil => contradiction
  | cons p ps ih =>
    rcases List.mem_cons.mp in_ with rfl|m
    · rfl
    · exact ih m

theorem mark_owner {I loc prev xs e} (in_ : e∈marks I loc prev xs) : ∃ q∈xs,e.addr=some (loc q) := by
  induction xs generalizing prev with
  | nil => contradiction
  | cons p ps ih =>
    rcases List.mem_cons.mp in_ with rfl|m
    · exact ⟨p,List.mem_cons_self,rfl⟩
    · obtain ⟨q,hq,eq⟩ := ih m;exact ⟨q,List.mem_cons_of_mem _ hq,eq⟩

theorem mark_frame (h : Storage) (I : Inputs) (loc : Point→ℕ) (prev xs a f) (safe : a∉xs.map loc ∨ f≠5) :
    read (applyEdits h (marks I loc prev xs)) a f=read h a f := by
  apply edit_frame
  intro e he
  obtain ⟨q,hq,eq⟩ := mark_owner he
  rw [mark_field he,eq]
  exact safe.imp_left (fun no mem => no (Option.mem_some_iff.mp mem ▸ List.mem_map_of_mem hq))

theorem mark_lookup {h : Storage} {I loc prev xs} (distinct : (xs.map loc).Nodup)
    (live : ∀ a∈xs,loc a∈h.keys) {pre q post} (eq : xs=pre++q::post) :
    read (applyEdits h (marks I loc prev xs)) (loc q) 5=some (Publish.encode loc (mixed I (pre.getLast?.or prev) q)) := by
  induction pre generalizing h prev xs with
  | nil =>
    subst xs
    have nd := (List.nodup_cons.mp distinct).1
    let k := setField h (loc q) 5 (Publish.encode loc (mixed I prev q))
    change read (applyEdits k (marks I loc (some q) post)) (loc q) 5=_
    rw [mark_frame k _ _ _ _ _ _ (.inl nd)]
    simp [k,set_read (live q List.mem_cons_self)]
  | cons p pre ih =>
    subst xs
    let k := setField h (loc p) 5 (Publish.encode loc (mixed I prev p))
    have last_ : (p::pre).getLast?.or prev=pre.getLast?.or (some p) := by
      cases pre with
      | nil => rfl
      | cons w ws => simp [List.getLast?_eq_some_getLast]
    rw [last_]
    exact ih (h:=k) (List.nodup_cons.mp distinct).2 (fun a ha => by simpa [k,set_keys] using live a (List.mem_cons_of_mem p ha)) rfl

theorem marks_incoming {h : Storage} {I loc} (nd : (I.visible.map loc).Nodup) (live : ∀ a∈I.visible,loc a∈h.keys) :
    Incoming (applyEdits h (marks I loc none I.visible)) I loc := by
  intro q hq
  obtain ⟨pre,post,cut⟩ := List.append_of_mem hq
  have prev := Publish.previous_of_cut cut
  refine ⟨mixed I pre.getLast? q,by simpa using (mark_lookup (I:=I) (prev:=none) nd live cut),?_⟩
  intro p
  rw [mixed_iff]
  apply and_congr_left
  intro _
  exact ⟨fun eq => by rw [eq] at prev;exact prev,fun edge => Publish.previous_unique upperVertex_x_injective prev (show Publish.Previous _ q (some p) from edge)⟩

theorem markStep_exec {s : Mem} {I loc p prev} (inc : Membership s.heap I loc) (mem : p∈I.visible)
    (pm : ∀ a∈prev,a∈I.visible) (cur : s.reg 0=.ptr (loc p)) (last_ : s.reg 33=Publish.encode loc prev) (nil_ : s.reg 5=.nil)
    (live : loc p∈s.heap.keys) {next : Word} (link : read s.heap (loc p) 6=some next) :
    ∃ u,markStep.exec s=some u ∧ u.heap=setField s.heap (loc p) 5 (Publish.encode loc (mixed I prev p)) ∧
      u.reg 0=next ∧ u.reg 33=.ptr (loc p) ∧ collecting u ∧
      ∀ k : Reg,k≠0 → k≠18 → k≠33 → k≠35 → u.reg k=s.reg k := by
  let val := Publish.encode loc (mixed I prev p)
  let t := s.put 35 val
  let k := setField s.heap (loc p) 5 val
  let m : Mem := {t with heap:=k}
  let n := m.put 33 (.ptr (loc p))
  let v := n.put 0 next
  let u := v.put 18 (.scalar (if v.reg 0=v.reg 1 then 0 else 1))
  have seek := lookupPartner_exec inc mem pm cur last_ nil_
  have wr : (putField 0 5 35).exec t=some m := putField_exec (v:=35) cur live
  have cp : (assign (.copy 0 33)).exec m=some n := by simp [assign,Script.exec,Atom.exec,Assignment.eval,n,show m.reg 0=.ptr (loc p) from cur]
  have rd : (load 0 6 0).exec n=some v := read_exec (s:=n) (b:=0) cur (show read k (loc p) 6=some next by simpa [k,set_read live] using link)
  refine ⟨u,?_,rfl,rfl,rfl,?_,?_⟩
  · simp [markStep,Script.exec,show lookupPartner.exec s=some t from seek,wr,cp,rd,checked v,u]
  · simp [collecting,u,Store.put,Function.update]
  · intro i c e p_ v_;exact (Function.update_of_ne e ..).trans ((Function.update_of_ne c ..).trans ((Function.update_of_ne p_ ..).trans (Function.update_of_ne v_ ..)))

end DCH.Merger.Physical.BridgeCode
