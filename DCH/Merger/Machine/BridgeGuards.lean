module

public import DCH.Merger.Machine.BridgeLinks

/-! The links installed on the fresh interval agree with the entire
updated public sequence. Every untouched prefix or suffix keeps its
old links. The same construction initializes a complete visible list. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

theorem Edit.read_same (h : Storage) (e : Edit) (a : ℕ) (f : Fin 9) (safe : a∉e.addr ∨ f≠e.field) :
    read (e.apply h) a f=read h a f := by
  cases e with | mk addr g w =>
    cases addr with
    | none => rfl
    | some i =>
      change read (setField h i g w) a f=_
      by_cases live : i∈h.keys
      · rw [set_read live]
        split
        · rename_i eq;exact False.elim (safe.elim (fun no => no (by simp [eq.1])) (fun no => no eq.2))
        · rfl
      · have absent := Finmap.lookup_eq_none.mpr (fun key => live (Finmap.mem_keys.mpr key))
        simp [setField,absent]

theorem edit_frame (h : Storage) {edits : List Edit} (a : ℕ) (f : Fin 9) (safe : ∀ e∈edits,a∉e.addr ∨ f≠e.field) :
    read (applyEdits h edits) a f=read h a f := by
  induction edits generalizing h with
  | nil => rfl
  | cons e es ih =>
    exact (ih (e.apply h) (fun v hv => safe v (.tail _ hv))).trans (e.read_same h a f (safe e List.mem_cons_self))

theorem stitch_frame (h : Storage) (l r : Option ℕ) (xs : List ℕ) (a : ℕ) (f : Fin 9)
    (prev : f=1 → a∉xs++r.toList) (next : f=6 → a∉l.toList++xs) (mark : f=2 → a∉xs) :
    read (applyEdits h (stitch l r xs)) a f=read h a f := by
  apply edit_frame
  induction xs generalizing l with
  | nil =>
    intro e he
    simp only [stitch,lastEdits,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl <;> simp_all <;> grind
  | cons p xs ih =>
    intro e he
    rcases List.mem_append.mp he with front|rest
    · simp only [rowEdits,List.mem_cons,List.not_mem_nil,or_false] at front
      rcases front with rfl|rfl|rfl <;> simp_all <;> grind
    · exact ih (some p) (fun eq => by have := prev eq;simp_all) (fun eq => by have := next eq;simp_all)
        (fun eq => by have := mark eq;simp_all) e rest

def Boundary (h : Storage) (l r : Option ℕ) (xs : List ℕ) : Prop :=
  Links h 6 (l.toList++xs) (name r) ∧ Links h 1 (r.toList++xs.reverse) (name l) ∧
    ∀ a∈xs,read h a 2=some (.ptr a)

theorem nextAt_name (xs : List ℕ) (r : Option ℕ) : nextAt xs (name r)=name (xs.head?.or r) := by cases xs <;> rfl

theorem stitch_boundary (h : Storage) (l r : Option ℕ) (xs : List ℕ)
    (nd : (l.toList++xs++r.toList).Nodup) (live : ∀ i∈l.toList++xs++r.toList,i∈h.keys) :
    Boundary (applyEdits h (stitch l r xs)) l r xs := by
  induction xs generalizing l h with
  | nil =>
    cases l <;> cases r <;> simp_all [Boundary,stitch,lastEdits,applyEdits,Edit.apply,name,Links,nextAt,set_read,set_keys]
  | cons q qs ih =>
    let m := applyEdits h (rowEdits l q)
    let out := applyEdits m (stitch (some q) r qs)
    have nd' : (q::qs++r.toList).Nodup := by simpa [List.append_assoc] using (List.nodup_append.mp (by simpa [List.append_assoc] using nd : (l.toList++((q::qs)++r.toList)).Nodup)).2.1
    have dis := (List.nodup_append.mp (by simpa [List.append_assoc] using nd : (l.toList++((q::qs)++r.toList)).Nodup)).2.2
    have qLive := live q (by simp)
    have curLive : ∀ a∈(some q).toList++qs++r.toList,a∈m.keys := fun a ha => by simp only [m,edits_keys];apply live;simp_all
    obtain ⟨fw,bw,marked⟩ := ih m (some q) (by simpa using nd') curLive
    have leftOut : ∀ a∈l,read out a 6=some (.ptr q) := by
      intro a ha
      have away : a∉q::qs++r.toList := fun has => dis a (Option.mem_toList.mpr ha) a (by simpa using has) rfl
      have frame := stitch_frame m (some q) r qs a 6 (by intro eq;contradiction) (fun _ => by simp_all) (by intro eq;contradiction)
      rw [frame];cases l with
      | none => contradiction
      | some i =>
        obtain rfl := Option.some.inj ha
        have lLive := live i (by simp)
        have ne : i≠q := by simp_all
        simp [m,rowEdits,applyEdits,Edit.apply,set_read,lLive,qLive,ne,set_keys]
    have back : read out q 1=some (name l) := by
      have no := (List.nodup_cons.mp nd').1
      have frame := stitch_frame m (some q) r qs q 1 (fun _ => no) (by intro eq;contradiction) (by intro eq;contradiction)
      rw [frame];cases l <;> simp [m,rowEdits,applyEdits,Edit.apply,set_read,qLive,set_keys]
    have shown : read out q 2=some (.ptr q) := by
      have no := (List.nodup_cons.mp nd').1
      have frame := stitch_frame m (some q) r qs q 2 (by intro eq;contradiction) (by intro eq;contradiction) (fun _ => by simp_all)
      rw [frame];cases l <;> simp [m,rowEdits,applyEdits,Edit.apply,set_read,qLive,set_keys]
    change Boundary (applyEdits h (rowEdits l q++stitch (some q) r qs)) l r (q::qs)
    rw [show applyEdits h (rowEdits l q++stitch (some q) r qs)=out by simp [out,m,applyEdits,List.foldl_append]]
    refine ⟨?_,?_,fun a ha => (List.mem_cons.mp ha).elim (fun eq => eq ▸ shown) (marked a)⟩
    · cases l with
      | none => exact fw
      | some a => exact ⟨leftOut a rfl,fw⟩
    · rw [List.reverse_cons,←List.append_assoc,links_append]
      exact ⟨bw,back,trivial⟩

structure Doubly (h : Storage) (xs : List ℕ) : Prop where
  forward : Links h 6 xs .nil
  backward : Links h 1 xs.reverse .nil

theorem splice_links {h k : Storage} (f : Fin 9) (pre old fresh post : List ℕ) (tail : Word)
    (was : Links h f (pre++old++post) tail)
    (little : Links k f (pre.getLast?.toList++fresh) (nextAt post tail))
    (frame : ∀ a∈pre.dropLast++post,read k a f=read h a f) : Links k f (pre++fresh++post) tail := by
  have after := (links_append (pre++old) post tail).mp was
  have last := after.2.copy (fun a ha => frame a (List.mem_append_right _ ha))
  cases pre using List.reverseRecOn with
  | nil => exact (links_append fresh post tail).mpr ⟨little,last⟩
  | append_singleton front_ edge_ =>
    have start : Links h f front_ (.ptr edge_) := by
      rw [List.append_assoc,List.append_assoc,links_append] at was
      exact was.1
    have kept := start.copy (fun a ha => frame a (List.mem_append_left _ (by simpa using ha)))
    have middle : Links k f (edge_::fresh++post) tail := (links_append (edge_::fresh) post tail).mpr ⟨by simpa using little,last⟩
    simpa only [List.append_assoc,List.singleton_append] using (links_append front_ (edge_::fresh++post) tail).mpr ⟨kept,middle⟩

end DCH.Merger.Physical.BridgeCode
