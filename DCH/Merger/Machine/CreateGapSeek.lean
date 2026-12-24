module

public import DCH.Merger.Machine.BridgeGapAtlas
public import DCH.Merger.Machine.BridgeInitial

/-! Locate the unique separated-domain bridge in the public list that
creation just emitted. The walk stops at the first non-null incoming
pointer and returns both actual public handle addresses. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.GapCreate
open PointerMachine FingerTree.Code SourceSplice BridgeCode Overlay Capture
open scoped Classical

def sample : Code := .seq (load 36 5 44) (.branch (.equal 44 5) (set 37 1) (set 37 0))
def step : Code := .seq (load 36 6 36) sample
def walk : Routine R F := .repeatWhile (.less 19 37) 5 (step.code 5)
def seek : Routine R F := .seq 5 (sample.code 5) walk

private theorem sample_word (s : Mem) (at_ : s.reg 36=.ptr i) (rd : read s.heap i 5=some w) (nil_ : s.reg 5=.nil) :
    sample.exec s=some ((s.put 44 w).put 37 (.scalar (if w=.nil then 1 else 0))) := by
  let u := s.put 44 w
  have get : (load 36 5 44 : Code).exec s=some u := read_exec at_ rd
  by_cases n : w=.nil <;> simp [sample,Script.exec,get,Comparison.target,u,Store.put,Function.update,nil_,n,BridgeCode.set,assign,Atom.exec,Assignment.eval]

private theorem walk_before (s : Mem) (loc : Point→ℕ) (pre post : List Point) (e : Point×Point)
    (nulls : ∀q∈pre,read s.heap (loc q) 5=some .nil) (bound : read s.heap (loc e.2) 5=some (.ptr (loc e.1)))
    (links : Links s.heap 6 ((pre++e.2::post).map loc) .nil) (ptr : s.reg 36=nextAt ((pre++e.2::post).map loc) .nil)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (word : s.reg 44=(if pre=[] then .ptr (loc e.1) else .nil)) (busy : s.reg 37=.scalar (if pre=[] then 0 else 1)) :
    ∃t,walk.Runs s t (pre.length*(step.cost+2)+1) s.size ∧ t.heap=s.heap ∧
      t.reg 36=.ptr (loc e.2) ∧ t.reg 44=.ptr (loc e.1) ∧ ∀i : Reg,i∉[36,37,44] → t.reg i=s.reg i := by
  induction pre generalizing s with
  | nil =>
    have stop : (Comparison.less 19 37).target s=some false := by simp [Comparison.target,zero,busy]
    exact ⟨s,by simpa [walk] using (Routine.while_done (reg:=5) (body:=step.code 5) stop),rfl,ptr,by simpa using word,fun _ _ => rfl⟩
  | cons q qs ih =>
    have go : (Comparison.less 19 37).target s=some true := by simp [Comparison.target,zero,busy]
    let n := nextAt ((qs++e.2::post).map loc) .nil
    let v := s.put 36 n
    let w : Word := if qs=[] then .ptr (loc e.1) else .nil
    let t := (v.put 44 w).put 37 (.scalar (if w=.nil then 1 else 0))
    have first : (load 36 6 36 : Code).exec s=some v := read_exec ptr links.1
    have sample_ : sample.exec v=some t := by
      cases qs with
      | nil => exact sample_word v rfl bound nil_
      | cons x xs => exact sample_word v rfl (nulls x (by simp)) nil_
    have action : step.exec s=some t := by simp [step,Script.exec,first,sample_]
    have frame_ (i : Reg) (safe : i∉[36,37,44]) : t.reg i=s.reg i := by
      simp only [List.mem_cons,not_or] at safe;simp [t,v,Store.put,safe]
    obtain ⟨u,rest,hu,ret,seen,keep⟩ := ih t (fun a m => nulls a (.tail _ m)) bound links.2
      (by simp [t,v,Store.put,n]) ((frame_ 5 (by decide)).trans nil_) ((frame_ 19 (by decide)).trans zero)
      (by simp [t,w,Store.put]) (by by_cases h : qs=[] <;> simp [t,w,h,Store.put])
    have joined := Routine.while_step go (Script.sound _ 5 action).1 rest
    exact ⟨u,joined.mono (by simp [Nat.add_mul];omega) (by change max (max s.size s.size) (max s.size s.size)≤s.size;simp),hu,ret,seen,fun i hi => (keep _ hi).trans (frame_ _ hi)⟩

private theorem mixed_of_incoming {I : Inputs} {q p : Point} (ex : exclusive I)
    (adj : Adjacent (upperVertices I.points) p q) (other : p∉I.side (chooseSide I q)) : Mixed I.left.toFinset I.right.toFinset p q := by
  have l := Finset.mem_union.mp (upperVertices_subset _ adj.1)
  have r := Finset.mem_union.mp (upperVertices_subset _ adj.2.1)
  by_cases left : q∈I.left
  · have no : p∉I.left := by simpa [chooseSide,left,Inputs.side] using other
    exact .inr ⟨l.resolve_left (fun m => no (List.mem_toFinset.mp m)),fun m => no (List.mem_toFinset.mp m),List.mem_toFinset.mpr left,Finset.disjoint_left.mp ex (List.mem_toFinset.mpr left)⟩
  · have no : p∉I.right := by simpa [chooseSide,left,Inputs.side] using other
    exact .inl ⟨l.resolve_right (fun m => no (List.mem_toFinset.mp m)),fun m => no (List.mem_toFinset.mp m),r.resolve_left (fun m => left (List.mem_toFinset.mp m)),fun m => left (List.mem_toFinset.mp m)⟩

theorem seek_run (s : Mem) (I : Inputs) (ok : I.Legal) (gp : GeneralPosition I.points) (ex : exclusive I)
    (loc : Point→ℕ) (e : Point×Point) (gap : gapPartner I e) (incoming : Incoming s.heap I loc)
    (links : Links s.heap 6 (I.visible.map loc) .nil) (head_ : s.reg 36=nextAt (I.visible.map loc) .nil)
    (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃t,seek.Runs s t (sample.cost+2+I.visible.length*(step.cost+2)) s.size ∧ t.heap=s.heap ∧
      t.reg 36=.ptr (loc e.2) ∧ t.reg 44=.ptr (loc e.1) ∧ ∀i : Reg,i∉[36,37,44] → t.reg i=s.reg i := by
  have m := mem_upperChain.mpr gap.1.2.1
  obtain ⟨pre,post,cut⟩ := List.append_of_mem (show e.2∈I.visible from m)
  have unique : I.visible.Nodup := (upperChain_increasing I.points).imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  have away (q) (mq : q∈pre) : q≠e.2 := (List.nodup_append.mp (cut ▸ unique)).2.2 q mq e.2 List.mem_cons_self
  have missing (q) (mq : q∈pre) : read s.heap (loc q) 5=some .nil := by
    obtain ⟨b,rd,yes⟩ := incoming q (cut ▸ List.mem_append_left _ mq)
    cases b with
    | none => exact rd
    | some z =>
      obtain ⟨adj,other⟩ := (yes z).mp rfl
      have prior := gap_old_or_event ok gp ex (e:=(z,q)) adj (mixed_of_incoming ex adj other) (gap_no_events ok gp ex gap)
      exact (away q mq (congrArg Prod.snd (gap_partner_unique prior gap))).elim
  have cross : e.1∉I.side (chooseSide I e.2) := by
    rcases gap.2.1 with forward|back
    · have no : e.2∉I.left := fun m => forward.2.2.2 (List.mem_toFinset.mpr m)
      simpa [chooseSide,no,Inputs.side] using forward.2.1
    · have yes := List.mem_toFinset.mp back.2.2.1
      simpa [chooseSide,yes,Inputs.side] using back.2.1
  obtain ⟨prior,rd,yes⟩ := incoming e.2 m
  rw [(yes e.1).mpr ⟨gap.1,cross⟩] at rd
  let w : Word := if pre=[] then .ptr (loc e.1) else .nil
  let u := (s.put 44 w).put 37 (.scalar (if w=.nil then 1 else 0))
  have first : sample.exec s=some u := by
    cases pre with
    | nil => exact sample_word s (by simpa [cut,nextAt] using head_) rd nil_
    | cons q qs => exact sample_word s (by simpa [cut,nextAt] using head_) (missing q List.mem_cons_self) nil_
  obtain ⟨t,rest,heap,ret,seen,keep⟩ := walk_before u loc pre post e missing rd (cut ▸ links)
    (by simpa [u,Store.put,←cut] using head_) nil_ zero (by simp [u,w,Store.put]) (by by_cases h : pre=[] <;> simp [u,w,Store.put,h])
  have joined := Routine.seq_runs 5 (Script.sound _ 5 first).1 rest
  have count : pre.length≤I.visible.length := by simp [cut]
  exact ⟨t,joined.mono (by have limit := Nat.mul_le_mul_right (step.cost+2) count;omega) (by simp [u,Store.size,Store.put]),heap,ret,seen,by
    intro i hi;simp only [List.mem_cons,not_or] at hi;rw [keep i (by simp [hi])];simp [u,Store.put,hi]⟩

end DCH.Merger.Physical.PaperReplace.GapCreate
