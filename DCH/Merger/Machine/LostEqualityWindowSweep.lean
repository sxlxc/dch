module

public import DCH.Merger.Machine.LostEqualityProjection

/-! Bounded traversal of an in-place historical site window. The first
record of the untouched suffix is a physical stop pointer. The loop
does not open or detach any record in that suffix. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice BridgeCode
open scoped Classical

def headTo (stop : Word) : List SiteRow→Word | []=>stop | z::_=>.ptr z.addr

def Segment (h : Storage) (stop : Word) : List SiteRow→Prop
  | []=>True
  | z::zs=>z.Stored h (headTo stop zs) ∧ .ptr z.addr≠stop ∧ Segment h stop zs

theorem Segment.framed {h k stop xs P} (st : Segment h stop xs) (fr : Frame P h k)
    (private_ : ∀z∈xs,z.Private P) : Segment k stop xs := by
  induction xs with
  | nil => trivial
  | cons z zs ih => exact ⟨fr.row (private_ _ List.mem_cons_self) st.1,st.2.1,ih st.2.2 (fun v m => private_ v (.tail _ m))⟩

theorem segment_of_stream (h : Storage) (before inside after_ : List SiteRow)
    (all_ : Stream h (before++inside++after_)) (nd : ((before++inside++after_).map SiteRow.addr).Nodup) :
    Segment h (rowHead after_) inside := by
  induction before with
  | cons u us ih => exact ih all_.2 (List.nodup_cons.mp nd).2
  | nil =>
    induction inside with
    | nil => trivial
    | cons v vs ih =>
      have next : rowHead (vs++after_)=headTo (rowHead after_) vs := by cases vs <;> rfl
      refine ⟨next ▸ all_.1,?_,ih all_.2 (List.nodup_cons.mp nd).2⟩
      cases after_ with
      | nil => simp [rowHead,name]
      | cons t ts =>
        have absent := (List.nodup_cons.mp nd).1
        intro eq;exact absent (Word.ptr.inj eq ▸ List.mem_map_of_mem (f:=SiteRow.addr) (List.mem_append_right vs (List.mem_cons_self (a:=t) (l:=ts))))

def windowCheck : Code := .branch (.equal 52 55) (set 53 0) (set 53 1)
def windowNext : Code := .seq (load 52 1 52) windowCheck
def windowStep (side retire : Bool) := Routine.seq 5 (visit side retire) (windowNext.code 5)
def windowLoop (side retire : Bool) := Routine.repeatWhile go 5 (windowStep side retire)
def windowSweep (side retire : Bool) := Routine.seq 5 (windowCheck.code 5) (windowLoop side retire)

private theorem checkedWindow (s : Mem) : windowCheck.exec s=some (s.put 53 (.scalar (if s.reg 52=s.reg 55 then 0 else 1))) := by
  by_cases h : s.reg 52=s.reg 55 <;> simp [windowCheck,Script.exec,Comparison.target,h,BridgeCode.set,assign,Atom.exec,Assignment.eval]

def preserved (i : Reg) := safe i ∧ i≠52 ∧ i≠53

theorem window_loop (s : Mem) (side retire : Bool) (xs : List SiteRow) (stop : Word) (P : Set ℕ) (loc room : Point→ℕ)
    (st : Segment s.heap stop xs) (private_ : ∀q,room q∈P) (public_ : ∀q,loc q∉P)
    (rows : ∀v∈xs,v.Private P ∧ contents s.heap loc room v) (cur : s.reg 52=headTo stop xs)
    (nil_ : s.reg 44=.nil) (zero : s.reg 54=.scalar 0) (end_ : s.reg 55=stop)
    (f : s.reg 53=.scalar (if s.reg 52=s.reg 55 then 0 else 1)) :
    ∃t,(windowLoop side retire).Runs s t (63*xs.length+1) s.size ∧ t.heap=patch room side retire xs s.heap ∧
      Frame P s.heap t.heap ∧ ∀i,preserved i → t.reg i=s.reg i := by
  induction xs generalizing s with
  | nil =>
    have done_ : go.target s=some false := by simp [go,Comparison.target,zero,f,cur,end_,headTo]
    exact ⟨s,Routine.while_done done_,rfl,Frame.ident _ _,fun _ _ => rfl⟩
  | cons v vs ih =>
    have pos : s.reg 52=.ptr v.addr := cur
    have go_ : go.target s=some true := by norm_num [go,Comparison.target,zero,f,pos,end_,st.2.1]
    obtain ⟨u,act,heap,fr,hold⟩ := visit_runs s side retire st.1 (rows _ List.mem_cons_self).1
      (rows _ List.mem_cons_self).2 private_ public_ pos nil_
    have hd := (hold 52 (by unfold safe;decide)).trans pos
    let k := u.put 52 (headTo stop vs)
    let t := k.put 53 (.scalar (if k.reg 52=k.reg 55 then 0 else 1))
    have adv : (load 52 1 52 : Code).exec u=some k := read_exec hd ((fr.keep _ 1 (.inr (.inl (by decide)))).trans st.1.1)
    have walk : windowNext.exec u=some t := by simp only [windowNext,Script.exec,adv,Option.bind_some,checkedWindow];rfl
    have trace := Routine.seq_runs 5 act (windowNext.sound 5 walk).1
    have tail : Segment t.heap stop vs := st.2.2.framed fr (fun v m => (rows v (.tail _ m)).1)
    have kept (i) (safe_ : preserved i) : t.reg i=s.reg i := by
      simp only [preserved] at safe_
      rw [show t.reg i=u.reg i by simp [t,k,Store.put,safe_.2.1,safe_.2.2]];exact hold i safe_.1
    obtain ⟨z,rest,hz,fz,regs⟩ := ih t tail (fun i m => by
      obtain ⟨off,route⟩ := rows i (.tail _ m)
      exact ⟨off,fun a b hab e he ab h => ⟨fr.route (public_ _) (route a b hab e he ab h).1,fr.route (public_ _) (route a b hab e he ab h).2⟩⟩)
      rfl ((kept 44 (by unfold preserved safe;decide)).trans nil_) ((kept 54 (by unfold preserved safe;decide)).trans zero)
      ((kept 55 (by unfold preserved safe;decide)).trans end_) rfl
    have sz : u.size=s.size := congrArg Finset.card fr.keys
    exact ⟨z,(Routine.while_step (reg:=5) go_ trace rest).mono (by change 56+1+4+2+(63*vs.length+1)≤63*(vs.length+1)+1;omega)
      (by change max (max s.size (max s.size u.size)) (max u.size u.size)≤_;rw [sz];simp),
      (show z.heap=patch room side retire vs (paintSite s.heap room side retire v) from heap ▸ hz),fr.then_ fz,fun i hi => (regs i hi).trans (kept i hi)⟩

theorem window_runs (s : Mem) (side retire : Bool) (xs : List SiteRow) (stop : Word) (P : Set ℕ) (loc room : Point→ℕ)
    (st : Segment s.heap stop xs) (private_ : ∀q,room q∈P) (public_ : ∀q,loc q∉P)
    (rows : ∀v∈xs,v.Private P ∧ contents s.heap loc room v) (cur : s.reg 52=headTo stop xs)
    (nil_ : s.reg 44=.nil) (zero : s.reg 54=.scalar 0) (end_ : s.reg 55=stop) :
    ∃t,(windowSweep side retire).Runs s t (63*xs.length+4) s.size ∧ t.heap=patch room side retire xs s.heap ∧
      Frame P s.heap t.heap ∧ ∀i,preserved i → t.reg i=s.reg i := by
  let u := s.put 53 (.scalar (if s.reg 52=s.reg 55 then 0 else 1))
  obtain ⟨t,walk,h,f,ret⟩ := window_loop u side retire xs stop P loc room st private_ public_ rows cur nil_ zero end_ rfl
  exact ⟨t,(Routine.seq_runs 5 (windowCheck.sound 5 (checkedWindow s)).1 walk).mono (by change 2+1+(63*xs.length+1)≤_;omega)
    (by change max s.size s.size≤s.size;simp),h,f,fun i hi => (ret i hi).trans (Function.update_of_ne hi.2.2 ..)⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
