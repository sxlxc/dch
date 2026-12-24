module

public import DCH.Merger.Machine.ClippedScanPush
import Mathlib.Tactic

/-! Canonicalize the generated window by visiting its temporary rows
in decreasing column order. The temporary source field is untouched;
the materialized upper chain is linked in increasing column order. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.HullScan
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay
open scoped Classical

def roll : List Row→List Row→List Row × ℕ
  | [],old => (old,0)
  | p::ps,old =>
    let z := roll ps (pushRows p old)
    (z.1,(Scan.push p.2 (old.map Prod.snd)).2+z.2)

theorem roll_append (xs ys old : List Row) :
    roll (xs++ys) old=let a := roll xs old;let b := roll ys a.1;(b.1,a.2+b.2) := by
  induction xs generalizing old with
  | nil => simp [roll]
  | cons p ps ih => simp [roll,ih,Nat.add_assoc]

theorem roll_reverse (xs : List Row) : ((roll xs.reverse []).1.map Prod.snd,(roll xs.reverse []).2)=Scan.build (xs.map Prod.snd) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.reverse_cons,roll_append,roll,List.map_cons,Scan.build,push_points]
    rw [←ih]
    simp

theorem push_subset (p : Row) (stack : List Row) : pushRows p stack⊆p::stack := by
  dsimp only [pushRows]
  split
  · exact List.cons_subset_cons _ (prune_subset _ _)
  · intro _ m;exact .tail _ (prune_subset _ _ m)

theorem roll_subset (xs old : List Row) : (roll xs old).1⊆xs++old := by
  induction xs generalizing old with
  | nil => simp [roll]
  | cons p ps ih =>
    intro z m
    rcases List.mem_append.mp (ih _ m) with todo|was
    · exact .tail _ (List.mem_append_left _ todo)
    · rcases List.mem_cons.mp (push_subset p old was) with rfl|kept
      · exact List.mem_cons_self
      · exact List.mem_append_right _ kept

theorem prune_sublist (p : Point) (xs : List Row) : (prune p xs).1.Sublist xs := by
  induction xs with
  | nil => exact .refl _
  | cons q qs ih =>
    cases e : Scan.action p q.2 (qs.map Prod.snd) <;> simp only [prune,e]
    · exact .refl _
    · exact .cons _ ih
    · exact .refl _

theorem push_sublist (p : Row) (xs : List Row) : (pushRows p xs).Sublist (p::xs) := by
  dsimp only [pushRows]
  split
  · exact .cons_cons _ (prune_sublist ..)
  · exact .cons _ (prune_sublist ..)

theorem roll_sublist (xs old : List Row) : (roll xs old).1.Sublist (xs.reverse++old) := by
  induction xs generalizing old with
  | nil => simpa only [roll,List.reverse_nil,List.nil_append] using List.Sublist.refl old
  | cons p ps ih =>
    simpa only [roll,List.reverse_cons,List.append_assoc,List.singleton_append] using
      (ih (pushRows p old)).trans ((push_sublist p old).append_left ps.reverse)

def checkInput : Code := .branch (.equal 160 5) (set 159 0) (set 159 1)
def nextInput : Code := .seq (load 160 7 160) checkInput
def start : Code := .seq (assign (.copy 156 149)) <| .seq (assign (.copy 156 160)) <| .seq (assign (.clear 161)) checkInput
def step : Routine R F := .seq 5 push (nextInput.code 5)
def loop : Routine R F := .repeatWhile (.less 19 159) 5 step
def run : Routine R F := .seq 5 (start.code 5) loop
def scanOverhead := nextInput.cost+3

private theorem check_input (s : Mem) : checkInput.exec s=some (s.put 159 (.scalar (if s.reg 160=s.reg 5 then 0 else 1))) := by
  by_cases h : s.reg 160=s.reg 5 <;> simp [checkInput,Script.exec,Comparison.target,h,BridgeCode.set,assign,Atom.exec,Assignment.eval]

private theorem scan_loop (s : Mem) (xs old : List Row) (pending : SampleRows s.heap xs) (hull : HullRows s.heap old)
    (unique : (xs.map Prod.fst).Nodup) (apart : ∀a∈xs,a.1∉old.map Prod.fst)
    (head : s.reg 160=sampleHead xs) (top : s.reg 161=sampleHead old) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0)
    (flag : s.reg 159=.scalar (if s.reg 160=s.reg 5 then 0 else 1)) :
    ∃t,loop.Runs s t (scanOverhead*xs.length+pushUnit*(roll xs old).2+1) s.size ∧ WritesNext s.heap t.heap (xs.map Prod.fst) ∧
      t.reg 161=sampleHead (roll xs old).1 ∧ HullRows t.heap (roll xs old).1 ∧ ∀j : Reg,j.val<150 → t.reg j=s.reg j := by
  induction xs generalizing s old with
  | nil =>
    have off : (Comparison.less 19 159).target s=some false := by norm_num [Comparison.target,zero,flag,head,nil_,sampleHead,name]
    exact ⟨s,by simpa [loop,roll] using (Routine.while_done (reg:=5) (body:=step) off),.refl ..,top,hull,fun _ _ => rfl⟩
  | cons p ps ih =>
    have on : (Comparison.less 19 159).target s=some true := by norm_num [Comparison.target,zero,flag,head,nil_,sampleHead,name]
    have here : s.reg 160=.ptr p.1 := head
    obtain ⟨v,one,frame,upper,good,held⟩ := push_run s p old pending.1 hull (apart p List.mem_cons_self) here top nil_ zero
    have read_ : read v.heap p.1 7=some (sampleHead ps) := (frame.2 p.1 7 (.inr (by decide))).trans pending.2.1
    let w := v.put 160 (sampleHead ps)
    let t := w.put 159 (.scalar (if w.reg 160=w.reg 5 then 0 else 1))
    have advance : (load 160 7 160 : Code).exec v=some w := read_exec ((held _ (.inr rfl)).trans here) read_
    have done_ : nextInput.exec v=some t := by simp only [nextInput,Script.exec,advance,Option.bind_some,check_input,t]
    have low (j : Reg) (bound : j.val<150) : t.reg j=s.reg j := by
      have a : j≠159 := fun eq => by subst j;contradiction
      have b : j≠160 := fun eq => by subst j;contradiction
      exact (Function.update_of_ne a ..).trans ((Function.update_of_ne b ..).trans (held _ (.inl bound)))
    obtain ⟨fresh,un⟩ := List.nodup_cons.mp unique
    have dis (q : Row) (mem : q∈ps) : q.1∉(pushRows p old).map Prod.fst := by
      intro hit;obtain ⟨z,zm,e⟩ := List.mem_map.mp hit
      rcases List.mem_cons.mp (push_subset _ _ zm) with rfl|orig
      · exact fresh (e ▸ List.mem_map_of_mem mem)
      · exact apart q (.tail _ mem) (e ▸ List.mem_map_of_mem orig)
    obtain ⟨z,rest,stable,top',rows,regs⟩ := ih t (pushRows p old) (frame.copyPending pending.2.2) good un dis rfl upper
      ((low _ (by decide)).trans nil_) ((low _ (by decide)).trans zero) rfl
    have body := Routine.seq_runs 5 one (nextInput.sound 5 done_).1
    have all_ := Routine.while_step on body rest
    have vs : v.size=s.size := congrArg Finset.card frame.1
    have ts : t.size=s.size := vs
    refine ⟨z,all_.mono ?_ (by rw [vs,ts];simp),frame.append stable,top',rows,fun j bound => (regs j bound).trans (low j bound)⟩
    simp only [scanOverhead,List.length_cons,Nat.mul_add,Nat.mul_one,roll]
    omega

theorem scan_stack (s : Mem) {data base} (buf : SampleStack s data.reverse base) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃ (t : Mem) (rows : List Row),run.Runs s t (start.cost+1+(scanOverhead+2*pushUnit)*data.length+1) s.size ∧
      WritesNext s.heap t.heap (buf.rows.map Prod.fst) ∧ t.reg 161=sampleHead rows ∧ HullRows t.heap rows ∧
      rows.map Prod.snd=(Scan.build data).1 ∧ rows.Sublist buf.rows.reverse ∧ t.reg 149=sampleHead buf.rows ∧ ∀j : Reg,j.val<149 → t.reg j=s.reg j := by
  let retained := s.put 149 (sampleHead buf.rows)
  let v := (retained.put 160 (sampleHead buf.rows)).put 161 .nil
  let u := v.put 159 (.scalar (if v.reg 160=v.reg 5 then 0 else 1))
  have args : start.exec s=some u := by
    have save : (assign (.copy 156 149) : Code).exec s=some retained := by
      change some (s.put 149 (s.reg 156))=_;rw [buf.top]
    have first : (assign (.copy 156 160) : Code).exec retained=some (retained.put 160 (sampleHead buf.rows)) := by
      change some (retained.put 160 (s.reg 156))=_;rw [buf.top]
    have second : (assign (.clear 161) : Code).exec (retained.put 160 (sampleHead buf.rows))=some v := rfl
    simp only [start,Script.exec,save,Option.bind_some,first,second,check_input,u]
  obtain ⟨t,exec,frame,top,rows,reg⟩ := scan_loop u buf.rows [] buf.stored trivial buf.distinct (by simp) rfl rfl nil_ zero rfl
  let out := (roll buf.rows []).1
  have eq := roll_reverse buf.rows.reverse
  rw [List.reverse_reverse,List.map_reverse,buf.values,List.reverse_reverse] at eq
  have len := congrArg List.length buf.values
  simp only [List.length_map,List.length_reverse] at len
  have visits : (roll buf.rows []).2≤2*data.length := (congrArg Prod.snd eq).trans_le (by have w := Scan.visits_le data;omega)
  have bound := Nat.mul_le_mul_left pushUnit visits
  have members : out.Sublist buf.rows.reverse := by simpa using roll_sublist buf.rows []
  refine ⟨t,out,(Routine.seq_runs 5 (start.sound 5 args).1 exec).mono ?_ (by simp [u,v,retained,Store.size,Store.put]),frame,top,rows,congrArg Prod.fst eq,members,
    (reg 149 (by decide)).trans (show u.reg 149=sampleHead buf.rows from rfl),?_⟩
  · rw [len,Nat.add_mul];rw [←Nat.mul_assoc,Nat.mul_comm pushUnit 2] at bound;omega
  · intro j low
    have off (i : Fin 192) (h : 149 ≤ i.val) : j≠i := fun e => (low.trans_le h).ne (congrArg Fin.val e)
    exact (reg j (by omega)).trans (by simp only [u,v,retained,Store.put,Function.update_of_ne (off 149 (by decide)),Function.update_of_ne (off 159 (by decide)),
      Function.update_of_ne (off 160 (by decide)),Function.update_of_ne (off 161 (by decide))])

end DCH.Merger.Physical.PaperReplace.ClippedLookup.HullScan
