module

public import DCH.Merger.Machine.BridgeFiniteSchedule

/-! Load the two finite-event handles on the old pivot's bridge rooms.
Remove the handles whose persistent event row occurs in the extractor's
retirement stream. One pass suffices for both sides of the pivot. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode.RepairBatch
open PointerMachine FingerTree.Code SourceSplice CertificateDifference Overlay
open FiniteQueue (Ticket)
open scoped Classical

def cancel (i : Reg) : Code := .branch (.equal i 48) (assign (.clear i)) .skip

def lostScan : ℕ→Code
  | 0 => .skip
  | n+1 => .branch (.equal 48 5) .skip (.seq (cancel 66) (.seq (cancel 67) (.seq (load 48 4 48) (lostScan n))))

def without (ids : List ℕ) (w : Word) := if w∈ids.map Word.ptr then Word.nil else w

theorem without_nil (ids : List ℕ) : without ids .nil=.nil := by simp [without]

theorem without_cons (a : ℕ) (ids : List ℕ) (w : Word) :
    without ids (if w=.ptr a then .nil else w)=without (a::ids) w := by
  by_cases h : w=.ptr a
  · simp [h,without]
  · simp [h,without]

theorem cancel_exec (s : Mem) (i : Reg) :
    ∃t,(cancel i).exec s=some t ∧ t.heap=s.heap ∧
      t.reg i=(if s.reg i=s.reg 48 then .nil else s.reg i) ∧ ∀k,k≠i → t.reg k=s.reg k := by
  by_cases eq : s.reg i=s.reg 48
  · refine ⟨s.put i .nil,?_,rfl,by simp [eq,Store.put],fun _ h => Function.update_of_ne h ..⟩
    simp [cancel,Script.exec,Comparison.target,eq,assign,Atom.exec,Assignment.eval]
  · exact ⟨s,by simp [cancel,Script.exec,Comparison.target,eq],rfl,by simp [eq],fun _ _ => rfl⟩

theorem lost_scan (n : ℕ) (s : Mem) (ids : List ℕ) (small : ids.length≤n) (nil_ : s.reg 5=.nil)
    (cur : s.reg 48=nextAt ids .nil) (links : Links s.heap 4 ids .nil) :
    ∃t,(lostScan n).exec s=some t ∧ t.heap=s.heap ∧ t.reg 66=without ids (s.reg 66) ∧
      t.reg 67=without ids (s.reg 67) ∧ ∀k : Reg,k∉[48,66,67] → t.reg k=s.reg k := by
  induction n generalizing s ids with
  | zero =>
    obtain rfl : ids=[] := List.length_eq_zero_iff.mp (Nat.le_zero.mp small)
    exact ⟨s,rfl,rfl,by simp [without],by simp [without],fun _ _ => rfl⟩
  | succ n ih =>
    cases ids with
    | nil =>
      exact ⟨s,by simp [lostScan,Script.exec,Comparison.target,cur,nextAt,nil_],rfl,by simp [without],by simp [without],fun _ _ => rfl⟩
    | cons a ids =>
      have ptr : s.reg 48=.ptr a := cur
      obtain ⟨u,runA,heapA,pa,ka⟩ := cancel_exec s 66
      obtain ⟨v,runB,heapB,pb,kb⟩ := cancel_exec u 67
      let m := v.put 48 (nextAt ids .nil)
      have heap : m.heap=s.heap := heapB.trans heapA
      have pv := (kb 48 (by decide)).trans ((ka 48 (by decide)).trans ptr)
      have next : (load 48 4 48 : Code).exec v=some m := read_exec pv (heap ▸ links.1)
      have keep (k : Reg) (away : k∉[48,66,67]) : m.reg k=s.reg k := by
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at away
        exact (Function.update_of_ne away.1 ..).trans ((kb k away.2.2).trans (ka k away.2.1))
      obtain ⟨t,walk,end_,la,lb,regs⟩ := ih m ids (by simpa using small) ((keep _ (by decide)).trans nil_) rfl (heap ▸ links.2)
      have m66 : m.reg 66=if s.reg 66=.ptr a then .nil else s.reg 66 := by
        change v.reg 66=_
        rw [kb _ (by decide),pa,ptr]
      have m67 : m.reg 67=if s.reg 67=.ptr a then .nil else s.reg 67 := by
        change v.reg 67=_
        rw [pb,ka _ (by decide),ka _ (by decide),ptr]
      exact ⟨t,by simp [lostScan,Script.exec,Comparison.target,ptr,nil_,runA,runB,next,walk],end_.trans heap,
        la.trans (m66 ▸ without_cons ..),lb.trans (m67 ▸ without_cons ..),fun k h => (regs k h).trans (keep k h)⟩

def incidentField (outgoing : Bool) : Fin 9 := if outgoing then 6 else 5

def incidentRows : Code := .seq (load 49 3 65) (.seq (load 65 (incidentField false) 66) (.seq (load 65 (incidentField true) 67) (assign (.copy 42 48))))
def survivingRows : Code := .seq incidentRows (lostScan 12)

theorem surviving_rows (s : Mem) (room : Bool→ℕ) (old : Bool→Word) (ids : List ℕ)
    (pivot : s.reg 49=.ptr (room true)) (mate : read s.heap (room true) 3=some (.ptr (room false)))
    (field : ∀g,read s.heap (room false) (incidentField g)=some (old g)) (nil_ : s.reg 5=.nil)
    (head_ : s.reg 42=nextAt ids .nil) (links : Links s.heap 4 ids .nil) (small : ids.length≤12) :
    ∃t,(survivingRows.code 5).Runs s t survivingRows.cost s.size ∧ t.heap=s.heap ∧
      t.reg 66=without ids (old false) ∧ t.reg 67=without ids (old true) ∧
      ∀k : Reg,k∉[48,65,66,67] → t.reg k=s.reg k := by
  let u := s.put 65 (.ptr (room false))
  let v := u.put 66 (old false)
  let w := v.put 67 (old true)
  let m := w.put 48 (s.reg 42)
  have at_ : (load 49 3 65 : Code).exec s=some u := read_exec pivot mate
  have l : (load 65 (incidentField false) 66 : Code).exec u=some v := read_exec rfl (field false)
  have r : (load 65 (incidentField true) 67 : Code).exec v=some w := read_exec rfl (field true)
  have cp : (assign (.copy 42 48) : Code).exec w=some m := rfl
  obtain ⟨t,scan,heap,lo,hi,regs⟩ := lost_scan 12 m ids small nil_ head_ links
  refine ⟨t,(Script.sound _ 5 (show survivingRows.exec s=some t by simp [survivingRows,incidentRows,Script.exec,at_,l,r,cp,scan])).1,
    heap,lo,hi,?_⟩
  intro k h
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  exact (regs k (by simp [h])).trans ((Function.update_of_ne h.1 ..).trans ((Function.update_of_ne h.2.2.2 ..).trans
    ((Function.update_of_ne h.2.2.1 ..).trans (Function.update_of_ne h.2.1 ..))))

end DCH.Merger.Physical.BridgeCode.RepairBatch
