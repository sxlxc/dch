module

public import DCH.Merger.Machine.ReplaceBlankEntry

/-! Blank Apply Shortcuts leaves both finite repair queues empty. Execute the splice, save and restore the pivot registers around room preparation and initialize both list heads. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow} {ent : BridgeEntry post prior v room}
  {atlas : Atlas I (fun g => cells g A B)} {handle : ℕ} {reuse : Point → Option ℕ} {csp : ℕ}
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas

def clearHeads : Code := .seq (assign (.clear 42)) (assign (.clear 20))

def emptyQueues (t v : Mem) := ((crossReturn t v).put 42 .nil).put 20 .nil

def blankFeed (d : Bool) : Routine Width F :=
  .seq 5 (liftRoutine (spliceEntry d))
    (.seq 5 ((Caller.scopedCall prepareBridges 5).bank (R+R)) (liftRoutine (clearHeads.code 5)))

def blankWork (d : Bool) (n : ℕ) :=
  openTime d n+Caller.allowance R F+clearHeads.cost+1

def blankStart (was : Storage) (d : Bool) (handle : ℕ) (L : List Point) (reuse : Point → Option ℕ) :=
  let m := entryStore (sourceEntry d) (sourceState was d) handle L reuse
  (m.extend (fun _ : Reg => .nil)).extend (fun _ : Fin (R+R) => .nil)

theorem SourceRun.blank_feed (run : SourceRun was d handle L reuse t v) :
    (blankFeed d).Runs (blankStart was d handle L reuse)
      (((emptyQueues t v).extend t.reg).extend (fun _ : Fin (R+R) => .nil))
      (blankWork d L.length) (openPeak was L.length) := by
  let outer := fun _ : Fin (R+R) => Word.nil
  let inner := fun _ : Reg => Word.nil
  have init := lift_routine run.splice inner outer
  have prep := (Caller.scopedCall prepareBridges 5).bank_runs outer
    (Caller.scoped_run prepareBridges 5 inner run.rooms)
  have clear : clearHeads.exec (crossReturn t v)=some (emptyQueues t v) := rfl
  have heads := lift_routine (Script.sound _ (5 : Reg) clear).1 t.reg outer
  have both := Routine.seq_runs (5 : Fin Width) init (Routine.seq_runs (5 : Fin Width) prep heads)
  refine both.mono ?_ ?_
  · unfold blankWork openTime
    omega
  · have last : (crossReturn t v).size≤openPeak was L.length := run.size
    have := run.held
    unfold openPeak at *
    omega

theorem BridgeEntry.blank_delta (ent : BridgeEntry post prior v room)
    (equal : finiteTags (J)=finiteTags I) (dir : ℕ) (addr : Tagged→ℕ) (old : Ray→Option RayRow) :
    ent.MarkedDelta (emptyQueues t v) dir addr old [] [] := by
  have frame : ent.CertificateFrame (emptyQueues t v) dir addr := by
    refine ⟨fun _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ => rfl,?_⟩
    intro j m
    have ne : j≠20 ∧ j≠42 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst j <;> decide
    exact (Function.update_of_ne ne.1 ..).trans (Function.update_of_ne ne.2 ..)
  refine ⟨frame,⟨rfl,trivial,rfl,trivial,?_,?_,by simp [labelled],by simp [labelled]⟩,
    by simp,trivial,by simp,by simp⟩ <;> simp [equal,labelled]

end DCH.Merger.Physical.PaperReplace
