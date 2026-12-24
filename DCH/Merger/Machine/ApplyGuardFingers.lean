module

public import DCH.Merger.Machine.GuardThreadFingers
public import DCH.Merger.Machine.PaperSpliceStage
public import DCH.Merger.ApplyShortcutCursor
import Mathlib.Tactic

/-! Expose both starting pointers of the outward guard walk. Each saved
source neighbor names an incidence row initialized on its signed column.
The projection from an input point to the clipped roof preserves that
column, including for an input above a shortcut. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.GuardFingers
open PointerMachine FingerTree.Code SourceSplice BridgeCode Overlay GuardIndex
open scoped Classical
variable {S V : Finset Point} {G : Finset Shortcut}
local notation "End" => SiteEnd S V G
local notation "C" => PointCertificate S V G
local notation "E" => EdgeEquality S V G
local notation "RRow" => GuardSeek.Row S V G

/-- The two attachment fields are private to the source shell. The public
union locator and the two source list links have distinct fields. -/
def sourceField (d : Bool) : Fin 9 := if d then 7 else 6
def inputReg (d : Bool) : Reg := if d then 8 else 7
def lostReg (d : Bool) : Reg := if d then 51 else 50
def outputReg (d : Bool) : Reg := if d then 57 else 56

def loadHead (d : Bool) : Code :=
  .branch (.equal (lostReg d) 5)
    (.branch (.equal (inputReg d) 5) (assign (.clear (outputReg d)))
      (.seq (load (inputReg d) (sourceField d) (outputReg d)) (load (outputReg d) 2 (outputReg d))))
    (assign (.clear (outputReg d)))

def loadPair : Code := .seq (loadHead false) (loadHead true)

def suffix (d : Bool) (rows : List RRow) (c : Option Cell) :=
  (c.map (fun a => GuardSeek.outward d rows a.point.1)).getD []

/-- The shell attachments select precisely the source columns that went
through the incidence sweep. A signed column is stored in the corresponding
private incidence row. -/
def Attached (h : Storage) (d : Bool) (points : List Incidence.Cell) (src : List Cell) : Prop :=
  ∀ c∈src,∃ id,(id,key d c.point.1)∈points ∧ read h c.addr (sourceField d)=some (.ptr id)

structure Side (h : Storage) (d : Bool) (Q : Finset C) (X : Finset E) (rows : List RRow)
    (loc : End→ℕ) (src : List Cell) where
  archive : GuardSeek.Archive d Q X rows
  thread : GuardSeek.Thread h d loc rows
  incidences : List Incidence.Cell
  fingers : GuardSeek.Fingers h d rows incidences
  attached : Attached h d incidences src

theorem Side.read {h d Q X rows loc src} (side : Side (S:=S) (V:=V) (G:=G) h d Q X rows loc src)
    (c : Cell) (member : c∈src) :
    ∃ id,read h c.addr (sourceField d)=some (.ptr id) ∧
      read h id 2=some (GuardSeek.head (GuardSeek.outward d rows c.point.1)) := by
  obtain ⟨id,mem,ptr⟩ := side.attached c member
  have f := side.fingers _ mem
  have invol : key d (key d c.point.1)=c.point.1 := by cases d <;> simp [key]
  exact ⟨id,ptr,by simpa only [invol] using f⟩

theorem load_one (d : Bool) (s : Mem) {Q : Finset C} {X : Finset E} {rows : List RRow}
    {loc : End→ℕ} {src : List Cell} (side : Side s.heap d Q X rows loc src)
    (c : Option Cell) (saved : Option ℕ) (member : ∀q∈c,q∈src)
    (arg : s.reg (inputReg d)=BridgeCode.word c) (lost : s.reg (lostReg d)=BridgeCode.name saved)
    (null : s.reg 5=.nil) :
    let w := if saved.isSome then Word.nil else GuardSeek.head (suffix d rows c)
    (loadHead d).exec s=some (s.put (outputReg d) w) := by
  cases saved with
  | some e =>
    simp [loadHead,Script.exec,Comparison.target,lost,BridgeCode.name,null,assign,Atom.exec,Assignment.eval]
  | none =>
    cases c with
    | none =>
      simp [loadHead,Script.exec,Comparison.target,lost,arg,BridgeCode.name,BridgeCode.word,null,suffix,GuardSeek.head,assign,Atom.exec,Assignment.eval]
    | some c =>
      obtain ⟨a,at_,field⟩ := side.read c (member c rfl)
      have u : (load (inputReg d) (sourceField d) (outputReg d) : Code).exec s=some (s.put (outputReg d) (.ptr a)) :=
        read_exec (by simpa [BridgeCode.word] using arg) at_
      have u' : (load (outputReg d) 2 (outputReg d) : Code).exec (s.put (outputReg d) (.ptr a))=
          some ((s.put (outputReg d) (.ptr a)).put (outputReg d) (GuardSeek.head (GuardSeek.outward d rows c.point.1))) :=
        read_exec (by simp [Store.put]) field
      simp only [loadHead,Script.exec,Comparison.target,lost,BridgeCode.name,Option.map_none,Option.getD_none,null,decide_true,
        Option.bind_some,↓reduceIte,arg,BridgeCode.word,Option.map_some,Option.getD_some,reduceCtorEq,decide_false,Bool.false_eq_true,
        u,u',suffix,Option.isSome_none,Option.some.injEq]
      simp [Store.put,Function.update_idem]

theorem load_pair {Q : Finset C} {X : Finset E} {rows : Bool→List RRow} {loc : End→ℕ} {src : List Cell}
    (s : Mem) (side : ∀d,Side s.heap d Q X (rows d) loc src)
    (c : Bool→Option Cell) (saved : Bool→Option ℕ) (member : ∀d q,q∈c d → q∈src)
    (arg : ∀d,s.reg (inputReg d)=BridgeCode.word (c d)) (lost : ∀d,s.reg (lostReg d)=BridgeCode.name (saved d))
    (null : s.reg 5=.nil) :
    ∃ t,(loadPair.code 5).Runs s t 11 s.size ∧ t.heap=s.heap ∧
      (∀d,(saved d).isSome=false → t.reg (outputReg d)=GuardSeek.head (suffix d (rows d) (c d))) ∧
      (∀d q,c d=some q → GuardSeek.Thread t.heap d loc (GuardSeek.outward d (rows d) q.point.1) ∧
        GuardSeek.Indexed d Q X (GuardSeek.outward d (rows d) q.point.1) q.point.1) ∧
      ∀ i : Reg,i≠56 → i≠57 → t.reg i=s.reg i := by
  let w (d : Bool) := if (saved d).isSome then Word.nil else GuardSeek.head (suffix d (rows d) (c d))
  let u := s.put 56 (w false)
  let t := u.put 57 (w true)
  have left := load_one false s (side false) (c false) (saved false) (member false) (arg false) (lost false) null
  have right := load_one true u (side true) (c true) (saved true) (member true)
    (by change s.reg 8=_;exact arg true) (by change s.reg 51=_;exact lost true) (by change s.reg 5=_;exact null)
  have a : (loadHead false).exec s=some u := left
  have b : (loadHead true).exec u=some t := right
  have ok : loadPair.exec s=some t := by simp [loadPair,Script.exec,a,b]
  exact ⟨t,(loadPair.sound 5 ok).1.mono (by decide) le_rfl,rfl,
    fun d nh => by cases d <;> simp [t,u,outputReg,Store.put,Function.update,w,nh],
    fun d q _ => ⟨(side d).thread.restrict_outward q.point.1 (side d).archive.sorted,(side d).archive.indexed q.point.1⟩,
    fun i a b => by simp [t,u,Store.put,Function.update,a,b]⟩

end DCH.Merger.Physical.PaperReplace.GuardFingers
