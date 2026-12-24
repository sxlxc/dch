module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateWindowCommit
import Mathlib.Tactic

/-! Run a list of short scans from the buffers of Phase II. The source fields stay readable until the sweep finishes. Each write targets the current endpoint fields. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay CreateShortcuts ShortcutRuns MarkerGap Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace CreateShortcuts
open ShortcutGuardScan (Ordered Increasing)
variable {l mid r : List CutGuard} {ms : List Point} {blocks : List Block}

variable {K N : Finset Shortcut} {x : ℝ} {old next : List CutGuard} {g : CutGuard}

open MarkerRead (Row Reads)
variable {edge current : Fields} {links : CutGuard → Links}

/-- A buffered scan and the marker rows associated with that scan. -/
structure Job where
  lo : ℝ
  hi : ℝ
  buf : Reestablish.Buffer
  rows : List Row

/-- Two linked sublists delimit a replacement. Their wings stay in place. -/
structure CutPatch where
  old : List CutGuard
  fresh : List CutGuard

def Job.read (j : Job) (edge : Fields) (links : CutGuard → Links) : TimeM ℕ CutPatch := do
  TimeM.tick (8*j.buf.work)
  let mid ← trace edge j.lo (fromBuffer j.buf)
  TimeM.tick (64*mid.length+5)
  let out ← body mid links j.rows j.buf.middle
  pure ⟨mid,out.2⟩

def CutPatch.commit (patch : CutPatch) (current : Fields) : TimeM ℕ Fields :=
  patchLinks current patch.old patch.fresh

def changes (edge : Fields) (links : CutGuard → Links) : List Job → TimeM ℕ (List CutPatch × Fields)
  | [] => do
    TimeM.tick 1
    pure ([],edge)
  | j::js => do
    let p ← j.read edge links
    let (tail,now) ← changes edge links js
    let final_ ← p.commit now
    TimeM.tick 9
    pure (p::tail,final_)

def Job.cost (j : Job) (chain : List Point) :=
  794*openColumns chain j.lo j.hi+290*j.rows.length+2230

structure Job.Valid (S T : Finset Point) (H : Finset Shortcut) (E : Finset Point) (Z : Set ℝ)
    (j : Job) : Prop where
  scan : ∃x,∃cur : Reestablish.Cursor (UpperChain (discretize T H)) x,
    x∈Icc j.lo j.hi ∧ j.buf=cur.collect j.lo j.hi
  rows : ∃F : Finset Point,∃gs : List (MarkerGap S T H),
    MarkerSchedule Z j.lo j.hi F gs ∧ Reads j.rows F gs ∧
    MarkedColumn F j.lo ∧ MarkedColumn F j.hi ∧ F⊆E ∧
    ∀p∈E,p.1∈Ioo j.lo j.hi → p∈F

structure CutPatch.Applies (p : CutPatch) (old next : List CutGuard) : Prop where
  splice : ∃l r,old=l++p.old++r ∧ next=l++p.fresh++r

inductive Applied : List CutGuard → List CutPatch → List CutGuard → Prop
  | done (xs) : Applied xs [] xs
  | cons {p : CutPatch} {ps old mid next} (tail : Applied old ps mid)
      (last : p.Applies mid next) : Applied old (p::ps) next

variable {j : Job}

theorem Job.read_cost (j : Job) (edge current : Fields) (links : CutGuard → Links) :
    let p := j.read edge links
    p.time+(p.ret.commit current).time=
      (place j.lo j.buf edge links j.rows).time+64*p.ret.old.length+5 := by
  simp only [Job.read,CutPatch.commit,place,patchLinks,TimeM.time_bind,TimeM.ret_bind,TimeM.time_pure,
    TimeM.ret_pure,TimeM.time_tick,paint_cost]
  omega

theorem Job.Valid.cost (ok : j.Valid S T H E Z)
    (orig : ExtentStore S T H old edge) (table : JumpTable T old links) (current : Fields) :
    let p := j.read edge links
    p.time+(p.ret.commit current).time≤j.cost (UpperChain (discretize T H)) := by
  obtain ⟨x,cur,pos,buffer⟩ := ok.scan
  obtain ⟨F,gs,plan,rows,_⟩ := ok.rows
  obtain ⟨l,mid,r,rfl,w⟩ := Window.split (a:=j.lo) (b:=j.hi) orig.index.order
  have billed := (w.place plan orig.index table orig.inc rows cur pos orig.active orig.index.separate).2
  have walk := bufferWalk cur pos
  have read_ := (w.inspect walk orig.index orig.index.separate orig.inc).1
  have used := w.visits orig.index orig.index.separate walk.scan
  have size := (cursor_read cur pos).2.2.1
  dsimp only
  rw [Job.read_cost]
  simp only [Job.read,TimeM.ret_bind,TimeM.ret_pure,buffer,read_,Job.cost]
  omega

end CreateShortcuts

end DCH.Merger
