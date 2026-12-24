module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.CreateChangeList
import Mathlib.Tactic

/-! A buffered query reads only the original incidence fields. The resulting splice is valid on any later list that agrees throughout that query's closed interval. -/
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

variable {j : Job} {p : CutPatch}

structure Job.Scanned (S T : Finset Point) (H : Finset Shortcut) (E : Finset Point) (Z : Set ℝ)
    (old : List CutGuard) (j : Job) (p : CutPatch) : Prop where
  result : ∃(l r : List CutGuard) (o : Result) (F : Finset Point) (gs : List (MarkerGap S T H)),
    old=l++p.old++r ∧ Window j.lo j.hi l p.old r ∧
    MarkerSchedule Z j.lo j.hi F gs ∧ MarkedColumn F j.lo ∧ MarkedColumn F j.hi ∧ F⊆E ∧
    (∀z∈E,z.1∈Ioo j.lo j.hi → z∈F) ∧ Renewed Z F gs l p.old r (o,p.fresh)

theorem Job.Valid.scanned (ok : j.Valid S T H E Z)
    (orig : ExtentStore S T H old edge) (table : JumpTable T old links) :
    j.Scanned S T H E Z old (j.read edge links).ret := by
  obtain ⟨x,cur,pos,buffer⟩ := ok.scan
  obtain ⟨F,gs,plan,rows,low,high,sub,crop⟩ := ok.rows
  obtain ⟨l,mid,r,rfl,w⟩ := Window.split (a:=j.lo) (b:=j.hi) orig.index.order
  have installed := (w.place plan orig.index table orig.inc rows cur pos orig.active orig.index.separate).1.installed
  have seen := (w.inspect (bufferWalk cur pos) orig.index orig.index.separate orig.inc).1
  simp only [place,TimeM.ret_bind,TimeM.ret_pure,seen] at installed
  simp only [Job.read,TimeM.ret_bind,TimeM.ret_pure,buffer,seen]
  exact ⟨⟨l,r,_,F,gs,rfl,w,plan,low,high,sub,crop,installed⟩⟩

def Job.ProtectedBy (S T : Finset Point) (H N : Finset Shortcut) (E : Finset Point) (Z : Set ℝ)
    (old : List CutGuard) (j : Job) (p : CutPatch) : Prop :=
  ∃(l r : List CutGuard) (o : Result) (F : Finset Point) (gs : List (MarkerGap S T H)),
    old=l++p.old++r ∧ Window j.lo j.hi l p.old r ∧ MarkerSchedule Z j.lo j.hi F gs ∧ F⊆E ∧
    (∀z∈E,z.1∈Ioo j.lo j.hi → z∈F) ∧ Renewed Z F gs l p.old r (o,p.fresh) ∧
    ∀x∈Icc j.lo j.hi,Agrees T (wings l r ∪ o.family) N x

theorem Job.Scanned.commit (scanned : j.Scanned S T H E Z old p)
    (idx : Extents T H old) (curr : ExtentStore S T K next current)
    (same : ∀x∈Icc j.lo j.hi,Agrees T H K x) :
    ∃(N : Finset Shortcut) (new_ : List CutGuard), p.Applies next new_ ∧
      ExtentStore S T N new_ (p.commit current).ret ∧ Changes T K N j.lo j.hi ∧
      j.ProtectedBy S T H N E Z old p := by
  obtain ⟨l,r,o,F,gs,rfl,w,plan,low,high,sub,crop,built⟩ := scanned.result
  obtain ⟨ll,rr,rfl,t⟩ := w.replay plan.order idx curr.index same
  have after_ := built.localRun.commit built.writes plan t curr
  have outside := built.localRun.replay_changes built.writes plan t curr.index
    (fun g m => (idx.members _).mpr ⟨g,(Window.sub ..).subset m,rfl⟩) low high
  exact ⟨_,_,⟨⟨ll,rr,rfl,rfl⟩⟩,after_,outside,l,r,o,F,gs,rfl,w,plan,sub,crop,built,
    fun _ pos => w.at_column idx t curr.index _ pos⟩

end CreateShortcuts

end DCH.Merger
